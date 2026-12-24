import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Proof of aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Completely proves H2.R1.H1 (genus-0 r = 2, 5 <= p <= q, s >= 2, one side subseteq {1, 2}):
-- 0. Step 0: b subseteq {1, 2} contradicts |b| <= |c| and |b| + |c| = d - s, so c subseteq {1, 2}
--    and w = max(b) >= 3 always.
-- 1. Part A (w >= 5, not b subseteq {1, w}): 1-vertex digon gluing (glue_digon_multiTree, f1 = q)
--    in Canonical Both-1 mode with Discrete IVT on sorted b_pool (maxGapOk (w - 2)).
-- 2. Part B (w >= 5, b subseteq {1, w}): direct formula for (p, w) = (5, 5), and 1D-Helly induction
--    on xw in [0, bw - 1] for all remaining cases.
-- 3. Part C (w = 4): 1-vertex digon gluing (w1 = 3, w2 = 1 => g1 = g2 = 1) via Discrete IVT for
--    maxGapOk 2, direct 1-variable formulas for b subseteq {1, 4} and c1 = 1 with b2 = 0, b4 = 1,
--    plus concrete d = 15 base maps M4 (p, q = 1 mod 3, c1 = 1) and M4b (p = 5, c1 = 1, b2 = 0, b4 = 1).
-- 4. Part D (w = 3): concrete d = 10 base map M3 (1-glue for p = 5; 2-glue via 1D-Helly on kb for
--    p >= 6) and concrete d = 15 base map M3_p8 (1-glue for p = 8, c1 = 1, b2 = 0).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points
open OMA.R_aist_zieve_conjecture_three_branch_points_R1
open Multiset (replicate mem_add mem_cons mem_cons_self mem_cons_of_mem mem_replicate mem_of_mem_erase mem_erase_of_ne card_add card_cons card_replicate card_erase_of_mem sum_add sum_cons sum_replicate count_add count_cons count_replicate count_singleton cons_erase singleton_add gcd_dvd cons_ne_zero count_pos card_zero card_singleton count_erase_of_ne count_erase_self replicate_add le_sum_of_mem exists_mem_of_ne_zero mem_singleton count_cons_self count_cons_of_ne count_eq_zero mem_map mem_coe card_pos cons_swap mem_filter)
open Finset (mem_univ card_image_of_injective card_univ card_union_of_disjoint disjoint_left sum_union sum_erase_add sum_insert card_insert_of_notMem)
open Subgroup (subset_closure closure_le closure_induction)

private abbrev fS {m n : ℕ} : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv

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
 simp only [mem_orbSet]; exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
 rw [disjoint_left]; intro x ha hb; exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
 ext x
 simp only [mem_orbSet, Finset.mem_singleton]; exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
 classical
 ext x
 rw [mem_orbSet, mem_support_cycleOf_iff]; exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq1 {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a = 1 ↔ p a = a := by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
   have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support; rw [← orbSet_eq_support_cycleOf hne] at h2
   change 2 ≤ oL p a at h2
   omega
 · intro h
   simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
 simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_sc {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
 simp [oL, orbSet_eq_of_sameCycle h]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
 rw [sum_cycleType]
 simpa using Finset.card_le_univ p.support

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹) = fullCycleType p := by
 simp [fullCycleType]

private lemma fct_inv {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p := by
 simp [fullCycleType]

private lemma real_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 subst h; exact hr

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
 p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
 p.symm_apply_apply x

private lemma tr_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
   Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
 have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
     Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
   apply le_antisymm
   · rw [closure_le]
     intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu; rcases hu with rfl | rfl | rfl
     · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
 change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
 rw [heq]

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
     intro hr; have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
     rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
     have hna : p ((p ^ n) u) ≠ a := by
       intro h; have := congrArg (fun z => p⁻¹ z) h; rw [perm_inv_apply p] at this; exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u) ≠ b := by
       intro h; have := congrArg (fun z => p⁻¹ z) h; rw [perm_inv_apply p] at this; exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
     exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
   intro y hy; obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq; have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
   let n := Nat.find hex
   have hn : (p ^ n) a = y := Nat.find_spec hex
   have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
     intro k hk; refine ⟨?_, ?_⟩
     · intro h
       have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
       have hlt : n - (k + 1) < n := by omega
       have h2 : (p ^ (n - (k + 1))) a = y := by
         have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
           rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
         rw [h1, hn] at h3; exact h3
       exact Nat.find_min hex hlt h2
     · intro h
       apply hab; have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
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
   intro y hy; obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq; have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
   let n := Nat.find hex
   have hn : (p ^ n) b = y := Nat.find_spec hex
   have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
     intro k hk; refine ⟨?_, ?_⟩
     · intro h
       apply hab; have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
       exact (sameCycle_of_nat_pow h1).symm
     · intro h
       have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
       have hlt : n - (k + 1) < n := by omega
       have h2 : (p ^ (n - (k + 1))) b = y := by
         have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
           rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
         rw [h1, hn] at h3; exact h3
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
 intro x; constructor
 · intro hx
   obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq; rw [← hn]; exact hpow n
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
     rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]; exact hfix _ (sameCycle_of_nat_pow rfl)
 constructor
 · intro hq
   obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq; rw [hpow n] at hn; exact sameCycle_of_nat_pow hn
 · intro hp
   obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq; exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sc_mswap {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
 intro x; have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
   constructor
   · rintro ⟨k, hk⟩
     refine ⟨k, ?_⟩; have := congrArg (fun z => p⁻¹ z) hk; rw [conj_zpow] at this
     simpa using this
   · rintro ⟨k, hk⟩
     refine ⟨k, ?_⟩; rw [conj_zpow]
     change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
     rw [hk, perm_apply_inv p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
 rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]; simp [sameCycle_symm_apply_right]

private lemma sc_mswap_o {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
 have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
   constructor
   · rintro ⟨k, hk⟩
     refine ⟨k, ?_⟩; have := congrArg (fun z => p⁻¹ z) hk; rw [conj_zpow] at this
     simpa using this
   · rintro ⟨k, hk⟩
     refine ⟨k, ?_⟩; rw [conj_zpow]
     change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
     rw [hk, perm_apply_inv p]
 rw [h1]; have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
 have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h); rw [sameCycle_swap_mul_other p ha' hb']
 exact ⟨fun h => by
     have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma fct_swapm {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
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
   intro x hx; rw [inv_eq_iff_eq]
   have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx; rw [h1.cycleOf_apply, perm_apply_inv p]
 have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
   intro x hx; rw [inv_eq_iff_eq]; exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
   intro x hx; rw [inv_eq_iff_eq]
   have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx; rw [h1.cycleOf_apply, perm_apply_inv p]
 have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
   intro x hx; rw [inv_eq_iff_eq]; exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb := by
   intro x
   by_cases hx : p.SameCycle a x
   · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left; exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x, p.SameCycle a x → r x = x := by
   intro x hx; have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
   change p (ca⁻¹ (cb⁻¹ x)) = x
   rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
 have hr_b : ∀ x, p.SameCycle b x → r x = x := by
   intro x hx; have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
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
   have h1 : ca * cb = cb * ca := hdisj_ab.commute; have h2 : r * ca = ca * r := hdisj_ra.commute
   have h3 : r * cb = cb * r := hdisj_rb.commute; have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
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
   simp only [mem_orbSet, Finset.mem_union]; exact sameCycle_swap_mul p hab x
 have hqa_ne : q a ≠ a := by
   intro h; have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
   exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card = oL p a + oL p b := by
   rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
     card_union_of_disjoint (orbSet_disjoint hab)]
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
   apply Equiv.ext; intro x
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
     have h2 : oL p u = 1 := (oL_eq1 p u).mpr hu; simp [hu, h1, h2]
   · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
     have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu; simp [hu, h1.cycleType, h2]
 have hua := hunit a; have hub := hunit b; have hqle := cycleType_sum_le q; have hple := cycleType_sum_le p
 have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
     (d - q.cycleType.sum) = d - p.cycleType.sum := by
   have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
   have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
     rw [hp_ct]; simp [add_assoc]
   have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
   have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2; omega
 have hrep : replicate (d - p.cycleType.sum) 1 =
     (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
     replicate (d - q.cycleType.sum) 1 := by
   rw [← hfix_cnt, replicate_add, replicate_add]; congr 1; congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType + replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
   p.cycleType + replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
 rw [hrep, hq_ct, hp_ct]
 have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
 rw [hpair, ← hua.1, ← hub.1]; simp only [ca, cb]; abel

private lemma fct_mswap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
 have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
 rw [h, fullCycleType_conj]; exact fct_swapm p hab

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a = oL p a + oL p b := by
 have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
   ext x
   simp only [mem_orbSet, Finset.mem_union]; exact sameCycle_swap_mul p hab x
 simp only [oL, horb, card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a = oL p a + oL p b := by
 have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
   ext x
   simp only [mem_orbSet, Finset.mem_union]; exact sc_mswap p hab x
 simp only [oL, horb, card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x = oL p x := by
 have horb : orbSet (swap a b * p) x = orbSet p x := by
   ext y
   simp only [mem_orbSet]; exact sameCycle_swap_mul_other p ha hb
 simp [oL, horb]

private lemma oL_mswap_o {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x = oL p x := by
 have horb : orbSet (p * swap a b) x = orbSet p x := by
   ext y
   simp only [mem_orbSet]; exact sc_mswap_o p ha hb
 simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
 toFun := Fin.cases 0 (fun i => (p i).succ)
 invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv := Fin.cases rfl (fun i => by simp)
 right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ext0 p i.succ = (p i).succ := rfl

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
   obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; rw [← ext0_pow, ext0_succ] at hk; exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
 · intro h
   obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (ext0 p).SameCycle i.succ 0 := by
 intro h; have := h.symm.eq_of_left (ext0_zero p); exact Fin.succ_ne_zero i this.symm

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
 (oL_eq1 (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (ext0 p) i.succ = oL p i := by
 have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [mem_orbSet, ext0_not_sameCycle_zero]
   · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
     exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
 simp only [oL, hbij, card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
   (ext0 p).cycleType = p.cycleType := by
 let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
   { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
     invFun := fun x => x.1.pred x.2
     left_inv := fun i => Fin.pred_succ i
     right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : ext0 p = p.extendDomain f := by
   apply Equiv.ext; intro x; refine Fin.cases ?_ (fun i => ?_) x
   · rw [ext0_zero]
     symm; exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
   · rw [ext0_succ]
     symm; exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (ext0 p) = fullCycleType p + {1} := by
 have hle := cycleType_sum_le p; simp only [fullCycleType, ext0_cycleType]
 have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
 rw [hsub, replicate_add, Multiset.replicate_one, add_assoc]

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
   rw [tr_iff_yz hmul]; have htr_yz := (tr_iff_yz hxyz).mp htr
   let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
   have hy' : y' ∈ G := subset_closure (by simp); have hz' : z' ∈ G := subset_closure (by simp)
   have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
     intro a; refine ⟨?_, ⟨z', hz', rfl⟩⟩
     by_cases hau : a = u
     · subst hau
       exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
     · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
       exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
       ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a; rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a; exact ⟨1, G.one_mem, rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a; rcases ih2 a with ⟨g2, hg2, h2⟩
       rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩; exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
     | inv f _ ih =>
       intro a; rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
       refine ⟨g⁻¹, G.inv_mem hg, ?_⟩; have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
       rw [← h', perm_inv_apply g]
   have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
     intro i; rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
     rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩; exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
   intro i j; have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j; rcases h0i with ⟨gi, hgi, hi⟩
   rcases h0j with ⟨gj, hgj, hj⟩; exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
 have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
 have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
 have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
   have h := fct_mswap (ext0 x) hnx; rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
   have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
   rw [hpair] at h
   simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
 have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
   have h := fct_mswap (ext0 y) hny; rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
   have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
   rw [hpair] at h
   simpa [y', t, add_assoc, add_comm, add_left_comm] using h
 have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
 have hy_sc0 : y'.SameCycle u.succ 0 :=
   (sc_mswap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0 = oL y u + 1 := by
   rw [← oL_sc hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
 have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z; refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
 · intro e hne
   have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
     hne ((ext0_sameCycle_succ y u e).mp h)
   have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
     ext0_not_sameCycle_zero y e h.symm
   refine ⟨by rw [oL_mswap_o (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
   rcases (sc_mswap (ext0 y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse
   have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (sc_mswap (ext0 y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_, hsc⟩
   rw [← oL_sc hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
     oL_sc hse]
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
   rw [tr_iff_yz hmul]; have htr_yz := (tr_iff_yz hxyz).mp htr
   let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
   have hy' : y' ∈ G := subset_closure (by simp); have hz' : z' ∈ G := subset_closure (by simp)
   have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
     intro a; refine ⟨⟨y', hy', rfl⟩, ?_⟩
     by_cases haz : z a = u
     · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
     · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
       exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
       ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a; rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a; exact ⟨1, G.one_mem, rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a; rcases ih2 a with ⟨g2, hg2, h2⟩
       rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩; exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
     | inv f _ ih =>
       intro a; rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
       refine ⟨g⁻¹, G.inv_mem hg, ?_⟩; have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
       rw [← h', perm_inv_apply g]
   have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
     intro i; rcases htr_yz u i with ⟨g0, hg0, hgi⟩
     rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩; exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
   intro i j; have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j; rcases h0i with ⟨gi, hgi, hi⟩
   rcases h0j with ⟨gj, hgj, hj⟩; exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
 have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
 have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
 have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
   have h := fct_mswap (ext0 x) hnx; rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
   have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
   rw [hpair] at h
   simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
 have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
 have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
   have h := fct_swapm (ext0 z) hnz; rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
   have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
   rw [hpair] at h
   simpa [z', t, add_assoc, add_comm, add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
 have hoL_z0 : oL z' 0 = oL z u + 1 := by
   rw [← oL_sc hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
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
   rw [← oL_sc hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
     oL_sc hse]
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
   rw [tr_iff_yz hmul]; have htr_yz := (tr_iff_yz hxyz).mp htr
   let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
   have hy' : y' ∈ G := subset_closure (by simp); have hz' : z' ∈ G := subset_closure (by simp)
   have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
     intro a; refine ⟨?_, ?_⟩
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
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a; rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a; exact ⟨1, G.one_mem, rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a; rcases ih2 a with ⟨g2, hg2, h2⟩
       rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩; exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
     | inv f _ ih =>
       intro a; rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
       refine ⟨g⁻¹, G.inv_mem hg, ?_⟩; have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
       rw [← h', perm_inv_apply g]
   have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
     intro i; rcases htr_yz u i with ⟨g0, hg0, hgi⟩
     rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩; exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
   intro i j; have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j; rcases h0i with ⟨gi, hgi, hi⟩
   rcases h0j with ⟨gj, hgj, hj⟩; exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
 have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
 have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
 have hfx : fullCycleType x' = fullCycleType x + {1} := by
   have htinv : t = t⁻¹ := by simp [t]
   rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
 have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
   have h := fct_swapm (ext0 y) hny; rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
   have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
   rw [hpair] at h
   simpa [y', t, add_assoc, add_comm, add_left_comm] using h
 have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
   have h := fct_mswap (ext0 z) hnz; rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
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
   rw [← oL_sc hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
     oL_sc hse]
 · intro e hne
   have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
     hne ((ext0_sameCycle_succ z u e).mp h)
   have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
     ext0_not_sameCycle_zero z e h.symm
   refine ⟨by rw [oL_mswap_o (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
   rcases (sc_mswap (ext0 z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse
   have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (sc_mswap (ext0 z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_, hsc⟩
   rw [← oL_sc hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
     oL_sc hse]

/-! ### 2-Edge Subdivision (`lift_subdiv`) for Family 1 (Theta & Dumbbell) -/

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
 have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
   apply Equiv.ext; intro v; refine Fin.cases ?_ (fun i => ?_) v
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

private lemma sc_mswap0 {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
 let t : Perm (Fin (m + 1)) := swap u.succ 0
 let q : Perm (Fin (m + 1)) := ext0 p * t
 have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
 have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
 have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
   intro i hi; have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
   simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
 have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
   intro i
   by_cases hi : i = u
   · rw [hi]
     refine ⟨(2 : ℕ), ?_⟩; rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
   · exact ⟨1, by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v : Fin (m + 1),
       (v = 0 → p.SameCycle a u) →
       (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
       (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
     intro v; refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _
       have hau : p.SameCycle a u := h0 rfl; rw [hq0]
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
     intro v; refine Fin.cases ?_ (fun i => ?_) v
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
       have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a)); rw [perm_apply_inv] at hs; exact ih.trans hs.symm
   have := hpow k
   rwa [hk] at this

private lemma sc_inv {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
 ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
  fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
 have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
   rw [mul_inv_rev, swap_inv]; congr 1
 rw [← sc_inv, hinv_eq, sc_mswap0, sc_inv]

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
     simp only [fullCycleType, count_add, Multiset.count_replicate_self]
     have h0 : p.cycleType.count 1 = 0 := count_eq_zero.mpr (fun h => by
       have := p.two_le_of_mem_cycleType h; omega)
     omega
   rw [one_mul, hct, Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
     ext u; simp [oL_eq1, Perm.mem_support]
   rw [hfilt, Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin]
 · set k := m' + 2
   have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
     have hne1 : 1 ≠ k := by omega
     simp only [fullCycleType, count_add, count_replicate, hne1, ↓reduceIte, add_zero]
     rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]; rfl
   rw [hct]
   let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
     ext u
     simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_biUnion, S]; constructor
     · intro ho
       have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq1 p u).mpr hfix] at ho; omega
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
         have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u; rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
   rw [hbi, Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
       _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne
     have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
     exact hd.disjoint_support

private lemma ex_oL_fct {d m : ℕ} {p : Perm (Fin d)}
   (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
 classical
 have hpos : 0 < (fullCycleType p).count m := count_pos.mpr hm
 have hm_pos : 0 < m := by
   by_contra h0
   have hm0 : m = 0 := by omega
   subst hm0; simp only [fullCycleType, mem_add, mem_replicate] at hm; rcases hm with h | ⟨_, h⟩
   · have := p.two_le_of_mem_cycleType h; omega
   · omega
 have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
   rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u, hu⟩; exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private def HMTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z = 1 ∧ Transitive x y z ∧
   oL x g = b.card + c.card - 1 ∧
   fullCycleType x = (b.card + c.card - 1) ::ₘ replicate (d - (b.card + c.card - 1)) 1 ∧
   fullCycleType y = b ∧ fullCycleType z = c ∧
   (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
   (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
   (ht : HMTree d b c) : HMTree d' b c := by
 subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
   (ht : HMTree d b c) : HMTree d c b := by
 rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _ = 1 := by rw [hxyz]; group
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
     rw [closure_le]; intro s hs
     simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs; rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j; rcases htr i j with ⟨p, hp, hij⟩; exact ⟨p, hsub hp, hij⟩
 have hzi : z⁻¹ = x * y := by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
     _ = x * y := by group
 have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
   intro w; rw [sc_inv, hzi, Perm.mul_apply]; exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g = oL x g := by
   simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sc_inv x g v
 refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
 · rw [hgoL_inv, hgoL, add_comm]
 · rw [fct_inv, hfx, add_comm]
 · rw [fct_inv, hfz]
 · rw [fct_inv, hfy]
 · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
   exact ⟨w, (sc_inv z u w).mpr hw1, (hface_iff w).mpr hw2⟩
 · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
   exact ⟨w, (sc_inv y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HMTree 1 {1} {1} := by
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
     fullCycleType x = k ::ₘ replicate (d - k) 1 ∧
     fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
     oL y u = s1 ∧ oL z u = s2 ∧
     (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
     (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
     x * y * z = 1 ∧ Transitive x y z ∧
     oL x g = k ∧
     fullCycleType x = k ::ₘ replicate (d + r - k) 1 ∧
     fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
     oL y u = s1 + r ∧ oL z u = s2 + r ∧
     (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
     (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
 induction r with
 | zero => intro d k s1 s2 b c _ h; simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0; rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
   rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
   let t := swap u.succ (0 : Fin (d + r + 1))
   let x' := t * ext0 x * t
   let y' := t * ext0 y
   let z' := ext0 z * t
   let g' := t g.succ
   have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
     intro a b; have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
     rw [hconj]; constructor
     · rintro ⟨n, hn⟩
       refine ⟨n, ?_⟩; have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
       rw [h1, Perm.mul_apply, Perm.mul_apply] at hn; have h2 := congrArg t hn; have hti : t⁻¹ a = t a := by simp [t]
       rw [hti] at h2
       simpa [t] using h2
     · rintro ⟨n, hn⟩
       refine ⟨n, ?_⟩; have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
       rw [h1, Perm.mul_apply, Perm.mul_apply]; have hti : t⁻¹ a = t a := by simp [t]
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
   have hfx'' : fullCycleType x' = k ::ₘ replicate (d + (r + 1) - k) 1 := by
     change fullCycleType (t * ext0 x * t) = _
     rw [hfx', hfx]
     have hrep : replicate (d + r - k) 1 + {1} = replicate (d + (r + 1) - k) 1 := by
       rw [add_comm, singleton_add, ← Multiset.replicate_succ]; congr 1; omega
     rw [Multiset.cons_add, hrep]
   have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
     rw [hfy, hyu] at hfy'
     have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
       rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
       simp only [← singleton_add]; abel
     exact add_right_cancel h1
   have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
     rw [hfz, hzu] at hfz'
     have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
       rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
       simp only [← singleton_add]; abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
     intro e he; rw [hsc_x']; have h1 : t g' = g.succ := by simp [g', t]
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
       exact ⟨w.succ, h0_z.symm.trans ((sc_mswap0 z u u w).mpr hw1), hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w, hw1, hw2⟩
       exact ⟨w.succ, (sc_mswap0 z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
   (ht : HMTree d b ((y0 - m) ::ₘ c)) :
   HMTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
 rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
 have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact mem_cons_self _ _
 rcases ex_oL_fct hmem with ⟨u0, hu0⟩; rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
 have hu_oL : oL z u = y0 - m := by rw [← oL_sc hu_sc, hu0]
 have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
   rw [← oL_sc hu_face, hgoL]
 rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
 let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
 let y1 := ext0 y
 let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
 let g1 : Fin (d + 1) := g.succ
 have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
 have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
   have hsc_gu : x1.SameCycle g1 (y u).succ := (sc_mswap0 x (y u) g (y u)).mpr hu_face; rw [oL_sc hsc_gu]
   have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u); have ho := oL_mul_swap_left (ext0 x) hns
   rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
 have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1 := by
   rw [hfx, hxu_oL, hk_eq] at hfx1
   have h1 : fullCycleType x1 + {b.card + c.card} =
       ((b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
     rw [hfx1]; have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
     rw [hrep]; simp only [← singleton_add]; abel
   exact add_right_cancel h1
 have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
   rw [hfy1, hfy, add_comm, singleton_add]
 have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
   rw [hfz, hu_oL] at hfz1
   have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
     rw [hfz1]; simp only [← singleton_add]; abel
   exact add_right_cancel h1
 have hx1_g0 : x1.SameCycle g1 0 := by
   have hsc_gu : x1.SameCycle g1 (y u).succ := (sc_mswap0 x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
 have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
   intro v; refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
   · rcases hyf e with ⟨w, hw1, hw2⟩
     exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
       by simpa [y1, ext0_succ] using (sc_mswap0 x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
   intro v; refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
   · rcases hzf e with ⟨w, hw1, hw2⟩
     exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
       by simpa [y1, ext0_succ] using (sc_mswap0 x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
     x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
     oL x1 g1 = b.card + c.card + 1 ∧
     fullCycleType x1 = (b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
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

private lemma mt_inf {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
   (ht : HMTree d b c) :
   HMTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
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
         rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]; exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
         rw [dif_neg hk]; dsimp only; rw [dif_neg hnot0, perm_inv_apply, hkl]
     right_inv := fun ⟨e, k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1 + 1 < g := by omega
         rw [dif_pos hk]; dsimp only; rw [dif_pos hlt]; exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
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
         rw [dif_pos hk]; dsimp only; rw [dif_pos hlt]; exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
         rw [dif_neg hk]; dsimp only; rw [dif_neg hnot_glast, perm_inv_apply, hkz]
     right_inv := fun ⟨e, k⟩ => by
       dsimp only
       by_cases hk : k.val + 1 < g
       · rw [dif_pos hk]; dsimp only
         rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]; exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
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
     intro hj; rw [pow_succ', Perm.mul_apply, ih (by omega)]; simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
 have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
   intro e; have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
   rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]; have hnot : ¬ (g - 1 + 1 < g) := by omega
   simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
 have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
     have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
     rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]; exact hYp_g ((y ^ (n : ℤ)) e)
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
     intro hj; rw [pow_succ', Perm.mul_apply, ih (by omega)]; have hpos : 0 < g - 1 - j := by omega
     simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
 have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
   intro e; have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
   rw [hpow, Perm.mul_apply]
   have hz_step : Zp (e, z0) = (z e, glast) := by
     simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
   rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]; exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
 have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
     have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
     rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]; exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
     rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
     rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
   ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ), by
     rw [zpow_natCast]; have h := hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
   intro e1 e2 k1 k2
   have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred]; constructor
   · rintro ⟨m, hm⟩
     let q : ℤ := m / (g : ℤ)
     let r : ℤ := m % (g : ℤ)
     have hm_eq : m = r + q * (g : ℤ) := by
       have := Int.emod_add_mul_ediv m (g : ℤ); linarith
     have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity); have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm; have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
     rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm; have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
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
   rw [hred]; constructor
   · rintro ⟨m, hm⟩
     let q : ℤ := m / (g : ℤ)
     let r : ℤ := m % (g : ℤ)
     have hm_eq : m = r + q * (g : ℤ) := by
       have := Int.emod_add_mul_ediv m (g : ℤ); linarith
     have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity); have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
     by_cases hr_zero : r = 0
     · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
       exact ⟨q, congrArg Prod.fst hm⟩
     · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
       have hr_lt : r.toNat - 1 < g := by omega
       rw [hr1, zpow_add_one, Perm.mul_apply] at hm
       have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
       rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
       have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm; simp [z0] at h2; omega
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
   intro e1 e2 k; constructor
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
   rw [tr_iff_yz hXYZ']; have htr_yz := (tr_iff_yz hxyz).mp htr
   let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
   have hY_mem : Y ∈ G := subset_closure (by simp); have hZ_mem : Z ∈ G := subset_closure (by simp)
   have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
     ⟨Y ^ k.val, G.pow_mem hY_mem _, by
       change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
       rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
       ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
     intro p0 hp0
     induction hp0 using closure_induction with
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
       intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩; refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
       rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
   intro i j; rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
   rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩; rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
   rcases htr_yz ei ej with ⟨p0, hp0, h0⟩; rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
   rcases hlift_k ej kj with ⟨p3, hp3, h3⟩; refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
   rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
 have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
   intro P u v; constructor
   · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
     rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
   · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
     rw [← map_zpow, hΦ_apply, hn]
 have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
     oL (Φ P) (φ u) = oL P u := by
   intro P u; simp only [oL]; refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha; rw [mem_orbSet] at ha ⊢
     have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
   · intro a1 _ a2 _ h; exact φ.symm.injective h
   · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
     rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
   intro e k
   have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
     ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
   rw [oL, horb, Finset.card_product, card_univ, Fintype.card_fin, mul_comm, ← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
   intro e k
   have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
     ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
   rw [oL, horb, Finset.card_product, card_univ, Fintype.card_fin, mul_comm, ← oL]
 have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
   intro e; simp only [oL]; refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
   · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
     rw [mem_orbSet, hXp_sc0] at h1 h2; exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
   (oL_eq1 Xp (e, k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k, oL P (e, k) = g * oL p e) →
     fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m = 0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0 = 0 := count_eq_zero.mpr (fun h => by
       rcases ex_oL_fct h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q, hq, h0⟩; rcases ex_oL_fct hq with ⟨u, hu⟩
       have hq_pos : 0 < q := hu ▸ oL_pos p u; exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1, h2]
   have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0; apply Nat.eq_of_mul_eq_mul_left hm_pos; rw [mul_count_fullCycleType]
   have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
       (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
     refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu; rw [Finset.mem_filter] at hu ⊢
       refine ⟨mem_univ _, ?_⟩; have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
       rw [Prod.mk.eta] at h1; rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]; exact hu.2
     · intro u1 _ u2 _ h; exact φ.symm.injective h
     · intro v hv; rw [Finset.mem_filter] at hv
       refine ⟨φ v, ?_, φ.symm_apply_apply v⟩; rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩; rw [hoL_congr, hoL_P]; exact hv.2
   rw [hcard_eq]
   by_cases hdvd : g ∣ m
   · rcases hdvd with ⟨q, rfl⟩
     have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
         (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
       ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
     rw [hfilt, Finset.card_product, card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt]; ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
       rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
     rw [hemp, Finset.card_empty, hcnt0, mul_zero]
 have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ replicate (d * g - (b.card + c.card - 1)) 1 := by
   classical
   have hX_add : fullCycleType X = fullCycleType x + replicate (d * (g - 1)) 1 := by
     ext m
     by_cases hm0 : m = 0
     · subst hm0
       have h1 : (fullCycleType X).count 0 = 0 := count_eq_zero.mpr (fun h => by
         rcases ex_oL_fct h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
       have h2 : (fullCycleType x + replicate (d * (g - 1)) 1).count 0 = 0 := by
         simp only [count_add, count_replicate, one_ne_zero, ↓reduceIte, add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases ex_oL_fct h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
       rw [h1, h2]
     have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0; apply Nat.eq_of_mul_eq_mul_left hm_pos
     rw [mul_count_fullCycleType, count_add, mul_add, mul_count_fullCycleType]
     have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
         (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
       refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu; rw [Finset.mem_filter] at hu ⊢
         exact ⟨mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
       · intro u1 _ u2 _ h; exact φ.symm.injective h
       · intro v hv; rw [Finset.mem_filter] at hv
         exact ⟨φ v, Finset.mem_filter.mpr ⟨mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1 : m = 1
     · subst hm1
       have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
           ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
         ext ⟨e, k⟩
         simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_union, Finset.mem_product,
           Finset.mem_singleton, Finset.mem_erase]
         by_cases hk : k = z0
         · subst hk; simp [hoL_X0]
         · simp [hk, hoL_Xk e k hk]
       rw [hpart, card_union_of_disjoint, Finset.card_product, Finset.card_product,
         Finset.card_singleton, mul_one, card_univ, Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
         Multiset.count_replicate_self, one_mul]
       rw [disjoint_left]; intro ⟨e, k⟩ h1 h2; simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
       exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
           (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
         ext ⟨e, k⟩
         simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
         by_cases hk : k = z0
         · subst hk; simp [hoL_X0]
         · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
       rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, count_replicate,
         if_neg (Ne.symm hm1), mul_zero, add_zero]
   rw [hX_add, hfx, Multiset.cons_add, ← replicate_add]; congr 1
   have hkd : b.card + c.card - 1 ≤ d := by
     have h1 := congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum = d := by
       simp only [fullCycleType, sum_add, sum_replicate, smul_eq_mul, mul_one]; have := cycleType_sum_le x; omega
     rw [hsumx] at h1; simp only [sum_cons, sum_replicate, smul_eq_mul, mul_one] at h1; omega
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
   rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩; rcases hyf e with ⟨w, hw1, hw2⟩
   refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
   have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
     rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
     change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
     rw [dif_neg hnot_glast]
   rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
 · intro u
   rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩; rcases hzf e with ⟨w, hw1, hw2⟩
   refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
   have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
     rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
     change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
     rw [dif_neg hnot_glast]
   rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma ms_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
   (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a := hdvd a (mem_cons_self _ _); have ht := ih (fun x hx => hdvd x (mem_cons_of_mem hx)); refine ⟨?_, ?_⟩
   · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons, sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma ms_min_ex {s : Multiset ℕ} (hs : s ≠ 0) :
   ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t = 0
   · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
   · rcases ih ht with ⟨m, hm, hmin⟩
     by_cases ham : a ≤ m
     · refine ⟨a, mem_cons_self _ _, fun y hy => ?_⟩
       rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m, mem_cons_of_mem hm, fun y hy => ?_⟩
       rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma ms_max_ex {s : Multiset ℕ} (hs : s ≠ 0) :
   ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t = 0
   · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
   · rcases ih ht with ⟨m, hm, hmax⟩
     by_cases hma : m ≤ a
     · refine ⟨a, mem_cons_self _ _, fun y hy => ?_⟩
       rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m, mem_cons_of_mem hm, fun y hy => ?_⟩
       rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma ms_sum_ge {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
   s.card * m ≤ s.sum := by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha := h a (mem_cons_self _ _); have ht := ih (fun x hx => h x (mem_cons_of_mem hx))
   simp only [card_cons, sum_cons, Nat.add_mul, one_mul]; omega

private lemma ms_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
   0 < s.gcd := by
 rcases exists_mem_of_ne_zero hs with ⟨x, hx⟩
 by_contra h0
 have hg0 : s.gcd = 0 := by omega
 have hx0 : x = 0 := by
   have := gcd_dvd hx; rw [hg0] at this; exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
   (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
   (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
   (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
   x ≤ d + 2 - (b.card + c.card) := by
 have h1 : b.card * x ≤ d := hbsum ▸ ms_sum_ge hxb; have h2 : c.card * x ≤ d := hcsum ▸ ms_sum_ge hxc
 have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
 set u := b.card + c.card
 set f := d + 2 - u
 have hu4 : 4 ≤ u := by omega
 have hf1 : 1 ≤ f := by omega
 have hd_eq : d = u + f - 2 := by omega
 by_contra hgt
 have hxf : f + 1 ≤ x := by omega
 have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf; have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
 zify at hu4 hf1 hbound2; nlinarith

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b := by
 by_cases hab : a = b
 · subst hab; exact hb
 · exact (mem_erase_of_ne hab).mpr ha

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
   have := congrArg Multiset.sum (cons_erase hxb_in); rw [hbsum, sum_cons] at this; dsimp only [b_rest]; omega
 have hbr_card : b_rest.card = b.card - 1 := card_erase_of_mem hxb_in
 set c1 := (yc - xb) ::ₘ (c.erase yc)
 set g1 := (b_rest + c1).gcd
 by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
 · exact ⟨yc, hyc_in, hxb_lt, h1⟩
 · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
     multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2 : 2 ≤ g1 := by
     have hg1_pos : 0 < g1 := ms_gcd_pos (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt; have hg1_1 : g1 = 1 := by omega
     rw [hg1_1, one_mul] at h1; omega
   have hce_ne : c.erase yc ≠ 0 := by
     intro h0; have := congrArg Multiset.card h0; rw [card_erase_of_mem hyc_in] at this; simp at this; omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩; have hy2_in : y2 ∈ c := mem_of_mem_erase hy2_er
   have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have hg1_dvd_sub1 : g1 ∣ yc - xb := gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb := by
     intro hdvd
     have hdvd_yc : g1 ∣ yc := by
       have : yc = (yc - xb) + xb := by omega
       rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b + c, g1 ∣ z := by
       intro z hz; rcases mem_add.mp hz with h | h
       · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall; rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
   have hxb_lt2 : xb < y2 := by
     have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
     have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er); omega
   set c2 := (y2 - xb) ::ₘ (c.erase y2)
   set g2 := (b_rest + c2).gcd
   by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
   · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
   · exfalso
     have hg2_ge2 : 2 ≤ g2 := by
       have hg2_pos : 0 < g2 := ms_gcd_pos (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt; have hg2_1 : g2 = 1 := by omega
       rw [hg2_1, one_mul] at h2; omega
     have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have hcop : Nat.Coprime g1 g2 := by
       rw [Nat.Coprime]; apply Nat.eq_one_of_dvd_one
       set p := Nat.gcd g1 g2
       have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2; have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
       have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
       have hp_xb : p ∣ xb := by
         have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1; have : xb = yc - (yc - xb) := by omega
         rw [this]; exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b + c, p ∣ z := by
         intro z hz; rcases mem_add.mp hz with h | h
         · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
     have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
       apply ms_sum_ge; intro z hz
       exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem := (c.erase yc).erase y2
     have hcr_card : c_rem.card = c.card - 2 := by
       dsimp only [c_rem]; rw [card_erase_of_mem hy2_er, card_erase_of_mem hyc_in]; simp only [Nat.pred_eq_sub_one]; omega
     have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
       apply ms_sum_ge; intro z hz; have hz1 : z ∈ c.erase yc := mem_of_mem_erase hz; have hzc : z ∈ c := mem_of_mem_erase hz1
       have hz2 : z ∈ c.erase y2 := by
         have h1' := cons_erase hy2_er
         have h2' := cons_erase hyc_in
         have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
           rw [← h2', ← h1', cons_swap]
         have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
         rw [h4']; exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
       have h1' := congrArg Multiset.sum (cons_erase hy2_er); have h2' := congrArg Multiset.sum (cons_erase hyc_in)
       rw [hcsum, sum_cons] at h2'; rw [sum_cons] at h1'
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
       intro heq; have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
       rw [Nat.Coprime, ← heq] at hcop; rw [hcop] at this; have := Nat.le_of_dvd (by decide) this; omega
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

private lemma univ_mTree (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card + c.card = n →
   b ≠ 0 → c ≠ 0 →
   (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
   b.sum = d → c.sum = d →
   (b + c).gcd * (b.card + c.card - 1) ≤ d →
   HMTree d b c := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card + c.card = n →
       b ≠ 0 → c ≠ 0 →
       (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
       b.sum = d → c.sum = d →
       (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
       HMTree d b c := by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle; have hb_pos_c : 1 ≤ b.card := card_pos.mpr hb0
     have hc_pos_c : 1 ≤ c.card := card_pos.mpr hc0
     by_cases hb1 : b.card = 1
     · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
       have hbv : bv = d := by simpa using hbsum
       subst bv; have hn1 : 1 + c.card = n := by simpa using hn
       by_cases hc1 : c.card = 1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
         have hcv : cv = d := by simpa using hcsum
         subst cv
         have hd1 : d = 1 := by
           have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
             simp only [mem_add, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd; have hd_pos : 0 < d := hbpos d (by simp); have := Nat.le_of_dvd (by decide) hdvd; omega
         subst hd1; exact multiTree_base_one
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
         set c_rest := c.erase c0
         have hcr_ne : c_rest ≠ 0 := by
           intro h0; have := congrArg Multiset.card h0; rw [card_erase_of_mem hc0_in] at this; simp at this; omega
         have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum : c_rest.sum = d - c0 := by
           have := congrArg Multiset.sum (cons_erase hc0_in); rw [hcsum, sum_cons] at this; dsimp only [c_rest]; omega
         have hc0_lt : c0 < d := by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩; have h1 := le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
         have hcr_card : c_rest.card = c.card - 1 := card_erase_of_mem hc0_in
         have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
           have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
             ms_sum_ge (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton]; rw [hcr_sum] at h1; have : 1 + c_rest.card - 1 = c_rest.card := by omega
           rw [this, mul_comm]; exact h1
         have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
           (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s := multiTree_symm hsub
         have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
           have := ms_sum_ge (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz); simp [hcr_sum] at this ⊢; omega
         have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1 : c.card = 1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
         have hcv : cv = d := by simpa using hcsum
         subst cv; have hn1 : b.card + 1 = n := by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
         set b_rest := b.erase b0
         have hbr_ne : b_rest ≠ 0 := by
           intro h0; have := congrArg Multiset.card h0; rw [card_erase_of_mem hb0_in] at this; simp at this; omega
         have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum : b_rest.sum = d - b0 := by
           have := congrArg Multiset.sum (cons_erase hb0_in); rw [hbsum, sum_cons] at this; dsimp only [b_rest]; omega
         have hb0_lt : b0 < d := by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩; have h1 := le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
         have hbr_card : b_rest.card = b.card - 1 := card_erase_of_mem hb0_in
         have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
           have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
             ms_sum_ge (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton]; rw [hbr_sum] at h1; have : b_rest.card + 1 - 1 = b_rest.card := by omega
           rw [this, mul_comm]; exact h1
         have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
           (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
           have := ms_sum_ge (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz); simp [hbr_sum] at this ⊢; omega
         have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres := multiTree_cast (d' := d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       · -- Both b.card >= 2 and c.card >= 2!
         have hb2 : 2 ≤ b.card := by omega
         have hc2 : 2 ≤ c.card := by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
             (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
             b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
             HMTree d b' c' := by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
           rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
           have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
             by_cases h12 : u1 ≤ u2
             · exact ⟨u1, u2, rfl, h12⟩
             · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
           rcases hord with ⟨b1, b2, hpair, hb12⟩; rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2 + c'.card = n := by simpa using hn'
           have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
           have hc'_ne : c' ≠ 0 := card_pos.mp (by omega); rcases ms_max_ex hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
           have hb1_pos : 0 < b1 := hb'pos b1 (by simp); have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
           have hb12_sum : b1 + b2 = d := by simpa using hb'sum
           by_cases hlt_max : b1 < cmax
           · set c_er := c'.erase cmax
             set c2 := (cmax - b1) ::ₘ c_er
             have hc2_sum : c2.sum = d - b1 := by
               have := congrArg Multiset.sum (cons_erase hcmax_in)
               rw [hc'sum, sum_cons] at this; simp only [c2, c_er, sum_cons]; omega
             have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card : c2.card = c'.card := by
               simp only [c2, card_cons, c_er, card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
             have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
               have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                 ms_sum_ge (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton]; rw [hc2_sum] at h1; have : 1 + c2.card - 1 = c2.card := by omega
               rw [this, mul_comm]; exact h1
             have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
               (by simp [hc2_card]; omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
               have h1 := ms_sum_ge (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
               simp only [mul_one, hc2_sum, c2, card_cons] at h1; simp only [card_singleton]; omega
             have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
               hb1_pos hlt_max hle_att hsub
             have hres := multiTree_cast (d' := d) (by omega) hatt
             have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
             rw [hbe, cons_erase hcmax_in] at hres; exact hres
           · -- cmax <= b1 <= b2!
             rcases ms_min_ex hc'_ne with ⟨x, hx_in, hx_le⟩
             set c_er := c'.erase x
             have hcer_ne : c_er ≠ 0 := by
               intro h0; have := congrArg Multiset.card h0; rw [card_erase_of_mem hx_in] at this; simp at this; omega
             have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum : c_er.sum = d - x := by
               have := congrArg Multiset.sum (cons_erase hx_in); rw [hc'sum, sum_cons] at this; dsimp only [c_er]; omega
             have hcer_card : c_er.card = c'.card - 1 := card_erase_of_mem hx_in
             have hx_lt_b2 : x < b2 := by
               by_contra hge
               have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
               have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
               have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                 have := hx_le z hz; have := hcmax_ge z hz; omega
               have hcs : c'.sum = c'.card * b2 := by
                 have h1 : c' = replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                 conv_lhs => rw [h1]; simp [smul_eq_mul]
               have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h; rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all; have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
               rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
             have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
               multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                 (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HMTree d {b1, b2} c' := by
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
               rw [hbe, cons_erase hx_in] at hres; exact hres
             by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
             · exact htry_b2 hgd1
             · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
               set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
               have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1 := ms_gcd_pos (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h; rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1 ≤ d - x := by
                 rw [← hcer_sum]; exact ms_sum_ge (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum : g1 ∣ d - x := by
                 have h1 : g1 ∣ b1 := gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2 : g1 ∣ b2 - x := gcd_dvd (mem_add.mpr (Or.inl (by simp))); have : d - x = b1 + (b2 - x) := by omega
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
                 intro z hz; have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt : g1 + 1 ≤ z := by omega
                 have hrest := ms_sum_ge (s := c_er.erase z) (m := g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs := congrArg Multiset.sum (cons_erase hz); have hc' := card_erase_of_mem hz
                 rw [hc', Nat.pred_eq_sub_one] at hrest; rw [hcer_sum, hcer_eq_g1, sum_cons] at hs
                 have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                   have h1 : 1 ≤ c_er.card := card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                   rw [Nat.add_mul, one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x := by
                 intro hdx; have hdb1 : g1 ∣ b1 := gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x := gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2 : g1 ∣ b2 := by
                   have : b2 = (b2 - x) + x := by omega
                   rw [this]; exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                   intro z hz; rcases mem_add.mp hz with h | h
                   · simp at h; rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx : z = x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                 have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                 rw [hg1_1, one_mul] at hgd1_gt; omega
               have hx_lt_b1 : x < b1 := by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩; have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                 have hz0_in : z0 ∈ c' := mem_of_mem_erase hz0
                 have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                 have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                 have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max); omega
               set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
               have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                 by_contra h2
                 have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                 have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge : c_er.card * g2 ≤ d - x := by
                   rw [← hcer_sum]; exact ms_sum_ge (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x := by
                   have h1 : g2 ∣ b2 := gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x := gcd_dvd (mem_add.mpr (Or.inl (by simp))); have : d - x = b2 + (b1 - x) := by omega
                   rw [this]; exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q, hq⟩
                 have hg2_pos : 0 < g2 := ms_gcd_pos (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h; rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                 have hq2 : q < c_er.card + 1 := by
                   have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                   have := Nat.lt_of_mul_lt_mul_left this; omega
                 have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                 have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2 : g1 ∣ b2 := hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x := gcd_dvd (mem_add.mpr (Or.inl (by simp))); have : x = b2 - (b2 - x) := by omega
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
               rw [hbe, cons_erase hx_in] at hres; exact hres
         by_cases hb2' : b.card = 2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card = 2
           · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3 ≤ b.card := by omega
             have hc3 : 3 ≤ c.card := by omega
             rcases ms_min_ex hb0 with ⟨xb, hxb_in, hxb_le⟩; rcases ms_min_ex hc0 with ⟨xc, hxc_in, hxc_le⟩
             rcases ms_max_ex hc0 with ⟨yc, hyc_in, hyc_ge⟩; rcases ms_max_ex hb0 with ⟨yb, hyb_in, hyb_ge⟩
             have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
               rintro ⟨h1, h2⟩
               have hall : ∀ z ∈ b + c, z = xb := by
                 intro z hz; rcases mem_add.mp hz with h | h
                 · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                 · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
               have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1 : xb = 1 := by
                 have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
               have hbs : b.sum = b.card := by
                 have h1' : b = replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1']; simp
               have hcs : c.sum = c.card := by
                 have h1' : c = replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1']; simp
               omega
             by_cases hside : xb ≤ xc ∧ xb < yc
             · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y, hy_in, hxb_lty, hgd_next⟩
               set b_er := b.erase xb
               set c_er := c.erase y
               have hber_sum : b_er.sum = d - xb := by
                 have := congrArg Multiset.sum (cons_erase hxb_in); rw [hbsum, sum_cons] at this; dsimp only [b_er]; omega
               have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                 have := congrArg Multiset.sum (cons_erase hy_in); rw [hcsum, sum_cons] at this
                 simp only [sum_cons, c_er]; omega
               have hber_card : b_er.card = b.card - 1 := card_erase_of_mem hxb_in
               have hcer_card : c_er.card = c.card - 1 := card_erase_of_mem hy_in
               have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                 multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                 (by simp [hber_card, hcer_card]; omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h'; omega; exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
               have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb ≤ d := hbsum ▸ le_sum_of_mem hxb_in
               have hres := multiTree_cast (d' := d) (by omega) hatt
               rw [cons_erase hxb_in, cons_erase hy_in] at hres; exact hres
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
                 have := congrArg Multiset.sum (cons_erase hxc_in); rw [hcsum, sum_cons] at this; dsimp only [c_er]; omega
               have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                 have := congrArg Multiset.sum (cons_erase hy_in); rw [hbsum, sum_cons] at this
                 simp only [sum_cons, b_er]; omega
               have hcer_card : c_er.card = c.card - 1 := card_erase_of_mem hxc_in
               have hber_card : b_er.card = b.card - 1 := card_erase_of_mem hy_in
               have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                 multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                 (by simp [hcer_card, hber_card]; omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h'; omega; exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
               have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc ≤ d := hcsum ▸ le_sum_of_mem hxc_in
               have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
               rw [cons_erase hxc_in, cons_erase hy_in] at hres; exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b + c ≠ 0 := by
     intro h; have := congrArg Multiset.card h; simp at this; exact hb0 this.1
   have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
     rcases mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
   have hg_pos : 0 < (b + c).gcd := ms_gcd_pos hbc_ne hbc_pos
   have hd_pos : 1 ≤ d := by
     rcases exists_mem_of_ne_zero hb0 with ⟨x, hx⟩; have h1 : x ≤ b.sum := le_sum_of_mem hx; have := hbpos x hx; omega
   set g := (b + c).gcd
   have hgb : ∀ x ∈ b, g ∣ x := fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx))
   have hgc : ∀ x ∈ c, g ∣ x := fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx)); have hdb := ms_div_gcd hg_pos hgb
   have hdc := ms_div_gcd hg_pos hgc
   have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
   set b' := b.map (· / g)
   set c' := c.map (· / g)
   set d' := d / g
   have hb'sum : b'.sum = d' := by
     apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
   have hc'sum : c'.sum = d' := by
     apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
     rcases mem_map.mp hy with ⟨x, hx, rfl⟩; exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
     rcases mem_map.mp hy with ⟨x, hx, rfl⟩; exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1 : (b' + c').gcd = 1 := by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
       intro x hx; have hgx : g ∣ x := gcd_dvd hx
       have hx_in : x / g ∈ b' + c' := by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3 := Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos' : 0 < (b' + c').gcd := ms_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
     have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
     have heq1 : (b' + c').gcd = 1 := by omega
     rw [heq1]
   have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle' : b'.card + c'.card - 1 ≤ d' := by
     rw [Multiset.card_map, Multiset.card_map]; have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf := mt_inf hd'_pos hg_pos ht'; rw [hdb.1, hdc.1] at hinf; exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-! ### Section 4A: Multi-Trees with a Guaranteed Digon (`HMTreeDig`) and `p = 2` Lift -/

private def HMTreeDig (d : ℕ) (b c : Multiset ℕ) (w : ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g u : Fin d),
   x * y * z = 1 ∧ Transitive x y z ∧
   oL x g = b.card + c.card - 1 ∧
   fullCycleType x = (b.card + c.card - 1) ::ₘ replicate (d - (b.card + c.card - 1)) 1 ∧
   fullCycleType y = b ∧ fullCycleType z = c ∧
   oL y u = w ∧ oL x (y u) = 1 ∧
   (∀ v : Fin d, ∃ e : Fin d, y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
   (∀ v : Fin d, ∃ e : Fin d, z.SameCycle v e ∧ x.SameCycle g (y e))

private lemma digonAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w : ℕ}
   (ht : HMTreeDig d b c w) : HMTreeDig d' b c w := by
 subst h; exact ht

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
   oL p u ∈ fullCycleType p := by
 classical
 rw [← count_pos]; have h1 := mul_count_fullCycleType p (oL p u)
 have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
 have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
   Finset.card_pos.mpr ⟨u, hmem⟩
 rw [← h1] at hpos; exact Nat.pos_of_mul_pos_left hpos

private lemma mt_inf_dig {d g w0 : ℕ} {b c : Multiset ℕ}
   (_hd : 1 ≤ d) (hg2 : 2 ≤ g) (hw0 : w0 ∈ b)
   (ht : HMTree d b c) :
   HMTreeDig (d * g) (b.map (g * ·)) (c.map (g * ·)) (g * w0) := by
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
         rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]; exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
         rw [dif_neg hk]; dsimp only; rw [dif_neg hnot0, perm_inv_apply, hkl]
     right_inv := fun ⟨e, k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1 + 1 < g := by omega
         rw [dif_pos hk]; dsimp only; rw [dif_pos hlt]; exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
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
         rw [dif_pos hk]; dsimp only; rw [dif_pos hlt]; exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
         rw [dif_neg hk]; dsimp only; rw [dif_neg hnot_glast, perm_inv_apply, hkz]
     right_inv := fun ⟨e, k⟩ => by
       dsimp only
       by_cases hk : k.val + 1 < g
       · rw [dif_pos hk]; dsimp only
         rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]; exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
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
     intro hj; rw [pow_succ', Perm.mul_apply, ih (by omega)]; simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
 have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
   intro e; have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
   rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]; have hnot : ¬ (g - 1 + 1 < g) := by omega
   simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
 have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
     have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
     rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]; exact hYp_g ((y ^ (n : ℤ)) e)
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
     intro hj; rw [pow_succ', Perm.mul_apply, ih (by omega)]; have hpos : 0 < g - 1 - j := by omega
     simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
 have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
   intro e; have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
   rw [hpow, Perm.mul_apply]
   have hz_step : Zp (e, z0) = (z e, glast) := by
     simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
   rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]; exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
 have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
     have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
     rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]; exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
     rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
     rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
   ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ), by
     rw [zpow_natCast]; have h := hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k :=
       Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
   intro e1 e2 k1 k2
   have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred]; constructor
   · rintro ⟨m, hm⟩
     let q : ℤ := m / (g : ℤ)
     let r : ℤ := m % (g : ℤ)
     have hm_eq : m = r + q * (g : ℤ) := by
       have := Int.emod_add_mul_ediv m (g : ℤ); linarith
     have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity); have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm; have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
     rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm; exact ⟨q, congrArg Prod.fst hm⟩
   · rintro ⟨n, hn⟩
     exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
 have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred]; constructor
   · rintro ⟨m, hm⟩
     let q : ℤ := m / (g : ℤ)
     let r : ℤ := m % (g : ℤ)
     have hm_eq : m = r + q * (g : ℤ) := by
       have := Int.emod_add_mul_ediv m (g : ℤ); linarith
     have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity); have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
     by_cases hr_zero : r = 0
     · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
       exact ⟨q, congrArg Prod.fst hm⟩
     · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
       have hr_lt : r.toNat - 1 < g := by omega
       rw [hr1, zpow_add_one, Perm.mul_apply] at hm
       have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
       rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
       have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm; simp [z0] at h2; omega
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
   intro e1 e2 k; constructor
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
   rw [tr_iff_yz hXYZ']; have htr_yz := (tr_iff_yz hxyz).mp htr
   let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
   have hY_mem : Y ∈ G := subset_closure (by simp); have hZ_mem : Z ∈ G := subset_closure (by simp)
   have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
     ⟨Y ^ k.val, G.pow_mem hY_mem _, by
       change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
       rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
       ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
     intro p0 hp0
     induction hp0 using closure_induction with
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
       intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩; refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
       rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
   intro i j; rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
   rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩; rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
   rcases htr_yz ei ej with ⟨p0, hp0, h0⟩; rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
   rcases hlift_k ej kj with ⟨p3, hp3, h3⟩; refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
   rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
 have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
   intro P u v; constructor
   · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
     rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
   · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
     rw [← map_zpow, hΦ_apply, hn]
 have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
     oL (Φ P) (φ u) = oL P u := by
   intro P u; simp only [oL]; refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha; rw [mem_orbSet] at ha ⊢
     exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
   · intro a1 _ a2 _ h; exact φ.symm.injective h
   · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
     rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
   intro e k
   have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
     ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
   rw [oL, horb, Finset.card_product, card_univ, Fintype.card_fin, mul_comm, ← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
   intro e k
   have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
     ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
   rw [oL, horb, Finset.card_product, card_univ, Fintype.card_fin, mul_comm, ← oL]
 have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
   intro e; simp only [oL]; refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
   · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
     rw [mem_orbSet, hXp_sc0] at h1 h2; exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
   (oL_eq1 Xp (e, k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k, oL P (e, k) = g * oL p e) →
     fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m = 0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0 = 0 := count_eq_zero.mpr (fun h => by
       rcases ex_oL_fct h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q, hq, h0⟩; rcases ex_oL_fct hq with ⟨u, hu⟩
       have hq_pos : 0 < q := hu ▸ oL_pos p u; exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1, h2]
   have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0; apply Nat.eq_of_mul_eq_mul_left hm_pos; rw [mul_count_fullCycleType]
   have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
       (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
     refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu; rw [Finset.mem_filter] at hu ⊢
       refine ⟨mem_univ _, ?_⟩; have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
       rw [Prod.mk.eta] at h1; rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]; exact hu.2
     · intro u1 _ u2 _ h; exact φ.symm.injective h
     · intro v hv; rw [Finset.mem_filter] at hv
       refine ⟨φ v, ?_, φ.symm_apply_apply v⟩; rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩; rw [hoL_congr, hoL_P]; exact hv.2
   rw [hcard_eq]
   by_cases hdvd : g ∣ m
   · rcases hdvd with ⟨q, rfl⟩
     have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
         (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
       ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
     rw [hfilt, Finset.card_product, card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt]; ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
       rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
     rw [hemp, Finset.card_empty, hcnt0, mul_zero]
 have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ replicate (d * g - (b.card + c.card - 1)) 1 := by
   classical
   have hX_add : fullCycleType X = fullCycleType x + replicate (d * (g - 1)) 1 := by
     ext m
     by_cases hm0 : m = 0
     · subst hm0
       have h1 : (fullCycleType X).count 0 = 0 := count_eq_zero.mpr (fun h => by
         rcases ex_oL_fct h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
       have h2 : (fullCycleType x + replicate (d * (g - 1)) 1).count 0 = 0 := by
         simp only [count_add, count_replicate, one_ne_zero, ↓reduceIte, add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases ex_oL_fct h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
       rw [h1, h2]
     have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0; apply Nat.eq_of_mul_eq_mul_left hm_pos
     rw [mul_count_fullCycleType, count_add, mul_add, mul_count_fullCycleType]
     have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
         (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
       refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu; rw [Finset.mem_filter] at hu ⊢
         exact ⟨mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
       · intro u1 _ u2 _ h; exact φ.symm.injective h
       · intro v hv; rw [Finset.mem_filter] at hv
         exact ⟨φ v, Finset.mem_filter.mpr ⟨mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1 : m = 1
     · subst hm1
       have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
           ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
         ext ⟨e, k⟩
         simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_union, Finset.mem_product,
           Finset.mem_singleton, Finset.mem_erase]
         by_cases hk : k = z0
         · subst hk; simp [hoL_X0]
         · simp [hk, hoL_Xk e k hk]
       rw [hpart, card_union_of_disjoint, Finset.card_product, Finset.card_product,
         Finset.card_singleton, mul_one, card_univ, Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
         Multiset.count_replicate_self, one_mul]
       rw [disjoint_left]; intro ⟨e, k⟩ h1 h2; simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
       exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
           (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
         ext ⟨e, k⟩
         simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
         by_cases hk : k = z0
         · subst hk; simp [hoL_X0]
         · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
       rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, count_replicate,
         if_neg (Ne.symm hm1), mul_zero, add_zero]
   rw [hX_add, hfx, Multiset.cons_add, ← replicate_add]; congr 1
   have hkd : b.card + c.card - 1 ≤ d := by
     have h1 := congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum = d := by
       simp only [fullCycleType, sum_add, sum_replicate, smul_eq_mul, mul_one]; have := cycleType_sum_le x; omega
     rw [hsumx] at h1; simp only [sum_cons, sum_replicate, smul_eq_mul, mul_one] at h1; omega
   have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
     have hdg : d + d * (g - 1) = d * g := by
       calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
         _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
         _ = d * g := by congr 1; omega
     omega
   rw [this]
 have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
 have hmem_w0 : w0 ∈ fullCycleType y := by rw [hfy]; exact hw0
 rcases ex_oL_fct hmem_w0 with ⟨e0, he0⟩
 have hYu : oL Y (φ (e0, z0)) = g * w0 := by
   rw [show Y = Φ Yp from rfl, hoL_congr, hoL_Y, he0]
 have hzu : oL X (Y (φ (e0, z0))) = 1 := by
   have hlt1 : z0.val + 1 < g := by change 0 + 1 < g; omega
   have hY_eq : Y (φ (e0, z0)) = φ (e0, ⟨1, hlt1⟩) := by
     rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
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
   rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩; rcases hyf e with ⟨w, hw1, hw2⟩
   refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
   have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
     rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
     change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
     rw [dif_neg hnot_glast]
   rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
 · intro u
   rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩; rcases hzf e with ⟨w, hw1, hw2⟩
   refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
   have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
     rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
     change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
     rw [dif_neg hnot_glast]
   rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma mt_opA_dig (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
   k ≤ d →
   (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
     x * y * z = 1 ∧ Transitive x y z ∧
     oL x g = k ∧
     fullCycleType x = k ::ₘ replicate (d - k) 1 ∧
     fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
     oL y u = s1 ∧ oL z u = s2 ∧
     oL y u0 = s1 ∧ oL x (y u0) = 1 ∧ y.SameCycle u u0 ∧
     (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
     (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d + r))) (g u u0 : Fin (d + r)),
     x * y * z = 1 ∧ Transitive x y z ∧
     oL x g = k ∧
     fullCycleType x = k ::ₘ replicate (d + r - k) 1 ∧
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
     intro a b; have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
     rw [hconj]; constructor
     · rintro ⟨n, hn⟩
       refine ⟨n, ?_⟩; have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
       rw [h1, Perm.mul_apply, Perm.mul_apply] at hn; have h2 := congrArg t hn; have hti : t⁻¹ a = t a := by simp [t]
       rw [hti] at h2; simpa [t] using h2
     · rintro ⟨n, hn⟩
       refine ⟨n, ?_⟩; have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
       rw [h1, Perm.mul_apply, Perm.mul_apply]; have hti : t⁻¹ a = t a := by simp [t]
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
   have hfx1' : fullCycleType x1 = k ::ₘ replicate (d + (r + 1) - k) 1 := by
     rw [hfx1, hfx]
     have hrep : replicate (d + r - k) 1 + {1} = replicate (d + (r + 1) - k) 1 := by
       rw [add_comm, singleton_add, ← Multiset.replicate_succ]; congr 1; omega
     rw [Multiset.cons_add, hrep]
   have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
     rw [hfy, hyu] at hfy1
     have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
       rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
       simp only [← singleton_add]; abel
     exact add_right_cancel h2
   have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
     rw [hfz, hzu] at hfz1
     have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
       rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
       simp only [← singleton_add]; abel
     exact add_right_cancel h2
   have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x1.SameCycle g1 (y1 e.succ) := by
     intro e he; rw [hsc_x1]; have h1 : t g1 = g.succ := by simp [g1, t]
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
       exact ⟨w.succ, h0_z.symm.trans ((sc_mswap0 z u u w).mpr hw1), hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w, hw1, hw2⟩
       exact ⟨w.succ, (sc_mswap0 z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma mt_att_w_dig {d w y0 : ℕ} {b c : Multiset ℕ}
   (hw : 2 ≤ w) (hwy : w < y0) (hk_le : b.card + c.card ≤ d)
   (ht : HMTree d b ((y0 - w) ::ₘ c)) :
   HMTreeDig (d + w) (w ::ₘ b) (y0 ::ₘ c) w := by
 rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
 have hmem : y0 - w ∈ fullCycleType z := by rw [hfz]; exact mem_cons_self _ _
 rcases ex_oL_fct hmem with ⟨u0, hu0⟩; rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
 have hu_oL : oL z u = y0 - w := by rw [← oL_sc hu_sc, hu0]
 have hxu_oL : oL x (y u) = b.card + ((y0 - w) ::ₘ c).card - 1 := by
   rw [← oL_sc hu_face, hgoL]
 rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, _⟩
 let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
 let y1 := ext0 y
 let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
 let g1 : Fin (d + 1) := g.succ
 have hL : b.card + ((y0 - w) ::ₘ c).card - 1 = b.card + c.card := by simp
 rw [hL] at hfx hgoL hxu_oL
 have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
   have hsc_gu : x1.SameCycle g1 (y u).succ := (sc_mswap0 x (y u) g (y u)).mpr hu_face
   rw [oL_sc hsc_gu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
     ext0_oL_succ, ext0_oL_zero, hxu_oL]
 have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1 := by
   rw [hfx, hxu_oL] at hfx1; have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
   have h2 : fullCycleType x1 + {b.card + c.card} =
       ((b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
     rw [hfx1, hsub]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
   rw [hfy1, hfy, add_comm, singleton_add]
 have hfz1' : fullCycleType z1 = (y0 - w + 1) ::ₘ c := by
   rw [hfz, hu_oL] at hfz1
   have h2 : fullCycleType z1 + {y0 - w} = ((y0 - w + 1) ::ₘ c) + {y0 - w} := by
     rw [hfz1]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hz0' : oL z1 0 = y0 - w + 1 := by rw [hz0, hu_oL]
 have hx1_g0 : x1.SameCycle g1 0 := by
   have hsc_gu : x1.SameCycle g1 (y u).succ := (sc_mswap0 x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
 have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
   intro v; refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
   rcases hyf e with ⟨w0, hw1, hw2⟩
   exact ⟨w0.succ, (ext0_sameCycle_iff y e w0).mpr hw1,
     by simpa [y1, ext0_succ] using (sc_mswap0 x (y u) g (y w0)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
   intro v; refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
   rcases hzf e with ⟨w0, hw1, hw2⟩
   exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff z u e w0).mpr hw1,
     by simpa [y1, ext0_succ] using (sc_mswap0 x (y u) g (y w0)).mpr hw2⟩
 -- Now apply FIRST lift_opA at 0 (creates the digon at y2 0 = (0 : Fin (d + 1)).succ!)
 rcases lift_opA hxyz1 htr1 (0 : Fin (d + 1)) with
   ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, hy2_sc, _, hz2_sc⟩
 let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 1 + 1))
 let x2 := t2 * ext0 x1 * t2
 let y2 := t2 * ext0 y1
 let z2 := ext0 z1 * t2
 let g2 := t2 g1.succ
 have hsc_x2 : ∀ a b : Fin (d + 1 + 1), x2.SameCycle a b ↔ (ext0 x1).SameCycle (t2 a) (t2 b) := by
   intro a b; have hconj : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
   rw [hconj]; constructor
   · rintro ⟨n, hn⟩
     refine ⟨n, ?_⟩; have h1 : (t2 * ext0 x1 * t2⁻¹) ^ n = t2 * (ext0 x1) ^ n * t2⁻¹ := conj_zpow
     rw [h1, Perm.mul_apply, Perm.mul_apply] at hn; have h2 := congrArg t2 hn; have hti : t2⁻¹ a = t2 a := by simp [t2]
     rw [hti] at h2; simpa [t2] using h2
   · rintro ⟨n, hn⟩
     refine ⟨n, ?_⟩; have h1 : (t2 * ext0 x1 * t2⁻¹) ^ n = t2 * (ext0 x1) ^ n * t2⁻¹ := conj_zpow
     rw [h1, Perm.mul_apply, Perm.mul_apply]; have hti : t2⁻¹ a = t2 a := by simp [t2]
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
   rw [hy20_eq]; exact (oL_eq1 x2 _).mpr (by simp [x2, t2, ext0_zero])
 have hfx2' : fullCycleType x2 =
     (b.card + c.card + 1) ::ₘ replicate (d + 1 + 1 - (b.card + c.card + 1)) 1 := by
   rw [hfx2, hfx1']
   have hrep : replicate (d + 1 - (b.card + c.card + 1)) 1 + {1} =
       replicate (d + 1 + 1 - (b.card + c.card + 1)) 1 := by
     rw [add_comm, singleton_add, ← Multiset.replicate_succ]; congr 1; omega
   rw [Multiset.cons_add, hrep]
 have hfy2' : fullCycleType y2 = 2 ::ₘ b := by
   rw [hfy1', hy0] at hfy2
   have h2 : fullCycleType y2 + {1} = (2 ::ₘ b) + {1} := by
     rw [hfy2]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfz2' : fullCycleType z2 = (y0 - w + 2) ::ₘ c := by
   rw [hfz1', hz0'] at hfz2
   have h2 : fullCycleType z2 + {y0 - w + 1} = ((y0 - w + 2) ::ₘ c) + {y0 - w + 1} := by
     rw [hfz2, show y0 - w + 1 + 1 = y0 - w + 2 by omega]
     simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have h0_y2 : y2.SameCycle 0 (0 : Fin (d + 1)).succ := ⟨1, by simp [y2, t2, ext0_zero]⟩
 have h0_z2 : z2.SameCycle (0 : Fin (d + 1)).succ 0 := ⟨1, by simp [z2, t2, ext0_zero]⟩
 have hy2_0' : oL y2 0 = 2 := by
   rw [oL_sc h0_y2, (hy2_sc 0 (SameCycle.refl _ _)).1, hy0]
 have hz2_0' : oL z2 0 = y0 - w + 2 := by
   rw [← oL_sc h0_z2, (hz2_sc 0 (SameCycle.refl _ _)).1, hz0']
 have hy2_face_lift : ∀ e : Fin (d + 1), x1.SameCycle g1 (y1 e) → x2.SameCycle g2 (y2 e.succ) := by
   intro e he; rw [hsc_x2]; have h1 : t2 g2 = g1.succ := by simp [g2, t2]
   have h2 : t2 (y2 e.succ) = (y1 e).succ := by simp [y2, t2, ext0_succ]
   rw [h1, h2, ext0_sameCycle_iff]; exact he
 have hyf2 : ∀ v : Fin (d + 1 + 1), ∃ e : Fin (d + 1 + 1), y2.SameCycle v e ∧ x2.SameCycle g2 (y2 e) := by
   intro v; refine Fin.cases ?_ (fun e => ?_) v
   · rcases hyf1 0 with ⟨w0, hw1, hw2⟩
     exact ⟨w0.succ, h0_y2.trans ((sameCycle_swap_zero_mul_iff y1 0 0 w0).mpr hw1), hy2_face_lift w0 hw2⟩
   · rcases hyf1 e with ⟨w0, hw1, hw2⟩
     exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff y1 0 e w0).mpr hw1, hy2_face_lift w0 hw2⟩
 have hzf2 : ∀ v : Fin (d + 1 + 1), ∃ e : Fin (d + 1 + 1), z2.SameCycle v e ∧ x2.SameCycle g2 (y2 e) := by
   intro v; refine Fin.cases ?_ (fun e => ?_) v
   · rcases hzf1 0 with ⟨w0, hw1, hw2⟩
     exact ⟨w0.succ, h0_z2.symm.trans ((sc_mswap0 z1 0 0 w0).mpr hw1), hy2_face_lift w0 hw2⟩
   · rcases hzf1 e with ⟨w0, hw1, hw2⟩
     exact ⟨w0.succ, (sc_mswap0 z1 0 e w0).mpr hw1, hy2_face_lift w0 hw2⟩
 rcases mt_opA_dig (w - 2) (by omega : b.card + c.card + 1 ≤ d + 1 + 1)
   ⟨x2, y2, z2, g2, 0, 0, hxyz2, htr2, by rw [hoL_x2, hg1_oL], hfx2', hfy2', hfz2',
     hy2_0', hz2_0', hy2_0', hx2_fix_y20, SameCycle.refl _ _, hyf2, hzf2⟩ with
   ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
 have hdim : d + 1 + 1 + (w - 2) = d + w := by omega
 have hcard : (w ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by
   simp only [card_cons]; omega
 have hw_eq : 2 + (w - 2) = w := by omega
 have hy0_eq : y0 - w + 2 + (w - 2) = y0 := by omega
 rw [hw_eq] at hfyf hyuf; rw [hy0_eq] at hfzf; rw [← hcard] at hgfoL hfxf
 exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma mt_opA_odig (r : ℕ) :
   ∀ {d k s1 s2 w : ℕ} {b c : Multiset ℕ},
   k ≤ d →
   (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
     x * y * z = 1 ∧ Transitive x y z ∧
     oL x g = k ∧
     fullCycleType x = k ::ₘ replicate (d - k) 1 ∧
     fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
     oL y u = s1 ∧ oL z u = s2 ∧
     oL y u0 = w ∧ oL x (y u0) = 1 ∧ ¬ y.SameCycle u u0 ∧
     (∀ v : Fin d, ∃ e : Fin d, y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
     (∀ v : Fin d, ∃ e : Fin d, z.SameCycle v e ∧ x.SameCycle g (y e))) →
   ∃ (x y z : Perm (Fin (d + r))) (g u u0 : Fin (d + r)),
     x * y * z = 1 ∧ Transitive x y z ∧
     oL x g = k ∧
     fullCycleType x = k ::ₘ replicate (d + r - k) 1 ∧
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
     intro a b; have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
     rw [hconj]; constructor
     · rintro ⟨n, hn⟩
       refine ⟨n, ?_⟩; have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
       rw [h1, Perm.mul_apply, Perm.mul_apply] at hn; have h2 := congrArg t hn; have hti : t⁻¹ a = t a := by simp [t]
       rw [hti] at h2; simpa [t] using h2
     · rintro ⟨n, hn⟩
       refine ⟨n, ?_⟩; have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
       rw [h1, Perm.mul_apply, Perm.mul_apply]; have hti : t⁻¹ a = t a := by simp [t]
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
   have hfx1' : fullCycleType x1 = k ::ₘ replicate (d + (r + 1) - k) 1 := by
     rw [hfx1, hfx]
     have hrep : replicate (d + r - k) 1 + {1} = replicate (d + (r + 1) - k) 1 := by
       rw [add_comm, singleton_add, ← Multiset.replicate_succ]; congr 1; omega
     rw [Multiset.cons_add, hrep]
   have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
     rw [hfy, hyu] at hfy1
     have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
       rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
       simp only [← singleton_add]; abel
     exact add_right_cancel h2
   have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
     rw [hfz, hzu] at hfz1
     have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
       rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
       simp only [← singleton_add]; abel
     exact add_right_cancel h2
   have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x1.SameCycle g1 (y1 e.succ) := by
     intro e he; rw [hsc_x1]; have h1 : t g1 = g.succ := by simp [g1, t]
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
       exact ⟨e0.succ, h0_z.symm.trans ((sc_mswap0 z u u e0).mpr he1), hy_face_lift e0 he2⟩
     · rcases hzf e with ⟨e0, he1, he2⟩
       exact ⟨e0.succ, (sc_mswap0 z u e e0).mpr he1, hy_face_lift e0 he2⟩

private lemma dig_pres_w {d m y0 w : ℕ} {b c : Multiset ℕ}
   (hm : 1 ≤ m) (hmy : m < y0) (hL2 : 2 ≤ b.card + c.card) (hk_le : b.card + c.card ≤ d)
   (ht : HMTreeDig d b ((y0 - m) ::ₘ c) w) :
   HMTreeDig (d + m) (m ::ₘ b) (y0 ::ₘ c) w := by
 rcases ht with ⟨x, y, z, g, ud, hxyz, htr, hgoL, hfx, hfy, hfz, hyud, hxud, hyf, hzf⟩
 have hL : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
 rw [hL] at hfx hgoL; have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact mem_cons_self _ _
 rcases ex_oL_fct hmem with ⟨u0, hu0⟩; rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
 have hu_oL : oL z u = y0 - m := by rw [← oL_sc hu_sc, hu0]
 have hxu_oL : oL x (y u) = b.card + c.card := by rw [← oL_sc hu_face, hgoL]
 rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, hy_sc1⟩
 let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
 let y1 := ext0 y
 let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
 let g1 : Fin (d + 1) := g.succ
 have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
   have hsc_gu : x1.SameCycle g1 (y u).succ := (sc_mswap0 x (y u) g (y u)).mpr hu_face
   rw [oL_sc hsc_gu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
     ext0_oL_succ, ext0_oL_zero, hxu_oL]
 have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1 := by
   rw [hfx, hxu_oL] at hfx1; have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
   have h2 : fullCycleType x1 + {b.card + c.card} =
       ((b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
     rw [hfx1, hsub]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
   rw [hfy1, hfy, add_comm, singleton_add]
 have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
   rw [hfz, hu_oL] at hfz1
   have h2 : fullCycleType z1 + {y0 - m} = ((y0 - m + 1) ::ₘ c) + {y0 - m} := by
     rw [hfz1]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hz0' : oL z1 0 = y0 - m + 1 := by rw [hz0, hu_oL]
 have hx1_g0 : x1.SameCycle g1 0 := by
   have hsc_gu : x1.SameCycle g1 (y u).succ := (sc_mswap0 x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
 have hne_x : ¬ x.SameCycle (y u) (y ud) := fun h => by
   have := oL_sc h; omega
 have hx1_ud : oL x1 (y1 ud.succ) = 1 := by
   have hy1ud : y1 ud.succ = (y ud).succ := ext0_succ y ud; rw [hy1ud]
   have hna : ¬ (ext0 x).SameCycle (y u).succ (y ud).succ := fun h =>
     hne_x ((ext0_sameCycle_succ x _ _).mp h)
   have hnb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (y ud).succ := fun h =>
     ext0_not_sameCycle_zero x (y ud) h.symm
   rw [oL_mswap_o (ext0 x) hna hnb, ext0_oL_succ, hxud]
 have hy1_ud : oL y1 ud.succ = w := by rw [(hy_sc1 ud).1, hyud]
 have hy1_ne0 : ¬ y1.SameCycle 0 ud.succ := fun h => ext0_not_sameCycle_zero y ud h.symm
 have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
   intro v; refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
   rcases hyf e with ⟨w0, hw1, hw2⟩
   exact ⟨w0.succ, (ext0_sameCycle_iff y e w0).mpr hw1,
     by simpa [y1, ext0_succ] using (sc_mswap0 x (y u) g (y w0)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
   intro v; refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
   rcases hzf e with ⟨w0, hw1, hw2⟩
   exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff z u e w0).mpr hw1,
     by simpa [y1, ext0_succ] using (sc_mswap0 x (y u) g (y w0)).mpr hw2⟩
 rcases mt_opA_odig (m - 1) (by omega : b.card + c.card + 1 ≤ d + 1)
   ⟨x1, y1, z1, g1, 0, ud.succ, hxyz1, htr1, hg1_oL, hfx1', hfy1', hfz1', hy0, hz0',
     hy1_ud, hx1_ud, hy1_ne0, hyf1, hzf1⟩ with
   ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
 have hdim : d + 1 + (m - 1) = d + m := by omega
 have hcard : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by
   simp only [card_cons]; omega
 have hm_eq : 1 + (m - 1) = m := by omega
 have hy0_eq : y0 - m + 1 + (m - 1) = y0 := by omega
 rw [hm_eq] at hfyf; rw [hy0_eq] at hfzf; rw [← hcard] at hgfoL hfxf
 exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma exists_other_orbit_of_count_ge2 {d k : ℕ} (p : Perm (Fin d)) (u0 : Fin d)
   (hcnt : 2 ≤ (fullCycleType p).count k) (hk : 0 < k) :
   ∃ u : Fin d, oL p u = k ∧ ¬ p.SameCycle u u0 := by
 by_contra hno
 push Not at hno
 have hsub : Finset.univ.filter (fun v : Fin d => oL p v = k) ⊆ orbSet p u0 := by
   intro v hv; rw [Finset.mem_filter] at hv; exact mem_orbSet.mpr (hno v hv.2).symm
 have hle := Finset.card_le_card hsub; rw [← mul_count_fullCycleType p k] at hle
 by_cases hu0 : oL p u0 = k
 · change k * (fullCycleType p).count k ≤ oL p u0 at hle
   rw [hu0] at hle; nlinarith
 · have hemp : Finset.univ.filter (fun v : Fin d => oL p v = k) = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem]; intro v hv; rw [Finset.mem_filter] at hv; have hsc := hno v hv.2
     exact hu0 (by rw [← oL_sc hsc, hv.2])
   have h0 := mul_count_fullCycleType p k; rw [hemp, Finset.card_empty] at h0; nlinarith

private lemma dig_pres_bo {d m x0 w : ℕ} {b c : Multiset ℕ}
   (hm : 1 ≤ m) (hmx : m < x0) (hw_in : w ∈ b) (hL2 : 2 ≤ b.card + c.card)
   (hk_le : b.card + c.card ≤ d)
   (ht : HMTreeDig d ((x0 - m) ::ₘ b) c w) :
   HMTreeDig (d + m) (x0 ::ₘ b) (m ::ₘ c) w := by
 rcases ht with ⟨x, y, z, g, ud, hxyz, htr, hgoL, hfx, hfy, hfz, hyud, hxud, hyf, hzf⟩
 have hL : ((x0 - m) ::ₘ b).card + c.card - 1 = b.card + c.card := by simp
 rw [hL] at hfx hgoL
 have hu_ex : ∃ u : Fin d, oL y u = x0 - m ∧ ¬ y.SameCycle u ud := by
   by_cases hxw : x0 - m = w
   · have hcnt : 2 ≤ (fullCycleType y).count (x0 - m) := by
       rw [hfy, count_cons_self]; have h1 : 1 ≤ b.count (x0 - m) := count_pos.mpr (hxw ▸ hw_in); omega
     exact exists_other_orbit_of_count_ge2 y ud hcnt (by omega)
   · have hmem : x0 - m ∈ fullCycleType y := by rw [hfy]; exact mem_cons_self _ _
     rcases ex_oL_fct hmem with ⟨u, hu⟩; exact ⟨u, hu, fun h => hxw (by rw [← hu, oL_sc h, hyud])⟩
 rcases hu_ex with ⟨u0, hu0, hne_u0⟩; rcases hyf u0 with ⟨u, hu_sc, hu_face⟩
 have hu_oL : oL y u = x0 - m := by rw [← oL_sc hu_sc, hu0]
 have hne_sc : ¬ y.SameCycle u ud := fun h => hne_u0 (hu_sc.trans h)
 have hxu_oL : oL x (y u) = b.card + c.card := by rw [← oL_sc hu_face, hgoL]
 rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hy_sc0, hy_other1, hy_same1, hz_sc1⟩
 let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
 let y1 := ext0 y * swap u.succ (0 : Fin (d + 1))
 let z1 := ext0 z
 let g1 : Fin (d + 1) := g.succ
 have hg1_sc_yu : x1.SameCycle g1 (y u).succ :=
   (sc_mswap0 x (y u) g (y u)).mpr hu_face
 have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
   rw [oL_sc hg1_sc_yu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
     ext0_oL_succ, ext0_oL_zero, hxu_oL]
 have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1 := by
   rw [hfx, hxu_oL] at hfx1; have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
   have h2 : fullCycleType x1 + {b.card + c.card} =
       ((b.card + c.card + 1) ::ₘ replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
     rw [hfx1, hsub]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1 = (x0 - m + 1) ::ₘ b := by
   rw [hfy, hu_oL] at hfy1
   have h2 : fullCycleType y1 + {x0 - m} = ((x0 - m + 1) ::ₘ b) + {x0 - m} := by
     rw [hfy1]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
   rw [hfz1, hfz, add_comm, singleton_add]
 have hy0' : oL y1 0 = x0 - m + 1 := by rw [hy0, hu_oL]
 have hne_u_ud : ud ≠ u := fun h => hne_sc (h ▸ SameCycle.refl _ _)
 have hy1_ud_eq : y1 ud.succ = (y ud).succ := by
   have hne1 : ud.succ ≠ u.succ := fun h => hne_u_ud (Fin.succ_injective _ h)
   simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
 have hne_x : ¬ x.SameCycle (y u) (y ud) := fun h => by
   have := oL_sc h; omega
 have hx1_ud : oL x1 (y1 ud.succ) = 1 := by
   rw [hy1_ud_eq]
   have hna : ¬ (ext0 x).SameCycle (y u).succ (y ud).succ := fun h =>
     hne_x ((ext0_sameCycle_succ x _ _).mp h)
   have hnb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (y ud).succ := fun h =>
     ext0_not_sameCycle_zero x (y ud) h.symm
   rw [oL_mswap_o (ext0 x) hna hnb, ext0_oL_succ, hxud]
 have hy1_ud_oL : oL y1 ud.succ = w := by rw [(hy_other1 ud hne_sc).1, hyud]
 have hy1_ud_ne : ¬ y1.SameCycle 0 ud.succ := fun h => (hy_other1 ud hne_sc).2 (hy_sc0.trans h)
 have h0_face : x1.SameCycle g1 (y1 0) := by
   have hy10 : y1 0 = (y u).succ := by
     change ext0 y (swap u.succ 0 0) = (y u).succ
     rw [swap_apply_right, ext0_succ]
   rw [hy10]; exact hg1_sc_yu
 have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
   intro v; refine Fin.cases ⟨0, SameCycle.refl _ _, h0_face⟩ (fun i => ?_) v; rcases hyf i with ⟨e, he_sc, he_face⟩
   by_cases hiu : y.SameCycle u i
   · exact ⟨0, (hy_same1 i hiu).2.symm.trans hy_sc0, h0_face⟩
   · have hene : e ≠ u := fun h => hiu (h ▸ he_sc.symm)
     have hye : y1 e.succ = (y e).succ := by
       have hne1 : e.succ ≠ u.succ := fun h => hene (Fin.succ_injective _ h)
       simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
     refine ⟨e.succ, (sc_mswap0 y u i e).mpr he_sc, ?_⟩; rw [hye]; exact (sc_mswap0 x (y u) g (y e)).mpr he_face
 have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
   intro v; refine Fin.cases ⟨0, SameCycle.refl _ _, h0_face⟩ (fun i => ?_) v; rcases hzf i with ⟨e, he_sc, he_face⟩
   by_cases heu : e = u
   · subst heu
     have hyu1 : y1 e.succ = 0 := by
       change ext0 y (swap e.succ 0 e.succ) = 0
       rw [swap_apply_left, ext0_zero]
     have h0sc : x1.SameCycle g1 0 := hg1_sc_yu.trans ⟨1, by simp [x1, ext0_zero]⟩
     refine ⟨e.succ, (hz_sc1 i).2 e |>.mpr he_sc, ?_⟩; rw [hyu1]; exact h0sc
   · have hye : y1 e.succ = (y e).succ := by
       have hne1 : e.succ ≠ u.succ := fun h => heu (Fin.succ_injective _ h)
       simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
     refine ⟨e.succ, (hz_sc1 i).2 e |>.mpr he_sc, ?_⟩; rw [hye]; exact (sc_mswap0 x (y u) g (y e)).mpr he_face
 rcases mt_opA_odig (m - 1) (by omega : b.card + c.card + 1 ≤ d + 1)
   ⟨x1, y1, z1, g1, 0, ud.succ, hxyz1, htr1, hg1_oL, hfx1', hfy1', hfz1', hy0', hz0,
     hy1_ud_oL, hx1_ud, hy1_ud_ne, hyf1, hzf1⟩ with
   ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
 have hdim : d + 1 + (m - 1) = d + m := by omega
 have hcard : (x0 ::ₘ b).card + (m ::ₘ c).card - 1 = b.card + c.card + 1 := by
   simp only [card_cons]; omega
 have hx0_eq : x0 - m + 1 + (m - 1) = x0 := by omega
 have hm_eq : 1 + (m - 1) = m := by omega
 rw [hx0_eq] at hfyf; rw [hm_eq] at hfzf; rw [← hcard] at hgfoL hfxf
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
 have hbr_c : 1 ≤ b_rem.card := card_pos.mpr hbr_ne; have hsb : b_rem.card * m ≤ b_rem.sum := ms_sum_ge hm_b
 have hsc : c.card * m ≤ c.sum := ms_sum_ge hm_c
 by_cases hm1 : m ≤ 1
 · omega
 · by_cases hm2 : m = 2
   · subst hm2
     by_contra hlt
     have hdeq : d = n := by omega
     have hall2 : ∀ x ∈ (w ::ₘ b_rem) + c, 2 ∣ x := by
       intro x hx
       have hsum_all : ((w ::ₘ b_rem) + c).sum = 2 * d := by
         simp only [sum_add, sum_cons, hbsum, hcsum]; omega
       have hge2 : ∀ y ∈ (w ::ₘ b_rem) + c, 2 ≤ y := by
         intro y hy; simp only [mem_add, mem_cons] at hy; rcases hy with (rfl | h1) | h2
         · exact hw2
         · exact hm_b y h1
         · exact hm_c y h2
       obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx; have hx2 : 2 ≤ x := hge2 x hx
       have ht_ge : t.card * 2 ≤ t.sum :=
         ms_sum_ge (fun y hy => hge2 y (ht ▸ mem_cons_of_mem hy))
       have htc : t.card + 1 = d := by
         have := congrArg Multiset.card ht; simp only [card_add, card_cons] at this; omega
       have hts : x + t.sum = 2 * d := by
         have := congrArg Multiset.sum ht; rw [hsum_all, sum_cons] at this; exact this.symm
       have hx_eq : x = 2 := by omega
       rw [hx_eq]
     have hdvd : 2 ∣ ((w ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2; rw [hg1] at hdvd; omega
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
 have hc_ne : c ≠ 0 := card_pos.mp (by omega); rcases ms_min_ex hbr_ne with ⟨mb, hmb_in, hmb_le⟩
 rcases ms_max_ex hbr_ne with ⟨Mb, hMb_in, hMb_ge⟩; rcases ms_min_ex hc_ne with ⟨mc, hmc_in, hmc_le⟩
 rcases ms_max_ex hc_ne with ⟨Mc, hMc_in, hMc_ge⟩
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
       gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hg1_br : ∀ x ∈ b_rem.erase mb, g1 ∣ x := fun x hx =>
       gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx)))
     have hg1_cr : ∀ y ∈ c.erase Mc, g1 ∣ y := fun y hy =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hy)))
     have hg1_diff : g1 ∣ (Mc - mb) :=
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     have hcr_ne : c.erase Mc ≠ 0 :=
       card_pos.mp (by rw [card_erase_of_mem hMc_in, Nat.pred_eq_sub_one]; omega)
     rcases exists_mem_of_ne_zero hcr_ne with ⟨y0, hy0_in⟩
     have hy0_c : y0 ∈ c := mem_of_mem_erase hy0_in
     have hg1_ndvd_mb : ¬ g1 ∣ mb := by
       intro hdm
       have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g1 ∣ x := by
         intro x hx; simp only [mem_add, mem_cons] at hx; rcases hx with (rfl | h1) | h2
         · exact hg1_w
         · by_cases hxmb : x = mb
           · subst hxmb; exact hdm
           · exact hg1_br x ((mem_erase_of_ne hxmb).mpr h1)
         · by_cases hxMc : x = Mc
           · rw [hxMc]
             have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega); rw [← hadd]; exact Nat.dvd_add hg1_diff hdm
           · exact hg1_cr x ((mem_erase_of_ne hxMc).mpr h2)
       have hd := Multiset.dvd_gcd.mpr hall; rw [hg1] at hd; have := Nat.eq_one_of_dvd_one hd; omega
     have hmb_lt_y0 : mb < y0 := by
       have hle := le_trans hmb_mc (hmc_le y0 hy0_c); have hne : mb ≠ y0 := fun h => hg1_ndvd_mb (h ▸ hg1_cr y0 hy0_in); omega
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
         have hMc_in_ery0 : Mc ∈ c.erase y0 := (mem_erase_of_ne hMc_ne_y0).mpr hMc_in
         have hg2_Mc : g2 ∣ Mc :=
           gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hMc_in_ery0)))
         have hg2_w : g2 ∣ w :=
           gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
         have hg2_br : ∀ x ∈ b_rem.erase mb, g2 ∣ x := fun x hx =>
           gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx)))
         have hg2_y0mb : g2 ∣ (y0 - mb) :=
           gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
         have hcop : Nat.Coprime g1 g2 := by
           rw [Nat.coprime_iff_gcd_eq_one]
           set p := Nat.gcd g1 g2
           have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2; have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
           have hpMc : p ∣ Mc := dvd_trans hp2 hg2_Mc; have hpdiff : p ∣ (Mc - mb) := dvd_trans hp1 hg1_diff
           have hpmb : p ∣ mb := by
             have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
             exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMc)
           have hall : ∀ x ∈ (w ::ₘ b_rem) + c, p ∣ x := by
             intro x hx; simp only [mem_add, mem_cons] at hx; rcases hx with (rfl | h1) | h2
             · exact dvd_trans hp1 hg1_w
             · by_cases hxmb : x = mb
               · subst hxmb; exact hpmb
               · exact dvd_trans hp1 (hg1_br x ((mem_erase_of_ne hxmb).mpr h1))
             · by_cases hxMc : x = Mc
               · subst hxMc; exact hpMc
               · exact dvd_trans hp1 (hg1_cr x ((mem_erase_of_ne hxMc).mpr h2))
           have hd := Multiset.dvd_gcd.mpr hall; rw [hg1] at hd; exact Nat.eq_one_of_dvd_one hd
         have hw_ge : g1 * g2 ≤ w :=
           dvd_le_of_pos (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
         have hbr_ge : ∀ x ∈ b_rem.erase mb, g1 * g2 ≤ x := fun x hx =>
           dvd_le_of_pos (hbr_pos x (mem_of_mem_erase hx))
             (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx) (hg2_br x hx))
         have hcr2_ge : ∀ y ∈ (c.erase Mc).erase y0, g1 * g2 ≤ y := fun y hy => by
           have hy1 : y ∈ c.erase Mc := mem_of_mem_erase hy
           have hy2 : y ∈ c.erase y0 := by
             rw [Multiset.erase_comm] at hy; exact mem_of_mem_erase hy
           exact dvd_le_of_pos (hc_pos y (mem_of_mem_erase hy1))
             (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy1)
               (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hy2)))))
         have hs_b : (b_rem.card - 1) * (g1 * g2) ≤ (b_rem.erase mb).sum := by
           rw [← Nat.pred_eq_sub_one, ← card_erase_of_mem hmb_in]; exact ms_sum_ge hbr_ge
         have hs_c : (c.card - 2) * (g1 * g2) ≤ ((c.erase Mc).erase y0).sum := by
           have hc2_eq : ((c.erase Mc).erase y0).card = c.card - 2 := by
             rw [card_erase_of_mem hy0_in, card_erase_of_mem hMc_in,
               Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
           rw [← hc2_eq]; exact ms_sum_ge hcr2_ge
         have hb_sum_eq : mb + (b_rem.erase mb).sum = d - w := by
           have := congrArg Multiset.sum (cons_erase hmb_in); rw [sum_cons] at this; omega
         have hc_sum_eq : Mc + y0 + ((c.erase Mc).erase y0).sum = d := by
           have h1 := congrArg Multiset.sum (cons_erase hMc_in); have h2 := congrArg Multiset.sum (cons_erase hy0_in)
           rw [hcsum, sum_cons] at h1; rw [sum_cons] at h2; omega
         have hMc_ge_g2 : g2 ≤ Mc := dvd_le_of_pos (hc_pos Mc hMc_in) hg2_Mc
         have hy0mb_ge_g2 : g2 ≤ y0 - mb := dvd_le_of_pos (by omega) hg2_y0mb; have hbr_c : 1 ≤ b_rem.card := card_pos.mpr hbr_ne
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
         gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       have hg1_diff : g1 ∣ (Mb - mc) :=
         gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
       have hg1_br : ∀ x ∈ b_rem.erase Mb, g1 ∣ x := fun x hx =>
         gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem hx))))
       have hg1_cr : ∀ y ∈ c.erase mc, g1 ∣ y := fun y hy =>
         gcd_dvd (mem_add.mpr (Or.inr hy))
       have hg1_ndvd_mc : ¬ g1 ∣ mc := by
         intro hdm
         have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g1 ∣ x := by
           intro x hx; simp only [mem_add, mem_cons] at hx; rcases hx with (rfl | h1) | h2
           · exact hg1_w
           · by_cases hxMb : x = Mb
             · rw [hxMb]
               have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega); rw [← hadd]; exact Nat.dvd_add hg1_diff hdm
             · exact hg1_br x ((mem_erase_of_ne hxMb).mpr h1)
           · by_cases hxmc : x = mc
             · subst hxmc; exact hdm
             · exact hg1_cr x ((mem_erase_of_ne hxmc).mpr h2)
         have hd := Multiset.dvd_gcd.mpr hall; rw [hg1] at hd; have := Nat.eq_one_of_dvd_one hd; omega
       by_cases hbr1 : b_rem.card = 1
       · have hb_single : b_rem = {Mb} := by
           rcases Multiset.card_eq_one.mp hbr1 with ⟨v, hv⟩; rw [hv] at hMb_in; simp at hMb_in; subst hMb_in; exact hv
         have hMb_sum : w + Mb = d := by rw [hb_single, Multiset.sum_singleton] at hbsum; exact hbsum
         have hn_eq : n = c.card + 2 := by omega
         have hcer_ne : c.erase mc ≠ 0 :=
           card_pos.mp (by rw [card_erase_of_mem hmc_in, Nat.pred_eq_sub_one]; omega)
         have hcer_sum : (c.erase mc).sum = d - mc := by
           have := congrArg Multiset.sum (cons_erase hmc_in); rw [hcsum, sum_cons] at this; omega
         have hcer_ge : ∀ y ∈ c.erase mc, g1 ≤ y := fun y hy =>
           dvd_le_of_pos (hc_pos y (mem_of_mem_erase hy)) (hg1_cr y hy)
         have hcer_sum_ge : (c.card - 1) * g1 ≤ (c.erase mc).sum := by
           rw [← Nat.pred_eq_sub_one, ← card_erase_of_mem hmc_in]; exact ms_sum_ge hcer_ge
         have hcer_dvd : g1 ∣ (c.erase mc).sum :=
           Multiset.dvd_sum (fun y hy => hg1_cr y hy)
         have hcer_sum_eq : (c.erase mc).sum = g1 * (c.card - 1) := by
           rcases hcer_dvd with ⟨q, hq⟩
           have hq_ge : c.card - 1 ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hcer_sum_ge) (by omega)
           have hq_lt : q < c.card := by
             have : g1 * q < g1 * c.card := by
               have hnc : n - 2 = c.card := by omega
               rw [← hq, hcer_sum, ← hnc]; exact Nat.lt_of_not_le hg1_ok
             exact Nat.lt_of_mul_lt_mul_left this
           have hq_eq : q = c.card - 1 := by omega
           rw [hq, hq_eq]
         have hall_g1 : ∀ y ∈ c.erase mc, y = g1 := by
           intro y hy; obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hy; have hy_ge : g1 ≤ y := hcer_ge y hy
           have ht_ge : t.card * g1 ≤ t.sum :=
             ms_sum_ge (fun z hz => hcer_ge z (ht ▸ mem_cons_of_mem hz))
           have htc : t.card + 1 = c.card - 1 := by
             have := congrArg Multiset.card ht; rw [card_erase_of_mem hmc_in, card_cons, Nat.pred_eq_sub_one] at this; omega
           have hts : y + t.sum = g1 * (c.card - 1) := by
             have := congrArg Multiset.sum ht; rw [hcer_sum_eq, sum_cons] at this; exact this.symm
           have hmul : g1 * (c.card - 1) = g1 + t.card * g1 := by
             rw [← htc, mul_add, mul_one]; ring
           omega
         have hw_ge_g1 : g1 ≤ w := dvd_le_of_pos (by omega) hg1_w
         have hdiff_ge_g1 : g1 ≤ Mb - mc := dvd_le_of_pos (by omega) hg1_diff
         have hc3 : 3 ≤ c.card := by
           have hsum_w : w + (Mb - mc) = g1 * (c.card - 1) := by omega
           have : g1 * 2 ≤ g1 * (c.card - 1) := by omega
           have : 2 ≤ c.card - 1 := Nat.le_of_mul_le_mul_left this (by omega); omega
         rcases exists_mem_of_ne_zero hcer_ne with ⟨y0, hy0_in⟩
         have hy0_eq : y0 = g1 := hall_g1 y0 hy0_in
         have hy0_c : y0 ∈ c := mem_of_mem_erase hy0_in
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
             have h2 : 3 * (c.card - 2) ≤ g1 * (c.card - 2) := Nat.mul_le_mul_right _ hg1_3; omega
         set g2 := ((w ::ₘ (Mb - y0) ::ₘ b_rem.erase Mb) + c.erase y0).gcd
         have hg2_eq1 : g2 = 1 := by
           have hcer2_ne : (c.erase mc).erase y0 ≠ 0 :=
             card_pos.mp (by
               rw [card_erase_of_mem hy0_in, card_erase_of_mem hmc_in,
                 Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega)
           rcases exists_mem_of_ne_zero hcer2_ne with ⟨z0, hz0_in⟩
           have hz0_cer : z0 ∈ c.erase mc := mem_of_mem_erase hz0_in
           have hz0_eq : z0 = g1 := hall_g1 z0 hz0_cer
           have hz0_ery0 : z0 ∈ c.erase y0 := by
             rw [Multiset.erase_comm] at hz0_in; exact mem_of_mem_erase hz0_in
           have hg2_dvd_g1 : g2 ∣ g1 := by
             rw [← hz0_eq]; exact gcd_dvd (mem_add.mpr (Or.inr hz0_ery0))
           have hmc_ne_y0 : mc ≠ y0 := fun h => hg1_ndvd_mc (by rw [h, hy0_eq])
           have hmc_ery0 : mc ∈ c.erase y0 := (mem_erase_of_ne hmc_ne_y0).mpr hmc_in
           have hg2_mc : g2 ∣ mc := gcd_dvd (mem_add.mpr (Or.inr hmc_ery0))
           have hg2_Mb : g2 ∣ Mb := by
             have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
             rw [← hadd]; exact Nat.dvd_add (dvd_trans hg2_dvd_g1 hg1_diff) hg2_mc
           have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g2 ∣ x := by
             intro x hx; rw [hb_single] at hx
             simp only [mem_add, mem_cons, mem_singleton] at hx; rcases hx with (rfl | rfl) | h2
             · exact dvd_trans hg2_dvd_g1 hg1_w
             · exact hg2_Mb
             · by_cases hxmc : x = mc
               · subst hxmc; exact hg2_mc
               · exact dvd_trans hg2_dvd_g1 (hg1_cr x ((mem_erase_of_ne hxmc).mpr h2))
           have hd := Multiset.dvd_gcd.mpr hall; rw [hg1] at hd; exact Nat.eq_one_of_dvd_one hd
         have hg2_ok : g2 * (n - 2) ≤ d - y0 := by rw [hg2_eq1, one_mul]; omega
         exact Or.inr (Or.inr ⟨y0, hy0_c, Mb, hMb_in, hy0_lt_Mb, hgap_y0, hg2_ok⟩)
       · have hbr2 : 2 ≤ b_rem.card := by have := card_pos.mpr hbr_ne; omega
         have hber_ne : b_rem.erase Mb ≠ 0 :=
           card_pos.mp (by rw [card_erase_of_mem hMb_in, Nat.pred_eq_sub_one]; omega)
         rcases exists_mem_of_ne_zero hber_ne with ⟨x0, hx0_in⟩
         have hx0_br : x0 ∈ b_rem := mem_of_mem_erase hx0_in
         have hmc_lt_x0 : mc < x0 := by
           have hle := le_trans hmc_mb (hmb_le x0 hx0_br); have hne : mc ≠ x0 := fun h => hg1_ndvd_mc (h ▸ hg1_br x0 hx0_in)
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
             have hMb_erx0 : Mb ∈ b_rem.erase x0 := (mem_erase_of_ne hMb_ne_x0).mpr hMb_in
             have hg2_w : g2 ∣ w :=
               gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
             have hg2_diff : g2 ∣ (x0 - mc) :=
               gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
             have hg2_Mb : g2 ∣ Mb :=
               gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem hMb_erx0))))
             have hg2_cr : ∀ y ∈ c.erase mc, g2 ∣ y := fun y hy =>
               gcd_dvd (mem_add.mpr (Or.inr hy))
             have hcop : Nat.Coprime g1 g2 := by
               rw [Nat.coprime_iff_gcd_eq_one]
               set p := Nat.gcd g1 g2
               have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2; have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
               have hpMb : p ∣ Mb := dvd_trans hp2 hg2_Mb; have hpdiff : p ∣ (Mb - mc) := dvd_trans hp1 hg1_diff
               have hpmc : p ∣ mc := by
                 have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                 exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMb)
               have hall : ∀ x ∈ (w ::ₘ b_rem) + c, p ∣ x := by
                 intro x hx; simp only [mem_add, mem_cons] at hx; rcases hx with (rfl | h1) | h2
                 · exact dvd_trans hp1 hg1_w
                 · by_cases hxMb : x = Mb
                   · subst hxMb; exact hpMb
                   · exact dvd_trans hp1 (hg1_br x ((mem_erase_of_ne hxMb).mpr h1))
                 · by_cases hxmc : x = mc
                   · subst hxmc; exact hpmc
                   · exact dvd_trans hp1 (hg1_cr x ((mem_erase_of_ne hxmc).mpr h2))
               have hd := Multiset.dvd_gcd.mpr hall; rw [hg1] at hd; exact Nat.eq_one_of_dvd_one hd
             have hw_ge : g1 * g2 ≤ w :=
               dvd_le_of_pos (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
             have hbr2_ge : ∀ x ∈ (b_rem.erase Mb).erase x0, g1 * g2 ≤ x := fun x hx => by
               have hx1 : x ∈ b_rem.erase Mb := mem_of_mem_erase hx
               have hx2 : x ∈ b_rem.erase x0 := by
                 rw [Multiset.erase_comm] at hx; exact mem_of_mem_erase hx
               exact dvd_le_of_pos (hbr_pos x (mem_of_mem_erase hx1))
                 (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx1)
                   (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem hx2))))))
             have hcr_ge : ∀ y ∈ c.erase mc, g1 * g2 ≤ y := fun y hy =>
               dvd_le_of_pos (hc_pos y (mem_of_mem_erase hy))
                 (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy) (hg2_cr y hy))
             have hs_b : (b_rem.card - 2) * (g1 * g2) ≤ ((b_rem.erase Mb).erase x0).sum := by
               have hb2_eq : ((b_rem.erase Mb).erase x0).card = b_rem.card - 2 := by
                 rw [card_erase_of_mem hx0_in, card_erase_of_mem hMb_in,
                   Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
               rw [← hb2_eq]; exact ms_sum_ge hbr2_ge
             have hs_c : (c.card - 1) * (g1 * g2) ≤ (c.erase mc).sum := by
               rw [← Nat.pred_eq_sub_one, ← card_erase_of_mem hmc_in]; exact ms_sum_ge hcr_ge
             have hb_sum_eq : Mb + x0 + ((b_rem.erase Mb).erase x0).sum = d - w := by
               have h1 := congrArg Multiset.sum (cons_erase hMb_in); have h2 := congrArg Multiset.sum (cons_erase hx0_in)
               rw [sum_cons] at h1 h2; omega
             have hc_sum_eq : mc + (c.erase mc).sum = d := by
               have := congrArg Multiset.sum (cons_erase hmc_in); rw [hcsum, sum_cons] at this; exact this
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
       have h1 : b_rem = replicate b_rem.card mb := Multiset.eq_replicate.mpr ⟨rfl, hall_br⟩
       conv_lhs => rw [h1]; simp [mul_comm]
     have hc_sum : c.sum = mb * c.card := by
       have h1 : c = replicate c.card mb := Multiset.eq_replicate.mpr ⟨rfl, hall_c⟩
       conv_lhs => rw [h1]; simp [mul_comm]
     have hmb_dvd_w : mb ∣ w := by
       have hsub : w = mb * (c.card - b_rem.card) := by
         rw [Nat.mul_sub_left_distrib]; omega
       exact ⟨c.card - b_rem.card, hsub⟩
     have hall_dvd : ∀ x ∈ (w ::ₘ b_rem) + c, mb ∣ x := by
       intro x hx; simp only [mem_add, mem_cons] at hx; rcases hx with (rfl | h1) | h2
       · exact hmb_dvd_w
       · rw [hall_br x h1]
       · rw [hall_c x h2]
     have hmb_dvd1 : mb ∣ 1 := by rw [← hg1]; exact Multiset.dvd_gcd.mpr hall_dvd
     have hmb_eq1 : mb = 1 := Nat.eq_one_of_dvd_one hmb_dvd1; have hbr_c : 1 ≤ b_rem.card := card_pos.mpr hbr_ne
     rw [hmb_eq1, one_mul] at hc_sum; omega

private lemma univ_mTree_dig :
   ∀ (n : ℕ) {d w : ℕ} {b_rem c : Multiset ℕ},
   b_rem.card + 1 + c.card = n → c ≠ 0 → 2 ≤ w →
   (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c, 0 < y) →
   w + b_rem.sum = d → c.sum = d → n ≤ d →
   ((w ::ₘ b_rem) + c).gcd * (n - 1) ≤ d →
   (3 ≤ w) →
   HMTreeDig d (w ::ₘ b_rem) c w := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro d w b_rem c hn hc0 hw2 hbr_pos hc_pos hbsum hcsum hn_le hgd hcond
   have hbc_ne : (w ::ₘ b_rem) + c ≠ 0 := by
     intro h; have := congrArg Multiset.card h; simp at this
   have hbc_pos : ∀ x ∈ (w ::ₘ b_rem) + c, 0 < x := fun x hx => by
     simp only [mem_add, mem_cons] at hx; rcases hx with (rfl | h1) | h2
     · omega
     · exact hbr_pos x h1
     · exact hc_pos x h2
   set g := ((w ::ₘ b_rem) + c).gcd
   have hg_pos : 0 < g := ms_gcd_pos hbc_ne hbc_pos
   by_cases hg2 : 2 ≤ g
   · have hgw : g ∣ w := gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hgb : ∀ x ∈ w ::ₘ b_rem, g ∣ x := fun x hx =>
       gcd_dvd (mem_add.mpr (Or.inl hx))
     have hgc : ∀ y ∈ c, g ∣ y := fun y hy =>
       gcd_dvd (mem_add.mpr (Or.inr hy))
     have hdb := ms_div_gcd hg_pos hgb; have hdc := ms_div_gcd hg_pos hgc
     have hdg : g ∣ d := by
       rw [← hcsum]; exact ⟨(c.map (· / g)).sum, by rw [← hdc.2, mul_comm]⟩
     set b' := (w ::ₘ b_rem).map (· / g)
     set c' := c.map (· / g)
     set d' := d / g
     have hb'sum : b'.sum = d' := by
       apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, sum_cons, hbsum, Nat.div_mul_cancel hdg]
     have hc'sum : c'.sum = d' := by
       apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
     have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
       rcases mem_map.mp hy with ⟨x, hx, rfl⟩
       have hxpos : 0 < x := by
         rcases mem_cons.mp hx with rfl | h1
         · omega
         · exact hbr_pos x h1
       exact Nat.div_pos (Nat.le_of_dvd hxpos (hgb x hx)) hg_pos
     have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
       rcases mem_map.mp hy with ⟨x, hx, rfl⟩; exact Nat.div_pos (Nat.le_of_dvd (hc_pos x hx) (hgc x hx)) hg_pos
     have hgd' : (b' + c').gcd * (b'.card + c'.card - 1) ≤ d' := by
       have hgcd1 : (b' + c').gcd = 1 := by
         apply Nat.eq_one_of_dvd_one
         have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g * (b' + c').gcd ∣ x := by
           intro x hx; have hgx : g ∣ x := gcd_dvd hx
           have hx_in : x / g ∈ b' + c' := by
             rcases mem_add.mp hx with h | h
             · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
             · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
           have h3 := Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
           rwa [Nat.mul_div_cancel' hgx] at h3
         have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hall)
         have hle1 : (b' + c').gcd ≤ 1 :=
           Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
         have hpos' : 0 < (b' + c').gcd := ms_gcd_pos (by simp [b', c']) (fun y hy => by
           rcases mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
         have : (b' + c').gcd = 1 := by omega
         rw [this]
       rw [hgcd1, one_mul]; have hcard_eq : b'.card + c'.card = n := by simp [b', c']; omega
       rw [hcard_eq]; have : g * (n - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
       exact Nat.le_of_mul_le_mul_left this hg_pos
     have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hdg) hg_pos
     have hmt := univ_mTree (b'.card + c'.card) rfl (by simp [b']) (by simp [c', hc0])
       hb'pos hc'pos hb'sum hc'sum hgd'
     have hw'_mem : w / g ∈ b' := Multiset.mem_map_of_mem _ (mem_cons_self _ _); have hinf := mt_inf_dig hd'_pos hg2 hw'_mem hmt
     rw [hdb.1, hdc.1, Nat.mul_div_cancel' hgw] at hinf; exact digonAt_cast (Nat.div_mul_cancel hdg) hinf
   · have hg1 : ((w ::ₘ b_rem) + c).gcd = 1 := by omega
     by_cases hbr0 : b_rem = 0
     · subst hbr0
       have hw_eq : w = d := by simpa using hbsum
       subst hw_eq; have hcard_c : 1 + c.card = n := by simpa using hn
       by_cases hc1 : c.card = 1
       · exfalso
         rcases Multiset.card_eq_one.mp hc1 with ⟨y, hy⟩; rw [hy, Multiset.sum_singleton] at hcsum; subst y
         have hdvd : w ∣ ((w ::ₘ (0 : Multiset ℕ)) + {w}).gcd := by
           apply Multiset.dvd_gcd.mpr; intro x hx; simp at hx; rw [hx]
         rw [hy] at hg1; rw [hg1] at hdvd; have := Nat.eq_one_of_dvd_one hdvd; omega
       · have hc2 : 2 ≤ c.card := by have := card_pos.mpr hc0; omega
         have hex_y2 : ∃ y0 ∈ c, 2 ≤ y0 := by
           by_contra hall1
           push Not at hall1; have h1 : ∀ y ∈ c, y = 1 := fun y hy => by have := hc_pos y hy; have := hall1 y hy; omega
           have hcs : c.sum = c.card := by
             have hrep : c = replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, h1⟩
             conv_lhs => rw [hrep]; simp
           omega
         rcases hex_y2 with ⟨y0, hy0_in, hy0_2⟩
         set c_er := c.erase y0
         have hc1_sum : ((y0 - 1) ::ₘ c_er).sum = w - 1 := by
           have := congrArg Multiset.sum (cons_erase hy0_in); rw [hcsum, sum_cons] at this; simp only [sum_cons, c_er]; omega
         have hc1_card : ((y0 - 1) ::ₘ c_er).card = c.card := by
           simp only [card_cons, c_er, card_erase_of_mem hy0_in, Nat.pred_eq_sub_one]; omega
         have hmt := univ_mTree (1 + c.card) (by simp [hc1_card])
           (d := w - 1) (b := {w - 1}) (c := (y0 - 1) ::ₘ c_er)
           (by simp) (by simp)
           (fun x hx => by simp at hx; omega)
           (fun y hy => by
             rcases mem_cons.mp hy with rfl | h1
             · omega
             · exact hc_pos y (mem_of_mem_erase h1))
           (by simp) hc1_sum
           (by
             have hcard_mt : ({w - 1} : Multiset ℕ).card + ((y0 - 1) ::ₘ c_er).card - 1 = c.card := by
               rw [card_singleton, hc1_card]; omega
             rw [hcard_mt]
             set g' := (({w - 1} : Multiset ℕ) + ((y0 - 1) ::ₘ c_er)).gcd
             have hge : ∀ y ∈ (y0 - 1) ::ₘ c_er, g' ≤ y := fun y hy => by
               have hypos : 0 < y := by
                 rcases mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1)
               exact dvd_le_of_pos hypos (gcd_dvd (mem_add.mpr (Or.inr hy)))
             have hsm := ms_sum_ge hge; rw [hc1_card, hc1_sum, mul_comm] at hsm; exact hsm)
         rcases hmt with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
         have hy0_mem_z : y0 - 1 ∈ fullCycleType z := by rw [hfz]; simp
         rcases ex_oL_fct hy0_mem_z with ⟨u, hzu⟩
         have hyu : oL y u = w - 1 := by
           have hm : oL y u ∈ fullCycleType y := oL_mem_fullCycleType y u; rw [hfy, mem_singleton] at hm; exact hm
         rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _⟩
         let t := swap u.succ (0 : Fin (w - 1 + 1))
         let x1 := t * ext0 x * t
         let y1 := t * ext0 y
         let z1 := ext0 z * t
         have hsc_x1 : ∀ a b : Fin (w - 1), x1.SameCycle (t a.succ) (t b.succ) ↔ x.SameCycle a b := by
           intro a b; rw [show x1 = t * ext0 x * t⁻¹ from by simp [x1, t]]
           constructor
           · intro hs
             have h1 : (ext0 x).SameCycle a.succ b.succ := by
               rcases hs with ⟨m, hm⟩; refine ⟨m, ?_⟩; rw [conj_zpow] at hm; have := congrArg t hm; simpa [t] using this
             exact (ext0_sameCycle_succ x a b).mp h1
           · intro hs
             rcases (ext0_sameCycle_succ x a b).mpr hs with ⟨m, hm⟩; exact ⟨m, by rw [conj_zpow]; simp [t, hm]⟩
         have hoL_x1 : ∀ a : Fin (w - 1), oL x1 (t a.succ) = oL x a := by
           intro a; have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
           have horb : orbSet x1 (t a.succ) = (orbSet (ext0 x) a.succ).image t := by
             ext v; simp only [mem_orbSet, Finset.mem_image]
             constructor
             · intro hv; refine ⟨t v, ?_, by simp [t]⟩
               rcases hv with ⟨m, hm⟩; refine ⟨m, ?_⟩; rw [hconj, conj_zpow] at hm; have := congrArg t hm; simpa [t] using this
             · rintro ⟨v0, hv0, rfl⟩; rcases hv0 with ⟨m, hm⟩
               exact ⟨m, by rw [hconj, conj_zpow]; simp [t, hm]⟩
           rw [oL, horb, card_image_of_injective _ t.injective]; exact ext0_oL_succ x a
         have hy1_0 : y1 0 = u.succ := by simp [y1, t, ext0_zero]
         have hx1_fix : x1 (y1 0) = y1 0 := by rw [hy1_0]; simp [x1, t, ext0_zero]
         have hfx1' : fullCycleType x1 =
             (({w} : Multiset ℕ).card + c.card - 1) ::ₘ
               replicate (w - 1 + 1 - (({w} : Multiset ℕ).card + c.card - 1)) 1 := by
           have hc_eq : ({w - 1} : Multiset ℕ).card + ((y0 - 1) ::ₘ c_er).card - 1 = c.card := by
             rw [card_singleton, hc1_card]; omega
           have hc_eq2 : ({w} : Multiset ℕ).card + c.card - 1 = c.card := by simp
           rw [hfx1, hfx, hc_eq, hc_eq2]
           have hrep : replicate (w - 1 - c.card) 1 + {1} =
               replicate (w - 1 + 1 - c.card) 1 := by
             rw [add_comm, singleton_add, ← Multiset.replicate_succ]; congr 1; omega
           rw [Multiset.cons_add, hrep]
         have hfy1' : fullCycleType y1 = {w} := by
           rw [hfy, hyu] at hfy1
           have h2 : fullCycleType y1 + {w - 1} = {w} + {w - 1} := by
             rw [hfy1, (by omega : w - 1 + 1 = w)]; exact add_comm _ _
           exact add_right_cancel h2
         have hfz1' : fullCycleType z1 = c := by
           rw [hfz, hzu] at hfz1
           have h2 : fullCycleType z1 + {y0 - 1} = (y0 ::ₘ c_er) + {y0 - 1} := by
             rw [hfz1, (by omega : y0 - 1 + 1 = y0)]; simp only [← singleton_add]; abel
           have h3 := add_right_cancel h2
           rw [h3]; exact cons_erase hy0_in
         have hy1_oL0 : oL y1 0 = w := by
           have hm : oL y1 0 ∈ fullCycleType y1 := oL_mem_fullCycleType y1 0; rw [hfy1', mem_singleton] at hm; exact hm
         have hres : HMTreeDig (w - 1 + 1) {w} c w := by
           refine ⟨x1, y1, z1, t gf.succ, 0, hxyz1, htr1, ?_, hfx1', hfy1', hfz1', hy1_oL0,
             (oL_eq1 x1 (y1 0)).mpr hx1_fix, ?_, ?_⟩
           · rw [hoL_x1, hgoL]
             simp only [card_singleton, hc1_card]
           · intro v
             rcases hyf u with ⟨e, _, he_face⟩; refine ⟨e.succ, ?_, ?_⟩
             · have hall_y : ∀ a b : Fin (w - 1 + 1), y1.SameCycle a b := by
                 intro a b
                 have hcard_orb : (orbSet y1 a).card = w - 1 + 1 := by
                   have := oL_mem_fullCycleType y1 a; rw [hfy1', mem_singleton] at this
                   show oL y1 a = w - 1 + 1; omega
                 have huniv : orbSet y1 a = Finset.univ :=
                   Finset.eq_univ_of_card _ (by rw [hcard_orb, Fintype.card_fin])
                 have hb_mem : b ∈ orbSet y1 a := by rw [huniv]; exact mem_univ b
                 exact mem_orbSet.mp hb_mem
               exact hall_y v e.succ
             · have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
               rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
           · intro v
             refine Fin.cases ?_ (fun i => ?_) v
             · rcases hzf u with ⟨e, he_sc, he_face⟩
               refine ⟨e.succ, ?_, ?_⟩
               · have hu0 : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
                 exact hu0.symm.trans ((sc_mswap0 z u u e).mpr he_sc)
               · have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                 rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
             · rcases hzf i with ⟨e, he_sc, he_face⟩
               refine ⟨e.succ, (sc_mswap0 z u i e).mpr he_sc, ?_⟩; have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
               rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
         exact digonAt_cast (by omega) hres
     · by_cases hc1 : c.card = 1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨y0, hy0⟩
         rw [hy0, Multiset.sum_singleton] at hcsum; subst y0
         have hw_lt : w < d := by
           rcases exists_mem_of_ne_zero hbr0 with ⟨x0, hx0⟩; have := le_sum_of_mem hx0; have := hbr_pos x0 hx0; omega
         have hmt := univ_mTree (b_rem.card + 1) (by simp)
           (d := d - w) (b := b_rem) (c := {d - w})
           hbr0 (by simp) hbr_pos (fun y hy => by simp at hy; omega) (by omega) (by simp)
           (by
             have hcard_mt : b_rem.card + ({d - w} : Multiset ℕ).card - 1 = b_rem.card := by simp
             rw [hcard_mt]
             set g' := (b_rem + {d - w}).gcd
             have hge : ∀ x ∈ b_rem, g' ≤ x := fun x hx =>
               dvd_le_of_pos (hbr_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
             have hsm := ms_sum_ge hge; rw [mul_comm] at hsm; omega)
         have hbr_le_dw : b_rem.card + (0 : Multiset ℕ).card ≤ d - w := by
           have := ms_sum_ge (m := 1) (s := b_rem) (fun x hx => hbr_pos x hx); simp at this ⊢; omega
         have hres := mt_att_w_dig (d := d - w) (w := w) (y0 := d)
           (b := b_rem) (c := 0) hw2 hw_lt hbr_le_dw hmt
         rw [hy0]; exact digonAt_cast (by omega) hres
       · have hc2 : 2 ≤ c.card := by have := card_pos.mpr hc0; omega
         have hbr_c : 1 ≤ b_rem.card := card_pos.mpr hbr0; have hn4 : 4 ≤ n := by omega
         by_cases hw3 : 3 ≤ w
         · rcases digonAt_step_w3 hn hbr0 hc2 hw3 hbr_pos hc_pos hbsum hcsum hn_le hg1 with
             ⟨v, hv_in, hw_lt_v, hgd_next⟩ |
             ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next⟩ |
             ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next⟩
           · set c_er := c.erase v
             have hcer_card : c_er.card = c.card - 1 := card_erase_of_mem hv_in
             have hcer_sum : ((v - w) ::ₘ c_er).sum = d - w := by
               have := congrArg Multiset.sum (cons_erase hv_in); rw [hcsum, sum_cons] at this; simp only [sum_cons, c_er]; omega
             have hmt := univ_mTree (n - 1) (by simp [hcer_card]; omega)
               (d := d - w) (b := b_rem) (c := (v - w) ::ₘ c_er)
               hbr0 (by simp) hbr_pos
               (fun y hy => by
                 rcases mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1))
               (by omega) hcer_sum
               (by
                 have hcard_eq : b_rem.card + ((v - w) ::ₘ c_er).card - 1 = n - 2 := by
                   simp [hcer_card]; omega
                 rw [hcard_eq]; exact hgd_next)
             have hk_le_dw : b_rem.card + c_er.card ≤ d - w := by
               have hg'_pos : 0 < (b_rem + ((v - w) ::ₘ c_er)).gcd :=
                 ms_gcd_pos (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · exact hbr_pos z h
                   · rcases mem_cons.mp h with rfl | h1
                     · omega
                     · exact hc_pos z (mem_of_mem_erase h1))
               have h1 := Nat.mul_le_mul_right (n - 2) (show 1 ≤ _ from hg'_pos); rw [one_mul] at h1; omega
             have hres := mt_att_w_dig (d := d - w) (w := w) (y0 := v)
               (b := b_rem) (c := c_er) hw2 hw_lt_v hk_le_dw hmt
             have hv_le_d : v ≤ d := hcsum ▸ le_sum_of_mem hv_in
             have hcast := digonAt_cast (by omega : d - w + w = d) hres; rw [cons_erase hv_in] at hcast; exact hcast
           · set b_er := b_rem.erase u
             set c_er := c.erase v
             have hber_card : b_er.card = b_rem.card - 1 := card_erase_of_mem hu_in
             have hcer_card : c_er.card = c.card - 1 := card_erase_of_mem hv_in
             have hber_sum : w + b_er.sum = d - u := by
               have := congrArg Multiset.sum (cons_erase hu_in); rw [sum_cons] at this; dsimp only [b_er]; omega
             have hcer_sum : ((v - u) ::ₘ c_er).sum = d - u := by
               have := congrArg Multiset.sum (cons_erase hv_in); rw [hcsum, sum_cons] at this; simp only [sum_cons, c_er]; omega
             have hsub := ih (n - 1) (by omega) (d := d - u) (w := w) (b_rem := b_er) (c := (v - u) ::ₘ c_er)
               (by simp [hber_card, hcer_card]; omega) (by simp) hw2
               (fun x hx => hbr_pos x (mem_of_mem_erase hx))
               (fun y hy => by
                 rcases mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1))
               hber_sum hcer_sum hgap
               (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) hw3
             have hatt := dig_pres_w (d := d - u) (m := u) (y0 := v) (w := w)
               (b := w ::ₘ b_er) (c := c_er) (hbr_pos u hu_in) hu_lt_v
               (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
             have hu_le_d : u ≤ d := by
               have := le_sum_of_mem hu_in; omega
             have hcast := digonAt_cast (by omega : d - u + u = d) hatt
             rw [cons_swap u w b_er, cons_erase hu_in, cons_erase hv_in] at hcast; exact hcast
           · set b_er := b_rem.erase v
             set c_er := c.erase u
             have hber_card : b_er.card = b_rem.card - 1 := card_erase_of_mem hv_in
             have hcer_card : c_er.card = c.card - 1 := card_erase_of_mem hu_in
             have hcer_ne : c_er ≠ 0 := card_pos.mp (by omega)
             have hber_sum : w + ((v - u) ::ₘ b_er).sum = d - u := by
               have := congrArg Multiset.sum (cons_erase hv_in); rw [sum_cons] at this; simp only [sum_cons, b_er]; omega
             have hcer_sum : c_er.sum = d - u := by
               have := congrArg Multiset.sum (cons_erase hu_in); rw [hcsum, sum_cons] at this; dsimp only [c_er]; omega
             have hsub := ih (n - 1) (by omega) (d := d - u) (w := w) (b_rem := (v - u) ::ₘ b_er) (c := c_er)
               (by simp [hber_card, hcer_card]; omega) hcer_ne hw2
               (fun x hx => by
                 rcases mem_cons.mp hx with rfl | h1
                 · omega
                 · exact hbr_pos x (mem_of_mem_erase h1))
               (fun y hy => hc_pos y (mem_of_mem_erase hy))
               hber_sum hcer_sum hgap
               (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) hw3
             have hsw : w ::ₘ (v - u) ::ₘ b_er = (v - u) ::ₘ w ::ₘ b_er := cons_swap _ _ _; rw [hsw] at hsub
             have hatt := dig_pres_bo (d := d - u) (m := u) (x0 := v) (w := w)
               (b := w ::ₘ b_er) (c := c_er) (hc_pos u hu_in) hu_lt_v (mem_cons_self _ _)
               (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
             have hu_le_d : u ≤ d := hcsum ▸ le_sum_of_mem hu_in
             have hcast := digonAt_cast (by omega : d - u + u = d) hatt
             rw [cons_swap v w b_er, cons_erase hv_in, cons_erase hu_in] at hcast; exact hcast
         · omega

/-! ### Section 4: Direct-Sum Gluing (`permSum`), 1-Vertex Digon Gluing, GCD Rescue, and A1/A2 Families -/

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 fS.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma pSum_l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   permSum p₁ p₂ (fS (Sum.inl i)) = fS (Sum.inl (p₁ i)) := by
 simp [permSum]

private lemma pSum_r {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   permSum p₁ p₂ (fS (Sum.inr j)) = fS (Sum.inr (p₂ j)) := by
 simp [permSum]

private lemma pSum_one {d₁ d₂ : ℕ} :
   permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
 apply Equiv.ext; intro x; obtain ⟨s, rfl⟩ := fS.surjective x
 cases s <;> simp [permSum]

private lemma pSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
 apply Equiv.ext; intro x; obtain ⟨s, rfl⟩ := fS.surjective x
 cases s <;> simp [permSum]

private lemma pSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← pSum_mul, mul_inv_cancel, mul_inv_cancel, pSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (permSum p₁ p₂ ^ k) (fS (Sum.inl i)) = fS (Sum.inl ((p₁ ^ k) i)) := by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add, zpow_one, Perm.mul_apply, pSum_l, ih, zpow_add, zpow_one, Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
     pSum_inv, pSum_l, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (permSum p₁ p₂ ^ k) (fS (Sum.inr j)) = fS (Sum.inr ((p₂ ^ k) j)) := by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add, zpow_one, Perm.mul_apply, pSum_r, ih, zpow_add, zpow_one, Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
     pSum_inv, pSum_r, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma pSum_sc_l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (permSum p₁ p₂).SameCycle (fS (Sum.inl a)) (fS (Sum.inl b)) ↔
     p₁.SameCycle a b := by
 constructor
 · rintro ⟨k, hk⟩
   rw [permSum_zpow_inl] at hk; have := fS.injective hk; exact ⟨k, Sum.inl.inj this⟩
 · rintro ⟨k, rfl⟩
   exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma pSum_sc_r {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (permSum p₁ p₂).SameCycle (fS (Sum.inr a)) (fS (Sum.inr b)) ↔
     p₂.SameCycle a b := by
 constructor
 · rintro ⟨k, hk⟩
   rw [permSum_zpow_inr] at hk; have := fS.injective hk; exact ⟨k, Sum.inr.inj this⟩
 · rintro ⟨k, rfl⟩
   exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma pSum_nsc_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (permSum p₁ p₂).SameCycle (fS (Sum.inl a)) (fS (Sum.inr b)) := by
 rintro ⟨k, hk⟩
 rw [permSum_zpow_inl] at hk; have := fS.injective hk; exact Sum.inl_ne_inr this

private lemma pSum_oL_l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (permSum p₁ p₂) (fS (Sum.inl a)) = oL p₁ a := by
 classical
 have h : orbSet (permSum p₁ p₂) (fS (Sum.inl a)) =
     (orbSet p₁ a).image (fun i => fS (Sum.inl i)) := by
   ext x
   obtain ⟨s, rfl⟩ := fS.surjective x
   cases s with
   | inl i =>
     simp only [mem_orbSet, Finset.mem_image, pSum_sc_l]; constructor
     · intro hi; exact ⟨i, hi, rfl⟩
     · rintro ⟨j, hj, hjeq⟩
       have := Sum.inl.inj (fS.injective hjeq); exact this ▸ hj
   | inr j =>
     simp only [mem_orbSet, Finset.mem_image]; constructor
     · intro hsc; exact absurd hsc (pSum_nsc_lr p₁ p₂ a j)
     · rintro ⟨_, _, heq⟩; exact absurd (fS.injective heq) Sum.inl_ne_inr
 rw [oL, oL, h, card_image_of_injective]; intro i j hij; exact Sum.inl.inj (fS.injective hij)

private lemma pSum_oL_r {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (permSum p₁ p₂) (fS (Sum.inr b)) = oL p₂ b := by
 classical
 have h : orbSet (permSum p₁ p₂) (fS (Sum.inr b)) =
     (orbSet p₂ b).image (fun j => fS (Sum.inr j)) := by
   ext x
   obtain ⟨s, rfl⟩ := fS.surjective x
   cases s with
   | inl i =>
     simp only [mem_orbSet, Finset.mem_image]; constructor
     · intro hsc; exact absurd hsc.symm (pSum_nsc_lr p₁ p₂ i b)
     · rintro ⟨_, _, heq⟩; exact absurd (fS.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [mem_orbSet, Finset.mem_image, pSum_sc_r]; constructor
     · intro hj; exact ⟨j, hj, rfl⟩
     · rintro ⟨k, hk, hkeq⟩
       have := Sum.inr.inj (fS.injective hkeq); exact this ▸ hk
 rw [oL, oL, h, card_image_of_injective]; intro i j hij; exact Sum.inr.inj (fS.injective hij)

private lemma pSum_fct {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm : m = 0
 · subst hm
   have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType, mem_add, mem_replicate] at hmem; rcases hmem with hct | ⟨_, h1⟩
       · have := two_le_of_mem_cycleType hct; omega
       · omega)
   rw [count_add, h0, h0, h0]
 · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
   apply Nat.eq_of_mul_eq_mul_left hm_pos
   rw [count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => fS (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => fS (Sum.inr j)) := by
     ext x
     obtain ⟨s, rfl⟩ := fS.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_union,
         Finset.mem_image, pSum_oL_l]
       constructor
       · intro hi; left; exact ⟨i, hi, rfl⟩
       · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
         · have := Sum.inl.inj (fS.injective hkeq); exact this ▸ hk
         · exact absurd (fS.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_union,
         Finset.mem_image, pSum_oL_r]
       constructor
       · intro hj; right; exact ⟨j, hj, rfl⟩
       · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
         · exact absurd (fS.injective hkeq) Sum.inl_ne_inr
         · have := Sum.inr.inj (fS.injective hkeq); exact this ▸ hk
   have hdisj : Disjoint
       ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => fS (Sum.inl i)))
       ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => fS (Sum.inr j))) := by
     rw [disjoint_left]; intro x hx1 hx2
     rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
     exact Sum.inr_ne_inl (fS.injective heq)
   rw [hpart, card_union_of_disjoint hdisj,
     card_image_of_injective _ (fun a b h => Sum.inl.inj (fS.injective h)),
     card_image_of_injective _ (fun a b h => Sum.inr.inj (fS.injective h))]

private lemma pSum_glue_alg {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := fS (Sum.inl u₁)
   let i₂ := fS (Sum.inr u₂)
   let j₁ := fS (Sum.inl (y₁ u₁))
   let j₂ := fS (Sum.inr (y₂ u₂))
   (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
 intro i₁ i₂ j₁ j₂
 have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext; intro x; obtain ⟨s, rfl⟩ := fS.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply, pSum_l]
     by_cases ha : a = u₁
     · subst ha
       have h1 : swap i₁ i₂ (fS (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
       have h2 : swap j₁ j₂ (fS (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂; rw [h1, h2]; exact (pSum_r y₁ y₂ u₂).symm
     · have hne1 : fS (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (fS.injective h))
       have hne2 : fS (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (fS.injective h)
       have hne3 : fS (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (fS.injective h)))
       have hne4 : fS (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (fS.injective h)
       rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, pSum_l]
   | inr b =>
     simp only [Perm.mul_apply, pSum_r]
     by_cases hb : b = u₂
     · subst hb
       have h1 : swap i₁ i₂ (fS (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
       have h2 : swap j₁ j₂ (fS (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂; rw [h1, h2]; exact (pSum_l y₁ y₂ u₁).symm
     · have hne1 : fS (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (fS.injective h)
       have hne2 : fS (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (fS.injective h))
       have hne3 : fS (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (fS.injective h)
       have hne4 : fS (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (fS.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, pSum_r]
 calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
     = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
   _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
   _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
   _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
   _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [pSum_mul, pSum_mul]
   _ = 1 := by rw [hxyz₁, hxyz₂, pSum_one]

private lemma pSum_glue_tr {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := fS (Sum.inl u₁)
   let i₂ := fS (Sum.inr u₂)
   let j₁ := fS (Sum.inl (y₁ u₁))
   let j₂ := fS (Sum.inr (y₂ u₂))
   Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
 intro i₁ i₂ j₁ j₂; have hxyz' := pSum_glue_alg hxyz₁ hxyz₂ u₁ u₂; rw [tr_iff_yz hxyz']
 set y' := permSum y₁ y₂ * swap i₁ i₂
 set z' := permSum z₁ z₂
 set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G := subset_closure (by simp); have hz'_mem : z' ∈ G := subset_closure (by simp)
 have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := pSum_nsc_lr y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
   intro a b hab
   have hsc : y'.SameCycle a b := by
     by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
     · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
       have h1 := (sc_mswap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
       have h2 := (sc_mswap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1); exact h1.symm.trans h2
     · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
       · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
         have h1 := (sc_mswap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
         have h2 := (sc_mswap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2); exact h1.symm.trans h2
       · exact (sc_mswap_o (permSum y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k, hk⟩; exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G, g (fS (Sum.inl a)) = fS (Sum.inl b) := by
   intro a b; have h1 := (tr_iff_yz hxyz₁).mp htr₁ a b; rcases h1 with ⟨g₁, hg₁, rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with hxy | hxz
     · rw [hxy]; exact hstep_y _ _ ((pSum_sc_l y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
     · rw [hxz]; exact ⟨z', hz'_mem, pSum_l z₁ z₂ a⟩
   | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2, hg2, heq2⟩; rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
     exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩; rw [perm_apply_inv] at heq
     exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G, g (fS (Sum.inr a)) = fS (Sum.inr b) := by
   intro a b; have h2 := (tr_iff_yz hxyz₂).mp htr₂ a b; rcases h2 with ⟨g₂, hg₂, rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with hxy | hxz
     · rw [hxy]; exact hstep_y _ _ ((pSum_sc_r y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
     · rw [hxz]; exact ⟨z', hz'_mem, pSum_r z₁ z₂ a⟩
   | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2, hg2, heq2⟩; rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
     exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩; rw [perm_apply_inv] at heq
     exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G, g i₁ = fS (Sum.inr (y₂ u₂)) := by
   refine ⟨y', hy'_mem, ?_⟩
   change permSum y₁ y₂ (swap i₁ i₂ i₁) = fS (Sum.inr (y₂ u₂))
   rw [swap_apply_left, pSum_r]
 intro p q; obtain ⟨sp, rfl⟩ := fS.surjective p; obtain ⟨sq, rfl⟩ := fS.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩; rcases hbridge with ⟨gb, hgb, heqb⟩
     rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
     exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
       rw [Perm.mul_apply, Perm.mul_apply, heq1, show fS (Sum.inl u₁) = i₁ from rfl,
         heqb, heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩; rcases hbridge with ⟨gb, hgb, heqb⟩
     rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
     have hbinv : gb⁻¹ (fS (Sum.inr (y₂ u₂))) = i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
       rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
         show i₁ = fS (Sum.inl u₁) from rfl, heq2]⟩

/-- 1-Vertex Digon Gluing: glues a `HMTreeDig` (`a₁ = {p, 1^{s₁}}`, `s₁ ≥ 1`) and a
   `HMTree` (`a₂ = {q - 1, 1^{s₂}}`) at a `y`-vertex `w₁ + w₂` to realize
   `a = {p, q, 1^{s₁ - 1 + s₂}}`, `b = (w₁ + w₂) ::ₘ b₁_rem + b₂_rem`, `c = c₁ + c₂`. -/
private lemma glue_dig_mt {d₁ d₂ p q w₁ w₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hp_card : b₁_rem.card + 1 + c₁.card = p + 1)
   (hq_card : b₂_rem.card + 1 + c₂.card = q)
   (hd₁_ge : p + 1 ≤ d₁) (_hd₂_ge : q - 1 ≤ d₂) (hq2 : 2 ≤ q)
   (ht₁ : HMTreeDig d₁ (w₁ ::ₘ b₁_rem) c₁ w₁)
   (ht₂ : HMTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x = p ::ₘ q ::ₘ replicate ((d₁ - p - 1) + (d₂ - (q - 1))) 1 ∧
     fullCycleType y = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem) ∧
     fullCycleType z = c₁ + c₂ ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases ht₁ with ⟨x₁, y₁, z₁, g₁, u₁, hxyz₁, htr₁, _, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁, _, _⟩
 rcases ht₂ with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
 have hw₂_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact mem_cons_self _ _
 rcases ex_oL_fct hw₂_mem with ⟨u₂0, hu₂0⟩; rcases hyf₂ u₂0 with ⟨u₂, hysc₂, hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = w₂ := by rw [← oL_sc hysc₂, hu₂0]
 have hc1_eq : (w₁ ::ₘ b₁_rem).card + c₁.card - 1 = p := by simp; omega
 have hc2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = q - 1 := by simp; omega
 have hxu₂ : oL x₂ (y₂ u₂) = q - 1 := by rw [← oL_sc hxsc₂, hgoL₂, hc2_eq]
 rw [hc1_eq] at hfx₁; rw [hc2_eq] at hfx₂
 let i₁ : Fin (d₁ + d₂) := fS (Sum.inl u₁)
 let i₂ : Fin (d₁ + d₂) := fS (Sum.inr u₂)
 let j₁ : Fin (d₁ + d₂) := fS (Sum.inl (y₁ u₁))
 let j₂ : Fin (d₁ + d₂) := fS (Sum.inr (y₂ u₂))
 let x' := permSum x₁ x₂ * swap j₁ j₂
 let y' := permSum y₁ y₂ * swap i₁ i₂
 let z' := permSum z₁ z₂
 have hxyz' : x' * y' * z' = 1 := pSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
 have htr' : Transitive x' y' z' := pSum_glue_tr hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := pSum_nsc_lr y₁ y₂ u₁ u₂
 have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := pSum_nsc_lr x₁ x₂ (y₁ u₁) (y₂ u₂)
 have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem) := by
   have h := fct_mswap (permSum y₁ y₂) hnot_y; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfy₁, hfy₂, hyu₁, hyu₂] at h
   have h2 : fullCycleType y' + ({w₁} + {w₂}) =
       ((w₁ + w₂) ::ₘ (b₁_rem + b₂_rem)) + ({w₁} + {w₂}) := by
     calc fullCycleType y' + ({w₁} + {w₂})
         = fullCycleType y' + {w₁, w₂} := by rfl
       _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {w₁ + w₂} := h
       _ = ((w₁ + w₂) ::ₘ (b₁_rem + b₂_rem)) + ({w₁} + {w₂}) := by
         simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z' = c₁ + c₂ := by
   rw [show z' = permSum z₁ z₂ from rfl, pSum_fct, hfz₁, hfz₂]
 have hfx' : fullCycleType x' = p ::ₘ q ::ₘ replicate ((d₁ - p - 1) + (d₂ - (q - 1))) 1 := by
   have h := fct_mswap (permSum x₁ x₂) hnot_x; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfx₁, hfx₂, hxu₁, hxu₂] at h
   have hq_add : 1 + (q - 1) = q := by omega
   have hs1_eq : d₁ - p = (d₁ - p - 1) + 1 := by omega
   rw [hq_add, hs1_eq, Multiset.replicate_succ] at h
   have h2 : fullCycleType x' + ({1} + {q - 1}) =
       (p ::ₘ q ::ₘ replicate ((d₁ - p - 1) + (d₂ - (q - 1))) 1) + ({1} + {q - 1}) := by
     calc fullCycleType x' + ({1} + {q - 1})
         = fullCycleType x' + {1, q - 1} := by rfl
       _ = (p ::ₘ 1 ::ₘ replicate (d₁ - p - 1) 1) +
           ((q - 1) ::ₘ replicate (d₂ - (q - 1)) 1) + {q} := h
       _ = (p ::ₘ q ::ₘ replicate ((d₁ - p - 1) + (d₂ - (q - 1))) 1) + ({1} + {q - 1}) := by
         rw [replicate_add]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma gcd_eq1_1 {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private def fPerm {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
 | [] => 1
 | l :: ls => l.formPerm * fPerm ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
   (hne : fPerm L x ≠ x) : ∃ l ∈ L, x ∈ l := by
 induction L with
 | nil => simp [fPerm] at hne
 | cons l ls ih =>
   by_cases hls : fPerm ls x = x
   · refine ⟨l, by simp, ?_⟩
     by_contra hnot
     have hl : l.formPerm x ≠ x := by
       simpa [fPerm, Perm.mul_apply, hls] using hne
     exact hl (List.formPerm_apply_of_notMem hnot)
   · rcases ih hls with ⟨l', hl', hxl'⟩
     exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
   (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
   (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
   (fPerm L).cycleType = (L.map List.length : Multiset ℕ) := by
 induction L with
 | nil => simp [fPerm]
 | cons l ls ih =>
   rw [List.pairwise_cons] at hdisj; have hl_nd : l.Nodup := hnodup l (by simp); have hl_len : 2 ≤ l.length := hlen l (by simp)
   have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (fPerm ls) := by
     intro x
     by_cases hx : x ∈ l
     · right; by_contra hne
       rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩; exact hdisj.1 l' hl' x hx hxl'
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
   simp only [fPerm, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
     singleton_add]
   rfl

private lemma fct_fPerm {d : ℕ} (p : Perm (Fin d))
   (L : List (List (Fin d))) (hp : p = fPerm L)
   (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
   (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
   fullCycleType p = (L.map List.length : Multiset ℕ) +
     replicate (d - (L.map List.length).sum) 1 := by
 subst hp; simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private def aPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
 | [] => 1
 | false :: ps => y * aPath y z ps
 | true :: ps => z * aPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
 | [], v => v
 | false :: ps, v => y (evalPath y z ps v)
 | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
   aPath y z ps v = evalPath y z ps v := by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [aPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
   aPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
 induction ps with
 | nil => exact Subgroup.one_mem _
 | cons b ps ih =>
   cases b
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih

private def ePathF {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
 | [], v => v
 | false :: ps, v => fy (ePathF fy fz ps v)
 | true :: ps, v => fz (ePathF fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
   (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
   evalPath y z ps v = ePathF fy fz ps v := by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [evalPath, ePathF, hy, hz, ih]

/-! ### Section 4B: `HasFaceB1`, `HasTwoFaceB1`, `HasTwoFaceBC`, Tree Gluing, and Base Maps -/

private def HasFaceB1 (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z = 1 ∧ Transitive x y z ∧
   fullCycleType x = q ::ₘ p ::ₘ replicate s 1 ∧
   fullCycleType y = b ∧ fullCycleType z = c ∧
   oL y u = 1 ∧ oL x (y u) = p

private def HasTwoFaceB1 (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
   x * y * z = 1 ∧ Transitive x y z ∧
   fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
   fullCycleType y = b ∧ fullCycleType z = c ∧
   oL y u₁ = 1 ∧ oL y u₂ = 1 ∧ u₁ ≠ u₂ ∧
   oL x (y u₁) = p ∧ oL x (y u₂) = q ∧ ¬ x.SameCycle (y u₁) (y u₂)

private def HasTwoFaceBC (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u_b u_c : Fin d),
   x * y * z = 1 ∧ Transitive x y z ∧
   fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
   fullCycleType y = b ∧ fullCycleType z = c ∧
   oL y u_b = 1 ∧ oL z u_c = 1 ∧
   oL x u_b = p ∧ oL x u_c = q ∧ ¬ x.SameCycle u_b u_c

private lemma HasFaceB1.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
   (h : HasFaceB1 d q p s b c) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩; exact ⟨x, y, z, by rw [hfx, cons_swap], hfy, hfz, hxyz, htr⟩

private lemma glue_2f_f {d₁ d₂ p₁ q₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
   (h1 : HasTwoFaceB1 d₁ p₁ q₁ s₁ (1 ::ₘ 1 ::ₘ b₁_rem) c₁)
   (h2 : HMTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
   HasFaceB1 (d₁ + d₂) (q₁ + k₂) p₁ (s₁ + (d₂ - k₂))
     (1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) (c₁ + c₂) := by
 rcases h1 with ⟨x₁, y₁, z₁, u₁, u₂, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁,
   hyu₁, hyu₂, hne_u, hxu₁, hxu₂, hnx_u⟩
 rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂; have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact mem_cons_self _ _
 rcases ex_oL_fct hw2_mem with ⟨v₂0, hv₂0⟩; rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_sc hyv₂_sc, hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_sc hxv₂_sc, hgoL₂]
 let i₁ : Fin (d₁ + d₂) := fS (Sum.inl u₂)
 let i₂ : Fin (d₁ + d₂) := fS (Sum.inr v₂)
 let j₁ : Fin (d₁ + d₂) := fS (Sum.inl (y₁ u₂))
 let j₂ : Fin (d₁ + d₂) := fS (Sum.inr (y₂ v₂))
 let x' := permSum x₁ x₂ * swap j₁ j₂
 let y' := permSum y₁ y₂ * swap i₁ i₂
 let z' := permSum z₁ z₂
 have hxyz' : x' * y' * z' = 1 := pSum_glue_alg hxyz₁ hxyz₂ u₂ v₂
 have htr' : Transitive x' y' z' := pSum_glue_tr hxyz₁ hxyz₂ htr₁ htr₂ u₂ v₂
 have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := pSum_nsc_lr y₁ y₂ u₂ v₂
 have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := pSum_nsc_lr x₁ x₂ (y₁ u₂) (y₂ v₂)
 have hfy' : fullCycleType y' = 1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) := by
   have h := fct_mswap (permSum y₁ y₂) hnot_y; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfy₁, hfy₂, hyu₂, hyv₂] at h
   have h2 : fullCycleType y' + ({1} + {w₂}) =
       (1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
     calc fullCycleType y' + ({1} + {w₂})
         = fullCycleType y' + {1, w₂} := by rfl
       _ = (1 ::ₘ 1 ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {1 + w₂} := h
       _ = (1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
         rw [show 1 + w₂ = w₂ + 1 by omega]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z' = c₁ + c₂ := by
   rw [show z' = permSum z₁ z₂ from rfl, pSum_fct, hfz₁, hfz₂]
 have hfx' : fullCycleType x' = (q₁ + k₂) ::ₘ p₁ ::ₘ replicate (s₁ + (d₂ - k₂)) 1 := by
   have h := fct_mswap (permSum x₁ x₂) hnot_x; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfx₁, hfx₂, hxu₂, hxv₂] at h
   have h2 : fullCycleType x' + ({q₁} + {k₂}) =
       ((q₁ + k₂) ::ₘ p₁ ::ₘ replicate (s₁ + (d₂ - k₂)) 1) + ({q₁} + {k₂}) := by
     calc fullCycleType x' + ({q₁} + {k₂})
         = fullCycleType x' + {q₁, k₂} := by rfl
       _ = (p₁ ::ₘ q₁ ::ₘ replicate s₁ 1) +
           (k₂ ::ₘ replicate (d₂ - k₂) 1) + {q₁ + k₂} := h
       _ = ((q₁ + k₂) ::ₘ p₁ ::ₘ replicate (s₁ + (d₂ - k₂)) 1) + ({q₁} + {k₂}) := by
         rw [replicate_add]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 let u' : Fin (d₁ + d₂) := fS (Sum.inl u₁)
 have hyu₁_fix : y₁ u₁ = u₁ := (oL_eq1 y₁ u₁).mp hyu₁; have hyu₂_fix : y₁ u₂ = u₂ := (oL_eq1 y₁ u₂).mp hyu₂
 have hny1 : ¬ (permSum y₁ y₂).SameCycle i₁ u' := by
   rw [pSum_sc_l]; intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
   have hfix : ∀ m : ℕ, (y₁ ^ m) u₂ = u₂ := by
     intro m; induction m with
     | zero => simp
     | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hyu₂_fix]
   rw [hfix n] at hn; exact hne_u hn.symm
 have hny2 : ¬ (permSum y₁ y₂).SameCycle i₂ u' := fun h =>
   pSum_nsc_lr y₁ y₂ u₁ v₂ h.symm
 have hyu' : oL y' u' = 1 := by
   rw [oL_mswap_o (permSum y₁ y₂) hny1 hny2, pSum_oL_l, hyu₁]
 have hy'_u' : y' u' = fS (Sum.inl (y₁ u₁)) := by
   have hne1 : u' ≠ i₁ := fun h => hny1 (h ▸ SameCycle.refl _ _); have hne2 : u' ≠ i₂ := fun h => hny2 (h ▸ SameCycle.refl _ _)
   change permSum y₁ y₂ (swap i₁ i₂ u') = fS (Sum.inl (y₁ u₁))
   rw [swap_apply_of_ne_of_ne hne1 hne2, pSum_l]
 have hnx1 : ¬ (permSum x₁ x₂).SameCycle j₁ (y' u') := by
   rw [hy'_u', pSum_sc_l]; exact fun h => hnx_u h.symm
 have hnx2 : ¬ (permSum x₁ x₂).SameCycle j₂ (y' u') := by
   rw [hy'_u']; exact fun h => pSum_nsc_lr x₁ x₂ (y₁ u₁) (y₂ v₂) h.symm
 have hxu' : oL x' (y' u') = p₁ := by
   rw [oL_mswap_o (permSum x₁ x₂) hnx1 hnx2, hy'_u', pSum_oL_l, hxu₁]
 exact ⟨x', y', z', u', hxyz', htr', hfx', hfy', hfz', hyu', hxu'⟩

/-- Glue a multi-tree onto the black 1-vertex `u_c` of a `HasTwoFaceBC` base map,
   preserving the white 1-vertex `u_b` as a `HasFaceB1` map. -/
private lemma glue_2fbc_fb {d₁ d₂ p₁ q₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂ c₁_rem c₂_rem : Multiset ℕ}
   (hk₂ : c₂_rem.card + 1 + b₂.card - 1 = k₂)
   (h1 : HasTwoFaceBC d₁ p₁ q₁ s₁ (1 ::ₘ b₁_rem) (1 ::ₘ c₁_rem))
   (h2 : HMTree d₂ (w₂ ::ₘ c₂_rem) b₂) :
   HasFaceB1 (d₁ + d₂) (q₁ + k₂) p₁ (s₁ + (d₂ - k₂))
     (1 ::ₘ (b₁_rem + b₂)) ((w₂ + 1) ::ₘ (c₁_rem + c₂_rem)) := by
 rcases h1 with ⟨x₁, y₁, z₁, u_b, u_c, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁,
   hyub, hzuc, hxub, hxuc, hnx_u⟩
 rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
 have hswap_alg : ∀ {d : ℕ} {x y z : Perm (Fin d)}, x * y * z = 1 → x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
   intro d x y z h; have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)
   have h2 : z⁻¹ * y⁻¹ = x := by
     have := congrArg Inv.inv h1
     simpa [mul_inv_rev] using this
   rw [mul_assoc, h2, inv_mul_cancel]
 have hswap_tr : ∀ {d : ℕ} {x y z : Perm (Fin d)}, Transitive x y z → Transitive x⁻¹ z⁻¹ y⁻¹ := by
   intro d x y z htr i j; rcases htr i j with ⟨g, hg, hgj⟩; refine ⟨g, ?_, hgj⟩
   have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
     rw [closure_le]; intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu; rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
   exact hsub hg
 have hoL_inv : ∀ {d : ℕ} (p : Perm (Fin d)) (u : Fin d), oL p⁻¹ u = oL p u := by
   intro d p u; simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sc_inv p u v
 let x₁s := x₁⁻¹; let y₁s := z₁⁻¹; let z₁s := y₁⁻¹
 have hxyz₁s : x₁s * y₁s * z₁s = 1 := hswap_alg hxyz₁; have htr₁s : Transitive x₁s y₁s z₁s := hswap_tr htr₁
 have hfx₁s : fullCycleType x₁s = p₁ ::ₘ q₁ ::ₘ replicate s₁ 1 := by
   rw [fct_inv, hfx₁]
 have hfy₁s : fullCycleType y₁s = 1 ::ₘ c₁_rem := by rw [fct_inv, hfz₁]
 have hfz₁s : fullCycleType z₁s = 1 ::ₘ b₁_rem := by rw [fct_inv, hfy₁]
 have hy₁s_uc_fix : y₁s u_c = u_c := by
   have hfix : z₁ u_c = u_c := (oL_eq1 z₁ u_c).mp hzuc; exact (z₁.symm_apply_eq).mpr hfix.symm
 have hz₁s_ub_fix : z₁s u_b = u_b := by
   have hfix : y₁ u_b = u_b := (oL_eq1 y₁ u_b).mp hyub; exact (y₁.symm_apply_eq).mpr hfix.symm
 have hy₁s_uc : oL y₁s u_c = 1 := (oL_eq1 y₁s u_c).mpr hy₁s_uc_fix
 have hx₁s_uc : oL x₁s (y₁s u_c) = q₁ := by rw [hy₁s_uc_fix, hoL_inv, hxuc]
 have hk2_eq : (w₂ ::ₘ c₂_rem).card + b₂.card - 1 = k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂; have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact mem_cons_self _ _
 rcases ex_oL_fct hw2_mem with ⟨v₂0, hv₂0⟩; rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_sc hyv₂_sc, hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_sc hxv₂_sc, hgoL₂]
 let i₁ : Fin (d₁ + d₂) := fS (Sum.inl u_c)
 let i₂ : Fin (d₁ + d₂) := fS (Sum.inr v₂)
 let j₁ : Fin (d₁ + d₂) := fS (Sum.inl (y₁s u_c))
 let j₂ : Fin (d₁ + d₂) := fS (Sum.inr (y₂ v₂))
 let x' := permSum x₁s x₂ * swap j₁ j₂
 let y' := permSum y₁s y₂ * swap i₁ i₂
 let z' := permSum z₁s z₂
 have hxyz' : x' * y' * z' = 1 := pSum_glue_alg hxyz₁s hxyz₂ u_c v₂
 have htr' : Transitive x' y' z' := pSum_glue_tr hxyz₁s hxyz₂ htr₁s htr₂ u_c v₂
 have hnot_y : ¬ (permSum y₁s y₂).SameCycle i₁ i₂ := pSum_nsc_lr y₁s y₂ u_c v₂
 have hnot_x : ¬ (permSum x₁s x₂).SameCycle j₁ j₂ := pSum_nsc_lr x₁s x₂ (y₁s u_c) (y₂ v₂)
 have hfy' : fullCycleType y' = (w₂ + 1) ::ₘ (c₁_rem + c₂_rem) := by
   have h := fct_mswap (permSum y₁s y₂) hnot_y; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfy₁s, hfy₂, hy₁s_uc, hyv₂] at h
   have h2 : fullCycleType y' + ({1} + {w₂}) =
       ((w₂ + 1) ::ₘ (c₁_rem + c₂_rem)) + ({1} + {w₂}) := by
     calc fullCycleType y' + ({1} + {w₂})
         = fullCycleType y' + {1, w₂} := by rfl
       _ = (1 ::ₘ c₁_rem) + (w₂ ::ₘ c₂_rem) + {1 + w₂} := h
       _ = ((w₂ + 1) ::ₘ (c₁_rem + c₂_rem)) + ({1} + {w₂}) := by
         rw [show 1 + w₂ = w₂ + 1 by omega]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z' = 1 ::ₘ (b₁_rem + b₂) := by
   rw [show z' = permSum z₁s z₂ from rfl, pSum_fct, hfz₁s, hfz₂]; simp only [← singleton_add]; abel
 have hfx' : fullCycleType x' = (q₁ + k₂) ::ₘ p₁ ::ₘ replicate (s₁ + (d₂ - k₂)) 1 := by
   have h := fct_mswap (permSum x₁s x₂) hnot_x; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfx₁s, hfx₂, hx₁s_uc, hxv₂] at h
   have h2 : fullCycleType x' + ({q₁} + {k₂}) =
       ((q₁ + k₂) ::ₘ p₁ ::ₘ replicate (s₁ + (d₂ - k₂)) 1) + ({q₁} + {k₂}) := by
     calc fullCycleType x' + ({q₁} + {k₂})
         = fullCycleType x' + {q₁, k₂} := by rfl
       _ = (p₁ ::ₘ q₁ ::ₘ replicate s₁ 1) +
           (k₂ ::ₘ replicate (d₂ - k₂) 1) + {q₁ + k₂} := h
       _ = ((q₁ + k₂) ::ₘ p₁ ::ₘ replicate (s₁ + (d₂ - k₂)) 1) + ({q₁} + {k₂}) := by
         rw [replicate_add]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 let u' : Fin (d₁ + d₂) := fS (Sum.inl u_b)
 have hz'_u' : z' u' = u' := by
   change permSum z₁s z₂ (fS (Sum.inl u_b)) = u'
   rw [pSum_l, hz₁s_ub_fix]
 have hnx1 : ¬ (permSum x₁s x₂).SameCycle j₁ u' := by
   rw [show j₁ = fS (Sum.inl u_c) by simp [j₁, hy₁s_uc_fix], pSum_sc_l]
   intro hsc; exact hnx_u ((sc_inv x₁ u_c u_b).mp hsc).symm
 have hnx2 : ¬ (permSum x₁s x₂).SameCycle j₂ u' := fun h =>
   pSum_nsc_lr x₁s x₂ u_b (y₂ v₂) h.symm
 have hxu' : oL x' u' = p₁ := by
   rw [oL_mswap_o (permSum x₁s x₂) hnx1 hnx2, pSum_oL_l, hoL_inv, hxub]
 let x'' := x'⁻¹; let y'' := z'⁻¹; let z'' := y'⁻¹
 have hy''_u' : y'' u' = u' := (z'.symm_apply_eq).mpr hz'_u'.symm
 refine ⟨x'', y'', z'', u', hswap_alg hxyz', hswap_tr htr',
   by rw [fct_inv, hfx'], by rw [fct_inv, hfz'], by rw [fct_inv, hfy'],
   (oL_eq1 y'' u').mpr hy''_u', ?_⟩
 rw [hy''_u', hoL_inv, hxu']

private lemma glue_f_real {d₁ d₂ q₁ p₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
   (h1 : HasFaceB1 d₁ q₁ p₁ s₁ (1 ::ₘ b₁_rem) c₁)
   (h2 : HMTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x = q₁ ::ₘ (p₁ + k₂) ::ₘ replicate (s₁ + (d₂ - k₂)) 1 ∧
     fullCycleType y = (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) ∧
     fullCycleType z = c₁ + c₂ ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
 rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂; have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact mem_cons_self _ _
 rcases ex_oL_fct hw2_mem with ⟨v₂0, hv₂0⟩; rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_sc hyv₂_sc, hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_sc hxv₂_sc, hgoL₂]
 let i₁ : Fin (d₁ + d₂) := fS (Sum.inl u₁)
 let i₂ : Fin (d₁ + d₂) := fS (Sum.inr v₂)
 let j₁ : Fin (d₁ + d₂) := fS (Sum.inl (y₁ u₁))
 let j₂ : Fin (d₁ + d₂) := fS (Sum.inr (y₂ v₂))
 let x' := permSum x₁ x₂ * swap j₁ j₂
 let y' := permSum y₁ y₂ * swap i₁ i₂
 let z' := permSum z₁ z₂
 have hxyz' : x' * y' * z' = 1 := pSum_glue_alg hxyz₁ hxyz₂ u₁ v₂
 have htr' : Transitive x' y' z' := pSum_glue_tr hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂
 have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := pSum_nsc_lr y₁ y₂ u₁ v₂
 have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := pSum_nsc_lr x₁ x₂ (y₁ u₁) (y₂ v₂)
 have hfy' : fullCycleType y' = (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) := by
   have h := fct_mswap (permSum y₁ y₂) hnot_y; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfy₁, hfy₂, hyu₁, hyv₂] at h
   have h2 : fullCycleType y' + ({1} + {w₂}) =
       ((w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
     calc fullCycleType y' + ({1} + {w₂})
         = fullCycleType y' + {1, w₂} := by rfl
       _ = (1 ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {1 + w₂} := h
       _ = ((w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
         rw [show 1 + w₂ = w₂ + 1 by omega]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z' = c₁ + c₂ := by
   rw [show z' = permSum z₁ z₂ from rfl, pSum_fct, hfz₁, hfz₂]
 have hfx' : fullCycleType x' = q₁ ::ₘ (p₁ + k₂) ::ₘ replicate (s₁ + (d₂ - k₂)) 1 := by
   have h := fct_mswap (permSum x₁ x₂) hnot_x; rw [pSum_fct, pSum_oL_l, pSum_oL_r, hfx₁, hfx₂, hxu₁, hxv₂] at h
   have h2 : fullCycleType x' + ({p₁} + {k₂}) =
       (q₁ ::ₘ (p₁ + k₂) ::ₘ replicate (s₁ + (d₂ - k₂)) 1) + ({p₁} + {k₂}) := by
     calc fullCycleType x' + ({p₁} + {k₂})
         = fullCycleType x' + {p₁, k₂} := by rfl
       _ = (q₁ ::ₘ p₁ ::ₘ replicate s₁ 1) +
           (k₂ ::ₘ replicate (d₂ - k₂) 1) + {p₁ + k₂} := h
       _ = (q₁ ::ₘ (p₁ + k₂) ::ₘ replicate (s₁ + (d₂ - k₂)) 1) + ({p₁} + {k₂}) := by
         rw [replicate_add]; simp only [← singleton_add]; abel
   exact add_right_cancel h2
 exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma mkBaseOrbit {d : ℕ} (x : Perm (Fin d)) (fx : Fin d → Fin d)
   (hfx_val : ∀ v : Fin d, x v = fx v)
   (u : Fin d) (r : ℕ) (hr : 0 < r)
   (hcyc : (fx^[r]) u = u)
   (hmin : ∀ k : Fin r, 0 < k.val → (fx^[k.val]) u ≠ u) :
   oL x u = r ∧ orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
 have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
   intro n; induction n with
   | zero => intro _; rfl
   | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
 have hcyc' : (x^[r]) u = u := by rw [hfx_iter]; exact hcyc
 have hmin' : ∀ k : Fin r, 0 < k.val → (x^[k.val]) u ≠ u := fun k hk => by rw [hfx_iter]; exact hmin k hk
 have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u) := by
   intro a b hab
   by_contra hne
   rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
   · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u) = (x^[a.val]) u := by
       rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
     have h2 : (x^[a.val]) ((x^[b.val - a.val]) u) = (x^[a.val]) u := by
       rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
     exact hmin' ⟨b.val - a.val, by omega⟩ (show 0 < b.val - a.val by omega)
       ((x.bijective.iterate a.val).1 h2)
   · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u) = (x^[b.val]) u := by
       rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
     have h2 : (x^[b.val]) ((x^[a.val - b.val]) u) = (x^[b.val]) u := by
       rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
     exact hmin' ⟨a.val - b.val, by omega⟩ (show 0 < a.val - b.val by omega)
       ((x.bijective.iterate b.val).1 h2)
 have horb : orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
   ext v; simp only [mem_orbSet, Finset.mem_image, mem_univ, true_and]
   constructor
   · intro hv
     obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq; refine ⟨⟨n % r, Nat.mod_lt n hr⟩, ?_⟩
     have hper : ∀ m : ℕ, (x ^ (r * m)) u = u := by
       have hrpow : (x ^ r) u = u := by rw [Equiv.Perm.coe_pow]; exact hcyc'
       intro m; induction m with
       | zero => simp
       | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hrpow, ih]
     have hdiv : n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
     conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
     rw [Equiv.Perm.coe_pow]
   · rintro ⟨k, rfl⟩
     exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
 exact ⟨by rw [oL, horb, card_image_of_injective _ hinj, card_univ, Fintype.card_fin], horb⟩

private lemma mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
   (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
   (hfy_val : ∀ v : Fin d, y v = fy v)
   (hfz_val : ∀ v : Fin d, z v = fz v)
   (hfx_val : ∀ v : Fin d, x v = fx v)
   (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
   (hpaths : ∀ v : Fin d, ePathF fy fz (paths v) ⟨0, hd⟩ = v) :
   x * y * z = 1 ∧ Transitive x y z := by
 have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
   change y (z (x v)) = v
   rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
 have hxyz : x * y * z = 1 := by
   have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx; rw [hx_inv, mul_assoc, inv_mul_cancel]
 refine ⟨hxyz, ?_⟩; rw [tr_iff_yz hxyz]
 let u₀ : Fin d := ⟨0, hd⟩
 intro i j
 have hgi : aPath y z (paths i) u₀ = i := by
   rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
 have hgj : aPath y z (paths j) u₀ = j := by
   rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
 refine ⟨aPath y z (paths j) * (aPath y z (paths i))⁻¹,
   Subgroup.mul_mem _ (applyPath_mem y z (paths j))
     (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
 change aPath y z (paths j) ((aPath y z (paths i))⁻¹ i) = j
 have hinv : (aPath y z (paths i))⁻¹ i = u₀ :=
   ((aPath y z (paths i)).symm_apply_eq).mpr hgi.symm
 rw [hinv, hgj]

private lemma mkFaceB1 {d q p s : ℕ} (hd : 0 < d) (hp : 0 < p)
   (Ly Lz Lx : List (List (Fin d)))
   (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
   (b c : Multiset ℕ)
   (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
     Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
     Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
     Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hfy_val : ∀ v : Fin d, fPerm Ly v = fy v)
   (hfz_val : ∀ v : Fin d, fPerm Lz v = fz v)
   (hfx_val : ∀ v : Fin d, fPerm Lx v = fx v)
   (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
   (hpaths : ∀ v : Fin d, ePathF fy fz (paths v) ⟨0, hd⟩ = v)
   (hfx : (Lx.map List.length : Multiset ℕ) +
     replicate (d - (Lx.map List.length).sum) 1 = q ::ₘ p ::ₘ replicate s 1)
   (hfy : (Ly.map List.length : Multiset ℕ) +
     replicate (d - (Ly.map List.length).sum) 1 = b)
   (hfz : (Lz.map List.length : Multiset ℕ) +
     replicate (d - (Lz.map List.length).sum) 1 = c)
   (hy0 : fy ⟨0, hd⟩ = ⟨0, hd⟩)
   (hxp_cyc : (fx^[p]) ⟨0, hd⟩ = ⟨0, hd⟩)
   (hxp_min : ∀ k : Fin p, 0 < k.val → (fx^[k.val]) ⟨0, hd⟩ ≠ ⟨0, hd⟩) :
   HasFaceB1 d q p s b c := by
 let y := fPerm Ly; let z := fPerm Lz; let x := fPerm Lx
 let u : Fin d := ⟨0, hd⟩
 have htr := mkBaseTrans hd x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
 have hy_u : y u = u := by rw [hfy_val]; exact hy0
 have ho := mkBaseOrbit x fx hfx_val u p hp hxp_cyc hxp_min
 refine ⟨x, y, z, u, htr.1, htr.2, ?_, ?_, ?_, (oL_eq1 y u).mpr hy_u, by rw [hy_u]; exact ho.1⟩
 · rw [fct_fPerm x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
 · rw [fct_fPerm y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
 · rw [fct_fPerm z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

private lemma mkTwoFaceB1 {d p q s : ℕ} (hd : 1 < d) (hp : 0 < p) (hq : 0 < q)
   (Ly Lz Lx : List (List (Fin d)))
   (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
   (b c : Multiset ℕ)
   (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
     Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
     Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
     Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hfy_val : ∀ v : Fin d, fPerm Ly v = fy v)
   (hfz_val : ∀ v : Fin d, fPerm Lz v = fz v)
   (hfx_val : ∀ v : Fin d, fPerm Lx v = fx v)
   (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
   (hpaths : ∀ v : Fin d, ePathF fy fz (paths v) ⟨0, by omega⟩ = v)
   (hfx : (Lx.map List.length : Multiset ℕ) +
     replicate (d - (Lx.map List.length).sum) 1 = p ::ₘ q ::ₘ replicate s 1)
   (hfy : (Ly.map List.length : Multiset ℕ) +
     replicate (d - (Ly.map List.length).sum) 1 = b)
   (hfz : (Lz.map List.length : Multiset ℕ) +
     replicate (d - (Lz.map List.length).sum) 1 = c)
   (hy0 : fy ⟨0, by omega⟩ = ⟨0, by omega⟩)
   (hy1 : fy ⟨1, hd⟩ = ⟨1, hd⟩)
   (hxp_cyc : (fx^[p]) ⟨0, by omega⟩ = ⟨0, by omega⟩)
   (hxp_min : ∀ k : Fin p, 0 < k.val → (fx^[k.val]) ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
   (hxq_cyc : (fx^[q]) ⟨1, hd⟩ = ⟨1, hd⟩)
   (hxq_min : ∀ k : Fin q, 0 < k.val → (fx^[k.val]) ⟨1, hd⟩ ≠ ⟨1, hd⟩)
   (hnx : ∀ k : Fin p, (fx^[k.val]) ⟨0, by omega⟩ ≠ ⟨1, hd⟩) :
   HasTwoFaceB1 d p q s b c := by
 let y := fPerm Ly; let z := fPerm Lz; let x := fPerm Lx
 let u₁ : Fin d := ⟨0, by omega⟩; let u₂ : Fin d := ⟨1, hd⟩
 have htr := mkBaseTrans (by omega) x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
 have hy_u₁ : y u₁ = u₁ := by rw [hfy_val]; exact hy0
 have hy_u₂ : y u₂ = u₂ := by rw [hfy_val]; exact hy1
 have h1 := mkBaseOrbit x fx hfx_val u₁ p hp hxp_cyc hxp_min
 have h2 := mkBaseOrbit x fx hfx_val u₂ q hq hxq_cyc hxq_min
 have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
   intro n; induction n with
   | zero => intro _; rfl
   | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
 have hnx_sc : ¬ x.SameCycle (y u₁) (y u₂) := by
   rw [hy_u₁, hy_u₂]; intro hsc; have hmem : u₂ ∈ orbSet x u₁ := mem_orbSet.mpr hsc
   rw [h1.2, Finset.mem_image] at hmem; rcases hmem with ⟨k, _, hk⟩; rw [hfx_iter] at hk; exact hnx k hk
 refine ⟨x, y, z, u₁, u₂, htr.1, htr.2, ?_, ?_, ?_,
   (oL_eq1 y u₁).mpr hy_u₁, (oL_eq1 y u₂).mpr hy_u₂,
   by simp [u₁, u₂], by rw [hy_u₁]; exact h1.1, by rw [hy_u₂]; exact h2.1, hnx_sc⟩
 · rw [fct_fPerm x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
 · rw [fct_fPerm y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
 · rw [fct_fPerm z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

private lemma mkTwoFaceBC {d p q s : ℕ} (hd : 1 < d) (hp : 0 < p) (hq : 0 < q)
   (Ly Lz Lx : List (List (Fin d)))
   (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
   (b c : Multiset ℕ)
   (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
     Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
     Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
     Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
   (hfy_val : ∀ v : Fin d, fPerm Ly v = fy v)
   (hfz_val : ∀ v : Fin d, fPerm Lz v = fz v)
   (hfx_val : ∀ v : Fin d, fPerm Lx v = fx v)
   (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
   (hpaths : ∀ v : Fin d, ePathF fy fz (paths v) ⟨0, by omega⟩ = v)
   (hfx : (Lx.map List.length : Multiset ℕ) +
     replicate (d - (Lx.map List.length).sum) 1 = p ::ₘ q ::ₘ replicate s 1)
   (hfy : (Ly.map List.length : Multiset ℕ) +
     replicate (d - (Ly.map List.length).sum) 1 = b)
   (hfz : (Lz.map List.length : Multiset ℕ) +
     replicate (d - (Lz.map List.length).sum) 1 = c)
   (hy0 : fy ⟨0, by omega⟩ = ⟨0, by omega⟩)
   (hz1 : fz ⟨1, hd⟩ = ⟨1, hd⟩)
   (hxp_cyc : (fx^[p]) ⟨0, by omega⟩ = ⟨0, by omega⟩)
   (hxp_min : ∀ k : Fin p, 0 < k.val → (fx^[k.val]) ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
   (hxq_cyc : (fx^[q]) ⟨1, hd⟩ = ⟨1, hd⟩)
   (hxq_min : ∀ k : Fin q, 0 < k.val → (fx^[k.val]) ⟨1, hd⟩ ≠ ⟨1, hd⟩)
   (hnx : ∀ k : Fin p, (fx^[k.val]) ⟨0, by omega⟩ ≠ ⟨1, hd⟩) :
   HasTwoFaceBC d p q s b c := by
 let y := fPerm Ly; let z := fPerm Lz; let x := fPerm Lx
 let u₁ : Fin d := ⟨0, by omega⟩; let u₂ : Fin d := ⟨1, hd⟩
 have htr := mkBaseTrans (by omega) x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
 have hy_u₁ : y u₁ = u₁ := by rw [hfy_val]; exact hy0
 have hz_u₂ : z u₂ = u₂ := by rw [hfz_val]; exact hz1
 have h1 := mkBaseOrbit x fx hfx_val u₁ p hp hxp_cyc hxp_min
 have h2 := mkBaseOrbit x fx hfx_val u₂ q hq hxq_cyc hxq_min
 have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
   intro n; induction n with
   | zero => intro _; rfl
   | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
 have hnx_sc : ¬ x.SameCycle u₁ u₂ := by
   intro hsc; have hmem : u₂ ∈ orbSet x u₁ := mem_orbSet.mpr hsc
   rw [h1.2, Finset.mem_image] at hmem; rcases hmem with ⟨k, _, hk⟩; rw [hfx_iter] at hk; exact hnx k hk
 refine ⟨x, y, z, u₁, u₂, htr.1, htr.2, ?_, ?_, ?_,
   (oL_eq1 y u₁).mpr hy_u₁, (oL_eq1 z u₂).mpr hz_u₂,
   h1.1, h2.1, hnx_sc⟩
 · rw [fct_fPerm x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
 · rw [fct_fPerm y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
 · rw [fct_fPerm z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

/-- Concrete Base M3: `d = 10, a = (5, 5), b = (1, 3^3), c = (1^2, 2^4)`, `u_b = 0`, `u_c = 1`. -/
private lemma base_M3 :
   HasTwoFaceBC 10 5 5 0 (1 ::ₘ 3 ::ₘ 3 ::ₘ {3}) (1 ::ₘ 1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2}) :=
 mkTwoFaceBC (d := 10) (p := 5) (q := 5) (s := 0) (by decide) (by decide) (by decide)
   [[1, 3, 2], [4, 5, 6], [7, 8, 9]]
   [[0, 8], [2, 6], [3, 9], [4, 7]]
   [[0, 8, 4, 2, 9], [1, 6, 5, 7, 3]]
   ![0, 3, 1, 2, 5, 6, 4, 8, 9, 7]
   ![8, 1, 6, 9, 7, 5, 2, 4, 0, 3]
   ![8, 6, 9, 1, 2, 7, 5, 3, 4, 0]
   ![[], [false, false, true, false, true], [false, true, false, true],
     [true, false, true], [true, false, false, true], [false, true, false, false, true],
     [true, false, true, false, true], [false, false, true], [true], [false, true]]
   (1 ::ₘ 3 ::ₘ 3 ::ₘ {3}) (1 ::ₘ 1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2})
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete Base M3_p8: `d = 15, a = (8, 7), b = (1^3, 3^4), c = (1, 2^7)`, `u = 0` on 7-face. -/
private lemma base_M3_p8 :
   HasFaceB1 15 8 7 0
     (1 ::ₘ 1 ::ₘ 1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {3})
     (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2}) :=
 mkFaceB1 (d := 15) (q := 8) (p := 7) (s := 0) (by decide) (by decide)
   [[3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14]]
   [[0, 4], [1, 7], [2, 9], [3, 13], [5, 10], [6, 14], [8, 11]]
   [[0, 4, 13, 12, 6, 11, 5], [1, 7, 14, 3, 10, 2, 9, 8]]
   ![0, 1, 2, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12]
   ![4, 7, 9, 13, 0, 10, 14, 1, 11, 2, 5, 8, 12, 3, 6]
   ![4, 7, 9, 10, 13, 0, 11, 14, 1, 8, 2, 5, 6, 12, 3]
   ![[], [true, false, true, false, true, false, false, true],
     [true, false, false, true, false, true], [false, false, true], [true], [false, true],
     [true, false, true, false, false, true], [false, true, false, true, false, false, true],
     [true, false, true, false, true], [false, false, true, false, true], [true, false, true],
     [false, true, false, true], [false, false, true, false, false, true],
     [true, false, false, true], [false, true, false, false, true]]
   (1 ::ₘ 1 ::ₘ 1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {3})
   (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2})
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)

/-- Concrete Base M4: `d = 15, a = (7, 7, 1), b = (1^3, 4^3), c = (1, 2^7)`, `u₁ = 0, u₂ = 1`. -/
private lemma base_M4 :
   HasTwoFaceB1 15 7 7 1
     (1 ::ₘ 1 ::ₘ 1 ::ₘ 4 ::ₘ 4 ::ₘ {4})
     (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2}) :=
 mkTwoFaceB1 (d := 15) (p := 7) (q := 7) (s := 1) (by decide) (by decide) (by decide)
   [[3, 4, 5, 6], [7, 8, 9, 10], [11, 12, 13, 14]]
   [[0, 3], [1, 12], [2, 11], [5, 13], [6, 8], [7, 10], [9, 14]]
   [[0, 3, 8, 10, 14, 5, 4], [1, 12, 2, 11, 9, 6, 13]]
   ![0, 1, 2, 4, 5, 6, 3, 8, 9, 10, 7, 12, 13, 14, 11]
   ![3, 12, 11, 0, 4, 13, 8, 10, 6, 14, 7, 2, 1, 5, 9]
   ![3, 12, 11, 8, 0, 4, 13, 7, 10, 6, 14, 9, 2, 1, 5]
   ![[], [true, false, false, false, true, false, false, true],
     [true, false, false, true, false, false, true], [true], [false, true], [false, false, true],
     [false, false, false, true], [false, false, false, true, false, false, false, true],
     [true, false, false, false, true], [false, true, false, false, false, true],
     [false, false, true, false, false, false, true], [false, false, true, false, false, true],
     [false, false, false, true, false, false, true], [true, false, false, true],
     [false, true, false, false, true]]
   (1 ::ₘ 1 ::ₘ 1 ::ₘ 4 ::ₘ 4 ::ₘ {4})
   (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2})
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete Base M4b: `d = 15, a = (5, 10), b = (1^3, 3^4), c = (1, 2^7)`, `u = 0` on 10-face. -/
private lemma base_M4b :
   HasFaceB1 15 5 10 0
     (1 ::ₘ 1 ::ₘ 1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {3})
     (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2}) :=
 mkFaceB1 (d := 15) (q := 5) (p := 10) (s := 0) (by decide) (by decide)
   [[3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14]]
   [[0, 14], [1, 9], [2, 7], [3, 8], [4, 13], [5, 11], [10, 12]]
   [[0, 14, 4, 8, 2, 7, 6, 3, 11, 12], [1, 9, 5, 13, 10]]
   ![0, 1, 2, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12]
   ![14, 9, 7, 8, 13, 11, 6, 2, 3, 1, 12, 5, 10, 4, 0]
   ![14, 9, 7, 11, 8, 13, 3, 6, 2, 5, 1, 12, 0, 10, 4]
   ![[], [true, false, false, true, false, true],
     [true, false, false, true, false, false, true, false, false, true],
     [false, false, true, false, false, true], [true, false, false, true],
     [false, true, false, false, true], [false, true, false, false, true, false, false, true],
     [false, false, true, false, false, true, false, false, true],
     [true, false, false, true, false, false, true], [false, false, true, false, true],
     [true, false, true], [false, true, false, true], [false, true], [false, false, true], [true]]
   (1 ::ₘ 1 ::ₘ 1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {3})
   (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2})
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)

/-! ### Section 5: Discrete IVT on Sorted Lists, Tight Helly Lemma, and G-Dense Theorem -/

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
 ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma get_mono {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
   (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
 classical
 induction L generalizing k with
 | nil =>
   have hk0 : k = 0 := by simpa using hk
   subst hk0; simp [minSum]
 | cons a t ih =>
   cases k with
   | zero => simp [minSum]
   | succ k' =>
     have hk' : k' ≤ t.length := by simpa using hk
     have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum := by
       simpa [minSum] using ih hk'
     rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
     have h0 : (0 : Fin (a :: t).length) ∈
         Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
     rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]; congr 1
     let e : Fin t.length ↪ Fin (a :: t).length :=
       ⟨Fin.succ, Fin.succ_injective _⟩
     have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
         (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
       ext x
       simp only [Finset.mem_erase, Finset.mem_filter, mem_univ, true_and, Finset.mem_map, e]; constructor
       · rintro ⟨hx0, hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j, by simpa using hxk, rfl⟩
       · rintro ⟨j, hjk, rfl⟩
         exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
     rw [heq, Finset.sum_map]; rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
   (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
     maxSum L k := by
 classical
 have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
   ext i; simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, iff_true]; omega
 have hdisj : Disjoint
     (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
   rw [disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter, mem_univ, true_and] at h1 h2; omega
 have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
   have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
   have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
     ext i; simp
   rw [h2, minSum, List.take_length] at h1; exact h1
 have hsum := sum_union hdisj (f := fun i : Fin L.length => L[i.val])
 rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
 have htd := congrArg List.sum (List.take_append_drop (L.length - k) L); rw [List.sum_append] at htd
 rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
   (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
 induction n generalizing k with
 | zero =>
   have hk0 : k = 0 := by omega
   subst hk0; simp
 | succ n ih =>
   cases k with
   | zero => simp
   | succ k' =>
     have hk' : k' ≤ n := by omega
     have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
     rw [← Finset.card_erase_add_one h0]
     let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
     have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
         (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
       ext x
       simp only [Finset.mem_erase, Finset.mem_filter, mem_univ, true_and, Finset.mem_map, e]; constructor
       · rintro ⟨hx0, hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j, by simpa using hxk, rfl⟩
       · rintro ⟨j, hjk, rfl⟩
         exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
     rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
   (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
 have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
   ext i; simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, iff_true]; omega
 have hdisj : Disjoint
     (Finset.univ.filter (fun i : Fin n => i.val < n - k))
     (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
   rw [disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter, mem_univ, true_and] at h1 h2; omega
 have h := card_union_of_disjoint hdisj; rw [hcomp, card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
 omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
   (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
   ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
 by_contra hall
 push Not at hall
 have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
   intro i hi j hij; obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
   induction d generalizing j with
   | zero =>
     have : j = i := Fin.ext (by omega); exact this ▸ hi
   | succ d ih =>
     have hlt : i.val + d < n := by omega
     have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
     have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev; have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
     exact this ▸ hnext
 have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
   intro i hi; rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩
   by_contra hlt
   push Not at hlt
   have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
     intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
   have hc1 := Finset.card_le_card hge
   have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
     have := finset_card_drop (n := n) (k := n - i.val) (by omega); have heq : n - (n - i.val) = i.val := by omega
     rwa [heq] at this
   rw [hc2, hcard] at hc1; omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
   ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
     s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
 classical
 let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
 let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
 refine ⟨s₁, s₂, ?_, ?_, ?_⟩
 · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
     have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
       rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
     exact congrArg Finset.val hu
   have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
     dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
   rw [hmap]
   have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
     have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
       simp [Fin.univ_def]
     have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
       apply List.ext_getElem
       · simp
       · intro i h1 h2; simp
     rw [h1, Multiset.map_coe, hmap_eq]
   exact hfl.symm
 · simp [s₁]
 · rfl

private lemma ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
   (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
   (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
   ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
     s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
 classical
 rcases hstep with hlo | hhi | hG
 · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
   rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
   exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
     by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
 · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
   rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
   exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
     by rw [hsum, sum_finset_drop hk]; exact hhi⟩
 · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
       S.card = k → S.sum (fun i => L[i.val]) ≤ B →
       k * L.length - S.sum (fun i => i.val) ≤ rem →
       ∃ T : Finset (Fin L.length), T.card = k ∧
         A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
     intro rem
     induction rem with
     | zero =>
       intro S hcard hle hrem
       have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
         by_cases hk0 : k = 0
         · exact Or.inr hk0
         · left
           have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
           simpa [hcard] using this
       rcases hSmax with hlt | rfl
       · omega
       · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
         subst hS0
         have hA0 : A = 0 := by
           have := hmax_ge; simp [maxSum] at this; omega
         exact ⟨∅, rfl, by simp [hA0], by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge : A ≤ S.sum (fun i => L[i.val])
       · exact ⟨S, hcard, hge, hle⟩
       · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
           intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
         rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
         let j : Fin L.length := ⟨i.val + 1, hi⟩
         let S' := insert j (S.erase i)
         have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
         have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
         have hcard' : S'.card = k := by
           rw [card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
           have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
           omega
         have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
           sum_erase_add S (fun x => L[x.val]) hi_in
         have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
           rw [sum_insert hj_not_er]; dsimp [j]; omega
         have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi; have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
         have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
           sum_erase_add S (fun x => x.val) hi_in
         have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
           rw [sum_insert hj_not_er]; dsimp [j]; omega
         have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
           have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
           simpa [hcard] using this
         exact ih S' hcard' hle' (by omega)
   let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
   rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
     with ⟨T, hTcard, hTge, hTle⟩
   rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
   exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

/-! ### Section 5B: Sorted-List Gap Preservation, Golden Crossing, and Mean Bounds -/

private lemma mn_add_mx (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
   minSum L k + maxSum L (L.length - k) = L.sum := by
 rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
   ← List.sum_append, List.take_append_drop]

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
   minSum L k ≤ maxSum L k := by
 have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
   rw [minSum]
   have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
     apply List.ext_getElem
     · simp [List.length_take, Nat.min_eq_left hk]
     · intro i h1 h2; simp
   rw [ht]
 have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
   rw [maxSum]
   have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
     apply List.ext_getElem
     · simp [List.length_drop]; omega
     · intro i h1 h2; simp
   rw [hd]
 rw [h1, h2]
 have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
     (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
   intro α l f g hfg
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.map_cons, List.sum_cons]; have ha := hfg a (by simp)
     have ht := ih (fun x hx => hfg x (by simp [hx])); omega
 exact hsum_le (List.finRange k) _ _ (fun i _ => by
   have hi := i.isLt; exact get_mono hsort (by omega) (by omega))

/-- Golden Crossing Lemma: for any sorted ascending list `L` with `L[0] = 1` and `k < L.length`,
   `minSum L (k + 1) ≤ maxSum L k + 1`. -/
private lemma mn_succ_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k : ℕ} (hk : k < L.length) (h0 : L[0]'(by omega) = 1) :
   minSum L (k + 1) ≤ maxSum L k + 1 := by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha : a = 1 := by simpa using h0
   subst ha; have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
   have hmin : minSum (1 :: t) (k + 1) = 1 + minSum t k := by
     simp [minSum]
   have hmax : maxSum (1 :: t) k = maxSum t k := by
     rw [maxSum, maxSum, List.length_cons]; have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
     rw [hpos, List.drop_succ_cons]
   rw [hmin, hmax]; have := minSum_le_maxSum ht_sort hk'; omega

private lemma mul_minSum_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
   L.length * minSum L k ≤ k * L.sum := by
 by_cases hk0 : k = 0
 · subst hk0; simp [minSum]
 · by_cases hkl : k = L.length
   · subst hkl; simp [minSum]
   · set A := L.take k
     set B := L.drop k
     have hAlen : A.length = k := by simp [A, List.length_take, Nat.min_eq_left hk]
     have hBlen : B.length = L.length - k := by simp [B, List.length_drop]
     have hAB : A.sum + B.sum = L.sum := by
       rw [← List.sum_append, List.take_append_drop]
     have hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
       intro a ha b hb; rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
       rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩; have h1 : A[i] = L[i]'(by omega) := List.getElem_take
       have h2 : B[j] = L[k + j]'(by omega) := List.getElem_drop; rw [h1, h2]; exact get_mono hsort (by omega) (by omega)
     have hmid : L[k - 1]'(by omega) ∈ A ∧ (∀ a ∈ A, a ≤ L[k - 1]'(by omega)) ∧
         (∀ b ∈ B, L[k - 1]'(by omega) ≤ b) := by
       refine ⟨?_, ?_, ?_⟩
       · have : A[k - 1]'(by omega) = L[k - 1]'(by omega) := List.getElem_take
         rw [← this]; exact List.getElem_mem (by omega)
       · intro a ha
         rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩; rw [List.getElem_take]; exact get_mono hsort (by omega) (by omega)
       · intro b hb
         rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩; rw [List.getElem_drop]; exact get_mono hsort (by omega) (by omega)
     have hlist_le : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → l.sum ≤ l.length * m := by
       intro l m hm; induction l with
       | nil => simp
       | cons x t ih =>
         simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
         have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
     have hlist_ge : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, m ≤ x) → l.length * m ≤ l.sum := by
       intro l m hm; induction l with
       | nil => simp
       | cons x t ih =>
         simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
         have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
     have hA_le := hlist_le A (L[k - 1]'(by omega)) hmid.2.1; have hB_ge := hlist_ge B (L[k - 1]'(by omega)) hmid.2.2
     rw [hAlen] at hA_le; rw [hBlen] at hB_ge
     have hcross : (L.length - k) * A.sum ≤ k * B.sum := by
       calc (L.length - k) * A.sum
           ≤ (L.length - k) * (k * L[k - 1]'(by omega)) := Nat.mul_le_mul_left _ hA_le
         _ = k * ((L.length - k) * L[k - 1]'(by omega)) := by ring
         _ ≤ k * B.sum := Nat.mul_le_mul_left _ hB_ge
     have hlen : L.length = (L.length - k) + k := by omega
     change L.length * A.sum ≤ k * L.sum
     calc L.length * A.sum
         = (L.length - k + k) * A.sum := by rw [← hlen]
       _ = (L.length - k) * A.sum + k * A.sum := Nat.add_mul _ _ _
       _ ≤ k * B.sum + k * A.sum := Nat.add_le_add_right hcross _
       _ = k * (A.sum + B.sum) := by ring
       _ = k * L.sum := by rw [hAB]

private lemma mul_maxSum_ge {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
   k * L.sum ≤ L.length * maxSum L k := by
 have h1 := mul_minSum_le hsort (show L.length - k ≤ L.length by omega)
 have h2 := mn_add_mx L (show L.length - k ≤ L.length by omega)
 rw [show L.length - (L.length - k) = k by omega] at h2
 have hlen : L.length = (L.length - k) + k := by omega
 nlinarith only [h1, h2, hlen]

/-- Tail mean bound for `maxSum`: if `L[0] = 1` and `k < L.length`, then
   `k * (L.sum - 1) ≤ (L.length - 1) * maxSum L k`. -/
private lemma tail_mx_ge {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k : ℕ} (hk : k < L.length) (h0 : L[0]'(by omega) = 1) :
   k * (L.sum - 1) ≤ (L.length - 1) * maxSum L k := by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha : a = 1 := by simpa using h0
   subst ha; have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
   have hmax : maxSum (1 :: t) k = maxSum t k := by
     rw [maxSum, maxSum, List.length_cons]; have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
     rw [hpos, List.drop_succ_cons]
   rw [hmax]
   simpa using mul_maxSum_ge ht_sort hk'

/-- `t`-ones-peeled bounds for a sorted ascending list `L` with `∀ x ∈ L, 1 ≤ x` and `t = L.count 1`. -/
private lemma sorted_split_ones {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   (hpos : ∀ x ∈ L, 1 ≤ x) :
   ∃ R : List ℕ, L = List.replicate (L.count 1) 1 ++ R ∧
     R.Pairwise (· ≤ ·) ∧ (∀ x ∈ R, 2 ≤ x) := by
 induction L with
 | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
 | cons a t ih =>
   have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
   have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (by simp [hx]); have ha_pos : 1 ≤ a := hpos a (by simp)
   by_cases ha1 : a = 1
   · subst ha1
     rcases ih ht_sort ht_pos with ⟨R, hR, hRsort, hR2⟩; refine ⟨R, ?_, hRsort, hR2⟩
     simp only [List.count_cons_self, List.replicate_succ, List.cons_append]
     exact congrArg (1 :: ·) hR
   · have ha2 : 2 ≤ a := by omega
     have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => by
       have := (List.pairwise_cons.mp hsort).1 x hx; omega
     have hcnt : (a :: t).count 1 = 0 := by
       rw [List.count_eq_zero]; intro hmem; rcases List.mem_cons.mp hmem with rfl | h1
       · omega
       · have := ht2 1 h1; omega
     refine ⟨a :: t, ?_, hsort, fun x hx => ?_⟩
     · rw [hcnt]; simp
     · rcases List.mem_cons.mp hx with rfl | h1
       · exact ha2
       · exact ht2 x h1

private lemma t1_bounds {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) :
   let t := L.count 1
   2 * L.length ≤ L.sum + t ∧
   (∀ j, j ≤ t → minSum L j = j) ∧
   (∀ j, t ≤ j → j ≤ L.length → (L.length - t) * (minSum L j - t) ≤ (j - t) * (L.sum - t)) := by
 intro t; rcases sorted_split_ones hsort hpos with ⟨R, hR, hRsort, hR2⟩
 have hlen : L.length = t + R.length := by
   have := congrArg List.length hR; simpa [t] using this
 have hsum : L.sum = t + R.sum := by
   have := congrArg List.sum hR; simpa [t] using this
 have hRsum : 2 * R.length ≤ R.sum := by
   have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
     intro l hl; induction l with
     | nil => simp
     | cons x l' ih =>
       simp only [List.length_cons, List.sum_cons]; have := hl x (by simp); have := ih (fun y hy => hl y (by simp [hy])); omega
   exact haux R hR2
 refine ⟨by omega, ?_, ?_⟩
 · intro j hj
   rw [minSum, hR, List.take_append_of_le_length (by simpa [t] using hj),
     List.take_replicate, Nat.min_eq_left hj, List.sum_replicate, smul_eq_mul, mul_one]
 · intro j htj hjlen
   have hmin : minSum L j = t + minSum R (j - t) := by
     rw [minSum, hR, List.take_append, List.length_replicate,
       List.take_replicate, Nat.min_eq_right htj, List.sum_append,
       List.sum_replicate, smul_eq_mul, mul_one, minSum]
   rw [hmin, show L.length - t = R.length by omega,
     show t + minSum R (j - t) - t = minSum R (j - t) by omega,
     show L.sum - t = R.sum by omega]
   exact mul_minSum_le hRsort (by omega)

/-! ### Section 5C: Tight Helly Existence Theorem for `Both-1` Mode (`f₁ = q`) -/

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
   (hab : a ≤ b) (ha : P a) :
   ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
 induction b with
 | zero =>
   have ha0 : a = 0 := by omega
   subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
 | succ b ih =>
   by_cases hPb : P (b + 1)
   · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
   · by_cases heq : a = b + 1
     · subst heq; exact absurd ha hPb
     · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
       refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
       by_cases hkb' : k = b
       · subst hkb'; exact hPb
       · exact hnext (by omega)

/-! ### Section 5C: Shared Helpers for `c ⊆ {1, 2}` and Parts A & B (`max(b) ≥ 5`) -/

private lemma ms_eq_12 {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) (hle : ∀ x ∈ s, x ≤ 2) :
   s = replicate (s.count 1) 1 + replicate (s.count 2) 2 := by
 ext t
 simp only [count_add, count_replicate]
 by_cases h1 : t = 1
 · subst h1; simp
 · by_cases h2 : t = 2
   · subst h2; simp
   · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
     exact count_eq_zero.mpr fun hm => by
       have hp := hpos t hm; have hl := hle t hm; omega

private lemma ms12_pos {m1 m2 : ℕ} :
   ∀ x ∈ replicate m1 1 + replicate m2 2, 0 < x := by
 intro x hx; simp only [mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private lemma ms12_card (m1 m2 : ℕ) :
   (replicate m1 1 + replicate m2 2).card = m1 + m2 := by simp

private lemma ms12_sum (m1 m2 : ℕ) :
   (replicate m1 1 + replicate m2 2).sum = m1 + 2 * m2 := by simp [mul_comm]

private lemma gcd_eq1_23 {s : Multiset ℕ} (h2 : 2 ∈ s) (h3 : 3 ∈ s) :
   s.gcd = 1 := by
 have hd2 : s.gcd ∣ 2 := gcd_dvd h2; have hd3 : s.gcd ∣ 3 := gcd_dvd h3
 exact Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_sub hd3 hd2)

/-- Universal 1-vertex digon gluing when `c = {1^{c₁}, 2^{c₂}}`.
   Splits `w = w₁ + w₂` (`w₁ ≥ 3, w₂ ≥ 1`) with `T₁` receiving `b₁_rem` and `f₁ - b₁_rem.card`
   black vertices (sum `d₁ = w₁ + b₁_rem.sum ∈ [f₁ + 1, f₁ + s + 1]`). -/
private lemma dig_c12 {d f₁ f₂ s w₁ w₂ c₁ c₂ : ℕ}
   {b b₁_rem b₂_rem c : Multiset ℕ}
   (hd : d = f₁ + f₂ + s) (hf₂ : 2 ≤ f₂)
   (hb_eq : b = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem))
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = f₁ + f₂)
   (hb₁_pos : ∀ x ∈ b₁_rem, 0 < x) (hb₂_pos : ∀ x ∈ b₂_rem, 0 < x)
   (hw₁ : 3 ≤ w₁) (hw₂ : 1 ≤ w₂)
   (hd₁_lo : f₁ + 1 ≤ w₁ + b₁_rem.sum) (hd₁_hi : w₁ + b₁_rem.sum ≤ f₁ + s + 1)
   (hkb₁ : b₁_rem.card + 1 ≤ f₁) (hkc₁ : f₁ - b₁_rem.card + 1 ≤ c₁ + c₂)
   (hy₁_lo : 2 * (f₁ - b₁_rem.card) ≤ w₁ + b₁_rem.sum + c₁)
   (hy₁_hi : w₁ + b₁_rem.sum ≤ 2 * (f₁ - b₁_rem.card))
   (hg₁ : ((w₁ ::ₘ b₁_rem) +
     (replicate (2 * (f₁ - b₁_rem.card) - (w₁ + b₁_rem.sum)) 1 +
      replicate ((w₁ + b₁_rem.sum) - (f₁ - b₁_rem.card)) 2)).gcd = 1)
   (hg₂ : ((w₂ ::ₘ b₂_rem) +
     (replicate (c₁ - (2 * (f₁ - b₁_rem.card) - (w₁ + b₁_rem.sum))) 1 +
      replicate (c₂ - ((w₁ + b₁_rem.sum) - (f₁ - b₁_rem.card))) 2)).gcd = 1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = f₁ ::ₘ f₂ ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 let d₁ := w₁ + b₁_rem.sum
 let d₂ := w₂ + b₂_rem.sum
 let kc₁ := f₁ - b₁_rem.card
 let y₁ := 2 * kc₁ - d₁
 let y₂ := d₁ - kc₁
 have hb_card : b.card = 1 + b₁_rem.card + b₂_rem.card := by
   rw [hb_eq]; simp only [card_cons, card_add]; omega
 have hc_card : c.card = c₁ + c₂ := by rw [hc_eq]; exact ms12_card c₁ c₂
 have hc_sum' : c₁ + 2 * c₂ = d := by rw [← hc_sum, hc_eq]; exact (ms12_sum c₁ c₂).symm
 have hb_sum' : d₁ + d₂ = d := by
   have : b.sum = w₁ + w₂ + b₁_rem.sum + b₂_rem.sum := by
     rw [hb_eq]; simp only [sum_cons, sum_add]; omega
   omega
 have hc₂_eq : c₂ = b.card + s := by omega
 have hy₁_le : y₁ ≤ c₁ := by dsimp only [y₁, kc₁, d₁]; omega
 have hy₂_le : y₂ ≤ c₂ := by dsimp only [y₂, kc₁, d₁]; omega
 have hy₂_pos : 1 ≤ y₂ := by dsimp only [y₂, kc₁, d₁]; omega
 have hkc₁_eq : y₁ + y₂ = kc₁ := by dsimp only [y₁, y₂, kc₁, d₁]; omega
 have hd₁_eq_c : y₁ + 2 * y₂ = d₁ := by dsimp only [y₁, y₂, kc₁, d₁]; omega
 let c₁_sub := replicate y₁ 1 + replicate y₂ 2
 let c₂_sub := replicate (c₁ - y₁) 1 + replicate (c₂ - y₂) 2
 have hc_split : c₁_sub + c₂_sub = c := by
   rw [hc_eq]; dsimp only [c₁_sub, c₂_sub]
   have h1 : replicate y₁ 1 + replicate (c₁ - y₁) 1 = replicate c₁ 1 := by
     rw [← replicate_add, Nat.add_sub_of_le hy₁_le]
   have h2 : replicate y₂ 2 + replicate (c₂ - y₂) 2 = replicate c₂ 2 := by
     rw [← replicate_add, Nat.add_sub_of_le hy₂_le]
   calc (replicate y₁ 1 + replicate y₂ 2) +
         (replicate (c₁ - y₁) 1 + replicate (c₂ - y₂) 2)
       = (replicate y₁ 1 + replicate (c₁ - y₁) 1) +
         (replicate y₂ 2 + replicate (c₂ - y₂) 2) := by abel
     _ = replicate c₁ 1 + replicate c₂ 2 := by rw [h1, h2]
 have hc₁_card : c₁_sub.card = kc₁ := by rw [ms12_card, hkc₁_eq]
 have hc₁_sum : c₁_sub.sum = d₁ := by rw [ms12_sum, hd₁_eq_c]
 have hc₂_card : c₂_sub.card = (c₁ - y₁) + (c₂ - y₂) := ms12_card _ _; have hc₂_sum : c₂_sub.sum = d₂ := by rw [ms12_sum]; omega
 have hT1 : HMTreeDig d₁ (w₁ ::ₘ b₁_rem) c₁_sub w₁ := by
   apply univ_mTree_dig (f₁ + 1)
   · rw [hc₁_card]; dsimp only [kc₁]; omega
   · intro h0; have := congrArg Multiset.card h0; rw [hc₁_card, card_zero] at this; dsimp only [kc₁] at this; omega
   · omega
   · exact hb₁_pos
   · exact ms12_pos
   · rfl
   · exact hc₁_sum
   · exact hd₁_lo
   · rw [hg₁, one_mul]; omega
   · exact hw₁
 have hT2 : HMTree d₂ (w₂ ::ₘ b₂_rem) c₂_sub := by
   apply univ_mTree f₂
   · simp only [card_cons, hc₂_card]; omega
   · exact cons_ne_zero
   · intro h0; have := congrArg Multiset.card h0; rw [hc₂_card, card_zero] at this; omega
   · intro x hx; rcases mem_cons.mp hx with rfl | hx'
     · omega
     · exact hb₂_pos x hx'
   · exact ms12_pos
   · simp only [sum_cons]; rfl
   · exact hc₂_sum
   · rw [hg₂, one_mul]; simp only [card_cons, hc₂_card]; omega
 have hgl := glue_dig_mt (p := f₁) (q := f₂)
   (by rw [hc₁_card]; dsimp only [kc₁]; omega)
   (by rw [hc₂_card]; omega)
   hd₁_lo (by omega) hf₂ hT1 hT2
 apply real_cast hb_sum'; rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
 refine ⟨x, y, z, ?_, by rw [hfy, ← hb_eq], by rw [hfz, hc_split], hxyz, htr⟩
 rw [hfx]; congr 2; congr 1; omega

/-- Helper: sorted list with `1` and an intermediate element `2 ≤ u < w` has `maxGapOk (w - 2)`. -/
private lemma maxGapOk_of_one_mid_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {w u : ℕ} (hw : 3 ≤ w) (h1 : 1 ∈ L) (hu : u ∈ L) (hu2 : 2 ≤ u) (huw : u < w)
   (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ w) :
   maxGapOk (w - 2) L := by
 intro i hi; have _ := h1
 by_contra hgt
 push Not at hgt; have hLi_ge : 1 ≤ L[i] := hpos _ (List.getElem_mem (by omega))
 have hLi1_le : L[i + 1] ≤ w := hle _ (List.getElem_mem hi); have hLi_lt_u : L[i] < u ∨ u < L[i + 1] := by omega
 rcases List.getElem_of_mem hu with ⟨j, hj, hLj⟩
 by_cases hji : j ≤ i
 · have h1 := get_mono hsort hji (by omega)
   rw [hLj] at h1; omega
 · have h1 := get_mono hsort (show i + 1 ≤ j by omega) hj
   rw [hLj] at h1; omega

/-- Helper: if `L` is sorted with `∀ x ∈ L, 1 ≤ x` and `¬ maxGapOk G L`, then `G + 2 ≤ L[L.length - 1]`. -/
private lemma last_ge_ngap {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {G : ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) (hng : ¬ maxGapOk G L) :
   ∃ hne : 0 < L.length, G + 2 ≤ L[L.length - 1]'(by omega) := by
 simp only [maxGapOk, not_forall, not_le] at hng; rcases hng with ⟨i, hi, hlt⟩
 have hLi : 1 ≤ L[i] := hpos _ (List.getElem_mem (by omega))
 have hmono := get_mono hsort (show i + 1 ≤ L.length - 1 by omega) (by omega)
 exact ⟨by omega, by omega⟩

/-- Helper: lower bound on `maxSum L k` from `L[L.length - k]` and `L[L.length - 1]`. -/
private lemma mx_ge_last {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
   (k - 1) * L[L.length - k]'(by omega) + L[L.length - 1]'(by omega) ≤ maxSum L k := by
 let D := L.drop (L.length - k)
 have hdrop : D.length = k := by simp [D]; omega
 have hD_sort : D.Pairwise (· ≤ ·) := hsort.drop
 have hD_eq : ∀ j (hj : j < k), D[j]'(by omega) = L[L.length - k + j]'(by omega) := by
   intro j hj; exact List.getElem_drop
 have hD_sum : D.sum = maxSum L k := rfl
 have haux : ∀ (M : List ℕ), M.Pairwise (· ≤ ·) → (hM : 1 ≤ M.length) →
     (M.length - 1) * M[0]'(by omega) + M[M.length - 1]'(by omega) ≤ M.sum := by
   intro M
   induction M with
   | nil => intro _ hM; simp at hM
   | cons a t ih =>
     intro hMs hM
     cases t with
     | nil => simp
     | cons b t' =>
       have ht_sort : (b :: t').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hMs).2
       have hab : a ≤ b := (List.pairwise_cons.mp hMs).1 b (by simp); have hih := ih ht_sort (by simp)
       have hlast : (a :: b :: t')[(a :: b :: t').length - 1]'(by simp) =
           (b :: t')[(b :: t').length - 1]'(by simp) := by simp
       have hlen : (a :: b :: t').length - 1 = (b :: t').length := by simp
       rw [hlast]; simp only [List.sum_cons, hlen, List.getElem_cons_zero] at hih ⊢
       have hmul : ((b :: t').length - 1) * a ≤ ((b :: t').length - 1) * b := Nat.mul_le_mul_left _ hab
       have hlen2 : (b :: t').length * a = ((b :: t').length - 1) * a + a := by
         have : (b :: t').length = (b :: t').length - 1 + 1 := by simp
         conv_lhs => rw [this]
         ring
       omega
 have h1 := haux D hD_sort (by omega)
 have h0 : D[0]'(by omega) = L[L.length - k]'(by omega) := by
   have := hD_eq 0 (by omega); simpa using this
 have hlast : D[D.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
   have hidx : L.length - k + (k - 1) = L.length - 1 := by omega
   simp only [hdrop, hD_eq (k - 1) (by omega), hidx]
 rw [h0, hlast, hdrop, hD_sum] at h1; exact h1

/-- Helper: step difference `maxSum L (k + 1) - maxSum L k = L[L.length - (k + 1)]`. -/
private lemma maxSum_succ_eq {L : List ℕ} {k : ℕ} (hk : k + 1 ≤ L.length) :
   maxSum L (k + 1) = L[L.length - (k + 1)]'(by omega) + maxSum L k := by
 have h1 : L.drop (L.length - (k + 1)) = L[L.length - (k + 1)]'(by omega) :: L.drop (L.length - k) := by
   rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
 rw [maxSum, maxSum, h1, List.sum_cons]

/-- Helper: `minSum L k = k` if `L[k] = 1` (for sorted list with elements `≥ 1`). -/
private lemma mn_eq_self_1 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k < L.length) (h1 : L[k] = 1) :
   minSum L k = k := by
 have htake : L.take k = List.replicate k 1 := by
   apply List.ext_getElem (by simp; omega); intro i hi1 hi2
   rw [List.getElem_take, List.getElem_replicate]; have hle := get_mono hsort (show i ≤ k by simp at hi1; omega) hk
   have hge := hpos _ (List.getElem_mem (show i < L.length by simp at hi1; omega))
   omega
 rw [minSum, htake, List.sum_replicate, smul_eq_mul, mul_one]

private lemma g5_n1w_f {d p q s w b_off b_res y1_lo y1_hi c₁ c₂ kp L_kp U_kp : ℕ}
   {b c s₁ s₂ : Multiset ℕ} {bp : List ℕ}
   (hp5 : 5 ≤ p) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hc_card : c.card = c₁ + c₂) (hw5 : 5 ≤ w)
   (hyh_le : y1_hi ≤ c₁)
   (hmode1 : 1 ≤ b_off ∨ 1 ≤ y1_lo) (hmode2 : 1 ≤ b_res ∨ y1_hi + 1 ≤ c₁)
   (hb_decomp : b = w ::ₘ (replicate (b_off + b_res) 1 + (bp : Multiset ℕ)))
   (hbp_pos : ∀ x ∈ bp, 1 ≤ x)
   (hsp : (bp : Multiset ℕ) = s₁ + s₂) (hscard : s₁.card = kp)
   (hkp_q1 : kp + b_off + 1 ≤ q)
   (hkp_lo1 : q + 1 ≤ kp + c.card + b_off)
   (hL_ge1 : q + 1 ≤ L_kp) (hL_ge2 : 2 * q ≤ L_kp + 2 * b_off + 2 * kp + y1_hi)
   (hU_le1 : U_kp ≤ q + s + 1) (hU_le2 : U_kp + 2 * b_off + 2 * kp + y1_lo ≤ 2 * q)
   (hLU : L_kp ≤ U_kp)
   (hAge : L_kp - (w - 1) - b_off ≤ s₁.sum) (hBle : s₁.sum ≤ U_kp - 3 - b_off) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 obtain ⟨w₁, w₂, hw₁_ge, hw₁_le, hw₂_ge, hw_sum, hd₁_lo, hd₁_hi⟩ :
     ∃ w₁ w₂ : ℕ, 3 ≤ w₁ ∧ w₁ ≤ w - 1 ∧ 1 ≤ w₂ ∧ w₁ + w₂ = w ∧
       L_kp ≤ w₁ + (b_off + s₁.sum) ∧ w₁ + (b_off + s₁.sum) ≤ U_kp := by
   refine ⟨max 3 (L_kp - b_off - s₁.sum), w - max 3 (L_kp - b_off - s₁.sum),
     le_max_left _ _, by omega, by omega, by omega, by omega, by omega⟩
 let b₁_rem : Multiset ℕ := replicate b_off 1 + s₁
 let b₂_rem : Multiset ℕ := replicate b_res 1 + s₂
 have hb_eq' : b = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem) := by
   rw [hw_sum, hb_decomp, hsp]; dsimp only [b₁_rem, b₂_rem]; rw [replicate_add]; congr 1; abel
 have hb₁_sum : b₁_rem.sum = b_off + s₁.sum := by simp [b₁_rem]
 have hb₁_card : b₁_rem.card = b_off + kp := by simp [b₁_rem, hscard]
 have hd₁_in : L_kp ≤ w₁ + b₁_rem.sum ∧ w₁ + b₁_rem.sum ≤ U_kp := by
   rw [hb₁_sum]; exact ⟨hd₁_lo, hd₁_hi⟩
 have hb₁_pos' : ∀ x ∈ b₁_rem, 0 < x := fun x hx => by
   simp only [b₁_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | hx'
   · omega
   · exact hbp_pos x (mem_coe.mp (hsp.symm ▸ mem_add.mpr (Or.inl hx')))
 have hb₂_pos' : ∀ x ∈ b₂_rem, 0 < x := fun x hx => by
   simp only [b₂_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | hx'
   · omega
   · exact hbp_pos x (mem_coe.mp (hsp.symm ▸ mem_add.mpr (Or.inr hx')))
 have hg₁ : ((w₁ ::ₘ b₁_rem) +
     (replicate (2 * (q - b₁_rem.card) - (w₁ + b₁_rem.sum)) 1 +
      replicate ((w₁ + b₁_rem.sum) - (q - b₁_rem.card)) 2)).gcd = 1 := by
   apply gcd_eq1_1; rcases hmode1 with hbo | hyl
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem
       (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩)))))
   · apply mem_add.mpr; right; apply mem_add.mpr; left
     apply mem_replicate.mpr; refine ⟨?_, rfl⟩; rw [hb₁_card]; omega
 have hg₂ : ((w₂ ::ₘ b₂_rem) +
     (replicate (c₁ - (2 * (q - b₁_rem.card) - (w₁ + b₁_rem.sum))) 1 +
      replicate (c₂ - ((w₁ + b₁_rem.sum) - (q - b₁_rem.card))) 2)).gcd = 1 := by
   apply gcd_eq1_1; rcases hmode2 with hbr | hyh
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem
       (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩)))))
   · apply mem_add.mpr; right; apply mem_add.mpr; left
     apply mem_replicate.mpr; refine ⟨?_, rfl⟩; rw [hb₁_card]; omega
 have hres := dig_c12 (d := d) (f₁ := q) (f₂ := p) (s := s) (w₁ := w₁) (w₂ := w₂)
   (c₁ := c₁) (c₂ := c₂) (by omega) (by omega) hb_eq' hc_eq hb_sum hc_sum (by omega)
   hb₁_pos' hb₂_pos' hw₁_ge hw₂_ge
   (le_trans hL_ge1 hd₁_in.1)
   (le_trans hd₁_in.2 hU_le1)
   (by rw [hb₁_card]; omega)
   (by rw [hb₁_card]; omega)
   (by rw [hb₁_card]; omega)
   (by rw [hb₁_card]; omega)
   hg₁ hg₂
 rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; exact ⟨x, y, z, by rw [hfx, cons_swap], hfy, hfz, hxyz, htr⟩

private lemma g5_n1w_hi {p q s w b_off b_res y1_lo y1_hi c₁ k_hi : ℕ}
   {bp : List ℕ} {L A : ℕ → ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw5 : 5 ≤ w)
   (hbo_yl : b_off + y1_lo = 1) (hy_gap : y1_lo + 1 ≤ y1_hi) (hyh_le : y1_hi ≤ c₁)
   (hbr_le : b_off + b_res ≤ 2) (hbr_cy : b_res + c₁ = y1_hi + 1)
   (hbp_sort : bp.Pairwise (· ≤ ·)) (hm_pos : 2 ≤ bp.length)
   (hbp0 : bp[0]'(by omega) = 1)
   (h2m : 2 * bp.length + c₁ + s + 2 + 2 * (b_off + b_res) = p + q)
   (hbp_sum : bp.sum + w + b_off + b_res = p + q + s)
   (hkhi_m : k_hi ≤ bp.length) (hkhi_2 : 2 * k_hi + 1 + 2 * b_off + y1_lo ≤ q)
   (hkhi_cases : k_hi = bp.length ∨ q ≤ 2 * k_hi + 2 + 2 * b_off + y1_lo)
   (hL_def : ∀ k, L k = max (q + 1) (2 * (q - b_off - k) - y1_hi))
   (hA_def : ∀ k, A k = L k - (w - 1) - b_off) :
   A k_hi ≤ maxSum bp k_hi := by
 by_cases hkm : k_hi = bp.length
 · rw [hkm, show maxSum bp bp.length = bp.sum by simp [maxSum], hA_def, hL_def]
   omega
 · have hk_lt : k_hi < bp.length := lt_of_le_of_ne hkhi_m hkm
   have htail := tail_mx_ge hbp_sort hk_lt hbp0
   have hk_eq : q ≤ 2 * k_hi + 2 + 2 * b_off + y1_lo := by
     rcases hkhi_cases with h | h <;> omega
   have hA_bound : A k_hi ≤ q + 3 - w - b_off := by
     rw [hA_def, hL_def]; omega
   by_cases hA0 : A k_hi = 0
   · omega
   · have hAk_pos : 1 ≤ A k_hi := by omega
     have hstrict : (bp.length - 1) * (A k_hi - 1) < k_hi * (bp.sum - 1) := by
       set M := 2 * (bp.length - 1)
       set Q := q - 3 - b_off
       set X := q + 2 - w - b_off
       set Y := bp.sum - 1
       have h2k' : Q ≤ 2 * k_hi := by dsimp only [Q]; omega
       have hA_le' : A k_hi - 1 ≤ X := by dsimp only [X]; omega
       have hXQ : X ≤ Q := by dsimp only [X, Q]; omega
       have hXY : X < Y := by dsimp only [X, Y]; omega
       have hQpos : 0 < Q := by dsimp only [Q]; omega
       have hMX_lt_QY : M * X < Q * Y := by
         by_cases hMQ : M ≤ Q
         · calc M * X ≤ Q * X := Nat.mul_le_mul_right X hMQ
             _ < Q * Y := Nat.mul_lt_mul_of_pos_left hXY hQpos
         · have hdiff : M - Q < Y - X := by dsimp only [M, Q, X, Y]; omega
           have hM_eq : M = Q + (M - Q) := by omega
           have hlt1 : X + (M - Q) < Y := by omega
           calc M * X = (Q + (M - Q)) * X := by rw [← hM_eq]
             _ = Q * X + (M - Q) * X := Nat.add_mul _ _ _
             _ ≤ Q * X + (M - Q) * Q := Nat.add_le_add_left (Nat.mul_le_mul_left _ hXQ) _
             _ = Q * (X + (M - Q)) := by ring
             _ < Q * Y := Nat.mul_lt_mul_of_pos_left hlt1 hQpos
       have hprod : 2 * ((bp.length - 1) * (A k_hi - 1)) < 2 * (k_hi * (bp.sum - 1)) := by
         calc 2 * ((bp.length - 1) * (A k_hi - 1)) = M * (A k_hi - 1) := by dsimp only [M]; ring
           _ ≤ M * X := Nat.mul_le_mul_left M hA_le'
           _ < Q * Y := hMX_lt_QY
           _ ≤ (2 * k_hi) * Y := Nat.mul_le_mul_right Y h2k'
           _ = 2 * (k_hi * (bp.sum - 1)) := by dsimp only [Y]; ring
       exact lt_of_mul_lt_mul_left hprod (Nat.zero_le 2)
     have hlt_mul : (bp.length - 1) * (A k_hi - 1) < (bp.length - 1) * maxSum bp k_hi :=
       lt_of_lt_of_le hstrict htail
     have h1 : A k_hi - 1 < maxSum bp k_hi := lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _); omega

private lemma g5_n1w_lo {p q s w b_off b_res y1_lo y1_hi c₁ c_card k_lo k_hi : ℕ}
   {bp : List ℕ} {U B : ℕ → ℕ}
   (hp5 : 5 ≤ p) (hs2 : 2 ≤ s) (hw5 : 5 ≤ w)
   (hbo_yl : b_off + y1_lo = 1) (hy_gap : y1_lo + 1 ≤ y1_hi) (hyh_le : y1_hi ≤ c₁)
   (hbr_le : b_off + b_res ≤ 2) (hbr_cy : b_res + c₁ = y1_hi + 1)
   (h2c : 2 * c_card = p + q + s + c₁)
   (hbp_sort : bp.Pairwise (· ≤ ·)) (hbp_pos : ∀ x ∈ bp, 1 ≤ x)
   (h2m : 2 * bp.length + c₁ + s + 2 + 2 * (b_off + b_res) = p + q)
   (hbp_sum : bp.sum + w + b_off + b_res = p + q + s)
   (ht_lt_m : bp.count 1 < bp.length)
   (hk_ord : k_lo ≤ k_hi) (hkhi_m : k_hi ≤ bp.length)
   (hkhi_2 : 2 * k_hi + 1 + 2 * b_off + y1_lo ≤ q)
   (hklo_cases : k_lo = 0 ∨ k_lo + c_card + b_off = q + 1 ∨
     (2 * k_lo + s + 2 * b_off + y1_hi ≤ q ∧ q ≤ 2 * k_lo + s + 2 * b_off + y1_hi + 1))
   (hU_def : ∀ k, U k = min (q + s + 1) (2 * (q - b_off - k) - y1_lo))
   (hB_def : ∀ k, B k = U k - 3 - b_off) :
   minSum bp k_lo ≤ B k_lo := by
 have ht_bounds := t1_bounds hbp_sort hbp_pos
 set t := bp.count 1
 have hB_ge : q + 1 - 3 - b_off ≤ B k_lo := by rw [hB_def, hU_def]; omega
 by_cases hkt : k_lo ≤ t
 · rw [ht_bounds.2.1 k_lo hkt]; omega
 · have ht_lt : t < k_lo := by omega
   have hklo_le_m : k_lo ≤ bp.length := le_trans hk_ord hkhi_m; have htb := ht_bounds.2.2 k_lo (by omega) hklo_le_m
   have hklo_pos : 1 ≤ k_lo := by omega
   have hB_t : t ≤ B k_lo := by omega
   have hstrict : (k_lo - t) * (bp.sum - t) < (bp.length - t) * (B k_lo + 1 - t) := by
     set K := k_lo - t
     set M := bp.length - t
     set S := bp.sum - t
     set V := B k_lo + 1 - t
     have hVpos : 0 < V := by dsimp only [V]; omega
     have hcase : k_lo + c_card + b_off = q + 1 ∨
         (2 * k_lo + s + 2 * b_off + y1_hi ≤ q ∧ q ≤ 2 * k_lo + s + 2 * b_off + y1_hi + 1) := by
       rcases hklo_cases with h | h | h
       · omega
       · exact Or.inl h
       · exact Or.inr h
     rcases hcase with hk1 | ⟨hk2a, hk2b⟩
     · have hmk : bp.length - k_lo = p - 2 - b_res := by omega
       have hB_exact : B k_lo = q + s - 2 - b_off := by rw [hB_def, hU_def]; omega
       have hKM : K < M := by dsimp only [K, M]; omega
       have hKV : K < V := by dsimp only [K, V]; omega
       by_cases hsb : S ≤ V
       · calc K * S ≤ K * V := Nat.mul_le_mul_left K hsb
           _ < M * V := Nat.mul_lt_mul_of_pos_right hKM hVpos
       · have hdiff : S - V < M - K := by dsimp only [K, M, S, V]; omega
         have hS_eq : S = V + (S - V) := by omega
         have hM_eq : M = K + (M - K) := by omega
         calc K * S = K * (V + (S - V)) := by rw [← hS_eq]
           _ = K * V + K * (S - V) := Nat.mul_add _ _ _
           _ ≤ K * V + V * (S - V) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_lt hKV)) _
           _ < K * V + V * (M - K) := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hdiff hVpos) _
           _ = (K + (M - K)) * V := by ring
           _ = M * V := by rw [← hM_eq]
     · have hB_exact : B k_lo = q + s - 2 - b_off := by rw [hB_def, hU_def]; omega
       have h2mk : 2 * (bp.length - k_lo) ≥ p - 3 - b_res := by omega
       have hKM : K < M := by dsimp only [K, M]; omega
       have h2KV : 2 * K < V := by dsimp only [K, V]; omega
       by_cases hsb : S ≤ V
       · calc K * S ≤ K * V := Nat.mul_le_mul_left K hsb
           _ < M * V := Nat.mul_lt_mul_of_pos_right hKM hVpos
       · have hSV_pos : 0 < S - V := by omega
         have hcmp : S - V ≤ 2 * (M - K) := by dsimp only [K, M, S, V]; omega
         have h2lt : 2 * (K * (S - V)) < 2 * (V * (M - K)) := by
           calc 2 * (K * (S - V)) = (2 * K) * (S - V) := by ring
             _ < V * (S - V) := Nat.mul_lt_mul_of_pos_right h2KV hSV_pos
             _ ≤ V * (2 * (M - K)) := Nat.mul_le_mul_left V hcmp
             _ = 2 * (V * (M - K)) := by ring
         have hlt1 : K * (S - V) < V * (M - K) := by omega
         have hS_eq : S = V + (S - V) := by omega
         have hM_eq : M = K + (M - K) := by omega
         calc K * S = K * (V + (S - V)) := by rw [← hS_eq]
           _ = K * V + K * (S - V) := Nat.mul_add _ _ _
           _ < K * V + V * (M - K) := Nat.add_lt_add_left hlt1 _
           _ = (K + (M - K)) * V := by ring
           _ = M * V := by rw [← hM_eq]
   have hlt_mul : (bp.length - t) * (minSum bp k_lo - t) < (bp.length - t) * (B k_lo + 1 - t) :=
     lt_of_le_of_lt htb hstrict
   have h1 : minSum bp k_lo - t < B k_lo + 1 - t := lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _); omega

private lemma g5_n1w_p1 {p q s w b_off b_res y1_lo y1_hi c₁ k_lo k_hi kp : ℕ}
   {bp : List ℕ} {L U A B : ℕ → ℕ}
   (hp5 : 5 ≤ p) (hs2 : 2 ≤ s) (hw5 : 5 ≤ w)
   (hbo_yl : b_off + y1_lo = 1) (hy_gap : y1_lo + 1 ≤ y1_hi)
   (hbr_le : b_off + b_res ≤ 2) (hbr_cy : b_res + c₁ = y1_hi + 1)
   (hbp_sort : bp.Pairwise (· ≤ ·)) (hbp_pos : ∀ x ∈ bp, 1 ≤ x)
   (hbp_gap : maxGapOk (w - 2) bp) (hm_pos : 2 ≤ bp.length)
   (h2m : 2 * bp.length + c₁ + s + 2 + 2 * (b_off + b_res) = p + q)
   (hbp_sum : bp.sum + w + b_off + b_res = p + q + s)
   (ht_pos : 1 ≤ bp.count 1)
   (hklo_p : k_lo ≤ kp) (hkhi_p : kp ≤ k_hi) (hkhi_m : k_hi ≤ bp.length)
   (hkhi_q : k_hi + 1 + b_off ≤ q) (hkhi_2 : 2 * k_hi + 1 + 2 * b_off + y1_lo ≤ q)
   (hkhi_cases : k_hi = bp.length ∨ q ≤ 2 * k_hi + 2 + 2 * b_off + y1_lo)
   (hL_def : ∀ k, L k = max (q + 1) (2 * (q - b_off - k) - y1_hi))
   (hU_def : ∀ k, U k = min (q + s + 1) (2 * (q - b_off - k) - y1_lo))
   (hA_def : ∀ k, A k = L k - (w - 1) - b_off)
   (hB_def : ∀ k, B k = U k - 3 - b_off)
   (hmax_p : A kp ≤ maxSum bp kp) (hB_lt : B kp < maxSum bp kp)
   (hlast_ge : w - 1 ≤ bp[bp.length - 1]'(by omega))
   (hLp : L kp = q + s + 1) (hUp : U kp = q + s + 1) :
   ∃ kp', k_lo ≤ kp' ∧ kp' ≤ k_hi ∧
     ∃ s₁ s₂ : Multiset ℕ, (bp : Multiset ℕ) = s₁ + s₂ ∧
       s₁.card = kp' ∧ A kp' ≤ s₁.sum ∧ s₁.sum ≤ B kp' := by
 have ht_bounds := t1_bounds hbp_sort hbp_pos; have h2kp : 2 * kp + s + 1 + 2 * b_off + y1_hi = q := by rw [hL_def] at hLp; omega
 have hkp_le_m : kp ≤ bp.length := le_trans hkhi_p hkhi_m
 set r := bp.length - kp
 have h2r : 2 * r + 2 + b_res = p := by omega
 have hr_ge2 : 2 ≤ r := by
   by_contra hlt
   have hr1 : r = 1 := by omega
   have hkp_m1 : kp = bp.length - 1 := by omega
   have hmx_m1 : maxSum bp kp = bp.sum - 1 := by
     have := mn_add_mx bp (show 1 ≤ bp.length by omega)
     rw [ht_bounds.2.1 1 ht_pos, show bp.length - 1 = kp by omega] at this
     omega
   have hB_eq : B kp = q + s - 2 - b_off := by rw [hB_def]; omega
   omega
 have hk1_le_hi : kp + 1 ≤ k_hi := by
   rcases hkhi_cases with h | h <;> omega
 have hL1 : L (kp + 1) = q + s - 1 := by rw [hL_def]; omega
 have hU1 : q + s ≤ U (kp + 1) := by rw [hU_def]; omega
 have hA1_le : A (kp + 1) ≤ A kp := by rw [hA_def, hA_def]; omega
 have hAB1 : A (kp + 1) ≤ B (kp + 1) := by rw [hA_def, hB_def]; omega
 have hmax1 : A (kp + 1) ≤ maxSum bp (kp + 1) := by
   have hstep := maxSum_succ_eq (L := bp) (k := kp) (by omega); omega
 have hmin1 : minSum bp (kp + 1) ≤ B (kp + 1) := by
   have hB1_ge : q + s - 3 - b_off ≤ B (kp + 1) := by rw [hB_def]; omega
   clear ht_bounds hkhi_cases hL_def hU_def hA_def hB_def
   by_contra hgt
   push Not at hgt; have hmn1_ge : q + s - 2 - b_off ≤ minSum bp (kp + 1) := by omega
   have hcompl := mn_add_mx bp (show kp + 1 ≤ bp.length by omega)
   have hmx_r1_le : maxSum bp (r - 1) ≤ 2 * r + 4 - w := by
     rw [show bp.length - (kp + 1) = r - 1 by omega] at hcompl; omega
   have hidx_pos : 2 ≤ bp[kp + 1]'(by omega) := by
     by_contra hlt2
     have hbp_k1 : bp[kp + 1]'(by omega) = 1 := by
       have := hbp_pos _ (List.getElem_mem (show kp + 1 < bp.length by omega)); omega
     have hmn_eq := mn_eq_self_1 hbp_sort hbp_pos (show kp + 1 < bp.length by omega) hbp_k1
     omega
   have hmx_r1_ge := mx_ge_last hbp_sort (k := r - 1) (by omega) (by omega)
   have hidx_eq : bp.length - (r - 1) = kp + 1 := by omega
   have h_el : 2 ≤ bp[bp.length - (r - 1)]'(by omega) := by simpa only [hidx_eq] using hidx_pos
   have hmul : (r - 1 - 1) * 2 ≤ (r - 1 - 1) * bp[bp.length - (r - 1)]'(by omega) :=
     Nat.mul_le_mul_left _ h_el
   have : (r - 1 - 1) * 2 = 2 * (r - 2) := by omega
   omega
 have hstep1 : A (kp + 1) ≤ minSum bp (kp + 1) ∨ maxSum bp (kp + 1) ≤ B (kp + 1) ∨
     w - 2 ≤ B (kp + 1) - A (kp + 1) + 1 := by
   by_cases hA1_pos : 1 ≤ A (kp + 1)
   · right; right; rw [hA_def] at hA1_pos ⊢; rw [hB_def]; omega
   · left; omega
 rcases ivt_sorted hbp_sort hbp_gap (show kp + 1 ≤ bp.length by omega)
     hAB1 hmin1 hmax1 hstep1 with ⟨s₁, s₂, hsp, hsc, hAge, hBle⟩
 exact ⟨kp + 1, by omega, hk1_le_hi, s₁, s₂, hsp, hsc, hAge, hBle⟩

private lemma g5_n1w_pk {p q s w b_off b_res y1_lo y1_hi c₁ c_card k_lo k_hi : ℕ}
   {bp : List ℕ} {L U A B : ℕ → ℕ}
   (hp5 : 5 ≤ p) (hs2 : 2 ≤ s) (hw5 : 5 ≤ w)
   (hbo_yl : b_off + y1_lo = 1) (hy_gap : y1_lo + 1 ≤ y1_hi) (hyh_le : y1_hi ≤ c₁)
   (hbr_le : b_off + b_res ≤ 2) (hbr_cy : b_res + c₁ = y1_hi + 1)
   (h2c : 2 * c_card = p + q + s + c₁)
   (hbp_sort : bp.Pairwise (· ≤ ·)) (hbp_pos : ∀ x ∈ bp, 1 ≤ x)
   (hbp_gap : maxGapOk (w - 2) bp) (hm_pos : 2 ≤ bp.length)
   (hbp0 : bp[0]'(by omega) = 1)
   (h2m : 2 * bp.length + c₁ + s + 2 + 2 * (b_off + b_res) = p + q)
   (hbp_sum : bp.sum + w + b_off + b_res = p + q + s)
   (ht_pos : 1 ≤ bp.count 1)
   (hk_ord : k_lo ≤ k_hi) (hkhi_m : k_hi ≤ bp.length)
   (hkhi_q : k_hi + 1 + b_off ≤ q) (hkhi_2 : 2 * k_hi + 1 + 2 * b_off + y1_lo ≤ q)
   (hklo_2 : q ≤ 2 * k_lo + s + 2 * b_off + y1_hi + 1)
   (hklo_cases : k_lo = 0 ∨ k_lo + c_card + b_off = q + 1 ∨
     (2 * k_lo + s + 2 * b_off + y1_hi ≤ q ∧ q ≤ 2 * k_lo + s + 2 * b_off + y1_hi + 1))
   (hkhi_cases : k_hi = bp.length ∨ q ≤ 2 * k_hi + 2 + 2 * b_off + y1_lo)
   (hL_def : ∀ k, L k = max (q + 1) (2 * (q - b_off - k) - y1_hi))
   (hU_def : ∀ k, U k = min (q + s + 1) (2 * (q - b_off - k) - y1_lo))
   (hA_def : ∀ k, A k = L k - (w - 1) - b_off)
   (hB_def : ∀ k, B k = U k - 3 - b_off)
   (hmax_hi : A k_hi ≤ maxSum bp k_hi)
   (hmin_lo : minSum bp k_lo ≤ B k_lo) :
   ∃ kp, k_lo ≤ kp ∧ kp ≤ k_hi ∧
     ∃ s₁ s₂ : Multiset ℕ, (bp : Multiset ℕ) = s₁ + s₂ ∧
       s₁.card = kp ∧ A kp ≤ s₁.sum ∧ s₁.sum ≤ B kp := by
 have ht_bounds := t1_bounds hbp_sort hbp_pos
 have hex_kp : ∃ kp, k_lo ≤ kp ∧ kp ≤ k_hi ∧ A kp ≤ maxSum bp kp ∧
     (k_lo < kp → maxSum bp (kp - 1) < A (kp - 1)) := by
   by_cases h0 : A k_lo ≤ maxSum bp k_lo
   · exact ⟨k_lo, le_rfl, hk_ord, h0, by omega⟩
   · rcases exists_max_below (P := fun k => maxSum bp k < A k) hk_ord (by omega)
       with ⟨k0, hklo0, hkhi0, hlt0, hnext0⟩
     have hlt_hi : k0 < k_hi := by
       by_contra hge
       have heq : k0 = k_hi := by omega
       subst heq; omega
     have hge1 : A (k0 + 1) ≤ maxSum bp (k0 + 1) := by
       have := hnext0 hlt_hi; omega
     exact ⟨k0 + 1, by omega, by omega, hge1, fun _ => by simpa using hlt0⟩
 rcases hex_kp with ⟨kp, hklo_p, hkhi_p, hmax_p, hmin_prev⟩
 have hmin_p : minSum bp kp ≤ B kp := by
   by_cases heq : kp = k_lo
   · subst heq; exact hmin_lo
   · have hprev := hmin_prev (by omega)
     have hkp_pos : 1 ≤ kp := by omega
     have hgc := mn_succ_le hbp_sort (k := kp - 1) (by omega) hbp0; rw [Nat.sub_add_cancel hkp_pos] at hgc
     have hLU_step : L (kp - 1) ≤ U kp + 1 := by
       rw [hL_def, hU_def]; refine max_le (le_trans (le_min ?_ ?_) (Nat.le_succ _)) ?_
       · omega
       · omega
       · have : 2 * (q - b_off - (kp - 1)) - y1_hi ≤ min (q + s + 1) (2 * (q - b_off - kp) - y1_lo) + 1 := by
           by_cases hcmp : q + s + 1 ≤ 2 * (q - b_off - kp) - y1_lo
           · rw [min_eq_left hcmp]; omega
           · rw [min_eq_right (le_of_not_ge hcmp)]; omega
         exact this
     have hAB_step : A (kp - 1) ≤ B kp := by rw [hA_def, hB_def]; omega
     omega
 have hLU_p : L kp ≤ U kp := by
   rw [hL_def, hU_def]; refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> omega
 have hAB_p : A kp ≤ B kp := by rw [hA_def, hB_def]; omega
 by_cases hstep_p : A kp ≤ minSum bp kp ∨ maxSum bp kp ≤ B kp ∨ w - 2 ≤ B kp - A kp + 1
 · rcases ivt_sorted hbp_sort hbp_gap (le_trans hkhi_p hkhi_m)
       hAB_p hmin_p hmax_p hstep_p with ⟨s₁, s₂, hsp, hsc, hAge, hBle⟩
   exact ⟨kp, hklo_p, hkhi_p, s₁, s₂, hsp, hsc, hAge, hBle⟩
 · push Not at hstep_p
   rcases hstep_p with ⟨hmn_lt, hB_lt, hwid_lt⟩
   have hLU_eq : L kp = U kp := by
     have hA_pos : 1 ≤ A kp := by omega
     rw [hA_def] at hwid_lt hA_pos; rw [hB_def] at hwid_lt; omega
   by_cases hgap' : maxGapOk (w - 3) bp
   · have hstep' : A kp ≤ minSum bp kp ∨ maxSum bp kp ≤ B kp ∨ w - 3 ≤ B kp - A kp + 1 := by
       right; right; have hA_pos : 1 ≤ A kp := by omega
       rw [hA_def] at hA_pos ⊢; rw [hB_def]; omega
     rcases ivt_sorted hbp_sort hgap' (le_trans hkhi_p hkhi_m)
         hAB_p hmin_p hmax_p hstep' with ⟨s₁, s₂, hsp, hsc, hAge, hBle⟩
     exact ⟨kp, hklo_p, hkhi_p, s₁, s₂, hsp, hsc, hAge, hBle⟩
   · have hlast_ge : w - 1 ≤ bp[bp.length - 1]'(by omega) := by
       have h1 := last_ge_ngap hbp_sort hbp_pos hgap'; have := h1.2; omega
     have hcases : (L kp = q + 1 ∧ U kp = q + 1) ∨ (L kp = q + s + 1 ∧ U kp = q + s + 1) := by
       rw [hL_def, hU_def] at hLU_eq ⊢; omega
     rcases hcases with ⟨hLp, hUp⟩ | ⟨hLp, hUp⟩
     · exfalso
       have h2kp : 2 * kp = q - 2 - b_off := by rw [hU_def] at hUp; omega
       have hkp_pos : 1 ≤ kp := by
         by_contra h0; have hk0 : kp = 0 := by omega
         subst hk0; simp [maxSum] at hB_lt
       have hkp_ge2 : 2 ≤ kp := by
         by_contra hlt
         have hk1 : kp = 1 := by omega
         have hmn1 : minSum bp 1 = 1 := by rw [ht_bounds.2.1 1 ht_pos]
         rw [hk1] at hmn_lt hLp; have : A 1 ≤ 1 := by rw [hA_def]; omega
         omega
       have hklo_lt : k_lo < kp := by
         rcases hklo_cases with h | h | ⟨h1, h2⟩ <;> omega
       have hprev := hmin_prev hklo_lt; have hA_prev : A (kp - 1) ≤ 2 * kp + 5 - w := by rw [hA_def, hL_def]; omega
       have hB_eq : B kp = 2 * kp := by rw [hB_def]; omega
       have hkp_le_m : kp ≤ bp.length := le_trans hkhi_p hkhi_m
       have hstep_mx := maxSum_succ_eq (L := bp) (k := kp - 1) (by omega); simp only [Nat.sub_add_cancel hkp_pos] at hstep_mx
       have h_elem : 2 ≤ bp[bp.length - kp]'(by omega) := by omega
       have h_elem_next : 2 ≤ bp[bp.length - (kp - 1)]'(by omega) :=
         le_trans h_elem (get_mono hbp_sort (by omega) (by omega))
       have hmx_lb := mx_ge_last hbp_sort (k := kp - 1) (by omega) (by omega)
       have hmx_lb2 : 2 * (kp - 2) + (w - 1) ≤ maxSum bp (kp - 1) := by
         have : (kp - 1 - 1) * 2 ≤ (kp - 1 - 1) * bp[bp.length - (kp - 1)]'(by omega) :=
           Nat.mul_le_mul_left _ h_elem_next
         have : (kp - 1 - 1) * 2 = 2 * (kp - 2) := by omega
         omega
       omega
     · exact g5_n1w_p1 hp5 hs2 hw5 hbo_yl hy_gap hbr_le hbr_cy
         hbp_sort hbp_pos hbp_gap hm_pos h2m hbp_sum ht_pos
         hklo_p hkhi_p hkhi_m hkhi_q hkhi_2 hkhi_cases hL_def hU_def hA_def hB_def
         hmax_p hB_lt hlast_ge hLp hUp

/-- Part A (`max(b) ≥ 5` and `¬(b ⊆ {1, w})`): complete proof via Canonical Both-1 mode
   (`f₁ = q`), `S_loose`, `tail_mx_ge`, `t1_bounds`, and Discrete IVT. -/
private lemma h1_ge5_n1w {d p q s w : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hb_ge : s + 2 ≤ b.card) (hbc : b.card ≤ c.card) (hc_le : c.card + 6 ≤ d)
   (hb_pos : ∀ x ∈ b, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y) (hc_le2 : ∀ y ∈ c, y ≤ 2)
   (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hones : 4 ≤ b.count 1 + c.count 1)
   (hw_mem : w ∈ b) (hw5 : 5 ≤ w) (hw_max : ∀ x ∈ b, x ≤ w)
   (hu_mid : ∃ u ∈ b, 2 ≤ u ∧ u < w) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have _ : _ ∧ _ ∧ _ := ⟨hb_ge, hbc, hc_le⟩
 set b₁ := b.count 1
 set c₁ := c.count 1
 set c₂ := c.count 2
 have hc_eq : c = replicate c₁ 1 + replicate c₂ 2 := ms_eq_12 hc_pos hc_le2
 have hc_card : c.card = c₁ + c₂ := by rw [hc_eq]; exact ms12_card c₁ c₂
 have hc_sum' : c₁ + 2 * c₂ = d := by rw [← hc_sum, hc_eq]; exact (ms12_sum c₁ c₂).symm
 have hb₁_pos : 1 ≤ b₁ := count_pos.mpr h1b; have hc₁_pos : 1 ≤ c₁ := count_pos.mpr h1c
 have hc₂_eq : c₂ = b.card + s := by omega
 have hb_card2 : 2 * b.card + c₁ + s = p + q := by omega
 have h2c : 2 * c.card = p + q + s + c₁ := by omega
 obtain ⟨b_off, b_res, y1_lo, y1_hi, hbo_yl, hy_gap, hyh_le, hb1_ge, hbr_le, hbr_cy, hmode1, hmode2⟩ :
     ∃ b_off b_res y1_lo y1_hi : ℕ,
       b_off + y1_lo = 1 ∧ y1_lo + 1 ≤ y1_hi ∧ y1_hi ≤ c₁ ∧
       b_off + b_res + 1 ≤ b₁ ∧ b_off + b_res ≤ 2 ∧
       b_res + c₁ = y1_hi + 1 ∧
       (1 ≤ b_off ∨ 1 ≤ y1_lo) ∧ (1 ≤ b_res ∨ y1_hi + 1 ≤ c₁) := by
   refine ⟨if 3 ≤ c₁ then 0 else if 3 ≤ b₁ then 1 else 0,
     if 3 ≤ c₁ then 0 else 1,
     if 3 ≤ c₁ then 1 else if 3 ≤ b₁ then 0 else 1,
     if 3 ≤ c₁ then c₁ - 1 else c₁, ?_⟩
   split_ifs <;> omega
 have hw_ne1 : w ≠ 1 := by omega
 have hcnt1_er : (b.erase w).count 1 = b₁ := by
   rw [count_erase_of_ne (Ne.symm hw_ne1)]
 have hrep_le : replicate (b_off + b_res) 1 ≤ b.erase w := by
   rw [Multiset.le_iff_count]; intro t
   by_cases ht : t = 1
   · subst ht; rw [Multiset.count_replicate_self, hcnt1_er]; omega
   · rw [count_replicate, if_neg (Ne.symm ht)]; exact Nat.zero_le _
 let b_pool : Multiset ℕ := (b.erase w) - replicate (b_off + b_res) 1
 have hb_decomp0 : b = w ::ₘ (replicate (b_off + b_res) 1 + b_pool) := by
   have h1 : replicate (b_off + b_res) 1 + b_pool = b.erase w := by
     ext t
     simp only [b_pool, count_add, Multiset.count_sub]; have := Multiset.le_iff_count.mp hrep_le t; omega
   rw [h1, cons_erase hw_mem]
 obtain ⟨bp, hbp_coe, hbp_sort⟩ : ∃ bp : List ℕ, (bp : Multiset ℕ) = b_pool ∧ bp.Pairwise (· ≤ ·) :=
   ⟨b_pool.sort (· ≤ ·), Multiset.sort_eq b_pool (· ≤ ·), Multiset.pairwise_sort b_pool (· ≤ ·)⟩
 have hb_decomp : b = w ::ₘ (replicate (b_off + b_res) 1 + (bp : Multiset ℕ)) := by
   rw [hbp_coe]; exact hb_decomp0
 have hbp_pos : ∀ x ∈ bp, 1 ≤ x := fun x hx => by
   have hx' : x ∈ b_pool := hbp_coe ▸ hx
   have hx'' : x ∈ b := mem_of_mem_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx'); exact hb_pos x hx''
 have hbp_le : ∀ x ∈ bp, x ≤ w := fun x hx => by
   have hx' : x ∈ b_pool := hbp_coe ▸ hx
   have hx'' : x ∈ b := mem_of_mem_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx'); exact hw_max x hx''
 have h1_bp : 1 ∈ bp := by
   have hcnt : b_pool.count 1 = b₁ - (b_off + b_res) := by
     rw [Multiset.count_sub, hcnt1_er, Multiset.count_replicate_self]
   have h1m : 1 ∈ b_pool := count_pos.mp (by omega); exact (mem_coe.mp (hbp_coe.symm ▸ h1m))
 have hu_bp : ∃ u ∈ bp, 2 ≤ u ∧ u < w := by
   rcases hu_mid with ⟨u, hu, hu2, huw⟩; have hu_er : u ∈ b.erase w := (mem_erase_of_ne (by omega)).mpr hu
   have hu_cnt : b_pool.count u = (b.erase w).count u := by
     rw [Multiset.count_sub, count_replicate, if_neg (by omega), Nat.sub_zero]
   have hu_pool : u ∈ b_pool := count_pos.mp (by rw [hu_cnt]; exact count_pos.mpr hu_er)
   exact ⟨u, mem_coe.mp (hbp_coe.symm ▸ hu_pool), hu2, huw⟩
 have hbp_gap : maxGapOk (w - 2) bp := by
   rcases hu_bp with ⟨u, hu, hu2, huw⟩; exact maxGapOk_of_one_mid_le hbp_sort (by omega) h1_bp hu hu2 huw hbp_pos hbp_le
 have hm_eq : bp.length + 1 + b_off + b_res = b.card := by
   have := congrArg Multiset.card hb_decomp
   simp only [card_cons, card_add, card_replicate,
     Multiset.coe_card] at this
   omega
 have h2m : 2 * bp.length + c₁ + s + 2 + 2 * (b_off + b_res) = p + q := by omega
 have hbp_sum : bp.sum + w + b_off + b_res = p + q + s := by
   have := congrArg Multiset.sum hb_decomp
   simp only [sum_cons, sum_add, sum_replicate, smul_eq_mul, mul_one,
     Multiset.sum_coe] at this
   omega
 have hm_pos : 2 ≤ bp.length := by
   rcases hu_bp with ⟨u, hu, hu2, _⟩; have h1 : 1 ∈ bp := h1_bp
   cases bp with
   | nil => simp at h1
   | cons a tl =>
     cases tl with
     | nil => simp at h1 hu; omega
     | cons b tl' => simp
 have hbp0 : bp[0]'(by omega) = 1 := by
   rcases List.getElem_of_mem h1_bp with ⟨j, hj, hLj⟩; have h1 := get_mono hbp_sort (Nat.zero_le j) hj
   have h2 := hbp_pos _ (List.getElem_mem (by omega : 0 < bp.length)); omega
 have ht_pos : 1 ≤ bp.count 1 := List.count_pos_iff.mpr h1_bp
 have ht_lt_m : bp.count 1 < bp.length := by
   rcases hu_bp with ⟨u, hu, hu2, _⟩
   have hcnt : ∀ l : List ℕ, u ∈ l → l.count 1 < l.length := by
     intro l; induction l with
     | nil => intro h; simp at h
     | cons a tl ih =>
       intro h; rcases List.mem_cons.mp h with rfl | htl
       · have hne : (u == 1) = false := beq_false_of_ne (by omega)
         have hle := List.count_le_length (a := 1) (l := tl)
         simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
       · have htl' := ih htl
         have h1 : (a :: tl).count 1 ≤ tl.count 1 + 1 := by
           simp only [List.count_cons]; split_ifs <;> omega
         simp only [List.length_cons]; omega
   exact hcnt bp hu
 obtain ⟨k_lo, hklo_1, hklo_2, hklo_cases⟩ :
     ∃ k_lo : ℕ, q + 1 ≤ k_lo + c.card + b_off ∧
       q ≤ 2 * k_lo + s + 2 * b_off + y1_hi + 1 ∧
       (k_lo = 0 ∨ k_lo + c.card + b_off = q + 1 ∨
         (2 * k_lo + s + 2 * b_off + y1_hi ≤ q ∧ q ≤ 2 * k_lo + s + 2 * b_off + y1_hi + 1)) := by
   refine ⟨max (q - (c.card - 1) - b_off) ((q - s - 2 * b_off - y1_hi) / 2), ?_, ?_, ?_⟩
   · have := le_max_left (q - (c.card - 1) - b_off) ((q - s - 2 * b_off - y1_hi) / 2); omega
   · have := le_max_right (q - (c.card - 1) - b_off) ((q - s - 2 * b_off - y1_hi) / 2); omega
   · omega
 obtain ⟨k_hi, hkhi_m, hkhi_q, hkhi_2, hkhi_cases⟩ :
     ∃ k_hi : ℕ, k_hi ≤ bp.length ∧ k_hi + 1 + b_off ≤ q ∧
       2 * k_hi + 1 + 2 * b_off + y1_lo ≤ q ∧
       (k_hi = bp.length ∨ q ≤ 2 * k_hi + 2 + 2 * b_off + y1_lo) := by
   refine ⟨min bp.length ((q - 1 - 2 * b_off - y1_lo) / 2), min_le_left _ _, ?_, ?_, ?_⟩
   · have := min_le_right bp.length ((q - 1 - 2 * b_off - y1_lo) / 2); omega
   · have := min_le_right bp.length ((q - 1 - 2 * b_off - y1_lo) / 2); omega
   · omega
 have hk_ord : k_lo ≤ k_hi := by
   rcases hklo_cases with hlo | hlo | ⟨hlo1, hlo2⟩ <;> rcases hkhi_cases with hhi | hhi <;> omega
 obtain ⟨L, U, A, B, hL_def, hU_def, hA_def, hB_def⟩ :
     ∃ L U A B : ℕ → ℕ,
       (∀ k, L k = max (q + 1) (2 * (q - b_off - k) - y1_hi)) ∧
       (∀ k, U k = min (q + s + 1) (2 * (q - b_off - k) - y1_lo)) ∧
       (∀ k, A k = L k - (w - 1) - b_off) ∧
       (∀ k, B k = U k - 3 - b_off) :=
   ⟨fun k => max (q + 1) (2 * (q - b_off - k) - y1_hi),
    fun k => min (q + s + 1) (2 * (q - b_off - k) - y1_lo),
    fun k => max (q + 1) (2 * (q - b_off - k) - y1_hi) - (w - 1) - b_off,
    fun k => min (q + s + 1) (2 * (q - b_off - k) - y1_lo) - 3 - b_off,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
 have hmax_hi := g5_n1w_hi hp5 hpq hs2 hw5 hbo_yl hy_gap hyh_le hbr_le hbr_cy
   hbp_sort hm_pos hbp0 h2m hbp_sum hkhi_m hkhi_2 hkhi_cases hL_def hA_def
 have hmin_lo := g5_n1w_lo hp5 hs2 hw5 hbo_yl hy_gap hyh_le hbr_le hbr_cy h2c
   hbp_sort hbp_pos h2m hbp_sum ht_lt_m hk_ord hkhi_m hkhi_2 hklo_cases hU_def hB_def
 rcases g5_n1w_pk hp5 hs2 hw5 hbo_yl hy_gap hyh_le hbr_le hbr_cy h2c
     hbp_sort hbp_pos hbp_gap hm_pos hbp0 h2m hbp_sum ht_pos
     hk_ord hkhi_m hkhi_q hkhi_2 hklo_2 hklo_cases hkhi_cases hL_def hU_def hA_def hB_def
     hmax_hi hmin_lo with ⟨kp, hklo_p, hkhi_p, s₁, s₂, hsp, hsc, hAge, hBle⟩
 have hL_ge1 : q + 1 ≤ L kp := by rw [hL_def]; exact le_max_left _ _
 have hL_ge2 : 2 * q ≤ L kp + 2 * b_off + 2 * kp + y1_hi := by
   have : 2 * (q - b_off - kp) - y1_hi ≤ L kp := by rw [hL_def]; exact le_max_right _ _
   omega
 have hU_le1 : U kp ≤ q + s + 1 := by rw [hU_def]; exact min_le_left _ _
 have hU_le2 : U kp + 2 * b_off + 2 * kp + y1_lo ≤ 2 * q := by
   have : U kp ≤ 2 * (q - b_off - kp) - y1_lo := by rw [hU_def]; exact min_le_right _ _
   omega
 have hLU : L kp ≤ U kp := by
   rw [hL_def, hU_def]; refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> omega
 exact g5_n1w_f hp5 hd hb_sum hc_sum hcard hc_eq hc_card hw5 hyh_le
   hmode1 hmode2 hb_decomp hbp_pos hsp hsc (by omega) (by omega)
   hL_ge1 hL_ge2 hU_le1 hU_le2 hLU (by rw [← hA_def]; exact hAge) (by rw [← hB_def]; exact hBle)

private lemma g5_1w_nj {p q s w b₁ bw c₁ xw : ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw5 : 5 ≤ w)
   (hb₁_pos : 1 ≤ b₁) (hc₁_pos : 1 ≤ c₁) (hones : 4 ≤ b₁ + c₁)
   (hb_ge : s + 2 ≤ b₁ + bw) (h55 : ¬ (p = 5 ∧ w = 5))
   (hgl_z : (bw : ℤ) * ((w : ℤ) - 2) = (b₁ : ℤ) + (c₁ : ℤ) + 2 * (s : ℤ))
   (h2bw_z : 2 * (bw : ℤ) = (p : ℤ) + (q : ℤ) - (s : ℤ) - 2 * (b₁ : ℤ) - (c₁ : ℤ))
   (hbw_wp2 : (bw : ℤ) * ((w : ℤ) + 2) = 2 * (p : ℤ) + 2 * (q : ℤ) - 3 * (b₁ : ℤ) - (c₁ : ℤ))
   (hxw_le : xw + 1 ≤ bw - 1)
   (hL : (2 * (q : ℤ) - ((w : ℤ) + 2) * (xw : ℤ) - ((w : ℤ) - 1) > 3 * (b₁ : ℤ) + (c₁ : ℤ) - 1) ∨
     (2 * (q : ℤ) - ((w : ℤ) + 2) * (xw : ℤ) - ((w : ℤ) - 1) - ((q : ℤ) - 1 - 2 * (xw : ℤ)) > (b₁ : ℤ)) ∨
     (2 * ((2 * (q : ℤ) - ((w : ℤ) + 2) * (xw : ℤ) - ((w : ℤ) - 1)) - ((q : ℤ) - 1 - 2 * (xw : ℤ))) >
       ((q : ℤ) - 1 - 2 * (xw : ℤ)) - ((q : ℤ) - 1 - 2 * (xw : ℤ)) % 2) ∨
     ((q : ℤ) - (s : ℤ) - 1 - 2 * (xw : ℤ) > 2 * (b₁ : ℤ) + (c₁ : ℤ) - 1))
   (hH : (2 * (q : ℤ) - ((w : ℤ) + 2) * ((xw + 1 : ℕ) : ℤ) - 3 < 1) ∨
     (2 * (q : ℤ) - ((w : ℤ) + 2) * ((xw + 1 : ℕ) : ℤ) - 3 < (q : ℤ) - (s : ℤ) - 1 - 2 * ((xw + 1 : ℕ) : ℤ)) ∨
     ((q : ℤ) - (s : ℤ) - 1 - 2 * ((xw + 1 : ℕ) : ℤ) - (c₁ : ℤ) >
       2 * ((2 * (q : ℤ) - ((w : ℤ) + 2) * ((xw + 1 : ℕ) : ℤ) - 3) -
         ((q : ℤ) - (s : ℤ) - 1 - 2 * ((xw + 1 : ℕ) : ℤ))))) :
   False := by
 have hb_ge_z : (s : ℤ) + 2 ≤ (b₁ : ℤ) + (bw : ℤ) := by omega
 set u : ℤ := (bw : ℤ) - (xw : ℤ)
 have hu2 : 2 ≤ u := by dsimp only [u]; omega
 have hnext_z : ((xw + 1 : ℕ) : ℤ) = (xw : ℤ) + 1 := by omega
 rw [hnext_z] at hH
 set A0 := 2 * (q : ℤ) - ((w : ℤ) + 2) * (xw : ℤ) - ((w : ℤ) - 1)
 set C0 := (q : ℤ) - (s : ℤ) - 1 - 2 * (xw : ℤ)
 set D0 := (q : ℤ) - 1 - 2 * (xw : ℤ)
 have hA0_u : A0 = 3 * (b₁ : ℤ) + (c₁ : ℤ) - 2 * (p : ℤ) + ((w : ℤ) + 2) * u - (w : ℤ) + 1 := by
   have : ((w : ℤ) + 2) * (xw : ℤ) = (bw : ℤ) * ((w : ℤ) + 2) - ((w : ℤ) + 2) * u := by
     dsimp only [u]; ring
   dsimp only [A0]; linarith only [hbw_wp2, this]
 have hD0_u : D0 = 2 * (b₁ : ℤ) + (c₁ : ℤ) + (s : ℤ) - 1 - (p : ℤ) + 2 * u := by
   dsimp only [D0, u]; linarith only [h2bw_z]
 have hC0_u : C0 = 2 * (b₁ : ℤ) + (c₁ : ℤ) - 1 - (p : ℤ) + 2 * u := by
   dsimp only [C0, u]; linarith only [h2bw_z]
 have hB1 : 2 * (q : ℤ) - ((w : ℤ) + 2) * ((xw : ℤ) + 1) - 3 = A0 - 6 := by
   dsimp only [A0]; ring
 have hC1 : (q : ℤ) - (s : ℤ) - 1 - 2 * ((xw : ℤ) + 1) = C0 - 2 := by
   dsimp only [C0]; ring
 have hmod_le : D0 % 2 ≤ 1 := by
   have := Int.emod_lt_of_pos D0 (by norm_num : (0 : ℤ) < 2); omega
 rw [hB1, hC1] at hH; have hp_z : (5 : ℤ) ≤ (p : ℤ) := by omega
 have hpq_z : (p : ℤ) ≤ (q : ℤ) := by omega
 have hw_z : (5 : ℤ) ≤ (w : ℤ) := by omega
 have hs_z : (2 : ℤ) ≤ (s : ℤ) := by omega
 have hb1_z : (1 : ℤ) ≤ (b₁ : ℤ) := by omega
 have hc1_z : (1 : ℤ) ≤ (c₁ : ℤ) := by omega
 have hones_z : (4 : ℤ) ≤ (b₁ : ℤ) + (c₁ : ℤ) := by omega
 have hxw_nn : (0 : ℤ) ≤ (xw : ℤ) := Int.natCast_nonneg xw
 have hwu_ge : 2 * ((w : ℤ) - 2) ≤ ((w : ℤ) - 2) * u := by nlinarith only [hw_z, hu2]
 have hwx_nn : 0 ≤ ((w : ℤ) - 2) * (xw : ℤ) := mul_nonneg (by linarith only [hw_z]) hxw_nn
 have hL_le : (3 * (b₁ : ℤ) + (c₁ : ℤ) ≤ A0) ∨ ((b₁ : ℤ) + 1 ≤ A0 - D0) ∨
     (D0 - D0 % 2 + 1 ≤ 2 * (A0 - D0)) ∨ (2 * (b₁ : ℤ) + (c₁ : ℤ) ≤ C0) := by
   rcases hL with h | h | h | h
   · exact Or.inl (by linarith only [Int.add_one_le_of_lt h])
   · exact Or.inr (Or.inl (by linarith only [Int.add_one_le_of_lt h]))
   · exact Or.inr (Or.inr (Or.inl (by linarith only [Int.add_one_le_of_lt h])))
   · exact Or.inr (Or.inr (Or.inr (by linarith only [Int.add_one_le_of_lt h])))
 have hH_le : (A0 ≤ 6) ∨ (A0 ≤ C0 + 3) ∨ (2 * A0 ≤ 3 * C0 - (c₁ : ℤ) + 5) := by
   rcases hH with h | h | h
   · exact Or.inl (by linarith only [Int.add_one_le_of_lt h])
   · exact Or.inr (Or.inl (by linarith only [Int.add_one_le_of_lt h]))
   · exact Or.inr (Or.inr (by linarith only [Int.add_one_le_of_lt h]))
 clear hL hH; rcases hL_le with hL0 | hL1 | hL2 | hL3 <;> rcases hH_le with hH0 | hH1 | hH2
 · have hb1_1 : (b₁ : ℤ) = 1 := by linarith only [hL0, hH0, hb1_z, hones_z]
   have hc1_3 : (c₁ : ℤ) = 3 := by linarith only [hL0, hH0, hb1_1, hones_z]
   have hmul : 3 * ((s : ℤ) + 1) ≤ (bw : ℤ) * ((w : ℤ) - 2) := by
     have : (s : ℤ) + 1 ≤ (bw : ℤ) := by linarith only [hb_ge_z, hb1_1]
     nlinarith only [this, hw_z]
   linarith only [hmul, hgl_z, hb1_1, hc1_3, hs_z]
 · have hL0' : 2 * (p : ℤ) ≤ ((w : ℤ) + 2) * u - (w : ℤ) + 1 := by linarith only [hL0, hA0_u]
   have hH1' : (w : ℤ) * (u - 1) + (b₁ : ℤ) - 1 ≤ (p : ℤ) := by
     have : ((w : ℤ) + 2) * u - (w : ℤ) - 2 * u = (w : ℤ) * (u - 1) := by ring
     linarith only [hH1, hA0_u, hC0_u, this]
   have hcomb : ((w : ℤ) - 2) * u + 2 * (b₁ : ℤ) ≤ (w : ℤ) + 3 := by
     have : 2 * ((w : ℤ) * (u - 1)) - ((w : ℤ) + 2) * u = ((w : ℤ) - 2) * u - 2 * (w : ℤ) := by ring
     linarith only [hL0', hH1', this]
   have hw_5z : (w : ℤ) = 5 := by linarith only [hcomb, hwu_ge, hw_z, hb1_z]
   have hb1_1z : (b₁ : ℤ) = 1 := by linarith only [hcomb, hwu_ge, hw_5z, hb1_z]
   have hu_2 : u = 2 := by
     have : ((w : ℤ) - 2) * u = 3 * u := by rw [hw_5z]; ring
     linarith only [hcomb, this, hw_5z, hb1_1z, hu2]
   have hp_5z : (p : ℤ) = 5 := by
     have : ((w : ℤ) + 2) * u = 14 := by rw [hw_5z, hu_2]; norm_num
     linarith only [hL0', this, hw_5z, hp_z]
   exact h55 ⟨by exact_mod_cast hp_5z, by exact_mod_cast hw_5z⟩
 · have hL0' : 2 * (p : ℤ) ≤ ((w : ℤ) + 2) * u - (w : ℤ) + 1 := by linarith only [hL0, hA0_u]
   have hH2' : 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) ≤ (p : ℤ) := by
     have : 2 * A0 - 3 * C0 = -(c₁ : ℤ) - (p : ℤ) + 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) + 5 := by
       rw [hA0_u, hC0_u]; ring
     linarith only [hH2, this]
   have hcomb : 3 * (((w : ℤ) - 2) * u) ≤ 3 * (w : ℤ) + 1 := by
     have : 4 * ((w : ℤ) - 1) * u - ((w : ℤ) + 2) * u = 3 * (((w : ℤ) - 2) * u) := by ring
     linarith only [hL0', hH2', this]
   linarith only [hcomb, hwu_ge, hw_z]
 · have h1 : ((w : ℤ) - 2) * (xw : ℤ) + (w : ℤ) + 2 * (b₁ : ℤ) ≤ 7 := by
     have hexp : ((w : ℤ) + 2) * (xw : ℤ) = (w : ℤ) * (xw : ℤ) + 2 * (xw : ℤ) := by ring
     have hL1q : (w : ℤ) * (xw : ℤ) + (w : ℤ) + (b₁ : ℤ) - 1 ≤ (q : ℤ) := by
       dsimp only [A0, D0] at hL1; linarith only [hL1, hexp]
     have hH0q : 2 * (q : ℤ) ≤ ((w : ℤ) + 2) * (xw : ℤ) + (w : ℤ) + 5 := by
       dsimp only [A0] at hH0; linarith only [hH0]
     have hdiff : 2 * ((w : ℤ) * (xw : ℤ)) - ((w : ℤ) + 2) * (xw : ℤ) = ((w : ℤ) - 2) * (xw : ℤ) := by ring
     linarith only [hL1q, hH0q, hdiff]
   have hw_5z : (w : ℤ) = 5 := by linarith only [h1, hwx_nn, hw_z, hb1_z]
   have hxw_0z : (xw : ℤ) = 0 := by
     have : ((w : ℤ) - 2) * (xw : ℤ) = 3 * (xw : ℤ) := by rw [hw_5z]; ring
     linarith only [h1, this, hw_5z, hb1_z, hxw_nn]
   have hp_5z : (p : ℤ) = 5 := by
     have hq5 : (q : ℤ) ≤ 5 := by
       dsimp only [A0] at hH0; have : ((w : ℤ) + 2) * (xw : ℤ) = 0 := by rw [hxw_0z]; ring
       linarith only [hH0, this, hw_5z]
     linarith only [hq5, hp_z, hpq_z]
   exact h55 ⟨by exact_mod_cast hp_5z, by exact_mod_cast hw_5z⟩
 · have : D0 = C0 + (s : ℤ) := by dsimp only [D0, C0]; ring
   linarith only [hL1, hH1, this, hb1_z, hs_z]
 · have hL1' : (p : ℤ) + (s : ℤ) - 1 ≤ (w : ℤ) * (u - 1) := by
     have : A0 - D0 = (b₁ : ℤ) - (p : ℤ) - (s : ℤ) + 2 + (w : ℤ) * (u - 1) := by
       rw [hA0_u, hD0_u]; ring
     linarith only [hL1, this]
   have hH2' : 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) ≤ (p : ℤ) := by
     have : 2 * A0 - 3 * C0 = -(c₁ : ℤ) - (p : ℤ) + 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) + 5 := by
       rw [hA0_u, hC0_u]; ring
     linarith only [hH2, this]
   have hcomb : ((w : ℤ) - 2) * u + (s : ℤ) ≤ (w : ℤ) + 1 := by
     have : 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) - (w : ℤ) * (u - 1) = ((w : ℤ) - 2) * u - (w : ℤ) := by ring
     linarith only [hL1', hH2', this]
   linarith only [hcomb, hwu_ge, hw_z, hs_z]
 · have hL2q : (2 * (w : ℤ) - 2) * (xw : ℤ) + 2 * (w : ℤ) - 5 ≤ (q : ℤ) := by
     have : 2 * A0 - 3 * D0 = (q : ℤ) - (2 * (w : ℤ) - 2) * (xw : ℤ) - 2 * (w : ℤ) + 5 := by
       dsimp only [A0, D0]; ring
     linarith only [hL2, hmod_le, this]
   have hH0q : 2 * (q : ℤ) ≤ ((w : ℤ) + 2) * (xw : ℤ) + (w : ℤ) + 5 := by
     dsimp only [A0] at hH0; linarith only [hH0]
   have h1 : 3 * (((w : ℤ) - 2) * (xw : ℤ)) + 3 * (w : ℤ) ≤ 15 := by
     have : 2 * ((2 * (w : ℤ) - 2) * (xw : ℤ)) - ((w : ℤ) + 2) * (xw : ℤ) =
         3 * (((w : ℤ) - 2) * (xw : ℤ)) := by ring
     linarith only [hL2q, hH0q, this]
   have hw_5z : (w : ℤ) = 5 := by linarith only [h1, hwx_nn, hw_z]
   have hxw_0z : (xw : ℤ) = 0 := by
     have : ((w : ℤ) - 2) * (xw : ℤ) = 3 * (xw : ℤ) := by rw [hw_5z]; ring
     linarith only [h1, this, hw_5z, hxw_nn]
   have hp_5z : (p : ℤ) = 5 := by
     have hq5 : (q : ℤ) ≤ 5 := by
       have : ((w : ℤ) + 2) * (xw : ℤ) = 0 := by rw [hxw_0z]; ring
       linarith only [hH0q, this, hw_5z]
     linarith only [hq5, hp_z, hpq_z]
   exact h55 ⟨by exact_mod_cast hp_5z, by exact_mod_cast hw_5z⟩
 · have hL2q : (2 * (w : ℤ) - 2) * (xw : ℤ) + 2 * (w : ℤ) - 5 ≤ (q : ℤ) := by
     have : 2 * A0 - 3 * D0 = (q : ℤ) - (2 * (w : ℤ) - 2) * (xw : ℤ) - 2 * (w : ℤ) + 5 := by
       dsimp only [A0, D0]; ring
     linarith only [hL2, hmod_le, this]
   have hH1q : (q : ℤ) + (s : ℤ) ≤ (w : ℤ) * (xw : ℤ) + (w : ℤ) + 1 := by
     have hexp : ((w : ℤ) + 2) * (xw : ℤ) = (w : ℤ) * (xw : ℤ) + 2 * (xw : ℤ) := by ring
     dsimp only [A0, C0] at hH1; linarith only [hH1, hexp]
   have : (2 * (w : ℤ) - 2) * (xw : ℤ) - (w : ℤ) * (xw : ℤ) = ((w : ℤ) - 2) * (xw : ℤ) := by ring
   linarith only [hL2q, hH1q, hwx_nn, hw_z, hs_z, this]
 · have : D0 = C0 + (s : ℤ) := by dsimp only [D0, C0]; ring
   linarith only [hL2, hH2, hmod_le, this, hs_z, hc1_z]
 · have hL3' : (p : ℤ) + 1 ≤ 2 * u := by linarith only [hL3, hC0_u]
   have hH0' : 3 * (b₁ : ℤ) + (c₁ : ℤ) + ((w : ℤ) + 2) * u - (w : ℤ) - 5 ≤ 2 * (p : ℤ) := by
     linarith only [hH0, hA0_u]
   have hcomb : ((w : ℤ) - 2) * u - (w : ℤ) + 3 * (b₁ : ℤ) + (c₁ : ℤ) ≤ 3 := by
     have : ((w : ℤ) + 2) * u - 4 * u = ((w : ℤ) - 2) * u := by ring
     linarith only [hL3', hH0', this]
   linarith only [hcomb, hwu_ge, hw_z, hb1_z, hones_z]
 · have hL3' : (p : ℤ) + 1 ≤ 2 * u := by linarith only [hL3, hC0_u]
   have hH1' : (w : ℤ) * (u - 1) + (b₁ : ℤ) - 1 ≤ (p : ℤ) := by
     have : ((w : ℤ) + 2) * u - (w : ℤ) - 2 * u = (w : ℤ) * (u - 1) := by ring
     linarith only [hH1, hA0_u, hC0_u, this]
   have hcomb : ((w : ℤ) - 2) * u + (b₁ : ℤ) ≤ (w : ℤ) := by
     have : (w : ℤ) * (u - 1) - 2 * u = ((w : ℤ) - 2) * u - (w : ℤ) := by ring
     linarith only [hL3', hH1', this]
   linarith only [hcomb, hwu_ge, hw_z, hb1_z]
 · have hL3' : (p : ℤ) + 1 ≤ 2 * u := by linarith only [hL3, hC0_u]
   have hH2' : 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) ≤ (p : ℤ) := by
     have : 2 * A0 - 3 * C0 = -(c₁ : ℤ) - (p : ℤ) + 2 * ((w : ℤ) - 1) * u - 2 * (w : ℤ) + 5 := by
       rw [hA0_u, hC0_u]; ring
     linarith only [hH2, this]
   have hcomb : 2 * (((w : ℤ) - 2) * u) ≤ 2 * (w : ℤ) - 1 := by
     have : 2 * ((w : ℤ) - 1) * u - 2 * u = 2 * (((w : ℤ) - 2) * u) := by ring
     linarith only [hL3', hH2', this]
   linarith only [hcomb, hwu_ge, hw_z]

private lemma g5_1w_xy {b₁ c₁ w s : ℕ} {A B C D : ℤ}
   (hw5 : 5 ≤ w) (hs2 : 2 ≤ s) (hb₁_pos : 1 ≤ b₁) (hc₁_pos : 1 ≤ c₁) (hones : 4 ≤ b₁ + c₁)
   (hL0 : A ≤ 3 * (b₁ : ℤ) + (c₁ : ℤ) - 1)
   (hL1 : A - D ≤ (b₁ : ℤ))
   (hL2 : 2 * (A - D) ≤ D - D % 2)
   (hL3 : C ≤ 2 * (b₁ : ℤ) + (c₁ : ℤ) - 1)
   (hH0 : 1 ≤ B) (hH1 : C ≤ B) (hH2 : C - (c₁ : ℤ) ≤ 2 * (B - C))
   (hBA : B = A + (w : ℤ) - 4) (hDC : D = C + (s : ℤ)) (hBD : B ≤ 2 * D - 1) :
   ∃ x1z y1z : ℤ,
     0 ≤ x1z ∧ x1z ≤ (b₁ : ℤ) ∧ 0 ≤ y1z ∧ y1z ≤ (c₁ : ℤ) ∧
     1 - x1z ≤ y1z ∧ y1z ≤ (b₁ : ℤ) + (c₁ : ℤ) - 1 - x1z ∧
     A - 3 * x1z ≤ y1z ∧ y1z ≤ B - 3 * x1z ∧
     C - 2 * x1z ≤ y1z ∧ y1z ≤ D - 2 * x1z := by
 obtain ⟨x1z, hx1_0, hx1_b1, hx1_L1, hx1_L2, hx1_L3, hx1_L4, hx1_L5,
     hx1_R1, hx1_R2, hx1_R3, hx1_R4, hx1_R5⟩ :
     ∃ x1z : ℤ, 0 ≤ x1z ∧ x1z ≤ (b₁ : ℤ) ∧
       A - (c₁ : ℤ) ≤ 3 * x1z ∧ A - (b₁ : ℤ) - (c₁ : ℤ) + 1 ≤ 2 * x1z ∧
       A - D ≤ x1z ∧ C - (c₁ : ℤ) ≤ 2 * x1z ∧ C - (b₁ : ℤ) - (c₁ : ℤ) + 1 ≤ x1z ∧
       3 * x1z ≤ B ∧ 2 * x1z ≤ D ∧ 2 * x1z ≤ B - 1 ∧ x1z ≤ D - 1 ∧ x1z ≤ B - C := by
   let L1 : ℤ := (A - (c₁ : ℤ) + 2) / 3
   let L2 : ℤ := (A - (b₁ : ℤ) - (c₁ : ℤ) + 2) / 2
   let L3 : ℤ := A - D
   let L4 : ℤ := (C - (c₁ : ℤ) + 1) / 2
   let L5 : ℤ := C - (b₁ : ℤ) - (c₁ : ℤ) + 1
   let R1 : ℤ := B / 3
   let R2 : ℤ := D / 2
   let R5 : ℤ := B - C
   have h_b1 : max 0 (max L1 (max L2 (max L3 (max L4 L5)))) ≤ (b₁ : ℤ) := by
     dsimp only [L1, L2, L3, L4, L5]; simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
   have h_R1 : max 0 (max L1 (max L2 (max L3 (max L4 L5)))) ≤ R1 := by
     clear h_b1; dsimp only [L1, L2, L3, L4, L5, R1]; simp only [max_le_iff]
     exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
   have h_R2 : max 0 (max L1 (max L2 (max L3 (max L4 L5)))) ≤ R2 := by
     clear h_b1 h_R1; dsimp only [L1, L2, L3, L4, L5, R2]; simp only [max_le_iff]
     exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
   have h_R5 : max 0 (max L1 (max L2 (max L3 (max L4 L5)))) ≤ R5 := by
     clear h_b1 h_R1 h_R2; dsimp only [L1, L2, L3, L4, L5, R5]; simp only [max_le_iff]
     exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
   let x0 : ℤ := max 0 (max L1 (max L2 (max L3 (max L4 L5))))
   have hx0_ge : 0 ≤ x0 ∧ L1 ≤ x0 ∧ L2 ≤ x0 ∧ L3 ≤ x0 ∧ L4 ≤ x0 ∧ L5 ≤ x0 :=
     ⟨le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
   refine ⟨x0, hx0_ge.1, h_b1, ?_, ?_, hx0_ge.2.2.2.1, ?_, hx0_ge.2.2.2.2.2,
     ?_, ?_, ?_, ?_, h_R5⟩
   · have : A - (c₁ : ℤ) ≤ 3 * L1 := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [L1]; omega
     linarith only [this, hx0_ge.2.1]
   · have : A - (b₁ : ℤ) - (c₁ : ℤ) + 1 ≤ 2 * L2 := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [L2]; omega
     linarith only [this, hx0_ge.2.2.1]
   · have : C - (c₁ : ℤ) ≤ 2 * L4 := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [L4]; omega
     linarith only [this, hx0_ge.2.2.2.2.1]
   · have : 3 * R1 ≤ B := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [R1]; omega
     linarith only [this, h_R1]
   · have : 2 * R2 ≤ D := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [R2]; omega
     linarith only [this, h_R2]
   · have : 2 * R1 ≤ B - 1 := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [R1]; omega
     linarith only [this, h_R1]
   · have : R2 ≤ D - 1 := by clear h_b1 h_R1 h_R2 h_R5 hx0_ge; dsimp only [R2]; omega
     linarith only [this, h_R2]
 refine ⟨x1z, max 0 (max (1 - x1z) (max (A - 3 * x1z) (C - 2 * x1z))),
   hx1_0, hx1_b1, le_max_left _ _, ?_,
   le_trans (le_max_left _ _) (le_max_right _ _), ?_,
   le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_,
   le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩ <;>
   simp only [max_le_iff] <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Part B (`max(b) ≥ 5` and `b ⊆ {1, w}`): direct formula for `(p, w) = (5, 5)` and
   exact 1D-Helly induction on `xw ∈ [0, bw - 1]` for all other cases. -/
private lemma h1_ge5_1w {d p q s w : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hb_ge : s + 2 ≤ b.card) (hbc : b.card ≤ c.card) (hc_le : c.card + 6 ≤ d)
   (hb_pos : ∀ x ∈ b, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y) (hc_le2 : ∀ y ∈ c, y ≤ 2)
   (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hones : 4 ≤ b.count 1 + c.count 1)
   (hw_mem : w ∈ b) (hw5 : 5 ≤ w) (hb_1w : ∀ x ∈ b, x = 1 ∨ x = w) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have _ : _ ∧ _ ∧ _ := ⟨hb_pos, hbc, hc_le⟩
 set b₁ := b.count 1
 set bw := b.count w
 set c₁ := c.count 1
 set c₂ := c.count 2
 have hb_eq_1w : b = replicate b₁ 1 + replicate bw w := by
   ext t
   simp only [count_add, count_replicate]
   by_cases h1 : t = 1
   · subst h1; simp [b₁, show w ≠ 1 by omega]
   · by_cases hw : t = w
     · subst hw; simp [bw, show (1 : ℕ) ≠ t by omega]
     · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm hw), add_zero]
       exact count_eq_zero.mpr fun hm => by rcases hb_1w t hm with rfl | rfl <;> omega
 have hc_eq : c = replicate c₁ 1 + replicate c₂ 2 := ms_eq_12 hc_pos hc_le2
 have hb_card : b.card = b₁ + bw := by rw [hb_eq_1w]; simp
 have hb_sum' : b₁ + bw * w = d := by rw [← hb_sum, hb_eq_1w]; simp [mul_comm]
 have hc_card : c.card = c₁ + c₂ := by rw [hc_eq]; exact ms12_card c₁ c₂
 have hc_sum' : c₁ + 2 * c₂ = d := by rw [← hc_sum, hc_eq]; exact (ms12_sum c₁ c₂).symm
 have hb₁_pos : 1 ≤ b₁ := count_pos.mpr h1b; have hc₁_pos : 1 ≤ c₁ := count_pos.mpr h1c
 have hbw_pos : 1 ≤ bw := count_pos.mpr hw_mem; have hc₂_eq : c₂ = b₁ + bw + s := by omega
 have hglobal : bw * (w - 2) = b₁ + c₁ + 2 * s := by
   have : bw * w = bw * (w - 2) + 2 * bw := by
     rw [mul_comm 2 bw, ← mul_add, Nat.sub_add_cancel (by omega)]
   omega
 -- Helper: given valid (xw, w₁, x₁, y₁), call dig_c12 and finish
 have hbuild : ∀ xw w₁ x₁ y₁ : ℕ,
     xw ≤ bw - 1 → 3 ≤ w₁ → w₁ ≤ w - 1 → x₁ ≤ b₁ → y₁ ≤ c₁ →
     1 ≤ x₁ + y₁ → x₁ + y₁ + 1 ≤ b₁ + c₁ →
     w₁ + xw * w + x₁ + 2 * xw + 2 * x₁ + y₁ = 2 * q →
     q + 1 ≤ w₁ + xw * w + x₁ → w₁ + xw * w + x₁ ≤ q + s + 1 →
     ∃ x y z : Perm (Fin d),
       fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
       fullCycleType y = b ∧ fullCycleType z = c ∧
       x * y * z = 1 ∧ Transitive x y z := by
   intro xw w₁ x₁ y₁ hxw hw₁_lo hw₁_hi hx₁ hy₁ h1_lo h1_hi heq hd₁_lo hd₁_hi
   let w₂ := w - w₁
   let b₁_rem := replicate x₁ 1 + replicate xw w
   let b₂_rem := replicate (b₁ - x₁) 1 + replicate (bw - 1 - xw) w
   have hb_eq' : b = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem) := by
     rw [show w₁ + w₂ = w by dsimp only [w₂]; omega, hb_eq_1w]
     dsimp only [b₁_rem, b₂_rem]
     have h1 : replicate x₁ 1 + replicate (b₁ - x₁) 1 = replicate b₁ 1 := by
       rw [← replicate_add, Nat.add_sub_of_le hx₁]
     have h2 : w ::ₘ (replicate xw w + replicate (bw - 1 - xw) w) =
         replicate bw w := by
       rw [← replicate_add, Nat.add_sub_of_le hxw, ← Multiset.replicate_succ,
         Nat.sub_add_cancel hbw_pos]
     calc replicate b₁ 1 + replicate bw w
         = (replicate x₁ 1 + replicate (b₁ - x₁) 1) +
           (w ::ₘ (replicate xw w + replicate (bw - 1 - xw) w)) := by rw [h1, h2]
       _ = w ::ₘ ((replicate x₁ 1 + replicate xw w) +
           (replicate (b₁ - x₁) 1 + replicate (bw - 1 - xw) w)) := by
           simp only [← singleton_add]; abel
   have hb₁_card : b₁_rem.card = x₁ + xw := by simp [b₁_rem]
   have hb₁_sum : b₁_rem.sum = x₁ + xw * w := by simp [b₁_rem, mul_comm]
   have hb₁_pos' : ∀ x ∈ b₁_rem, 0 < x := fun x hx => by
     simp only [b₁_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
   have hb₂_pos' : ∀ x ∈ b₂_rem, 0 < x := fun x hx => by
     simp only [b₂_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
   have hg₁ : ((w₁ ::ₘ b₁_rem) +
       (replicate (2 * (q - b₁_rem.card) - (w₁ + b₁_rem.sum)) 1 +
        replicate ((w₁ + b₁_rem.sum) - (q - b₁_rem.card)) 2)).gcd = 1 := by
     apply gcd_eq1_1
     by_cases hx1p : 1 ≤ x₁
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem
         (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩)))))
     · apply mem_add.mpr; right; apply mem_add.mpr; left
       apply mem_replicate.mpr; refine ⟨?_, rfl⟩; rw [hb₁_card, hb₁_sum]; omega
   have hg₂ : ((w₂ ::ₘ b₂_rem) +
       (replicate (c₁ - (2 * (q - b₁_rem.card) - (w₁ + b₁_rem.sum))) 1 +
        replicate (c₂ - ((w₁ + b₁_rem.sum) - (q - b₁_rem.card))) 2)).gcd = 1 := by
     apply gcd_eq1_1
     by_cases hx1l : x₁ + 1 ≤ b₁
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem
         (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩)))))
     · apply mem_add.mpr; right; apply mem_add.mpr; left
       apply mem_replicate.mpr; refine ⟨?_, rfl⟩; rw [hb₁_card, hb₁_sum]; omega
   have hxw_le_bw : xw * w + w ≤ bw * w := by
     have : xw + 1 ≤ bw := by omega
     calc xw * w + w = (xw + 1) * w := by ring
       _ ≤ bw * w := Nat.mul_le_mul_right w this
   have hres := dig_c12 (d := d) (f₁ := q) (f₂ := p) (s := s) (w₁ := w₁) (w₂ := w₂)
     (c₁ := c₁) (c₂ := c₂) (by omega) (by omega) hb_eq' hc_eq hb_sum hc_sum (by omega)
     hb₁_pos' hb₂_pos' hw₁_lo (by dsimp only [w₂]; omega)
     (by rw [hb₁_sum]; omega) (by rw [hb₁_sum]; omega)
     (by rw [hb₁_card]; omega) (by rw [hb₁_card]; omega)
     (by rw [hb₁_card, hb₁_sum]; omega) (by rw [hb₁_card, hb₁_sum]; omega)
     hg₁ hg₂
   rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; exact ⟨x, y, z, by rw [hfx, cons_swap], hfy, hfz, hxyz, htr⟩
 -- Special case (p, w) = (5, 5): direct formula with T₂ = ((1, 5), (2, 2, 2))
 by_cases h55 : p = 5 ∧ w = 5
 · rcases h55 with ⟨hp_eq, hw_eq⟩
   have hb_sum5 : b₁ + 5 * bw = d := by rw [← hb_sum', hw_eq]; ring
   have hgl5 : 3 * bw = b₁ + c₁ + 2 * s := by
     have : bw * (w - 2) = 3 * bw := by rw [hw_eq]; ring
     omega
   have hbw_ge2' : 2 ≤ bw := by omega
   let w₁ := 4; let w₂ := 1
   let b₁_rem := replicate b₁ 1 + replicate (bw - 2) 5
   let b₂_rem := replicate 1 5
   have hb_eq' : b = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem) := by
     rw [show w₁ + w₂ = 5 by rfl, hb_eq_1w, hw_eq]
     dsimp only [b₁_rem, b₂_rem]
     have h2 : 5 ::ₘ (replicate (bw - 2) 5 + replicate 1 5) =
         replicate bw 5 := by
       rw [← replicate_add, ← Multiset.replicate_succ, show bw - 2 + 1 + 1 = bw by omega]
     calc replicate b₁ 1 + replicate bw 5
         = replicate b₁ 1 + (5 ::ₘ (replicate (bw - 2) 5 + replicate 1 5)) := by rw [h2]
       _ = 5 ::ₘ ((replicate b₁ 1 + replicate (bw - 2) 5) + replicate 1 5) := by
           simp only [← singleton_add]; abel
   have hb₁_card : b₁_rem.card = b₁ + (bw - 2) := by simp [b₁_rem]
   have hb₁_sum : b₁_rem.sum = b₁ + (bw - 2) * 5 := by simp [b₁_rem, mul_comm]
   have hb₁_pos' : ∀ x ∈ b₁_rem, 0 < x := fun x hx => by
     simp only [b₁_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
   have hb₂_pos' : ∀ x ∈ b₂_rem, 0 < x := fun x hx => by
     simp only [b₂_rem, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; decide
   have hg₁ : ((w₁ ::ₘ b₁_rem) +
       (replicate (2 * (q - b₁_rem.card) - (w₁ + b₁_rem.sum)) 1 +
        replicate ((w₁ + b₁_rem.sum) - (q - b₁_rem.card)) 2)).gcd = 1 :=
     gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_of_mem
       (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩))))))
   have hg₂ : ((w₂ ::ₘ b₂_rem) +
       (replicate (c₁ - (2 * (q - b₁_rem.card) - (w₁ + b₁_rem.sum))) 1 +
        replicate (c₂ - ((w₁ + b₁_rem.sum) - (q - b₁_rem.card))) 2)).gcd = 1 :=
     gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   have hres := dig_c12 (d := d) (f₁ := q) (f₂ := p) (s := s) (w₁ := w₁) (w₂ := w₂)
     (c₁ := c₁) (c₂ := c₂) (by omega) (by omega) hb_eq' hc_eq hb_sum hc_sum (by omega)
     hb₁_pos' hb₂_pos' (by decide) (by decide)
     (by rw [hb₁_sum]; dsimp only [w₁]; omega) (by rw [hb₁_sum]; dsimp only [w₁]; omega)
     (by rw [hb₁_card]; omega) (by rw [hb₁_card]; omega)
     (by rw [hb₁_card, hb₁_sum]; dsimp only [w₁]; omega)
     (by rw [hb₁_card, hb₁_sum]; dsimp only [w₁]; omega)
     hg₁ hg₂
   rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; exact ⟨x, y, z, by rw [hfx, cons_swap], hfy, hfz, hxyz, htr⟩
 · -- General case ¬(p = 5 ∧ w = 5): 1D-Helly induction on xw ∈ [0, bw - 1] over ℤ
   let Az : ℤ → ℤ := fun x => 2 * (q : ℤ) - ((w : ℤ) + 2) * x - ((w : ℤ) - 1)
   let Bz : ℤ → ℤ := fun x => 2 * (q : ℤ) - ((w : ℤ) + 2) * x - 3
   let Cz : ℤ → ℤ := fun x => (q : ℤ) - (s : ℤ) - 1 - 2 * x
   let Dz : ℤ → ℤ := fun x => (q : ℤ) - 1 - 2 * x
   let LOW : ℕ → Prop := fun xw =>
     Az xw > 3 * (b₁ : ℤ) + (c₁ : ℤ) - 1 ∨
     Az xw - Dz xw > (b₁ : ℤ) ∨
     2 * (Az xw - Dz xw) > Dz xw - (Dz xw % 2) ∨
     Cz xw > 2 * (b₁ : ℤ) + (c₁ : ℤ) - 1
   let HIGH : ℕ → Prop := fun xw =>
     Bz xw < 1 ∨
     Bz xw < Cz xw ∨
     Cz xw - (c₁ : ℤ) > 2 * (Bz xw - Cz xw)
   have hnot_high0 : ¬ HIGH 0 := by
     dsimp only [HIGH, Bz, Cz]; push Not; refine ⟨by omega, by omega, by omega⟩
   have hgl_z : (bw : ℤ) * ((w : ℤ) - 2) = (b₁ : ℤ) + (c₁ : ℤ) + 2 * (s : ℤ) := by
     have := congrArg (Nat.cast (R := ℤ)) hglobal
     push_cast [Nat.cast_sub (show 2 ≤ w by omega)] at this
     exact this
   have hd_z : (b₁ : ℤ) + (bw : ℤ) * (w : ℤ) = (p : ℤ) + (q : ℤ) + (s : ℤ) := by
     have := congrArg (Nat.cast (R := ℤ)) hb_sum'
     push_cast at this; omega
   have h2bw_z : 2 * (bw : ℤ) = (p : ℤ) + (q : ℤ) - (s : ℤ) - 2 * (b₁ : ℤ) - (c₁ : ℤ) := by
     have h1 : (bw : ℤ) * ((w : ℤ) - 2) = (bw : ℤ) * (w : ℤ) - 2 * (bw : ℤ) := by ring
     linarith only [hgl_z, hd_z, h1]
   have hbw_wp2 : (bw : ℤ) * ((w : ℤ) + 2) = 2 * (p : ℤ) + 2 * (q : ℤ) - 3 * (b₁ : ℤ) - (c₁ : ℤ) := by
     have h1 : (bw : ℤ) * ((w : ℤ) + 2) = (bw : ℤ) * (w : ℤ) + 2 * (bw : ℤ) := by ring
     linarith only [hd_z, h2bw_z, h1]
   have hnot_low_end : ¬ LOW (bw - 1) := by
     clear hbuild hnot_high0 hb_eq_1w hc_eq hb_card hc_card hb_sum hc_sum hcard hb_ge hbc hc_le
       hb_pos hc_pos hc_le2 h1b h1c hw_mem hb_1w hglobal hb_sum' hc_sum' hc₂_eq
     dsimp only [LOW, Az, Dz, Cz]; push Not; have hxw_z : ((bw - 1 : ℕ) : ℤ) = (bw : ℤ) - 1 := by omega
     rw [hxw_z]
     have hAz_end : 2 * (q : ℤ) - ((w : ℤ) + 2) * ((bw : ℤ) - 1) - ((w : ℤ) - 1) =
         3 * (b₁ : ℤ) + (c₁ : ℤ) + 3 - 2 * (p : ℤ) := by
       have : ((w : ℤ) + 2) * ((bw : ℤ) - 1) = (bw : ℤ) * ((w : ℤ) + 2) - ((w : ℤ) + 2) := by ring
       linarith only [hbw_wp2, this]
     have hDz_end : (q : ℤ) - 1 - 2 * ((bw : ℤ) - 1) =
         2 * (b₁ : ℤ) + (c₁ : ℤ) + (s : ℤ) + 1 - (p : ℤ) := by linarith only [h2bw_z]
     have hCz_end : (q : ℤ) - (s : ℤ) - 1 - 2 * ((bw : ℤ) - 1) =
         2 * (b₁ : ℤ) + (c₁ : ℤ) + 1 - (p : ℤ) := by linarith only [h2bw_z]
     refine ⟨?_, ?_, ?_, ?_⟩
     · omega
     · omega
     · have hmod : ((q : ℤ) - 1 - 2 * ((bw : ℤ) - 1)) % 2 ≤ 1 := by
         have := Int.emod_lt_of_pos ((q : ℤ) - 1 - 2 * ((bw : ℤ) - 1)) (by norm_num : (0 : ℤ) < 2); omega
       omega
     · omega
   have hno_jump : ∀ xw, xw + 1 ≤ bw - 1 → ¬ (LOW xw ∧ HIGH (xw + 1)) := by
     intro xw hxw_le ⟨hL, hH⟩; exact g5_1w_nj hp5 hpq hs2 hw5 hb₁_pos hc₁_pos hones (by omega) h55
       hgl_z h2bw_z hbw_wp2 hxw_le hL hH
   -- 1D-Helly induction on xw ∈ [0, bw - 1] finds xw with ¬LOW xw ∧ ¬HIGH xw
   have hex_xw : ∃ xw, xw ≤ bw - 1 ∧ ¬ LOW xw ∧ ¬ HIGH xw := by
     classical
     by_cases h0 : ¬ LOW 0
     · exact ⟨0, Nat.zero_le _, h0, hnot_high0⟩
     · push Not at h0
       rcases exists_max_below (P := LOW) (Nat.zero_le (bw - 1)) h0 with ⟨k, _, hkle, hLk, hnext⟩
       have hlt : k < bw - 1 := by
         by_contra hge
         have heq : k = bw - 1 := by omega
         subst heq; exact hnot_low_end hLk
       have hnotL : ¬ LOW (k + 1) := hnext hlt; have hnotH : ¬ HIGH (k + 1) := fun hH => hno_jump k (by omega) ⟨hLk, hH⟩
       exact ⟨k + 1, by omega, hnotL, hnotH⟩
   rcases hex_xw with ⟨xw, hxw_le, hnotL, hnotH⟩; dsimp only [LOW, HIGH] at hnotL hnotH
   push Not at hnotL hnotH; rcases hnotL with ⟨hL0, hL1, hL2, hL3⟩
   rcases hnotH with ⟨hH0, hH1, hH2⟩; have hBA : Bz xw = Az xw + (w : ℤ) - 4 := by dsimp only [Az, Bz]; omega
   have hDC : Dz xw = Cz xw + (s : ℤ) := by dsimp only [Cz, Dz]; omega
   have hBD : Bz xw ≤ 2 * Dz xw - 1 := by
     have hnn : 0 ≤ ((w : ℤ) - 2) * (xw : ℤ) := mul_nonneg (by omega) (by omega)
     have hexp : ((w : ℤ) - 2) * (xw : ℤ) = ((w : ℤ) + 2) * (xw : ℤ) - 4 * (xw : ℤ) := by ring
     dsimp only [Bz, Dz]; linarith only [hnn, hexp]
   rcases g5_1w_xy hw5 hs2 hb₁_pos hc₁_pos hones hL0 hL1 hL2 hL3 hH0 hH1 hH2 hBA hDC hBD
     with ⟨x1z, y1z, hx1_0, hx1_b1, hy1_0, hy1_c1, hy1_1, hy1_bc, hy1_A, hy1_B, hy1_C, hy1_D⟩
   let x₁ : ℕ := x1z.toNat
   let y₁ : ℕ := y1z.toNat
   have hx₁_cast : (x₁ : ℤ) = x1z := Int.toNat_of_nonneg hx1_0; have hy₁_cast : (y₁ : ℤ) = y1z := Int.toNat_of_nonneg hy1_0
   let w₁z : ℤ := 2 * (q : ℤ) - ((w : ℤ) + 2) * (xw : ℤ) - 3 * x1z - y1z
   have hw₁z_bounds : 3 ≤ w₁z ∧ w₁z ≤ (w : ℤ) - 1 := by
     dsimp only [w₁z, Az, Bz] at hy1_A hy1_B ⊢; omega
   let w₁ : ℕ := w₁z.toNat
   have hw₁_cast : (w₁ : ℤ) = w₁z := Int.toNat_of_nonneg (by omega)
   apply hbuild xw w₁ x₁ y₁ hxw_le (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega)
   · zify; rw [hw₁_cast, hx₁_cast, hy₁_cast]; dsimp only [w₁z]; ring
   · zify; rw [hw₁_cast, hx₁_cast]; dsimp only [w₁z, Dz] at hy1_D ⊢; linarith only [hy1_D]
   · zify; rw [hw₁_cast, hx₁_cast]; dsimp only [w₁z, Cz] at hy1_C ⊢; linarith only [hy1_C]

/-! ### Section 5D: Parts C (`max(b) = 4`), D (`max(b) = 3`), and Main Theorem `H2.R1.H1` -/

private def minSum3 (m1 m2 _m3 k : ℕ) : ℕ :=
 max k (max (2 * k - m1) (3 * k - 2 * m1 - m2))

private def maxSum3 (_m1 m2 m3 k : ℕ) : ℕ :=
 min (3 * k) (min (2 * k + m3) (k + m2 + 2 * m3))

private lemma ms_eq_123 {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) (hle : ∀ x ∈ s, x ≤ 3) :
   s = replicate (s.count 1) 1 + replicate (s.count 2) 2 +
     replicate (s.count 3) 3 := by
 ext t
 simp only [count_add, count_replicate]
 by_cases h1 : t = 1
 · subst h1; simp
 · by_cases h2 : t = 2
   · subst h2; simp
   · by_cases h3 : t = 3
     · subst h3; simp
     · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), add_zero]
       exact count_eq_zero.mpr fun hm => by
         have hp := hpos t hm; have hl := hle t hm; omega

private lemma ms_eq_1234 {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) (hle : ∀ x ∈ s, x ≤ 4) :
   s = replicate (s.count 1) 1 + replicate (s.count 2) 2 +
     replicate (s.count 3) 3 + replicate (s.count 4) 4 := by
 ext t
 simp only [count_add, count_replicate]
 by_cases h1 : t = 1
 · subst h1; simp
 · by_cases h2 : t = 2
   · subst h2; simp
   · by_cases h3 : t = 3
     · subst h3; simp
     · by_cases h4 : t = 4
       · subst h4; simp
       · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3),
           if_neg (Ne.symm h4), add_zero]
         exact count_eq_zero.mpr fun hm => by
           have hp := hpos t hm; have hl := hle t hm; omega

private lemma ms123_pos {m1 m2 m3 : ℕ} :
   ∀ x ∈ replicate m1 1 + replicate m2 2 + replicate m3 3, 0 < x := by
 intro x hx; simp only [mem_add, mem_replicate] at hx; rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide

private lemma ms123_card (m1 m2 m3 : ℕ) :
   (replicate m1 1 + replicate m2 2 + replicate m3 3).card =
     m1 + m2 + m3 := by simp

private lemma ms123_sum (m1 m2 m3 : ℕ) :
   (replicate m1 1 + replicate m2 2 + replicate m3 3).sum =
     m1 + 2 * m2 + 3 * m3 := by simp [mul_comm]

private lemma ex_sp123 {m1 m2 m3 k S : ℕ}
   (_hk : k ≤ m1 + m2 + m3)
   (hlo : minSum3 m1 m2 m3 k ≤ S) (hhi : S ≤ maxSum3 m1 m2 m3 k)
   (hpar : m2 = 0 → (S - k) % 2 = 0) :
   ∃ x1 x2 x3 : ℕ, x1 ≤ m1 ∧ x2 ≤ m2 ∧ x3 ≤ m3 ∧
     x1 + x2 + x3 = k ∧ x1 + 2 * x2 + 3 * x3 = S := by
 simp only [minSum3, maxSum3, max_le_iff, le_min_iff] at hlo hhi
 let e := S - k
 let a := if e ≤ m2 then 0 else (e - m2 + 1) / 2
 let x3 := max a (e - k)
 have hx3_m3 : x3 ≤ m3 := by dsimp only [x3, a, e]; split_ifs <;> omega
 have h2x3_e : 2 * x3 ≤ e := by
   dsimp only [x3, a, e]
   by_cases hm2 : m2 = 0
   · have hp := hpar hm2; split_ifs <;> omega
   · split_ifs <;> omega
 have he_m2 : e - 2 * x3 ≤ m2 := by dsimp only [x3, a, e]; split_ifs <;> omega
 have hx3_k : e - x3 ≤ k := by dsimp only [x3, a, e]; split_ifs <;> omega
 have hx1_m1 : k - (e - x3) ≤ m1 := by dsimp only [x3, a, e]; split_ifs <;> omega
 refine ⟨k - (e - x3), e - 2 * x3, x3, hx1_m1, he_m2, hx3_m3, ?_, ?_⟩
 · clear * - h2x3_e hx3_k; omega
 · have hke : k + e = S := by clear * - hlo; dsimp only [e]; omega
   clear * - h2x3_e hx3_k hke; omega

/-- Digon glue helper for Part C (`w₁ = 3, w₂ = 1`, with automatic `gcd = 1`). -/
private lemma h1_eq4_glue31 {d p q s c₁ c₂ f₁ f₂ : ℕ} {b b₁_rem b₂_rem c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (horient : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q))
   (hb_sp : b = 4 ::ₘ (b₁_rem + b₂_rem))
   (hb1p : ∀ x ∈ b₁_rem, 0 < x) (hb2p : ∀ x ∈ b₂_rem, 0 < x)
   (hd1_lo : f₁ + 1 ≤ 3 + b₁_rem.sum) (hd1_hi : 3 + b₁_rem.sum ≤ f₁ + s + 1)
   (hkb1 : b₁_rem.card + 1 ≤ f₁) (hkc1 : f₁ - b₁_rem.card + 1 ≤ c₁ + c₂)
   (hy1_lo : 2 * (f₁ - b₁_rem.card) ≤ 3 + b₁_rem.sum + c₁)
   (hy1_hi : 3 + b₁_rem.sum ≤ 2 * (f₁ - b₁_rem.card)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hf_sum : f₁ + f₂ = p + q ∧ 2 ≤ f₂ := by rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
 have hg₁ : ((3 ::ₘ b₁_rem) +
     (replicate (2 * (f₁ - b₁_rem.card) - (3 + b₁_rem.sum)) 1 +
      replicate ((3 + b₁_rem.sum) - (f₁ - b₁_rem.card)) 2)).gcd = 1 :=
   gcd_eq1_23
     (mem_add.mpr (Or.inr (mem_add.mpr (Or.inr
       (mem_replicate.mpr ⟨by omega, rfl⟩)))))
     (mem_add.mpr (Or.inl (mem_cons_self _ _)))
 have hg₂ : ((1 ::ₘ b₂_rem) +
     (replicate (c₁ - (2 * (f₁ - b₁_rem.card) - (3 + b₁_rem.sum))) 1 +
      replicate (c₂ - ((3 + b₁_rem.sum) - (f₁ - b₁_rem.card))) 2)).gcd = 1 :=
   gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_self _ _)))
 have hres := dig_c12 (d := d) (f₁ := f₁) (f₂ := f₂) (s := s) (w₁ := 3) (w₂ := 1)
   (c₁ := c₁) (c₂ := c₂) (by omega) hf_sum.2 hb_sp hc_eq hb_sum hc_sum (by omega)
   hb1p hb2p (by decide) (by decide) hd1_lo hd1_hi hkb1 hkc1 hy1_lo hy1_hi hg₁ hg₂
 rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 · exact ⟨x, y, z, by rw [hfx, cons_swap], hfy, hfz, hxyz, htr⟩
 · exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Part C subcase C2a: `b ⊆ {1, 4}`, `c₁ = 1`, `p ≡ q ≡ 1 (mod 3)` via 1- or 2-glue onto `base_M4`. -/
private lemma h1_eq4_c2a {d p q s b₁ b₄ c₂ : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_14 : b = replicate b₁ 1 + replicate b₄ 4)
   (hc_eq : c = replicate 1 1 + replicate c₂ 2)
   (hcard : b₁ + b₄ + (1 + c₂) = p + q)
   (hb_sum' : b₁ + 4 * b₄ = d) (hc_sum' : 1 + 2 * c₂ = d)
   (hb1_ge3 : 3 ≤ b₁) (_hbal : 2 * b₄ = b₁ + 1 + 2 * s)
   (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hb4_ge4 : 4 ≤ b₄ := by omega
 have hc2_ge9 : 9 ≤ c₂ := by omega
 have hp_ge7 : 7 ≤ p := by omega
 by_cases hp7 : p = 7
 · clear hp3 hq3
   obtain ⟨d₂, hd₂_eq⟩ : ∃ n, n + 15 = d := ⟨d - 15, by omega⟩
   let b₂_rem := replicate (b₁ - 2) 1 + replicate (b₄ - 4) 4
   let c₂_sub := replicate (c₂ - 7) 2
   have hT2 : HMTree d₂ (3 ::ₘ b₂_rem) c₂_sub := by
     apply univ_mTree (q - 7 + 1)
     · simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
       clear * - hcard hp7 hb1_ge3 hb4_ge4 hc2_ge9; omega
     · exact cons_ne_zero
     · intro h0; have := congrArg Multiset.card h0
       simp only [c₂_sub, card_replicate, card_zero] at this; clear * - this hc2_ge9; omega
     · intro x hx; rcases mem_cons.mp hx with rfl | hx'
       · decide
       · simp only [b₂_rem, mem_add, mem_replicate] at hx'
         rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
     · intro y hy; simp only [c₂_sub, mem_replicate] at hy; rcases hy with ⟨_, rfl⟩; decide
     · simp only [b₂_rem, sum_cons, sum_add, sum_replicate, smul_eq_mul]
       clear * - hb_sum' hd₂_eq hb1_ge3 hb4_ge4; omega
     · simp only [c₂_sub, sum_replicate, smul_eq_mul]
       clear * - hc_sum' hd₂_eq hc2_ge9; omega
     · have hg : ((3 ::ₘ b₂_rem) + c₂_sub).gcd = 1 :=
         gcd_eq1_23
           (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hc2_ge9; omega, rfl⟩)))
           (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       rw [hg, one_mul]; simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
       clear * - hcard hd hp7 hd₂_eq hs2 hb1_ge3 hb4_ge4 hc2_ge9; omega
   have hfb := glue_2f_f (k₂ := q - 7)
     (by simp only [b₂_rem, c₂_sub, card_add, card_replicate]
         clear * - hcard hp7 hb1_ge3 hb4_ge4 hc2_ge9; omega) base_M4 hT2
   have hrl := hfb.toRealizable; apply real_cast (show 15 + d₂ = d by clear * - hd₂_eq; omega)
   rcases hrl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
   · rw [hfx]; congr 1; · clear * - hp7; omega
     congr 1; · clear * - hp7 hpq; omega
     congr 1; clear * - hd hp7 hpq hd₂_eq hs2; omega
   · rw [hfy, hb_14]; dsimp only [b₂_rem]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp; clear * - hb1_ge3; omega
     · rcases eq_or_ne t 4 with rfl | h4
       · simp; clear * - hb4_ge4; omega
       · simp [h1, h4, Ne.symm h1, Ne.symm h4]
   · rw [hfz, hc_eq]; dsimp only [c₂_sub]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp
     · rcases eq_or_ne t 2 with rfl | h2
       · simp; clear * - hc2_ge9; omega
       · simp [h1, h2, Ne.symm h1, Ne.symm h2]
 · have hp10 : 10 ≤ p := by omega
   have hb4_ge5 : 5 ≤ b₄ := by
     by_contra hlt; have hb4_4 : b₄ = 4 := by omega
     have : b₁ = 3 ∧ s = 2 := by omega
     omega
   obtain ⟨kp, hkp_eq⟩ : ∃ kp, p = 3 * kp + 7 := ⟨(p - 7) / 3, by omega⟩
   obtain ⟨kq, hkq_eq⟩ : ∃ kq, q = 3 * kq + 7 := ⟨(q - 7) / 3, by omega⟩
   clear hp3 hq3 hp7; have hkp_pos : 1 ≤ kp := by omega
   have hkq_ge : kp ≤ kq := by omega
   have hsum_k : 3 * kp + 3 * kq + 13 = b₁ + b₄ + c₂ := by omega
   obtain ⟨x4, hx4_b1, hx4_b2, hx4_b3, hx4_b4, hx4_b5, hx4_b6⟩ :
       ∃ x4, x4 + 5 ≤ b₄ ∧ 2 * x4 + 1 ≤ 2 * kp ∧ 2 * kp ≤ 2 * x4 + b₁ ∧
         kp ≤ 2 * x4 + 2 ∧ 2 * x4 + 3 ≤ kp + s ∧ x4 + 9 + kp ≤ c₂ := by
     let x4_lo := max 0 (max ((2 * kp - b₁ + 1) / 2) ((kp - 1) / 2))
     let x4_hi := min (b₄ - 5) (min ((2 * kp - 1) / 2) (min ((kp + s - 3) / 2) (c₂ - 9 - kp)))
     have hx4_ord : x4_lo ≤ x4_hi := by
       dsimp only [x4_lo, x4_hi]; simp only [max_le_iff, le_min_iff]
       exact ⟨⟨Nat.zero_le _, by omega, by omega⟩, ⟨Nat.zero_le _, by omega, by omega⟩,
         ⟨Nat.zero_le _, by omega, by omega⟩, ⟨Nat.zero_le _, by omega, by omega⟩⟩
     have hlo1 : (2 * kp - b₁ + 1) / 2 ≤ x4_lo := le_trans (le_max_left _ _) (le_max_right _ _)
     have hlo2 : (kp - 1) / 2 ≤ x4_lo := le_trans (le_max_right _ _) (le_max_right _ _)
     have hhi1 : x4_lo ≤ b₄ - 5 := le_trans hx4_ord (min_le_left _ _)
     have hhi2 : x4_lo ≤ (2 * kp - 1) / 2 := le_trans hx4_ord (le_trans (min_le_right _ _) (min_le_left _ _))
     have hhi3 : x4_lo ≤ (kp + s - 3) / 2 := le_trans hx4_ord (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
     have hhi4 : x4_lo ≤ c₂ - 9 - kp := le_trans hx4_ord (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
     exact ⟨x4_lo, by omega, by omega, by omega, by omega, by omega, by omega⟩
   obtain ⟨x1, hx1_eq⟩ : ∃ x1, x1 + 2 * x4 + 1 = 2 * kp := ⟨2 * kp - 1 - 2 * x4, by omega⟩
   obtain ⟨y2, hy2_eq⟩ : ∃ y2, y2 = kp + 1 + x4 := ⟨_, rfl⟩; obtain ⟨d₁, hd₁_eq⟩ : ∃ d₁, d₁ = 2 * y2 := ⟨_, rfl⟩
   obtain ⟨d₂, hd₂_eq⟩ : ∃ d₂, d₂ + 15 + d₁ = d := ⟨d - 15 - d₁, by omega⟩
   let b₁_rem := replicate x1 1 + replicate x4 4
   let c₁_sub := replicate y2 2
   let b₂_rem := replicate (b₁ - 1 - x1) 1 + replicate (b₄ - 5 - x4) 4
   let c₂_sub := replicate (c₂ - 7 - y2) 2
   have hT1 : HMTree d₁ (3 ::ₘ b₁_rem) c₁_sub := by
     apply univ_mTree (3 * kp + 1)
     · simp only [b₁_rem, c₁_sub, card_cons, card_add, card_replicate]
       clear * - hx1_eq hy2_eq; omega
     · exact cons_ne_zero
     · intro h0; have := congrArg Multiset.card h0
       simp only [c₁_sub, card_replicate, card_zero] at this; clear * - this hy2_eq; omega
     · intro x hx; rcases mem_cons.mp hx with rfl | hx'
       · decide
       · simp only [b₁_rem, mem_add, mem_replicate] at hx'
         rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
     · intro y hy; simp only [c₁_sub, mem_replicate] at hy; rcases hy with ⟨_, rfl⟩; decide
     · simp only [b₁_rem, sum_cons, sum_add, sum_replicate, smul_eq_mul]
       clear * - hx1_eq hy2_eq hd₁_eq; omega
     · simp only [c₁_sub, sum_replicate, smul_eq_mul]
       clear * - hd₁_eq; omega
     · have hg : ((3 ::ₘ b₁_rem) + c₁_sub).gcd = 1 :=
         gcd_eq1_23
           (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hy2_eq; omega, rfl⟩)))
           (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       rw [hg, one_mul]; simp only [b₁_rem, c₁_sub, card_cons, card_add, card_replicate]
       clear * - hx1_eq hy2_eq hd₁_eq hx4_b4; omega
   have hT2 : HMTree d₂ (3 ::ₘ b₂_rem) c₂_sub := by
     apply univ_mTree (3 * kq + 1)
     · simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
       clear * - hsum_k hx1_eq hy2_eq hx4_b1 hx4_b3 hx4_b6; omega
     · exact cons_ne_zero
     · intro h0; have := congrArg Multiset.card h0
       simp only [c₂_sub, card_replicate, card_zero] at this; clear * - this hy2_eq hx4_b6; omega
     · intro x hx; rcases mem_cons.mp hx with rfl | hx'
       · decide
       · simp only [b₂_rem, mem_add, mem_replicate] at hx'
         rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
     · intro y hy; simp only [c₂_sub, mem_replicate] at hy; rcases hy with ⟨_, rfl⟩; decide
     · simp only [b₂_rem, sum_cons, sum_add, sum_replicate, smul_eq_mul]
       clear * - hb_sum' hd₁_eq hd₂_eq hx1_eq hy2_eq hx4_b1 hx4_b3; omega
     · simp only [c₂_sub, sum_replicate, smul_eq_mul]
       clear * - hc_sum' hd₁_eq hd₂_eq hy2_eq hx4_b6; omega
     · have hg : ((3 ::ₘ b₂_rem) + c₂_sub).gcd = 1 :=
         gcd_eq1_23
           (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hy2_eq hx4_b6; omega, rfl⟩)))
           (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       rw [hg, one_mul]; simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
       clear * - hsum_k hd hkp_eq hkq_eq hd₁_eq hd₂_eq hx1_eq hy2_eq hx4_b1 hx4_b3 hx4_b5 hx4_b6; omega
   have hfb := glue_2f_f (k₂ := 3 * kp)
     (by simp only [b₁_rem, c₁_sub, card_add, card_replicate]
         clear * - hx1_eq hy2_eq; omega) base_M4 hT1
   have hgl := glue_f_real (k₂ := 3 * kq)
     (by simp only [b₂_rem, c₂_sub, card_add, card_replicate]
         clear * - hsum_k hx1_eq hy2_eq hx4_b1 hx4_b3 hx4_b6; omega) hfb hT2
   apply real_cast (show 15 + d₁ + d₂ = d by clear * - hd₂_eq; omega)
   rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
   · rw [hfx, show 7 + 3 * kp = p by clear * - hkp_eq; omega,
       show 7 + 3 * kq = q by clear * - hkq_eq; omega,
       show 1 + (d₁ - 3 * kp) + (d₂ - 3 * kq) = s by
         clear * - hd hkp_eq hkq_eq hd₁_eq hd₂_eq hy2_eq hx4_b4 hx4_b5; omega]
   · rw [hfy, hb_14]; dsimp only [b₁_rem, b₂_rem]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp; clear * - hx1_eq hx4_b3; omega
     · rcases eq_or_ne t 4 with rfl | h4
       · simp; clear * - hx4_b1; omega
       · simp [h1, h4, Ne.symm h1, Ne.symm h4]
   · rw [hfz, hc_eq]; dsimp only [c₁_sub, c₂_sub]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp
     · rcases eq_or_ne t 2 with rfl | h2
       · simp; clear * - hy2_eq hx4_b6; omega
       · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Part C subcase C2b: `b ⊆ {1, 4}` with `c₁ ≥ 2 ∨ p % 3 ≠ 1 ∨ q % 3 ≠ 1`, via 1D-Helly on `K`
   and digon glue (`w₁ = 3, w₂ = 1`). -/
private lemma h1_eq4_c2b {d p q s b₁ b₄ c₁ c₂ : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hb_14 : b = replicate b₁ 1 + replicate b₄ 4)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hb_card : b.card = b₁ + b₄) (hb_sum' : b₁ + 4 * b₄ = d)
   (hc_card : c.card = c₁ + c₂) (hc_sum' : c₁ + 2 * c₂ = d)
   (hb₁_pos : 1 ≤ b₁) (hb₄_pos : 1 ≤ b₄) (hc₁_pos : 1 ≤ c₁)
   (hones' : 4 ≤ b₁ + c₁) (hbal : 2 * b₄ = b₁ + c₁ + 2 * s)
   (hC2b : ¬(c₁ = 1 ∧ p % 3 = 1 ∧ q % 3 = 1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hchoose : ∃ f₁ f₂, ((f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q)) ∧ (2 ≤ c₁ ∨ f₁ % 3 ≠ 1) := by
   by_cases h : 2 ≤ c₁ ∨ q % 3 ≠ 1
   · exact ⟨q, p, Or.inl ⟨rfl, rfl⟩, h⟩
   · exact ⟨p, q, Or.inr ⟨rfl, rfl⟩, Or.inr (by omega)⟩
 rcases hchoose with ⟨f₁, f₂, horient, hmod⟩
 have hf_bounds : 5 ≤ f₁ ∧ 5 ≤ f₂ ∧ f₁ + f₂ = p + q := by
   rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
 let K_lo := (2 * f₁ - 1 - c₁) / 3
 let K_hi := (2 * f₁ - 3) / 3
 have hK_ord : K_lo ≤ K_hi := by
   clear * - hf_bounds hc₁_pos hmod; dsimp only [K_lo, K_hi]; omega
 have hex_K : ∃ K, K_lo ≤ K ∧ K ≤ K_hi ∧ 2 * f₁ - 3 ≤ 3 * K + c₁ ∧ 3 * K ≤ 2 * f₁ - 3 ∧
     max 0 (max ((K - b₁ + 1) / 2) ((f₁ - 1 - K) / 2)) ≤
     min (b₄ - 1) (min (K / 2) ((f₁ + s - 2 - K) / 2)) := by
   let K_small : ℕ → Prop := fun K => b₄ - 1 < (f₁ - 1 - K) / 2 ∨ K / 2 < (f₁ - 1 - K) / 2
   let K_big : ℕ → Prop := fun K => b₄ - 1 < (K - b₁ + 1) / 2 ∨ (f₁ + s - 2 - K) / 2 < (K - b₁ + 1) / 2
   have hnot_big_lo : ¬ K_big K_lo := by
     dsimp only [K_big, K_lo]; push Not
     refine ⟨by clear * - hf_bounds hd hb_sum' hbal hs2 hc₁_pos hb₁_pos hb₄_pos hones'; omega,
       by clear * - hf_bounds hd hb_sum' hbal hs2 hc₁_pos hb₁_pos hb₄_pos hones'; omega⟩
   have hnot_small_hi : ¬ K_small K_hi := by
     dsimp only [K_small, K_hi]; push Not
     refine ⟨by clear * - hf_bounds hd hb_sum' hbal hs2 hc₁_pos hb₁_pos hb₄_pos hones'; omega,
       by clear * - hf_bounds; omega⟩
   have hno_jump : ∀ K, K_lo ≤ K → K < K_hi → ¬ (K_small K ∧ K_big (K + 1)) := by
     intro K _ _ ⟨hS, hB⟩; dsimp only [K_small, K_big] at hS hB
     clear * - hS hB hs2 hbal hb₁_pos hc₁_pos hones' hf_bounds hd hb_sum'
     rcases hS with hS1 | hS2 <;> rcases hB with hB1 | hB2 <;> omega
   have hex : ∃ K, K_lo ≤ K ∧ K ≤ K_hi ∧ ¬ K_small K ∧ ¬ K_big K := by
     classical
     by_cases h0 : ¬ K_small K_lo
     · exact ⟨K_lo, le_rfl, hK_ord, h0, hnot_big_lo⟩
     · push Not at h0
       rcases exists_max_below (P := K_small) hK_ord h0 with ⟨k, hklo, hkhi, hSk, hnext⟩
       have hlt : k < K_hi := by
         by_contra hge; have heq : k = K_hi := by omega
         subst heq; exact hnot_small_hi hSk
       exact ⟨k + 1, by omega, by omega, hnext hlt, fun hB => hno_jump k hklo hlt ⟨hSk, hB⟩⟩
   rcases hex with ⟨K, hKlo, hKhi, hnotS, hnotB⟩; dsimp only [K_small, K_big] at hnotS hnotB
   push Not at hnotS hnotB; refine ⟨K, hKlo, hKhi, ?_, ?_, ?_⟩
   · clear * - hKlo hf_bounds hc₁_pos hmod; dsimp only [K_lo] at hKlo; omega
   · clear * - hKhi hf_bounds; dsimp only [K_hi] at hKhi; omega
   · simp only [max_le_iff, le_min_iff]
     exact ⟨⟨Nat.zero_le _, hnotB.1, hnotS.1⟩,
       ⟨Nat.zero_le _, by clear * - hb₁_pos; omega, hnotS.2⟩,
       ⟨Nat.zero_le _, hnotB.2, by clear * - hs2; omega⟩⟩
 rcases hex_K with ⟨K, _, _, hy1_le, hy1_ge, hx4_ord⟩
 obtain ⟨x4, hx4_b⟩ : ∃ x4, x4 ≤ b₄ - 1 ∧ 2 * x4 ≤ K ∧ K - b₁ ≤ 2 * x4 ∧
     f₁ ≤ 3 + K + 2 * x4 + 1 - 2 ∧ 3 + K + 2 * x4 ≤ f₁ + s + 1 := by
   let x4_v := max 0 (max ((K - b₁ + 1) / 2) ((f₁ - 1 - K) / 2))
   have hlo1 : (K - b₁ + 1) / 2 ≤ x4_v := le_trans (le_max_left _ _) (le_max_right _ _)
   have hlo2 : (f₁ - 1 - K) / 2 ≤ x4_v := le_trans (le_max_right _ _) (le_max_right _ _)
   have hhi1 : x4_v ≤ b₄ - 1 := le_trans hx4_ord (min_le_left _ _)
   have hhi2 : x4_v ≤ K / 2 := le_trans hx4_ord (le_trans (min_le_right _ _) (min_le_left _ _))
   have hhi3 : x4_v ≤ (f₁ + s - 2 - K) / 2 := le_trans hx4_ord (le_trans (min_le_right _ _) (min_le_right _ _))
   exact ⟨x4_v, hhi1, by omega, by omega, by omega, by omega⟩
 obtain ⟨x1, hx1_eq⟩ : ∃ x1, x1 + 2 * x4 = K := ⟨K - 2 * x4, by omega⟩
 let b₁_rem := replicate x1 1 + replicate x4 4
 let b₂_rem := replicate (b₁ - x1) 1 + replicate (b₄ - 1 - x4) 4
 have hb_sp : b = 4 ::ₘ (b₁_rem + b₂_rem) := by
   rw [hb_14]; dsimp only [b₁_rem, b₂_rem]
   ext t; simp only [count_cons, count_add, count_replicate]
   rcases eq_or_ne t 1 with rfl | h1
   · simp; clear * - hx1_eq hx4_b; omega
   · rcases eq_or_ne t 4 with rfl | h4
     · simp; clear * - hx4_b hb₄_pos; omega
     · simp [h4, Ne.symm h1, Ne.symm h4]
 have hb1p : ∀ x ∈ b₁_rem, 0 < x := fun x hx => by
   simp only [b₁_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
 have hb2p : ∀ x ∈ b₂_rem, 0 < x := fun x hx => by
   simp only [b₂_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
 have hb1c : b₁_rem.card = x1 + x4 := by simp only [b₁_rem, card_add, card_replicate]
 have hb1s : b₁_rem.sum = x1 + 4 * x4 := by
   simp only [b₁_rem, sum_add, sum_replicate, smul_eq_mul]; omega
 exact h1_eq4_glue31 hp5 hpq hd hb_sum hc_sum hcard hc_eq horient hb_sp hb1p hb2p
   (by rw [hb1s]; clear * - hx1_eq hx4_b hf_bounds; omega)
   (by rw [hb1s]; clear * - hx1_eq hx4_b; omega)
   (by rw [hb1c]; clear * - hx1_eq hy1_ge hf_bounds; omega)
   (by rw [hb1c]; clear * - hx1_eq hx4_b hy1_le hf_bounds hc_card hc₁_pos hd hc_sum'; omega)
   (by rw [hb1c, hb1s]; clear * - hx1_eq hy1_le hf_bounds; omega)
   (by rw [hb1c, hb1s]; clear * - hx1_eq hy1_ge hf_bounds; omega)

/-- Part C subcase C3: `c₁ = 1 ∧ b₂ = 0 ∧ b₄ = 1` (`b = {1^{b₁}, 3^{b₃}, 4}`). -/
private lemma h1_eq4_c3 {d p q s b₁ b₃ c₂ : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hb_134 : b = replicate b₁ 1 + replicate b₃ 3 + {4})
   (hc_eq : c = replicate 1 1 + replicate c₂ 2)
   (hb_card : b.card = b₁ + b₃ + 1) (hb_sum' : b₁ + 3 * b₃ + 4 = d)
   (hc_card : c.card = 1 + c₂) (hc_sum' : 1 + 2 * c₂ = d)
   (hb1_ge3 : 3 ≤ b₁) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hb3_eq : b₃ = b₁ + 2 * s - 1 := by omega
 have hb3_ge6 : 6 ≤ b₃ := by omega
 have hc2_ge12 : 12 ≤ c₂ := by omega
 by_cases hp5_eq : p = 5
 · obtain ⟨d₂, hd₂_eq⟩ : ∃ n, n + 15 = d := ⟨d - 15, by omega⟩
   let b₂_rem := replicate (b₁ - 2) 1 + replicate (b₃ - 4) 3
   let c₂_sub := replicate (c₂ - 7) 2
   have hT2 : HMTree d₂ (3 ::ₘ b₂_rem) c₂_sub := by
     apply univ_mTree (q - 10 + 1)
     · simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
       clear * - hcard hb_card hc_card hp5_eq hb1_ge3 hb3_ge6 hc2_ge12; omega
     · exact cons_ne_zero
     · intro h0; have := congrArg Multiset.card h0
       simp only [c₂_sub, card_replicate, card_zero] at this; clear * - this hc2_ge12; omega
     · intro x hx; rcases mem_cons.mp hx with rfl | hx'
       · decide
       · simp only [b₂_rem, mem_add, mem_replicate] at hx'
         rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
     · intro y hy; simp only [c₂_sub, mem_replicate] at hy; rcases hy with ⟨_, rfl⟩; decide
     · simp only [b₂_rem, sum_cons, sum_add, sum_replicate, smul_eq_mul]
       clear * - hb_sum' hd₂_eq hb1_ge3 hb3_ge6; omega
     · simp only [c₂_sub, sum_replicate, smul_eq_mul]
       clear * - hc_sum' hd₂_eq hc2_ge12; omega
     · have hg : ((3 ::ₘ b₂_rem) + c₂_sub).gcd = 1 :=
         gcd_eq1_23
           (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hc2_ge12; omega, rfl⟩)))
           (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       rw [hg, one_mul]; simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
       clear * - hcard hb_card hc_card hd hp5_eq hd₂_eq hs2 hb1_ge3 hb3_ge6 hc2_ge12; omega
   have hgl := glue_f_real (k₂ := q - 10)
     (by simp only [b₂_rem, c₂_sub, card_add, card_replicate]
         clear * - hcard hb_card hc_card hp5_eq hb1_ge3 hb3_ge6 hc2_ge12; omega) base_M4b hT2
   apply real_cast (show 15 + d₂ = d by clear * - hd₂_eq; omega)
   rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
   · rw [hfx, show 10 + (q - 10) = q by clear * - hcard hb_card hc_card hb1_ge3 hb3_ge6 hc2_ge12 hp5_eq; omega,
       show 0 + (d₂ - (q - 10)) = s by clear * - hd hd₂_eq hp5_eq hs2 hcard hb_card hc_card hb1_ge3 hb3_ge6 hc2_ge12; omega, hp5_eq]
   · rw [hfy, hb_134]; dsimp only [b₂_rem]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp; clear * - hb1_ge3; omega
     · rcases eq_or_ne t 3 with rfl | h3
       · simp; clear * - hb3_ge6; omega
       · rcases eq_or_ne t 4 with rfl | h4
         · simp
         · simp [h1, h3, h4, Ne.symm h1, Ne.symm h3]
   · rw [hfz, hc_eq]; dsimp only [c₂_sub]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp
     · rcases eq_or_ne t 2 with rfl | h2
       · simp; clear * - hc2_ge12; omega
       · simp [h1, h2, Ne.symm h1, Ne.symm h2]
 · have hp6 : 6 ≤ p := by omega
   have hq_ge : 2 * q ≤ d - s + (q - p) := by omega
   have hrel : 4 * b₃ = d - 4 + 2 * s - 1 := by omega
   have hq_b3 : q + 3 * s - 2 ≤ 4 * b₃ + (q - p) := by omega
   have hx3_ex : ∃ x3 y1 : ℕ, x3 ≤ b₃ ∧ y1 ≤ 1 ∧ (2 * q - 3 - y1 - 5 * x3) % 3 = 0 ∧
       5 * x3 + y1 ≤ 2 * q - 3 ∧ 2 * q - 3 ≤ 5 * x3 + y1 + 3 * b₁ ∧
       q - 3 + y1 ≤ 4 * x3 ∧ 4 * x3 ≤ q + 3 * s - 3 + y1 := by
     obtain ⟨x3_a, hxa_le1, hxa_le2, hxa_le3, hxa_eq⟩ :
         ∃ x3_a, x3_a ≤ b₃ ∧ 4 * x3_a ≤ q + 3 * s - 2 ∧ 5 * x3_a ≤ 2 * q - 3 ∧
           (x3_a = b₃ ∨ x3_a = (q + 3 * s - 2) / 4 ∨ x3_a = (2 * q - 3) / 5) := by
       let v := min b₃ (min ((q + 3 * s - 2) / 4) ((2 * q - 3) / 5))
       refine ⟨v, min_le_left _ _, ?_, ?_, ?_⟩
       · have := le_trans (min_le_right b₃ (min ((q + 3 * s - 2) / 4) ((2 * q - 3) / 5))) (min_le_left _ _)
         dsimp only [v]; omega
       · have := le_trans (min_le_right b₃ (min ((q + 3 * s - 2) / 4) ((2 * q - 3) / 5))) (min_le_right _ _)
         dsimp only [v]; omega
       · dsimp only [v]
         rcases min_choice b₃ (min ((q + 3 * s - 2) / 4) ((2 * q - 3) / 5)) with h | h
         · exact Or.inl h
         · rcases min_choice ((q + 3 * s - 2) / 4) ((2 * q - 3) / 5) with h' | h'
           · exact Or.inr (Or.inl (h.trans h'))
           · exact Or.inr (Or.inr (h.trans h'))
     have hxa_ge1 : 1 ≤ x3_a := by
       clear * - hxa_eq hb3_ge6 hp6 hpq hs2; rcases hxa_eq with h | h | h <;> omega
     have hxa_lo : q - 2 ≤ 4 * x3_a ∧ 2 * q - 3 ≤ 5 * x3_a + 3 * b₁ := by
       clear * - hxa_eq hp6 hpq hs2 hd hb_sum' hb1_ge3 hb3_eq hb3_ge6 hc_sum' hc2_ge12; rcases hxa_eq with h | h | h <;> omega
     by_cases h0 : (2 * q - 3 - 5 * x3_a) % 3 = 0 ∧ 4 * x3_a ≤ q + 3 * s - 3
     · exact ⟨x3_a, 0, hxa_le1, by decide, by simpa using h0.1,
         by clear * - hxa_le3; omega, by clear * - hxa_lo; omega,
         by clear * - hxa_lo hp6 hpq; omega, by clear * - h0; omega⟩
     · by_cases h1 : (2 * q - 4 - 5 * x3_a) % 3 = 0 ∧ 5 * x3_a + 1 ≤ 2 * q - 3
       · exact ⟨x3_a, 1, hxa_le1, le_rfl, by clear * - h1 hxa_le3; omega, h1.2,
           by clear * - hxa_lo; omega, by clear * - hxa_lo hp6 hpq; omega, by clear * - hxa_le2 hp6 hpq hs2; omega⟩
       · have hmod2 : (2 * q - 3 - 5 * x3_a) % 3 = 2 := by
           clear * - h0 h1 hxa_le2 hxa_le3 hp6 hpq hs2; omega
         have hxa_lo2 : 2 * q - 3 ≤ 5 * (x3_a - 1) + 1 + 3 * b₁ ∧ q - 2 ≤ 4 * (x3_a - 1) := by
           clear * - hxa_eq hxa_le2 hxa_le3 hxa_ge1 hmod2 hp6 hpq hs2 hd hb_sum' hb1_ge3 hb3_eq hb3_ge6 hc_sum' hc2_ge12
           rcases hxa_eq with h | h | h <;> omega
         exact ⟨x3_a - 1, 1, by clear * - hxa_le1; omega, le_rfl,
           by clear * - hmod2 hxa_le3 hxa_ge1; omega,
           by clear * - hxa_le3 hxa_ge1; omega, by clear * - hxa_lo2; omega,
           by clear * - hxa_lo2 hp6 hpq; omega, by clear * - hxa_le2 hxa_ge1 hp6 hpq hs2; omega⟩
   rcases hx3_ex with ⟨x3, y1, hx3_le, hy1_le, hmod3, hx1_nn, hx1_le, hd1_lo, hd1_hi⟩
   obtain ⟨x1, hx1_eq⟩ : ∃ x1, 3 * x1 + 5 * x3 + y1 = 2 * q - 3 :=
     ⟨(2 * q - 3 - y1 - 5 * x3) / 3, by omega⟩
   let b₁_rem := replicate x1 1 + replicate x3 3
   let b₂_rem := replicate (b₁ - x1) 1 + replicate (b₃ - x3) 3
   have hb_sp : b = 4 ::ₘ (b₁_rem + b₂_rem) := by
     rw [hb_134]; dsimp only [b₁_rem, b₂_rem]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp; clear * - hx1_eq hx1_le; omega
     · rcases eq_or_ne t 3 with rfl | h3
       · simp; clear * - hx3_le; omega
       · rcases eq_or_ne t 4 with rfl | h4
         · simp
         · simp [h4, Ne.symm h1, Ne.symm h3]
   have hb1p : ∀ x ∈ b₁_rem, 0 < x := fun x hx => by
     simp only [b₁_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
   have hb2p : ∀ x ∈ b₂_rem, 0 < x := fun x hx => by
     simp only [b₂_rem, mem_add, mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
   have hb1c : b₁_rem.card = x1 + x3 := by simp only [b₁_rem, card_add, card_replicate]
   have hb1s : b₁_rem.sum = x1 + 3 * x3 := by
     simp only [b₁_rem, sum_add, sum_replicate, smul_eq_mul]; omega
   exact h1_eq4_glue31 hp5 hpq hd hb_sum hc_sum hcard hc_eq (Or.inl ⟨rfl, rfl⟩) hb_sp hb1p hb2p
     (by rw [hb1s]; clear * - hx1_eq hd1_lo hp6 hpq; omega)
     (by rw [hb1s]; clear * - hx1_eq hd1_hi hp6 hpq; omega)
     (by rw [hb1c]; clear * - hx1_eq hp6 hpq; omega)
     (by rw [hb1c]; clear * - hx1_eq hd1_hi hy1_le hd hc_sum' hp6 hpq hs2; omega)
     (by rw [hb1c, hb1s]; clear * - hx1_eq hy1_le hp6 hpq; omega)
     (by rw [hb1c, hb1s]; clear * - hx1_eq hy1_le hp6 hpq; omega)

private lemma minSum_eq_take_sum {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·)) (_hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (_hk : k ≤ L.length) : minSum L k = (L.take k).sum := rfl

private lemma maxSum_eq_drop_sum {br : List ℕ} (_hbr_sort : br.Pairwise (· ≤ ·)) (_hbr_pos : ∀ x ∈ br, 1 ≤ x) {k : ℕ} (_hk : k ≤ br.length) : maxSum br k = (br.drop (br.length - k)).sum := rfl

private lemma mn_le_mx_3ones {br : List ℕ} {kp : ℕ}
   (hbr_sort : br.Pairwise (· ≤ ·)) (hbr_pos : ∀ x ∈ br, 1 ≤ x)
   (ht3 : 3 ≤ br.count 1) (hkp2 : 2 ≤ kp) (hkp_lt : kp < br.length)
   (hlast3 : 3 ≤ br[br.length - 1]'(by omega)) :
   minSum br kp ≤ maxSum br (kp - 1) := by
 have ht_bounds := t1_bounds hbr_sort hbr_pos
 have hmn_split : minSum br kp = 2 + ((br.drop 2).take (kp - 2)).sum := by
   have htake2 : br.take 2 = [1, 1] := by
     have h0 := ht_bounds.2.1 2 (by omega); have hlen2 : (br.take 2).length = 2 := by simp only [List.length_take]; omega
     rcases List.length_eq_two.mp hlen2 with ⟨a, b', hab⟩
     have ha : 1 ≤ a := hbr_pos a (List.mem_of_mem_take (by rw [hab]; simp))
     have hb' : 1 ≤ b' := hbr_pos b' (List.mem_of_mem_take (by rw [hab]; simp))
     rw [minSum_eq_take_sum hbr_sort hbr_pos (by omega), hab] at h0; simp at h0
     rw [hab, show a = 1 by omega, show b' = 1 by omega]
   have hsplit : br.take kp = br.take 2 ++ (br.drop 2).take (kp - 2) := by
     rw [← List.take_append_drop 2 (br.take kp), List.take_take, Nat.min_eq_left hkp2, List.drop_take]
   rw [minSum_eq_take_sum hbr_sort hbr_pos (by omega), hsplit, List.sum_append, htake2]; simp
 have hmx_split : maxSum br (kp - 1) =
     ((br.drop (br.length - (kp - 1))).take (kp - 2)).sum + br[br.length - 1]'(by omega) := by
   have hsp : br.drop (br.length - (kp - 1)) =
       (br.drop (br.length - (kp - 1))).take (kp - 2) ++ [br[br.length - 1]'(by omega)] := by
     apply List.ext_getElem (by
       simp only [List.length_drop, List.length_append, List.length_take, List.length_singleton]; omega)
     intro i hi1 hi2
     by_cases hi : i < kp - 2
     · rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop]; omega),
         List.getElem_take]
     · have hie : i = kp - 2 := by simp only [List.length_drop] at hi1; omega
       subst hie; rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop]; omega)]
       simp only [List.getElem_drop, List.length_take, List.length_drop,
         Nat.min_eq_left (by omega : kp - 2 ≤ br.length - (br.length - (kp - 1))),
         Nat.sub_self, List.getElem_cons_zero]
       congr 1; omega
   rw [maxSum_eq_drop_sum hbr_sort hbr_pos (by omega)]
   conv_lhs => rw [hsp]
   rw [List.sum_append, List.sum_singleton]
 have hsum_cmp : ((br.drop 2).take (kp - 2)).sum ≤ ((br.drop (br.length - (kp - 1))).take (kp - 2)).sum := by
   have hlen1 : ((br.drop 2).take (kp - 2)).length = kp - 2 := by
     simp only [List.length_take, List.length_drop]; omega
   have hlen2 : ((br.drop (br.length - (kp - 1))).take (kp - 2)).length = kp - 2 := by
     simp only [List.length_take, List.length_drop]; omega
   have hpw : ∀ (L1 L2 : List ℕ), (hlen : L1.length = L2.length) →
       (∀ i (hi : i < L1.length), L1[i] ≤ L2[i]'(by omega)) → L1.sum ≤ L2.sum := by
     intro L1; induction L1 with
     | nil => intro L2 hlen _; cases L2 with | nil => simp | cons _ _ => simp at hlen
     | cons a t1 ih =>
       intro L2 hlen hle; cases L2 with
       | nil => simp at hlen
       | cons b' t2 =>
         simp only [List.sum_cons]; have h0 : a ≤ b' := hle 0 (by simp)
         have ht := ih t2 (by simpa using hlen) (fun i hi => hle (i + 1) (by simpa using hi)); omega
   apply hpw _ _ (by omega); intro i hi
   rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]; exact get_mono hbr_sort (by omega) (by omega)
 omega

/-- Pure list-splitting core for Part C subcase C1: given sorted `br` with `maxGapOk 2 br`,
   finds a subset split `(s₁, s₂)` in the valid digon window. -/
private lemma eq4_c1_sp {d p q s c₁ c₂ m Sbr t ccard : ℕ} {br : List ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hm : br.length = m) (hSbr : br.sum = Sbr) (ht : br.count 1 = t)
   (hcard_m : m + 1 + ccard = p + q) (hSbr_eq : Sbr + 4 = d)
   (hccard_eq : ccard = c₁ + c₂) (hc2_eq : c₂ = m + 1 + s)
   (hc₁_pos : 1 ≤ c₁) (ht_pos : 1 ≤ t) (hones_t : 4 ≤ t + c₁)
   (ht_lt_m : t < m) (hm_ge3 : 3 ≤ m)
   (hbr_sort : br.Pairwise (· ≤ ·)) (hbr_pos : ∀ x ∈ br, 1 ≤ x)
   (hbr_gap : maxGapOk 2 br) (hbr0 : br[0]'(by omega) = 1)
   (hlast_or : maxGapOk 1 br ∨ 5 ≤ br[m - 1]'(by omega) + min 2 c₁) :
   ∃ kp s₁ s₂,
     max 0 (max (q - (ccard - 1)) ((q - s - c₁) / 2)) ≤ kp ∧
     kp ≤ min m (min (q - 1) ((q - 1) / 2)) ∧
     (br : Multiset ℕ) = s₁ + s₂ ∧ s₁.card = kp ∧
     max (q + 1) (2 * (q - kp) - c₁) - 3 ≤ s₁.sum ∧
     s₁.sum ≤ min (q + s + 1) (2 * (q - kp)) - 3 := by
 have ht_bounds := t1_bounds hbr_sort hbr_pos; dsimp only at ht_bounds; rw [hm, hSbr, ht] at ht_bounds
 let k_lo : ℕ := max 0 (max (q - (ccard - 1)) ((q - s - c₁) / 2))
 let k_hi : ℕ := min m (min (q - 1) ((q - 1) / 2))
 let L : ℕ → ℕ := fun k => max (q + 1) (2 * (q - k) - c₁)
 let U : ℕ → ℕ := fun k => min (q + s + 1) (2 * (q - k))
 let A : ℕ → ℕ := fun k => L k - 3
 let B : ℕ → ℕ := fun k => U k - 3
 have hk_ord : k_lo ≤ k_hi := by
   dsimp only [k_lo, k_hi]; clear * - hp5 hpq hs2 hcard_m hccard_eq hc2_eq hc₁_pos hm_ge3; omega
 have hmax_hi : A k_hi ≤ maxSum br k_hi := by
   by_cases hkm : k_hi = m
   · have hmx_m : maxSum br m = Sbr := by
       rw [maxSum_eq_drop_sum hbr_sort hbr_pos (by omega), hm, Nat.sub_self, List.drop_zero, hSbr]
     rw [hkm, hmx_m]; dsimp only [A, L]; dsimp only [k_hi] at hkm
     clear * - hkm hp5 hpq hs2 hd hcard_m hSbr_eq hccard_eq hc2_eq hc₁_pos; omega
   · have hk_lt : k_hi < m := lt_of_le_of_ne (min_le_left _ _) hkm
     have htail := tail_mx_ge hbr_sort (k := k_hi) (by clear * - hk_lt hm; omega) hbr0; rw [hm, hSbr] at htail
     have hk_eq : k_hi = (q - 1) / 2 := by
       dsimp only [k_hi] at hk_lt ⊢; clear * - hk_lt hp5 hpq; omega
     have h2k : q ≤ 2 * k_hi + 2 := by clear * - hk_eq; omega
     have h2m : 2 * (m - 1) + c₁ + s + 4 = p + q := by
       clear * - hcard_m hccard_eq hc2_eq hm_ge3; omega
     have hbrs : (Sbr - 1) + 5 = p + q + s := by clear * - hd hSbr_eq hp5 hpq hs2; omega
     have hstrict : (m - 1) * (A k_hi - 1) < k_hi * (Sbr - 1) := by
       have hA_le' : (A k_hi - 1) + 3 ≤ q ∨ ((A k_hi - 1) + 2 = q ∧ c₁ = 1 ∧ q % 2 = 0) := by
         dsimp only [A, L]; clear * - hk_eq hp5 hpq hc₁_pos; omega
       rcases hA_le' with hA1 | ⟨hA1, hc1_1, hqev⟩
       · nlinarith only [h2k, h2m, hbrs, hA1, hp5, hpq, hs2, hc₁_pos, hm_ge3]
       · have h2k' : 2 * k_hi + 2 = q := by clear * - hk_eq hqev hp5 hpq; omega
         have hq6 : 6 ≤ q := by clear * - hp5 hpq hqev; omega
         nlinarith only [h2k', h2m, hbrs, hA1, hc1_1, hp5, hpq, hs2, hq6, hm_ge3]
     by_cases hA0 : A k_hi = 0
     · clear * - hA0; omega
     · by_contra hlt
       have hle : maxSum br k_hi ≤ A k_hi - 1 := by clear * - hlt hA0; omega
       nlinarith only [htail, hstrict, hle]
 have hmin_lo : minSum br k_lo ≤ B k_lo := by
   by_cases hkt : k_lo ≤ t
   · rw [ht_bounds.2.1 k_lo hkt]
     dsimp only [B, U]; have := hk_ord; dsimp only [k_hi] at this; clear * - hkt this hp5 hpq hs2; omega
   · have ht_lt : t < k_lo := by clear * - hkt; omega
     have hklo_le_m : k_lo ≤ m := le_trans hk_ord (min_le_left _ _)
     have htb := ht_bounds.2.2 k_lo (by clear * - ht_lt; omega) hklo_le_m
     have hcase : k_lo = q - (ccard - 1) ∨ k_lo = (q - s - c₁) / 2 := by
       dsimp only [k_lo] at ht_lt ⊢; clear * - ht_lt; omega
     have hB_t : t ≤ B k_lo := by
       dsimp only [B, U]; have := hk_ord; dsimp only [k_hi] at this; clear * - ht_lt this hp5 hpq hs2; omega
     have hstrict : (k_lo - t) * (Sbr - t) < (m - t) * (B k_lo + 1 - t) := by
       have hx_pos : 1 ≤ k_lo - t := by clear * - ht_lt; omega
       have hp3 : 2 ≤ p - 3 := by clear * - hp5; omega
       rcases hcase with hk1 | hk2
       · have hmk : m - k_lo = (p - 3) + 1 := by
           clear * - hk1 ht_lt ht_pos hcard_m hccard_eq hc2_eq hm_ge3 hp5 hpq hs2; omega
         have hB_ex : B k_lo = q + s - 2 := by
           dsimp only [B, U]; clear * - hk1 ht_lt ht_pos hcard_m hccard_eq hc2_eq hp5 hpq hs2 hc₁_pos; omega
         have hsp1 : Sbr - t ≤ (B k_lo + 1 - t) + (p - 3) := by
           clear * - hSbr_eq hd hB_ex hp5 hpq hs2 hB_t; omega
         have hsp2 : m - t = (k_lo - t) + (p - 3) + 1 := by
           clear * - hmk ht_lt hklo_le_m; omega
         have hsp3 : (k_lo - t) + (p - 3) + 1 ≤ B k_lo + 1 - t := by
           clear * - hsp2 hcard_m hccard_eq hc2_eq hB_ex hp5 hpq hs2 hB_t ht_lt_m; omega
         nlinarith only [hsp1, hsp2, hsp3, hx_pos, hp3]
       · have hB_ex : B k_lo = q + s - 2 := by
           dsimp only [B, U]; clear * - hk2 ht_lt ht_pos hp5 hpq hs2 hc₁_pos; omega
         have h2mk : (p - 3) + 1 ≤ 2 * (m - k_lo) := by
           clear * - hk2 ht_lt ht_pos hcard_m hccard_eq hc2_eq hm_ge3 hp5 hpq hs2 hc₁_pos; omega
         have h2k_le : 2 * (k_lo - t) + 1 ≤ B k_lo + 1 - t := by
           clear * - hk2 ht_lt hB_ex hs2 hc₁_pos ht_pos; omega
         have hsp1 : Sbr - t = (B k_lo + 1 - t) + (p - 3) := by
           clear * - hSbr_eq hd hB_ex hp5 hpq hs2 hB_t; omega
         have hsp2 : m - t = (k_lo - t) + (m - k_lo) := by
           clear * - ht_lt hklo_le_m; omega
         nlinarith only [h2mk, h2k_le, hsp1, hsp2, hx_pos, hp3]
     by_contra hgt
     have hle : B k_lo + 1 - t ≤ minSum br k_lo - t := by clear * - hgt hB_t; omega
     have hmt_pos : 1 ≤ m - t := by clear * - ht_lt_m; omega
     nlinarith only [htb, hstrict, hle, hmt_pos]
 have hex_kp : ∃ kp, k_lo ≤ kp ∧ kp ≤ k_hi ∧ A kp ≤ maxSum br kp ∧
     (k_lo < kp → maxSum br (kp - 1) < A (kp - 1)) := by
   by_cases h0 : A k_lo ≤ maxSum br k_lo
   · exact ⟨k_lo, le_rfl, hk_ord, h0, by omega⟩
   · rcases exists_max_below (P := fun k => maxSum br k < A k) hk_ord (by clear * - h0; omega)
       with ⟨k0, hk0_lo, hk0_hi, hlt0, hnext0⟩
     have hlt_hi : k0 < k_hi := by
       by_contra hge; have heq : k0 = k_hi := by clear * - hge hk0_hi; omega
       subst heq; clear * - hlt0 hmax_hi; omega
     exact ⟨k0 + 1, by clear * - hk0_lo; omega, by clear * - hlt_hi; omega,
       by have := hnext0 hlt_hi; clear * - this; omega, fun _ => by simpa using hlt0⟩
 rcases hex_kp with ⟨kp, hklo_p, hkhi_p, hmax_p, hmin_prev⟩; have hkp_le_m : kp ≤ m := le_trans hkhi_p (min_le_left _ _)
 have hmin_p : minSum br kp ≤ B kp := by
   by_cases heq : kp = k_lo
   · subst heq; exact hmin_lo
   · have hprev := hmin_prev (by clear * - hklo_p heq; omega)
     have hkp_pos : 1 ≤ kp := by clear * - hklo_p heq; omega
     have hgc := mn_succ_le hbr_sort (k := kp - 1)
       (by clear * - hkp_le_m hkp_pos hm; omega) hbr0
     rw [Nat.sub_add_cancel hkp_pos] at hgc
     have hAB_s1 : A (kp - 1) ≤ B kp + 1 := by
       dsimp only [A, B, L, U]; dsimp only [k_lo, k_hi] at hklo_p hkhi_p
       clear * - hklo_p hkhi_p heq hkp_pos hp5 hpq hs2 hc₁_pos; omega
     by_cases hlt1 : maxSum br (kp - 1) < B kp
     · clear * - hgc hlt1; omega
     · have hmx_eq : maxSum br (kp - 1) = B kp := by clear * - hprev hAB_s1 hlt1; omega
       have hA1_eq : A (kp - 1) = B kp + 1 := by clear * - hprev hAB_s1 hlt1; omega
       by_cases hmin_le : minSum br kp ≤ B kp
       · exact hmin_le
       · exfalso
         have hB_eq : B kp = 2 * (q - kp) - 3 := by
           dsimp only [A, B, L, U] at hA1_eq ⊢; dsimp only [k_lo, k_hi] at hklo_p hkhi_p
           clear * - hA1_eq hklo_p hkhi_p heq hkp_pos hp5 hpq hs2 hc₁_pos; omega
         have hkp_lt_m : kp < m := by
           by_contra hge
           have hkm : kp = m := by clear * - hge hkp_le_m; omega
           have hmx_m : maxSum br (m - 1) = Sbr - 1 := by
             have h1 := mn_add_mx br (k := 1) (by clear * - hm hm_ge3; omega)
             rw [hm, hSbr, ht_bounds.2.1 1 ht_pos] at h1; clear * - h1; omega
           rw [hkm] at hmx_eq; have hB_le : B m ≤ q + s - 2 := by dsimp only [B, U]; clear * - hp5 hpq hs2; omega
           clear * - hmx_eq hmx_m hB_le hSbr_eq hd hp5 hpq hs2; omega
         have hkp_ge2 : 2 ≤ kp := by
           by_contra hlt; have hk1 : kp = 1 := by clear * - hlt hkp_pos; omega
           rw [hk1] at hB_eq hmx_eq
           rw [maxSum_eq_drop_sum hbr_sort hbr_pos (Nat.zero_le _), Nat.sub_zero, List.drop_length] at hmx_eq
           simp only [List.sum_nil] at hmx_eq; clear * - hB_eq hmx_eq hp5 hpq; omega
         have hc1_1 : c₁ = 1 := by
           dsimp only [A, B, L, U] at hA1_eq; dsimp only [k_lo, k_hi] at hklo_p hkhi_p
           clear * - hA1_eq hklo_p hkhi_p heq hkp_pos hp5 hpq hc₁_pos hs2; omega
         have ht_ge3 : 3 ≤ t := by clear * - hones_t hc1_1; omega
         have hlast_ge3 : 3 ≤ br[br.length - 1]'(by omega) := by
           by_contra hlt3
           have hle2 : ∀ x ∈ br, x ≤ 2 := fun x hx => by
             rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
             have := get_mono hbr_sort (show j ≤ br.length - 1 by omega) (by omega)
             omega
           have hsum2 : maxSum br (kp - 1) ≤ 2 * (kp - 1) := by
             have haux : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2) → l.sum ≤ 2 * l.length := by
               intro l; induction l with
               | nil => intro _; simp
               | cons a tl ih =>
                 intro hl; simp only [List.sum_cons, List.length_cons]
                 have := hl a (by simp); have := ih (fun y hy => hl y (by simp [hy])); omega
             have h1 := haux (br.drop (br.length - (kp - 1))) (fun x hx => hle2 x (List.mem_of_mem_drop hx))
             rw [maxSum_eq_drop_sum hbr_sort hbr_pos (by clear * - hkp_le_m hm; omega)]
             have hlen : (br.drop (br.length - (kp - 1))).length = kp - 1 := by
               simp only [List.length_drop]; clear * - hkp_le_m hm; omega
             rw [hlen] at h1; exact h1
           dsimp only [k_hi] at hkhi_p; clear * - hsum2 hmx_eq hB_eq hkhi_p hkp_ge2; omega
         have hle := mn_le_mx_3ones hbr_sort hbr_pos (by omega) hkp_ge2
           (by omega) hlast_ge3
         clear * - hle hmx_eq hmin_le; omega
 have hAB_p : A kp ≤ B kp := by
   dsimp only [A, B, L, U]; dsimp only [k_lo, k_hi] at hklo_p hkhi_p; clear * - hklo_p hkhi_p hp5 hpq hs2 hc₁_pos; omega
 by_cases hstep_p : A kp ≤ minSum br kp ∨ maxSum br kp ≤ B kp ∨ 2 ≤ B kp - A kp + 1
 · rcases ivt_sorted hbr_sort hbr_gap (by clear * - hkp_le_m hm; omega)
       hAB_p hmin_p hmax_p hstep_p with ⟨s₁, s₂, hsp, hsc, hAge, hBle⟩
   exact ⟨kp, s₁, s₂, hklo_p, hkhi_p, hsp, hsc, hAge, hBle⟩
 · push Not at hstep_p
   rcases hstep_p with ⟨hmn_lt, hB_lt, hwid_lt⟩; have hAB_eq : A kp = B kp := by clear * - hAB_p hwid_lt; omega
   have hLU_eq : L kp = U kp := by
     have hA_pos : 1 ≤ A kp := by clear * - hmn_lt; omega
     dsimp only [A, B] at hAB_eq hA_pos; clear * - hAB_eq hA_pos; omega
   rcases hlast_or with hgap1 | hlast_c1
   · rcases ivt_sorted hbr_sort hgap1 (by clear * - hkp_le_m hm; omega)
         hAB_p hmin_p hmax_p (Or.inr (Or.inr (by omega))) with ⟨s₁, s₂, hsp, hsc, hAge, hBle⟩
     exact ⟨kp, s₁, s₂, hklo_p, hkhi_p, hsp, hsc, hAge, hBle⟩
   · have hcases : (L kp = q + 1 ∧ U kp = q + 1) ∨ (L kp = q + s + 1 ∧ U kp = q + s + 1) := by
       dsimp only [L, U] at hLU_eq ⊢; clear * - hLU_eq hs2 hc₁_pos; omega
     rcases hcases with ⟨hLp, hUp⟩ | ⟨hLp, hUp⟩
     · exfalso
       have h2kp : 2 * kp = q - 1 := by
         dsimp only [U] at hUp; dsimp only [k_hi] at hkhi_p; clear * - hUp hkhi_p hp5 hpq hs2; omega
       have hkp_ge2 : 2 ≤ kp := by clear * - h2kp hp5 hpq; omega
       have hklo_lt : k_lo < kp := by
         dsimp only [k_lo]; clear * - h2kp hcard_m hccard_eq hc2_eq hp5 hpq hs2 hc₁_pos; omega
       have hprev := hmin_prev hklo_lt
       have htail := tail_mx_ge hbr_sort (k := kp - 1) (by clear * - hkp_le_m hkp_ge2 hm; omega) hbr0; rw [hm, hSbr] at htail
       by_cases hc1_2 : 2 ≤ c₁
       · have hA1 : A (kp - 1) = q - 2 := by
           dsimp only [A, L]; clear * - h2kp hc1_2 hp5 hpq; omega
         have hstep_mx : maxSum br kp = br[br.length - kp]'(by omega) + maxSum br (kp - 1) := by
           have h := maxSum_succ_eq (L := br) (k := kp - 1) (by clear * - hkp_le_m hkp_ge2 hm; omega)
           have heq : br[br.length - (kp - 1 + 1)]'(by omega) = br[br.length - kp]'(by omega) := by
             congr 1; omega
           rw [heq] at h
           rwa [Nat.sub_add_cancel (by clear * - hkp_ge2; omega : 1 ≤ kp)] at h
         have hB_eq : B kp = 2 * kp - 1 := by
           dsimp only [B]; clear * - hUp h2kp hp5 hpq; omega
         have h_el : 2 ≤ br[br.length - kp]'(by omega) := by
           clear * - hstep_mx hB_lt hB_eq hprev hA1 h2kp; omega
         have h_el1 : 2 ≤ br[br.length - (kp - 1)]'(by omega) :=
           le_trans h_el (get_mono hbr_sort (by omega) (by omega))
         have hlast3 : 3 ≤ br[br.length - 1]'(by omega) := by
           have hlast' : 5 ≤ br[br.length - 1]'(by omega) + min 2 c₁ := by simpa only [hm] using hlast_c1
           clear * - hlast' hc1_2; omega
         have hmx_lb := mx_ge_last hbr_sort (k := kp - 1) (by clear * - hkp_ge2; omega)
           (by clear * - hkp_le_m hm; omega)
         have hmul : (kp - 1 - 1) * 2 ≤ (kp - 1 - 1) * br[br.length - (kp - 1)]'(by omega) :=
           Nat.mul_le_mul_left _ h_el1
         have hlin : (kp - 1 - 1) * 2 + 4 = 2 * kp := by clear * - hkp_ge2; omega
         clear * - hmx_lb hmul hlast3 hprev hA1 h2kp hlin; omega
       · have hc1_1 : c₁ = 1 := by clear * - hc1_2 hc₁_pos; omega
         have hkp_ge3 : 3 ≤ kp := by
           clear * - h2kp hc1_1 hones_t ht_lt_m hcard_m hccard_eq hc2_eq hpq hs2; omega
         have hA1 : A (kp - 1) = q - 1 := by
           dsimp only [A, L]; clear * - h2kp hc1_1 hp5 hpq; omega
         have hmax_le : maxSum br (kp - 1) ≤ 2 * (kp - 1) + 1 := by
           clear * - hprev hA1 h2kp hkp_ge3; omega
         have hbrs : 2 * (m - 1) + 4 ≤ Sbr - 1 := by
           clear * - hSbr_eq hd hcard_m hccard_eq hc2_eq hc1_1 hs2 hm_ge3; omega
         have hm_le : m - 1 ≤ 2 * (kp - 1) + 1 := by
           clear * - h2kp hcard_m hccard_eq hc2_eq hc1_1 hpq hs2 hm_ge3 hkp_ge3; omega
         have hk1_ge2 : 2 ≤ kp - 1 := by clear * - hkp_ge3; omega
         nlinarith only [htail, hmax_le, hbrs, hm_le, hk1_ge2]
     · have h2kp : 2 * kp + s + 1 + c₁ = q := by
         dsimp only [L] at hLp; dsimp only [k_hi] at hkhi_p; clear * - hLp hkhi_p hs2 hc₁_pos hp5 hpq; omega
       obtain ⟨r, hr_eq⟩ : ∃ r, r + kp = m := ⟨m - kp, by clear * - hkp_le_m; omega⟩
       have h2r : 2 * r = p - 1 := by
         clear * - hr_eq h2kp hcard_m hccard_eq hc2_eq hp5 hpq hs2 hc₁_pos; omega
       have hr_ge2 : 2 ≤ r := by clear * - h2r hp5; omega
       have hk1_le_hi : kp + 1 ≤ k_hi := by
         dsimp only [k_hi]; clear * - hr_eq hr_ge2 h2kp hs2 hc₁_pos; omega
       have hL1 : L (kp + 1) = q + s - 1 := by
         dsimp only [L]; clear * - h2kp hs2 hc₁_pos; omega
       have hU1 : U (kp + 1) = q + s - 1 + min 2 c₁ := by
         dsimp only [U]; clear * - h2kp hs2 hc₁_pos; omega
       have hAB1 : A (kp + 1) ≤ B (kp + 1) := by
         dsimp only [A, B]; clear * - hL1 hU1 hp5 hpq hs2; omega
       have hmax1 : A (kp + 1) ≤ maxSum br (kp + 1) := by
         have hstep := maxSum_succ_eq (L := br) (k := kp) (by clear * - hr_eq hr_ge2 hm; omega)
         dsimp only [A] at hmax_p ⊢; clear * - hstep hmax_p hLp hL1; omega
       have hmin1 : minSum br (kp + 1) ≤ B (kp + 1) := by
         by_contra hgt
         push Not at hgt; have hcompl := mn_add_mx br (k := kp + 1) (by clear * - hr_eq hr_ge2 hm; omega)
         rw [hm, hSbr, show m - (kp + 1) = r - 1 by clear * - hr_eq hr_ge2; omega] at hcompl
         have hmx_r1_le : maxSum br (r - 1) + min 2 c₁ ≤ 2 * r := by
           dsimp only [B] at hgt; clear * - hcompl hgt hU1 hSbr_eq hd h2r hp5 hpq hs2 hc₁_pos; omega
         have hidx_ge2 : 2 ≤ br[kp + 1]'(by omega) := by
           by_contra hlt2
           have h1 : br[kp + 1]'(by omega) = 1 := by
             have := hbr_pos _ (List.getElem_mem (show kp + 1 < br.length by omega)); omega
           have hms := mn_eq_self_1 hbr_sort hbr_pos (show kp + 1 < br.length by omega) h1
           dsimp only [B] at hgt; clear * - hms hgt hU1 h2kp hs2 hc₁_pos hp5 hpq; omega
         have hmx_r1_ge := mx_ge_last hbr_sort (k := r - 1)
           (by clear * - hr_ge2; omega) (by clear * - hr_eq hm; omega)
         have hidx_eq : br.length - (r - 1) = kp + 1 := by clear * - hr_eq hr_ge2 hm; omega
         have h_el : 2 ≤ br[br.length - (r - 1)]'(by omega) := by simpa only [hidx_eq] using hidx_ge2
         have hmul : (r - 1 - 1) * 2 ≤ (r - 1 - 1) * br[br.length - (r - 1)]'(by omega) :=
           Nat.mul_le_mul_left _ h_el
         have hlast' : 5 ≤ br[br.length - 1]'(by omega) + min 2 c₁ := by simpa only [hm] using hlast_c1
         have hr2 : (r - 1 - 1) * 2 + 4 = 2 * r := by clear * - hr_ge2; omega
         clear * - hmx_r1_ge hmul hlast' hmx_r1_le hr2; omega
       have hstep1 : A (kp + 1) ≤ minSum br (kp + 1) ∨ maxSum br (kp + 1) ≤ B (kp + 1) ∨
           2 ≤ B (kp + 1) - A (kp + 1) + 1 := by
         right; right; dsimp only [A, B]; clear * - hL1 hU1 hp5 hpq hs2 hc₁_pos; omega
       rcases ivt_sorted hbr_sort hbr_gap (by clear * - hr_eq hr_ge2 hm; omega)
           hAB1 hmin1 hmax1 hstep1 with ⟨s₁, s₂, hsp, hsc, hAge, hBle⟩
       exact ⟨kp + 1, s₁, s₂, by clear * - hklo_p; omega, hk1_le_hi, hsp, hsc, hAge, hBle⟩

/-- Part C subcase C1: general `maxGapOk 2` via Discrete IVT with `w₁ = 3, w₂ = 1`. -/
private lemma h1_eq4_c1 {d p q s b₁ b₂ b₃ b₄ c₁ c₂ : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hb_ge : s + 2 ≤ b.card) (_hbc : b.card ≤ c.card) (hc_le : c.card + 6 ≤ d)
   (hb_pos : ∀ x ∈ b, 0 < x) (h1b : 1 ∈ b) (h4b : 4 ∈ b) (hb_le4 : ∀ x ∈ b, x ≤ 4)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hb₁_def : b₁ = b.count 1) (hb₂_def : b₂ = b.count 2)
   (hb₃_def : b₃ = b.count 3) (hb₄_def : b₄ = b.count 4)
   (hb_card : b.card = b₁ + b₂ + b₃ + b₄) (hb_sum' : b₁ + 2 * b₂ + 3 * b₃ + 4 * b₄ = d)
   (hc_card : c.card = c₁ + c₂) (hc_sum' : c₁ + 2 * c₂ = d)
   (hb₁_pos : 1 ≤ b₁) (hb₄_pos : 1 ≤ b₄) (hc₁_pos : 1 ≤ c₁) (hones' : 4 ≤ b₁ + c₁)
   (hb23_pos : 1 ≤ b₂ + b₃) (hnot_c3 : b₄ = 1 → b₂ = 0 → 2 ≤ c₁) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hc₂_eq : c₂ = b.card + s := by omega
 let b_rem := b.erase 4
 let br : List ℕ := b_rem.sort (· ≤ ·)
 have hbr_coe : (br : Multiset ℕ) = b_rem := Multiset.sort_eq _ _
 have hbr_sort : br.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
 have hbr_pos : ∀ x ∈ br, 1 ≤ x := fun x hx =>
   hb_pos x (mem_of_mem_erase (hbr_coe ▸ mem_coe.mpr hx))
 have hbr_le4 : ∀ x ∈ br, x ≤ 4 := fun x hx =>
   hb_le4 x (mem_of_mem_erase (hbr_coe ▸ mem_coe.mpr hx))
 have h1_br : 1 ∈ br := mem_coe.mp (hbr_coe.symm ▸ (mem_erase_of_ne (by decide)).mpr h1b)
 have hbr_gap : maxGapOk 2 br := by
   by_cases hb2_pos : 1 ≤ b₂
   · have h2_br : 2 ∈ br := mem_coe.mp (hbr_coe.symm ▸
       (mem_erase_of_ne (by decide)).mpr (count_pos.mp (hb₂_def ▸ hb2_pos)))
     exact maxGapOk_of_one_mid_le hbr_sort (w := 4) (by decide) h1_br h2_br (by decide) (by decide) hbr_pos hbr_le4
   · have hb3_pos : 1 ≤ b₃ := by omega
     have h3_br : 3 ∈ br := mem_coe.mp (hbr_coe.symm ▸
       (mem_erase_of_ne (by decide)).mpr (count_pos.mp (hb₃_def ▸ hb3_pos)))
     exact maxGapOk_of_one_mid_le hbr_sort (w := 4) (by decide) h1_br h3_br (by decide) (by decide) hbr_pos hbr_le4
 obtain ⟨m, hm_def⟩ : ∃ m, br.length = m := ⟨_, rfl⟩; obtain ⟨Sbr, hSbr_def⟩ : ∃ Sbr, br.sum = Sbr := ⟨_, rfl⟩
 obtain ⟨t, ht_def⟩ : ∃ t, br.count 1 = t := ⟨_, rfl⟩
 have hb_card_m : b.card = m + 1 := by
   have h1 := congrArg Multiset.card (cons_erase h4b)
   change (4 ::ₘ b_rem).card = b.card at h1
   rw [card_cons, ← hbr_coe, Multiset.coe_card, hm_def] at h1; omega
 have hSbr_eq : Sbr + 4 = d := by
   have h1 := congrArg Multiset.sum (cons_erase h4b)
   change (4 ::ₘ b_rem).sum = b.sum at h1
   rw [sum_cons, ← hbr_coe, Multiset.sum_coe, hSbr_def, hb_sum] at h1; omega
 have ht_eq : t = b₁ := by
   rw [← ht_def, ← Multiset.coe_count, hbr_coe, count_erase_of_ne (by decide), ← hb₁_def]
 have hm_ge3 : 3 ≤ m := by omega
 have ht_lt_m : t < m := by omega
 have hbr0 : br[0]'(by omega) = 1 := by
   rcases List.getElem_of_mem h1_br with ⟨j, hj, hLj⟩; have h1 := get_mono hbr_sort (Nat.zero_le j) hj
   have h2 := hbr_pos _ (List.getElem_mem (by omega : 0 < br.length)); omega
 have hlast_or : maxGapOk 1 br ∨ 5 ≤ br[m - 1]'(by omega) + min 2 c₁ := by
   by_cases hgap1 : maxGapOk 1 br
   · exact Or.inl hgap1
   · right
     by_cases hb4_ge2 : 2 ≤ b₄
     · have h4_br : 4 ∈ br := mem_coe.mp (hbr_coe.symm ▸
         count_pos.mp (by rw [count_erase_self, ← hb₄_def]; omega))
       rcases List.getElem_of_mem h4_br with ⟨j, hj, hLj⟩; have := get_mono hbr_sort (show j ≤ m - 1 by omega) (by omega)
       omega
     · have hb4_1 : b₄ = 1 := by omega
       have hbr_le3 : ∀ x ∈ br, x ≤ 3 := fun x hx => by
         have hx_le := hbr_le4 x hx
         by_contra h4; have hx4 : x = 4 := by omega
         subst hx4; have hcnt : b_rem.count 4 = 0 := by rw [count_erase_self, ← hb₄_def]; omega
         exact absurd (hbr_coe ▸ mem_coe.mpr hx) (count_eq_zero.mp hcnt)
       by_cases hb2_pos : 1 ≤ b₂
       · exfalso; apply hgap1
         have h2_br : 2 ∈ br := mem_coe.mp (hbr_coe.symm ▸
           (mem_erase_of_ne (by decide)).mpr (count_pos.mp (hb₂_def ▸ hb2_pos)))
         exact maxGapOk_of_one_mid_le hbr_sort (w := 3) (by decide) h1_br h2_br (by decide) (by decide) hbr_pos hbr_le3
       · have hc1_ge2 : 2 ≤ c₁ := hnot_c3 hb4_1 (by omega)
         have hb3_pos : 1 ≤ b₃ := by omega
         have h3_br : 3 ∈ br := mem_coe.mp (hbr_coe.symm ▸
           (mem_erase_of_ne (by decide)).mpr (count_pos.mp (hb₃_def ▸ hb3_pos)))
         rcases List.getElem_of_mem h3_br with ⟨j, hj, hLj⟩; have := get_mono hbr_sort (show j ≤ m - 1 by omega) (by omega)
         omega
 rcases eq4_c1_sp hp5 hpq hs2 hd hm_def hSbr_def ht_def
     (by omega) hSbr_eq hc_card (by omega) hc₁_pos (by omega) (by omega) ht_lt_m hm_ge3
     hbr_sort hbr_pos hbr_gap hbr0 hlast_or with ⟨kp, s₁, s₂, hklo, hkhi, hsp, hsc, hAge, hBle⟩
 have hb_sp : b = 4 ::ₘ (s₁ + s₂) := by rw [← hsp, hbr_coe, cons_erase h4b]
 have hb1p : ∀ x ∈ s₁, 0 < x := fun x hx =>
   hbr_pos x (mem_coe.mp (hsp.symm ▸ mem_add.mpr (Or.inl hx)))
 have hb2p : ∀ x ∈ s₂, 0 < x := fun x hx =>
   hbr_pos x (mem_coe.mp (hsp.symm ▸ mem_add.mpr (Or.inr hx)))
 exact h1_eq4_glue31 hp5 hpq hd hb_sum hc_sum hcard hc_eq (Or.inl ⟨rfl, rfl⟩) hb_sp hb1p hb2p
   (by clear * - hAge hp5 hpq; omega)
   (by clear * - hBle hp5 hpq hs2; omega)
   (by rw [hsc]; clear * - hkhi hp5 hpq; omega)
   (by rw [hsc]; clear * - hklo hc_card hc₁_pos hc₂_eq hs2; omega)
   (by rw [hsc]; clear * - hAge hp5 hpq; omega)
   (by rw [hsc]; clear * - hBle hkhi hp5 hpq; omega)

/-- Part C (`max(b) = 4`): dispatches to C2 (`b ⊆ {1, 4}`), C3 (`c₁ = 1 ∧ b₂ = 0 ∧ b₄ = 1`),
   and C1 (general `maxGapOk 2` via Discrete IVT with `w₁ = 3, w₂ = 1`). -/
private lemma h1_eq4 {d p q s : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (hb_ge : s + 2 ≤ b.card) (hbc : b.card ≤ c.card) (hc_le : c.card + 6 ≤ d)
   (hb_pos : ∀ x ∈ b, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y) (hc_le2 : ∀ y ∈ c, y ≤ 2)
   (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hones : 4 ≤ b.count 1 + c.count 1)
   (h4b : 4 ∈ b) (hb_le4 : ∀ x ∈ b, x ≤ 4) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 obtain ⟨b₁, hb₁_def⟩ : ∃ n, n = b.count 1 := ⟨_, rfl⟩; obtain ⟨b₂, hb₂_def⟩ : ∃ n, n = b.count 2 := ⟨_, rfl⟩
 obtain ⟨b₃, hb₃_def⟩ : ∃ n, n = b.count 3 := ⟨_, rfl⟩; obtain ⟨b₄, hb₄_def⟩ : ∃ n, n = b.count 4 := ⟨_, rfl⟩
 obtain ⟨c₁, hc₁_def⟩ : ∃ n, n = c.count 1 := ⟨_, rfl⟩; obtain ⟨c₂, hc₂_def⟩ : ∃ n, n = c.count 2 := ⟨_, rfl⟩
 have hones' : 4 ≤ b₁ + c₁ := by rw [hb₁_def, hc₁_def]; exact hones
 have hb_eq : b = replicate b₁ 1 + replicate b₂ 2 +
     replicate b₃ 3 + replicate b₄ 4 := by
   rw [hb₁_def, hb₂_def, hb₃_def, hb₄_def]; exact ms_eq_1234 hb_pos hb_le4
 have hc_eq : c = replicate c₁ 1 + replicate c₂ 2 := by
   rw [hc₁_def, hc₂_def]; exact ms_eq_12 hc_pos hc_le2
 have hb_card : b.card = b₁ + b₂ + b₃ + b₄ := by rw [hb_eq]; simp
 have hb_sum' : b₁ + 2 * b₂ + 3 * b₃ + 4 * b₄ = d := by
   rw [← hb_sum, hb_eq]; simp only [sum_add, sum_replicate, smul_eq_mul]; omega
 have hc_card : c.card = c₁ + c₂ := by rw [hc_eq]; exact ms12_card c₁ c₂
 have hc_sum' : c₁ + 2 * c₂ = d := by rw [← hc_sum, hc_eq]; exact (ms12_sum c₁ c₂).symm
 have hb₁_pos : 1 ≤ b₁ := by rw [hb₁_def]; exact count_pos.mpr h1b
 have hb₄_pos : 1 ≤ b₄ := by rw [hb₄_def]; exact count_pos.mpr h4b
 have hc₁_pos : 1 ≤ c₁ := by rw [hc₁_def]; exact count_pos.mpr h1c
 by_cases hC2 : b₂ = 0 ∧ b₃ = 0
 · rcases hC2 with ⟨hb2_0, hb3_0⟩
   have hb_14 : b = replicate b₁ 1 + replicate b₄ 4 := by
     rw [hb_eq, hb2_0, hb3_0]; simp
   have hbal : 2 * b₄ = b₁ + c₁ + 2 * s := by omega
   by_cases hC2a : c₁ = 1 ∧ p % 3 = 1 ∧ q % 3 = 1
   · rcases hC2a with ⟨hc1_1, hp3, hq3⟩
     exact h1_eq4_c2a hp5 hpq hs2 hd hb_14 (hc1_1 ▸ hc_eq)
       (by omega) (by omega) (by omega) (by omega) (by omega) hp3 hq3
   · exact h1_eq4_c2b hp5 hpq hs2 hd hb_sum hc_sum hcard hb_14 hc_eq
       (by omega) (by omega) hc_card hc_sum' hb₁_pos hb₄_pos hc₁_pos hones' hbal hC2a
 · have hb23_pos : 1 ≤ b₂ + b₃ := by omega
   by_cases hC3 : c₁ = 1 ∧ b₂ = 0 ∧ b₄ = 1
   · rcases hC3 with ⟨hc1_1, hb2_0, hb4_1⟩
     have hb_134 : b = replicate b₁ 1 + replicate b₃ 3 + {4} := by
       rw [hb_eq, hb2_0, hb4_1]; simp
     exact h1_eq4_c3 hp5 hpq hs2 hd hb_sum hc_sum hcard hb_134 (hc1_1 ▸ hc_eq)
       (by omega) (by omega) (by omega) (by omega) (by omega)
   · have hnot_c3 : b₄ = 1 → b₂ = 0 → 2 ≤ c₁ := by omega
     exact h1_eq4_c1 hp5 hpq hs2 hd hb_sum hc_sum hcard hb_ge hbc hc_le
       hb_pos h1b h4b hb_le4 hc_eq hb₁_def hb₂_def hb₃_def hb₄_def hb_card hb_sum'
       hc_card hc_sum' hb₁_pos hb₄_pos hc₁_pos hones' hb23_pos hnot_c3

/-- 2-glue helper onto `base_M3` for Part D subcase D3. -/
private lemma eq3_d3_g2 {d p q s b₁ b₂ b₃ c₁ c₂ B1 B2 B3 C1 C2 Btot Ctot
   f₁ f₂ kb S x1 x2 x3 : ℕ} {b c : Multiset ℕ}
   (hp6 : 6 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_eq : b = replicate b₁ 1 + replicate b₂ 2 + replicate b₃ 3)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hb_sum' : b₁ + 2 * b₂ + 3 * b₃ = d) (hc_sum' : c₁ + 2 * c₂ = d)
   (hB1_def : B1 = b₁) (hB2_def : B2 = b₂) (hB3_def : B3 + 4 = b₃)
   (hC1_def : C1 + 1 = c₁) (hC2_def : C2 + 5 = c₂)
   (hBtot_def : Btot = B1 + B2 + B3) (hCtot_def : Ctot = C1 + C2)
   (htot : Btot + Ctot + 10 = p + q)
   (hor : (f₁ = p ∧ f₂ = q) ∨ (f₁ = q ∧ f₂ = p))
   (hkb1 : 1 ≤ kb) (_hkbB : kb ≤ Btot) (hkbk1 : kb ≤ f₁ - 5) (hkcC : f₁ - 5 - kb + 1 ≤ Ctot)
   (hS_lo : f₁ - 5 ≤ S) (hS_hi : S ≤ f₁ - 5 + s)
   (hS_c1 : 1 + (f₁ - 5 - kb) ≤ S) (hS_c2 : S ≤ 1 + (f₁ - 5 - kb) + C2)
   (hS_y1lo : 1 + 2 * (f₁ - 5 - kb) ≤ S + C1) (hS_y1hi : S ≤ 1 + 2 * (f₁ - 5 - kb))
   (hx1 : x1 ≤ B1) (hx2 : x2 ≤ B2) (hx3 : x3 ≤ B3)
   (hxc : x1 + x2 + x3 = kb) (hxs : x1 + 2 * x2 + 3 * x3 = S)
   (hgcd2 : x1 < B1 ∨ x3 < B3 ∨ 1 + 2 * (f₁ - 5 - kb) - S < C1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hf_eq : f₁ + f₂ = p + q ∧ 6 ≤ f₁ ∧ 6 ≤ f₂ := by
   clear * - hor hp6 hpq; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
 obtain ⟨k1, hk1_def⟩ : ∃ n, n + 5 = f₁ := ⟨f₁ - 5, by clear * - hf_eq; omega⟩
 obtain ⟨k2, hk2_def⟩ : ∃ n, n + 5 = f₂ := ⟨f₂ - 5, by clear * - hf_eq; omega⟩
 obtain ⟨kc, hkc_def⟩ : ∃ n, n + kb = k1 := ⟨k1 - kb, by clear * - hkbk1 hk1_def; omega⟩
 have hkcC' : kc + 1 ≤ Ctot := by clear * - hkcC hk1_def hkc_def; omega
 have hS_lo' : k1 ≤ S := by clear * - hS_lo hk1_def; omega
 have hS_hi' : S ≤ k1 + s := by clear * - hS_hi hk1_def; omega
 have hS_c1' : 1 + kc ≤ S := by clear * - hS_c1 hk1_def hkc_def; omega
 have hS_c2' : S ≤ 1 + kc + C2 := by clear * - hS_c2 hk1_def hkc_def; omega
 have hS_y1lo' : 1 + 2 * kc ≤ S + C1 := by clear * - hS_y1lo hk1_def hkc_def; omega
 have hS_y1hi' : S ≤ 1 + 2 * kc := by clear * - hS_y1hi hk1_def hkc_def; omega
 have hgcd2' : x1 < B1 ∨ x3 < B3 ∨ 1 + 2 * kc < S + C1 := by
   rcases hgcd2 with h | h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (by clear * - h hk1_def hkc_def hS_y1hi'; omega))
 clear hkbk1 hkcC hS_lo hS_hi hS_c1 hS_c2 hS_y1lo hS_y1hi hgcd2
 obtain ⟨y1, hy1_def⟩ : ∃ n, n + S = 1 + 2 * kc := ⟨1 + 2 * kc - S, by clear * - hS_y1hi'; omega⟩
 obtain ⟨y2, hy2_def⟩ : ∃ n, n + 1 + kc = S := ⟨S - 1 - kc, by clear * - hS_c1'; omega⟩
 obtain ⟨d₁, hd₁_def⟩ : ∃ n, n = S := ⟨_, rfl⟩
 obtain ⟨d₂, hd₂_def⟩ : ∃ n, n + 10 + d₁ = d :=
   ⟨d - 10 - d₁, by clear * - hd hf_eq hk1_def hS_hi' hd₁_def; omega⟩
 obtain ⟨rx1, hrx1⟩ : ∃ n, n + x1 = B1 := ⟨B1 - x1, by clear * - hx1; omega⟩
 obtain ⟨rx2, hrx2⟩ : ∃ n, n + x2 = B2 := ⟨B2 - x2, by clear * - hx2; omega⟩
 obtain ⟨rx3, hrx3⟩ : ∃ n, n + x3 = B3 := ⟨B3 - x3, by clear * - hx3; omega⟩
 obtain ⟨ry1, hry1⟩ : ∃ n, n + y1 = C1 := ⟨C1 - y1, by clear * - hS_y1lo' hy1_def; omega⟩
 obtain ⟨ry2, hry2⟩ : ∃ n, n + y2 = C2 := ⟨C2 - y2, by clear * - hS_c2' hy2_def; omega⟩
 let b₁_sub := replicate x1 1 + replicate x2 2 + replicate x3 3
 let c₁_rem := replicate y1 1 + replicate y2 2
 let b₂_rem := replicate rx1 1 + replicate rx2 2 + replicate rx3 3
 let c₂_sub := replicate ry1 1 + replicate ry2 2
 have hT1 : HMTree d₁ (1 ::ₘ c₁_rem) b₁_sub := by
   apply univ_mTree (k1 + 1)
   · simp only [c₁_rem, b₁_sub, card_cons, card_add, card_replicate]
     clear * - hy1_def hy2_def hkc_def hxc; omega
   · exact cons_ne_zero
   · intro h0; have := congrArg Multiset.card h0
     simp only [b₁_sub, card_add, card_replicate, card_zero] at this; clear * - this hxc hkb1; omega
   · intro x hx; rcases mem_cons.mp hx with rfl | hx'
     · decide
     · exact ms12_pos x hx'
   · exact ms123_pos
   · simp only [c₁_rem, sum_cons, sum_add, sum_replicate, smul_eq_mul]
     clear * - hy1_def hy2_def hd₁_def; omega
   · simp only [b₁_sub, sum_add, sum_replicate, smul_eq_mul]
     clear * - hxs hd₁_def; omega
   · have hg : ((1 ::ₘ c₁_rem) + b₁_sub).gcd = 1 :=
       gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     rw [hg, one_mul]; simp only [c₁_rem, b₁_sub, card_cons, card_add, card_replicate]
     clear * - hy1_def hy2_def hkc_def hxc hd₁_def hS_lo'; omega
 have hT2 : HMTree d₂ (2 ::ₘ b₂_rem) c₂_sub := by
   apply univ_mTree (k2 + 1)
   · simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
     clear * - hrx1 hrx2 hrx3 hry1 hry2 hBtot_def hCtot_def htot hf_eq hk1_def hk2_def hxc hy1_def hy2_def hkc_def; omega
   · exact cons_ne_zero
   · intro h0; have := congrArg Multiset.card h0
     simp only [c₂_sub, card_add, card_replicate, card_zero] at this
     clear * - this hry1 hry2 hCtot_def hkcC' hy1_def hy2_def; omega
   · intro x hx; rcases mem_cons.mp hx with rfl | hx'
     · decide
     · exact ms123_pos x hx'
   · exact ms12_pos
   · simp only [b₂_rem, sum_cons, sum_add, sum_replicate, smul_eq_mul]
     clear * - hrx1 hrx2 hrx3 hB1_def hB2_def hB3_def hb_sum' hxs hd₁_def hd₂_def; omega
   · simp only [c₂_sub, sum_add, sum_replicate, smul_eq_mul]
     clear * - hry1 hry2 hC1_def hC2_def hc_sum' hy1_def hy2_def hd₁_def hd₂_def; omega
   · have hg : ((2 ::ₘ b₂_rem) + c₂_sub).gcd = 1 := by
       rcases hgcd2' with hx1lt | hx3lt | hy1lt
       · exact gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_of_mem
           (mem_add.mpr (Or.inl (mem_add.mpr (Or.inl
             (mem_replicate.mpr ⟨by clear * - hx1lt hrx1; omega, rfl⟩))))))))
       · exact gcd_eq1_23
           (mem_add.mpr (Or.inl (mem_cons_self _ _)))
           (mem_add.mpr (Or.inl (mem_cons_of_mem
             (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hx3lt hrx3; omega, rfl⟩))))))
       · exact gcd_eq1_1 (mem_add.mpr (Or.inr
           (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hy1lt hy1_def hry1; omega, rfl⟩)))))
     rw [hg, one_mul]; simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]
     clear * - hrx1 hrx2 hrx3 hry1 hry2 hBtot_def hCtot_def htot hf_eq hk1_def hk2_def hxc hy1_def hy2_def hkc_def hd₁_def hd₂_def hd hS_hi'; omega
 have hfb := glue_2fbc_fb (k₂ := k1)
   (by simp only [c₁_rem, b₁_sub, card_add, card_replicate]
       clear * - hy1_def hy2_def hkc_def hxc; omega) base_M3 hT1
 have hgl := glue_f_real (k₂ := k2)
   (by simp only [b₂_rem, c₂_sub, card_add, card_replicate]
       clear * - hrx1 hrx2 hrx3 hry1 hry2 hBtot_def hCtot_def htot hf_eq hk1_def hk2_def hxc hy1_def hy2_def hkc_def; omega) hfb hT2
 apply real_cast (show 10 + d₁ + d₂ = d by clear * - hd₂_def; omega)
 rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
 · rw [hfx, show 5 + k1 = f₁ by clear * - hk1_def; omega,
     show 5 + k2 = f₂ by clear * - hk2_def; omega,
     show 0 + (d₁ - k1) + (d₂ - k2) = s by
       clear * - hd hf_eq hk1_def hk2_def hd₁_def hd₂_def hS_lo' hS_hi'; omega]
   rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   · exact rfl
   · exact cons_swap _ _ _
 · rw [hfy, hb_eq]; dsimp only [b₁_sub, b₂_rem]
   ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
   rcases eq_or_ne t 1 with rfl | h1
   · simp; clear * - hrx1 hB1_def; omega
   · rcases eq_or_ne t 2 with rfl | h2
     · simp; clear * - hrx2 hB2_def; omega
     · rcases eq_or_ne t 3 with rfl | h3
       · simp; clear * - hrx3 hB3_def; omega
       · simp [h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
 · rw [hfz, hc_eq]; dsimp only [c₁_rem, c₂_sub]
   ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
   rcases eq_or_ne t 1 with rfl | h1
   · simp; clear * - hry1 hC1_def; omega
   · rcases eq_or_ne t 2 with rfl | h2
     · simp; clear * - hry2 hC2_def; omega
     · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- 1D-Helly lemma on `kb` for orientation `(p, q)` in Part D subcase D3. -/
private lemma eq3_d3_hl {d p q s B1 B2 B3 C1 C2 Btot Ctot : ℕ}
   (hp6 : 6 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hB1_pos : 1 ≤ B1) (hB3_ge4 : 4 ≤ B3) (hC2_ge6 : 6 ≤ C2)
   (hBtot : Btot = B1 + B2 + B3) (hCtot : Ctot = C1 + C2)
   (htot : Btot + Ctot + 10 = p + q)
   (hBsum : B1 + 2 * B2 + 3 * B3 + 12 = d)
   (hC2_eq : C2 + 1 = Btot + s) (hB1C1 : 3 ≤ B1 + C1)
   (hB3_eq : B3 + 3 = B1 + C1 + 2 * s) :
   let k1p := p - 5
   let kb_lo_p := max 1 (k1p + 1 - Ctot)
   let kb_hi_p := min Btot k1p
   let S_lo_p := fun kb => max k1p (max (1 + 2 * (k1p - kb) - C1) (1 + (k1p - kb)))
   let S_hi_p := fun kb => min (k1p + s) (min (1 + 2 * (k1p - kb)) (1 + (k1p - kb) + C2))
   ∃ kmin kmax : ℕ, kb_lo_p ≤ kmin ∧ kmin ≤ kmax ∧ kmax ≤ kb_hi_p ∧
     (∀ kb, kmin ≤ kb → kb ≤ kmax →
       max (S_lo_p kb) (minSum3 B1 B2 B3 kb) ≤ min (S_hi_p kb) (maxSum3 B1 B2 B3 kb) ∧
       k1p ≤ 1 + 2 * (k1p - kb) ∧ 1 + 2 * (k1p - kb) ≤ k1p + s + C1) ∧
     (kmin = kb_lo_p ∨ (k1p + s + C1 < 1 + 2 * (k1p - (kmin - 1)) ∨ maxSum3 B1 B2 B3 (kmin - 1) < S_lo_p (kmin - 1))) ∧
     (kmax = kb_hi_p ∨ (1 + 2 * (k1p - (kmax + 1)) < k1p ∨ 1 + (k1p - (kmax + 1)) + C2 < k1p ∨
       S_hi_p (kmax + 1) < minSum3 B1 B2 B3 (kmax + 1))) := by
 dsimp only; obtain ⟨k1p, hk1p⟩ : ∃ n, n + 5 = p := ⟨p - 5, by clear * - hp6; omega⟩
 have hk1_sub : p - 5 = k1p := by clear * - hk1p; omega
 rw [hk1_sub]
 let kb_lo_p := max 1 (k1p + 1 - Ctot)
 let kb_hi_p := min Btot k1p
 let S_lo_p := fun kb => max k1p (max (1 + 2 * (k1p - kb) - C1) (1 + (k1p - kb)))
 let S_hi_p := fun kb => min (k1p + s) (min (1 + 2 * (k1p - kb)) (1 + (k1p - kb) + C2))
 let TS : ℕ → Prop := fun kb => k1p + s + C1 < 1 + 2 * (k1p - kb) ∨ maxSum3 B1 B2 B3 kb < S_lo_p kb
 let TB : ℕ → Prop := fun kb => 1 + 2 * (k1p - kb) < k1p ∨ 1 + (k1p - kb) + C2 < k1p ∨ S_hi_p kb < minSum3 B1 B2 B3 kb
 have hk1p_pos : 1 ≤ k1p := by clear * - hp6 hk1p; omega
 have h2k1p_le : 2 * k1p + s ≤ B1 + 2 * B2 + 3 * B3 + 2 := by
   clear * - hpq hd hk1p hBsum; omega
 have hk_ord : kb_lo_p ≤ kb_hi_p := by
   dsimp only [kb_lo_p, kb_hi_p]; clear * - hk1p_pos hB1_pos hB3_ge4 hBtot hCtot hC2_ge6 htot hk1p hpq; omega
 have hnot_TB_lo : ¬ TB kb_lo_p := by
   dsimp only [TB, S_hi_p, minSum3, kb_lo_p]; push Not
   refine ⟨by clear * - hk1p_pos hC2_ge6 hCtot hC2_eq hBtot hB1_pos hB3_ge4 hs2 htot hk1p hpq; omega,
     by clear * - hk1p_pos hC2_ge6 hCtot hC2_eq hs2 htot hk1p hpq; omega, ?_⟩
   simp only [max_le_iff, le_min_iff]
   exact ⟨⟨by clear * - hk1p_pos hs2 hCtot hC2_ge6 hC2_eq htot hk1p hpq hBtot; omega,
       by clear * - hk1p_pos hs2 hCtot hC2_ge6 hC2_eq hB1_pos hBtot hB3_ge4 htot hk1p hpq; omega,
       by clear * - hk1p_pos hs2 hCtot hC2_ge6 hC2_eq hB1_pos hBtot hB3_ge4 htot hk1p hpq; omega⟩,
     ⟨by clear * - hk1p_pos hs2 hCtot hC2_ge6 hBtot htot hk1p hpq hC2_eq; omega,
       by clear * - hk1p_pos hs2 hCtot hC2_ge6 hBtot htot hk1p hpq hC2_eq hB1_pos; omega,
       by clear * - hk1p_pos hs2 hCtot hC2_ge6 hBtot htot hk1p hpq hC2_eq hB1_pos hB3_ge4; omega⟩,
     ⟨by clear * - hk1p_pos hs2 hCtot hC2_ge6 hBtot htot hk1p hpq hC2_eq; omega,
       by clear * - hk1p_pos hs2 hCtot hC2_ge6 hBtot htot hk1p hpq hC2_eq hB1_pos; omega,
       by clear * - hk1p_pos hs2 hCtot hC2_ge6 hBtot htot hk1p hpq hC2_eq hB1_pos hB3_ge4; omega⟩⟩
 have hnot_TS_hi : ¬ TS kb_hi_p := by
   dsimp only [TS, S_lo_p, maxSum3, kb_hi_p]; push Not
   refine ⟨by clear * - hk1p_pos hs2 hBtot hB1_pos hB3_ge4 hCtot htot hk1p hpq hC2_eq; omega, ?_⟩
   simp only [max_le_iff, le_min_iff]
   exact ⟨⟨by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega,
       by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega,
       by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega⟩,
     ⟨by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega,
       by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega,
       by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega⟩,
     ⟨by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega,
       by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega,
       by clear * - hk1p_pos hBtot hB1_pos hB3_ge4 h2k1p_le hs2 hB3_eq; omega⟩⟩
 have hTS_anti : ∀ a b, a ≤ b → b ≤ kb_hi_p → TS b → TS a := by
   intro a b hab hbh hTb; dsimp only [TS] at hTb ⊢; rcases hTb with h1 | h2
   · left; clear * - hab h1; omega
   · right
     have hmx : maxSum3 B1 B2 B3 a ≤ maxSum3 B1 B2 B3 b := by
       simp only [maxSum3, le_min_iff]
       exact ⟨le_trans (min_le_left _ _) (by clear * - hab; omega),
         le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by clear * - hab; omega),
         le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by clear * - hab; omega)⟩
     have hS : S_lo_p b ≤ S_lo_p a := by
       dsimp only [S_lo_p]; simp only [max_le_iff]
       exact ⟨le_max_left _ _,
         le_trans (by clear * - hab; omega : 1 + 2 * (k1p - b) - C1 ≤ 1 + 2 * (k1p - a) - C1)
           (le_trans (le_max_left _ _) (le_max_right _ _)),
         le_trans (by clear * - hab; omega : 1 + (k1p - b) ≤ 1 + (k1p - a))
           (le_trans (le_max_right _ _) (le_max_right _ _))⟩
     clear * - h2 hmx hS; omega
 have hTB_mono : ∀ a b, kb_lo_p ≤ a → a ≤ b → b ≤ kb_hi_p → TB a → TB b := by
   intro a b _ hab _ hTa; dsimp only [TB] at hTa ⊢; rcases hTa with h1 | h2 | h3
   · left; clear * - hab h1; omega
   · right; left; clear * - hab h2; omega
   · right; right
     have hmn : minSum3 B1 B2 B3 a ≤ minSum3 B1 B2 B3 b := by
       simp only [minSum3, max_le_iff]
       exact ⟨le_trans (by clear * - hab; omega) (le_max_left _ _),
         le_trans (by clear * - hab; omega) (le_trans (le_max_left _ _) (le_max_right _ _)),
         le_trans (by clear * - hab; omega) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
     have hS : S_hi_p b ≤ S_hi_p a := by
       dsimp only [S_hi_p]; simp only [le_min_iff]
       exact ⟨min_le_left _ _,
         le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by clear * - hab; omega),
         le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by clear * - hab; omega)⟩
     clear * - h3 hmn hS; omega
 have hno_jump : ∀ kb, kb_lo_p ≤ kb → kb < kb_hi_p → ¬ (TS kb ∧ TB (kb + 1)) := by
   intro kb hlo hlt ⟨hS, hB⟩; have hkb1 : 1 ≤ kb := le_trans (le_max_left _ _) hlo
   have hkb_lt_B : kb < Btot := lt_of_lt_of_le hlt (min_le_left _ _)
   have hkb_lt_k1 : kb < k1p := lt_of_lt_of_le hlt (min_le_right _ _)
   by_cases hS1 : k1p + s + C1 < 1 + 2 * (k1p - kb)
   · dsimp only [TB] at hB
     rcases hB with hB1 | hB2 | hB3
     · clear * - hS1 hB1 hs2 hkb_lt_k1; omega
     · clear * - hB2 hkb_lt_B hC2_eq hs2 hkb_lt_k1; omega
     · have hShi_ge : k1p + s - 1 ≤ S_hi_p (kb + 1) := by
         dsimp only [S_hi_p]; simp only [le_min_iff]
         exact ⟨by clear * - hs2; omega, by clear * - hS1 hkb_lt_k1; omega,
           by clear * - hkb_lt_B hC2_eq hkb_lt_k1; omega⟩
       have hmn_le : minSum3 B1 B2 B3 (kb + 1) ≤ k1p + s - 1 := by
         simp only [minSum3, max_le_iff]
         exact ⟨by clear * - hkb_lt_k1 hs2; omega,
           by clear * - hS1 hkb_lt_k1 hB1_pos hs2; omega,
           by clear * - hS1 hkb_lt_k1 hB1_pos hs2 hB3_eq h2k1p_le hBtot; omega⟩
       clear * - hB3 hShi_ge hmn_le; omega
   · have hS2 : maxSum3 B1 B2 B3 kb < S_lo_p kb := hS.resolve_left hS1
     have hSlo_le : S_lo_p kb ≤ k1p + s := by
       dsimp only [S_lo_p]; simp only [max_le_iff]
       exact ⟨by clear * - hs2; omega, by clear * - hS1; omega, by clear * - hs2 hkb1 hkb_lt_k1; omega⟩
     by_cases hB1 : 1 + 2 * (k1p - (kb + 1)) < k1p
     · have hSlo_le_mx : S_lo_p kb ≤ maxSum3 B1 B2 B3 kb := by
         have hSlo_ub : S_lo_p kb ≤ max k1p (1 + 2 * (k1p - kb)) := by
           dsimp only [S_lo_p]; simp only [max_le_iff]
           exact ⟨le_max_left _ _, le_trans (by omega) (le_max_right _ _),
             le_trans (by clear * - hkb_lt_k1; omega) (le_max_right _ _)⟩
         have hmx_ge : max k1p (1 + 2 * (k1p - kb)) ≤ maxSum3 B1 B2 B3 kb := by
           simp only [maxSum3, max_le_iff, le_min_iff]
           exact ⟨⟨by clear * - hB1 hkb1 hkb_lt_k1; omega, by clear * - hB1 hkb1 hkb_lt_k1; omega⟩,
             ⟨by clear * - hB1 hB3_ge4 hkb1 hkb_lt_k1; omega, by clear * - hB1 hB3_ge4 hkb1 hkb_lt_k1; omega⟩,
             ⟨by clear * - hB1 hB3_ge4 hB3_eq h2k1p_le hs2 hkb1 hkb_lt_k1; omega,
               by clear * - hB1 hB3_ge4 hB3_eq h2k1p_le hs2 hkb1 hkb_lt_k1; omega⟩⟩
         exact le_trans hSlo_ub hmx_ge
       clear * - hS2 hSlo_le_mx; omega
     · by_cases hB2 : 1 + (k1p - (kb + 1)) + C2 < k1p
       · clear * - hB2 hkb_lt_B hC2_eq hs2 hkb_lt_k1; omega
       · have hB3 : S_hi_p (kb + 1) < minSum3 B1 B2 B3 (kb + 1) :=
           (hB.resolve_left hB1).resolve_left hB2
         have hkb_lt2 : kb + 2 ≤ Btot := by
           by_contra hge
           have hkb_eq : kb + 1 = Btot := by clear * - hge hkb_lt_B; omega
           have hmx_ge : k1p + s ≤ maxSum3 B1 B2 B3 kb := by
             simp only [maxSum3, le_min_iff]
             exact ⟨by clear * - hkb_eq hkb_lt_k1 hBtot hB3_ge4 hB1_pos h2k1p_le hs2; omega,
               by clear * - hkb_eq hkb_lt_k1 hBtot hB3_ge4 hB1_pos h2k1p_le hs2; omega,
               by clear * - hkb_eq hkb_lt_k1 hBtot hB3_ge4 hB1_pos h2k1p_le hs2; omega⟩
           clear * - hS2 hSlo_le hmx_ge; omega
         by_cases hC1_2 : 2 ≤ C1
         · have hS_cmp : S_lo_p kb ≤ S_hi_p (kb + 1) := by
             dsimp only [S_lo_p, S_hi_p]; simp only [max_le_iff, le_min_iff]
             exact ⟨⟨by clear * - hs2; omega, by clear * - hS1; omega, by clear * - hs2 hkb1 hkb_lt_k1; omega⟩,
               ⟨by clear * - hB1; omega, by clear * - hC1_2 hkb_lt_k1; omega, by clear * - hkb1 hkb_lt_k1 hB1; omega⟩,
               ⟨by clear * - hB2; omega, by clear * - hkb_lt_B hC2_eq hS1 hs2 hkb_lt_k1; omega,
                 by clear * - hC2_ge6 hkb_lt_k1; omega⟩⟩
           have hmn_mx : minSum3 B1 B2 B3 (kb + 1) ≤ maxSum3 B1 B2 B3 kb + 1 := by
             simp only [minSum3, maxSum3]
             have h1 : kb + 1 ≤ 3 * kb + 1 ∧ kb + 1 ≤ 2 * kb + B3 + 1 ∧ kb + 1 ≤ kb + B2 + 2 * B3 + 1 := by
               clear * - hkb1 hB3_ge4; omega
             have h2 : 2 * (kb + 1) - B1 ≤ 3 * kb + 1 ∧ 2 * (kb + 1) - B1 ≤ 2 * kb + B3 + 1 ∧
                 2 * (kb + 1) - B1 ≤ kb + B2 + 2 * B3 + 1 := by
               clear * - hkb1 hB1_pos hB3_ge4 hkb_lt2 hBtot; omega
             have h3 : 3 * (kb + 1) - 2 * B1 - B2 ≤ 3 * kb + 1 ∧ 3 * (kb + 1) - 2 * B1 - B2 ≤ 2 * kb + B3 + 1 ∧
                 3 * (kb + 1) - 2 * B1 - B2 ≤ kb + B2 + 2 * B3 + 1 := by
               clear * - hkb1 hB1_pos hB3_ge4 hkb_lt2 hBtot; omega
             clear * - h1 h2 h3; omega
           clear * - hS2 hB3 hS_cmp hmn_mx; omega
         · have hB1_ge2 : 2 ≤ B1 := by clear * - hC1_2 hB1C1; omega
           have hS_cmp : S_lo_p kb ≤ S_hi_p (kb + 1) + 2 := by
             dsimp only [S_lo_p, S_hi_p]
             have h1 : k1p ≤ k1p + s + 2 ∧ k1p ≤ 1 + 2 * (k1p - (kb + 1)) + 2 ∧
                 k1p ≤ 1 + (k1p - (kb + 1)) + C2 + 2 := by
               clear * - hs2 hB1 hB2; omega
             have h2 : 1 + 2 * (k1p - kb) - C1 ≤ k1p + s + 2 ∧
                 1 + 2 * (k1p - kb) - C1 ≤ 1 + 2 * (k1p - (kb + 1)) + 2 ∧
                 1 + 2 * (k1p - kb) - C1 ≤ 1 + (k1p - (kb + 1)) + C2 + 2 := by
               clear * - hS1 hkb_lt_k1 hkb_lt_B hC2_eq hs2; omega
             have h3 : 1 + (k1p - kb) ≤ k1p + s + 2 ∧
                 1 + (k1p - kb) ≤ 1 + 2 * (k1p - (kb + 1)) + 2 ∧
                 1 + (k1p - kb) ≤ 1 + (k1p - (kb + 1)) + C2 + 2 := by
               clear * - hs2 hkb1 hkb_lt_k1 hC2_ge6; omega
             clear * - h1 h2 h3; omega
           have hmn_mx : minSum3 B1 B2 B3 (kb + 1) + 1 ≤ maxSum3 B1 B2 B3 kb := by
             simp only [minSum3, maxSum3]
             have h1 : kb + 1 + 1 ≤ 3 * kb ∧ kb + 1 + 1 ≤ 2 * kb + B3 ∧ kb + 1 + 1 ≤ kb + B2 + 2 * B3 := by
               clear * - hkb1 hB3_ge4; omega
             have h2 : 2 * (kb + 1) - B1 + 1 ≤ 3 * kb ∧ 2 * (kb + 1) - B1 + 1 ≤ 2 * kb + B3 ∧
                 2 * (kb + 1) - B1 + 1 ≤ kb + B2 + 2 * B3 := by
               clear * - hkb1 hB1_ge2 hB3_ge4 hkb_lt2 hBtot; omega
             have h3 : 3 * (kb + 1) - 2 * B1 - B2 + 1 ≤ 3 * kb ∧ 3 * (kb + 1) - 2 * B1 - B2 + 1 ≤ 2 * kb + B3 ∧
                 3 * (kb + 1) - 2 * B1 - B2 + 1 ≤ kb + B2 + 2 * B3 := by
               clear * - hkb1 hB1_ge2 hB3_ge4 hkb_lt2 hBtot; omega
             clear * - h1 h2 h3; omega
           clear * - hS2 hB3 hS_cmp hmn_mx; omega
 have hex_min : ∃ kmin, kb_lo_p ≤ kmin ∧ kmin ≤ kb_hi_p ∧ ¬ TS kmin ∧ (kmin = kb_lo_p ∨ TS (kmin - 1)) := by
   classical
   by_cases h0 : ¬ TS kb_lo_p
   · exact ⟨kb_lo_p, le_rfl, hk_ord, h0, Or.inl rfl⟩
   · push Not at h0
     rcases exists_max_below (P := TS) hk_ord h0 with ⟨k, hklo, hkhi, hTk, hnext⟩
     have hlt : k < kb_hi_p := by
       by_contra hge; have heq : k = kb_hi_p := by omega
       subst heq; exact hnot_TS_hi hTk
     exact ⟨k + 1, by omega, by omega, hnext hlt, Or.inr (by simpa using hTk)⟩
 have hex_max : ∃ kmax, kb_lo_p ≤ kmax ∧ kmax ≤ kb_hi_p ∧ ¬ TB kmax ∧ (kmax = kb_hi_p ∨ TB (kmax + 1)) := by
   classical
   rcases exists_max_below (P := fun k => ¬ TB k) hk_ord hnot_TB_lo with ⟨k, hklo, hkhi, hnk, hnext⟩
   refine ⟨k, hklo, hkhi, hnk, ?_⟩
   by_cases heq : k = kb_hi_p
   · exact Or.inl heq
   · right; have := hnext (by omega); exact not_not.mp this
 rcases hex_min with ⟨kmin, hmin_lo, hmin_hi, hnotS_min, hmin_edge⟩
 rcases hex_max with ⟨kmax, hmax_lo, hmax_hi, hnotB_max, hmax_edge⟩
 have hmin_le_max : kmin ≤ kmax := by
   by_contra hgt
   have h1 : TB kmin := hTB_mono (kmax + 1) kmin (by omega) (by omega) hmin_hi
     (hmax_edge.resolve_left (by omega))
   have h2 : TS (kmin - 1) := hmin_edge.resolve_left (by omega)
   have h3 : kb_lo_p ≤ kmin - 1 := by
     rcases hmin_edge with rfl | _
     · exact absurd h1 hnot_TB_lo
     · omega
   exact hno_jump (kmin - 1) h3 (by omega) ⟨h2, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ kmin)] using h1⟩
 refine ⟨kmin, kmax, hmin_lo, hmin_le_max, hmax_hi, ?_, hmin_edge, hmax_edge⟩; intro kb h1 h2
 have hnotS : ¬ TS kb := fun h => hnotS_min (hTS_anti kmin kb h1 (le_trans h2 hmax_hi) h)
 have hnotB : ¬ TB kb := fun h => hnotB_max (hTB_mono kb kmax (le_trans hmin_lo h1) h2 hmax_hi h)
 dsimp only [TS, TB] at hnotS hnotB; push Not at hnotS hnotB; refine ⟨?_, hnotB.1, hnotS.1⟩
 have hSlo_le_Shi : S_lo_p kb ≤ S_hi_p kb := by
   dsimp only [S_lo_p, S_hi_p]; simp only [max_le_iff, le_min_iff]
   have hkb1 : 1 ≤ kb := le_trans (le_max_left _ _) (le_trans hmin_lo h1)
   have hkbC : k1p + 1 - Ctot ≤ kb := le_trans (le_max_right _ _) (le_trans hmin_lo h1)
   have hkbk : kb ≤ k1p := le_trans h2 (le_trans hmax_hi (min_le_right _ _))
   have hnotS1 := hnotS.1; have hnotB1 := hnotB.1; have hnotB2 := hnotB.2.1
   exact ⟨⟨by clear * - hs2; omega, by clear * - hnotS1; omega, by clear * - hs2 hkb1 hkbk; omega⟩,
     ⟨by clear * - hnotB1; omega, by omega, by clear * - hkbk; omega⟩,
     ⟨by clear * - hnotB2; omega, by clear * - hkbC hCtot hkbk; omega, by clear * - hC2_ge6; omega⟩⟩
 have hmn_le_mx : minSum3 B1 B2 B3 kb ≤ maxSum3 B1 B2 B3 kb := by
   simp only [minSum3, maxSum3, max_le_iff, le_min_iff]
   have hkbB : kb ≤ Btot := le_trans h2 (le_trans hmax_hi (min_le_left _ _))
   exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
     ⟨by clear * - hBtot hkbB; omega, by clear * - hBtot hkbB; omega, by clear * - hBtot hkbB; omega⟩⟩
 exact max_le (le_min hSlo_le_Shi hnotS.2) (le_min hnotB.2.2 hmn_le_mx)

/-- Part D subcase D3 with `b₂ = 0` (`B2 = 0`): resolves parity via `(p, q)` or direct `kbq` on `(q, p)`. -/
private lemma h1_eq3_d3_b20 {d p q s b₁ b₃ c₁ c₂ B1 B3 C1 C2 Btot Ctot : ℕ} {b c : Multiset ℕ}
   (hp6 : 6 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_eq : b = replicate b₁ 1 + replicate 0 2 + replicate b₃ 3)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hb_sum' : b₁ + 2 * 0 + 3 * b₃ = d) (hc_sum' : c₁ + 2 * c₂ = d)
   (hB1_def : B1 = b₁) (hB3_def : B3 + 4 = b₃)
   (hC1_def : C1 + 1 = c₁) (hC2_def : C2 + 5 = c₂)
   (hBtot_def : Btot = B1 + 0 + B3) (hCtot_def : Ctot = C1 + C2)
   (hB1_pos : 1 ≤ B1) (hB3_ge4 : 4 ≤ B3) (hC2_ge6 : 6 ≤ C2)
   (htot : Btot + Ctot + 10 = p + q)
   (hBsum : B1 + 2 * 0 + 3 * B3 + 12 = d)
   (hC2_eq : C2 + 1 = Btot + s) (hB1C1 : 3 ≤ B1 + C1)
   (hB3_eq : B3 + 3 = B1 + C1 + 2 * s)
   (hnot_p8 : p = 8 → c₁ = 1 → 0 = 0 → False) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hhelly_p := eq3_d3_hl (d := d) (p := p) (q := q) (s := s)
   (B1 := B1) (B2 := 0) (B3 := B3) (C1 := C1) (C2 := C2) (Btot := Btot) (Ctot := Ctot)
   hp6 hpq hs2 hd hB1_pos hB3_ge4 hC2_ge6 hBtot_def hCtot_def htot hBsum hC2_eq hB1C1 hB3_eq
 dsimp only at hhelly_p
 let k1p := p - 5
 let kb_lo_p := max 1 (k1p + 1 - Ctot)
 let kb_hi_p := min Btot k1p
 let S_lo_p := fun kb => max k1p (max (1 + 2 * (k1p - kb) - C1) (1 + (k1p - kb)))
 let S_hi_p := fun kb => min (k1p + s) (min (1 + 2 * (k1p - kb)) (1 + (k1p - kb) + C2))
 have hmn_even : ∀ kb, kb ≤ Btot → (minSum3 B1 0 B3 kb - kb) % 2 = 0 := by
   intro kb _; simp only [minSum3]; clear * -; omega
 have hmx_even : ∀ kb, kb ≤ Btot → (maxSum3 B1 0 B3 kb - kb) % 2 = 0 := by
   intro kb _; simp only [maxSum3]; clear * -; omega
 have hmn_ge_kb : ∀ kb, kb ≤ minSum3 B1 0 B3 kb := fun kb => by simp only [minSum3]; exact le_max_left _ _
 have htry_kb : ∀ f₁ f₂ kb : ℕ, ((f₁ = p ∧ f₂ = q) ∨ (f₁ = q ∧ f₂ = p)) →
     let k1 := f₁ - 5
     let S_lo := max k1 (max (1 + 2 * (k1 - kb) - C1) (1 + (k1 - kb)))
     let S_hi := min (k1 + s) (min (1 + 2 * (k1 - kb)) (1 + (k1 - kb) + C2))
     let lo := max S_lo (minSum3 B1 0 B3 kb)
     let hi := min S_hi (maxSum3 B1 0 B3 kb)
     1 ≤ kb → kb ≤ Btot → kb ≤ k1 → k1 - kb + 1 ≤ Ctot →
     (kb < Btot ∨ 8 ≤ f₂) →
     lo ≤ hi → (lo < hi ∨ (lo - kb) % 2 = 0) →
     ∃ x y z : Perm (Fin d),
       fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
       fullCycleType y = b ∧ fullCycleType z = c ∧
       x * y * z = 1 ∧ Transitive x y z := by
   intro f₁ f₂ kb hor k1 S_lo S_hi lo hi hkb1 hkbB hkbk1 hkcC hkb_or hlohi hpar
   have hf_eq : f₁ + f₂ = p + q ∧ 6 ≤ f₁ ∧ 6 ≤ f₂ := by
     clear * - hor hp6 hpq; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
   let S := if (lo - kb) % 2 = 0 then lo else lo + 1
   have hS_in : lo ≤ S ∧ S ≤ hi ∧ (S - kb) % 2 = 0 := by
     dsimp only [S]; clear * - hlohi hpar; split_ifs <;> omega
   have hkb_lt_B : kb < Btot := by
     rcases hkb_or with hlt | hf2_8
     · exact hlt
     · by_contra hge
       have hkb_eq : kb = Btot := by clear * - hge hkbB; omega
       have hS_eq : S = B1 + 3 * B3 := by
         have h1 : minSum3 B1 0 B3 Btot = B1 + 3 * B3 := by
           simp only [minSum3]; clear * - hBtot_def; omega
         have h2 : maxSum3 B1 0 B3 Btot = B1 + 3 * B3 := by
           simp only [maxSum3]; clear * - hBtot_def; omega
         have hlo_ge : minSum3 B1 0 B3 kb ≤ S := le_trans (le_max_right _ _) hS_in.1
         have hhi_le : S ≤ maxSum3 B1 0 B3 kb := le_trans hS_in.2.1 (min_le_right _ _)
         rw [hkb_eq, h1] at hlo_ge; rw [hkb_eq, h2] at hhi_le; clear * - hlo_ge hhi_le; omega
       have hS_le : S ≤ k1 + s := le_trans hS_in.2.1 (le_trans (min_le_left _ _) (min_le_left _ _))
       clear * - hS_eq hS_le hBsum hd hf_eq hf2_8; dsimp only [k1] at hS_le; omega
   rcases ex_sp123 (m1 := B1) (m2 := 0) (m3 := B3) (k := kb) (S := S)
     (by clear * - hkbB hBtot_def; omega) (le_trans (le_max_right _ _) hS_in.1)
     (le_trans hS_in.2.1 (min_le_right _ _)) (fun _ => hS_in.2.2)
     with ⟨x1, x2, x3, hx1, hx2, hx3, hxc, hxs⟩
   have hgcd : x1 < B1 ∨ x3 < B3 ∨ 1 + 2 * (f₁ - 5 - kb) - S < C1 := by
     by_cases h1 : x1 < B1
     · exact Or.inl h1
     · exact Or.inr (Or.inl (by clear * - h1 hx1 hxc hx2 hkb_lt_B hBtot_def; omega))
   have hS_lo_le : S_lo ≤ S := le_trans (le_max_left _ _) hS_in.1
   have hS_le_hi : S ≤ S_hi := le_trans hS_in.2.1 (min_le_left _ _); dsimp only [S_lo, S_hi] at hS_lo_le hS_le_hi
   simp only [max_le_iff, le_min_iff] at hS_lo_le hS_le_hi; exact eq3_d3_g2 hp6 hpq hs2 hd hb_eq hc_eq hb_sum' hc_sum'
     hB1_def rfl hB3_def hC1_def hC2_def hBtot_def hCtot_def htot hor hkb1 hkbB hkbk1 hkcC
     hS_lo_le.1 hS_le_hi.1 hS_lo_le.2.2 hS_le_hi.2.2 (by clear * - hS_lo_le; omega) hS_le_hi.2.1
     hx1 hx2 hx3 hxc hxs hgcd
 rcases hhelly_p with ⟨kmin_p, kmax_p, hlo_p, hle_p, hhi_p, hval_p, hedge_min_p, hedge_max_p⟩
 let lo_p := fun kb => max (S_lo_p kb) (minSum3 B1 0 B3 kb)
 let hi_p := fun kb => min (S_hi_p kb) (maxSum3 B1 0 B3 kb)
 have hq_ge8 : 8 ≤ q := by clear * - htot hBtot_def hCtot_def hB1_pos hB3_ge4 hC2_ge6 hpq; omega
 have htight_odd : ∀ kb, kb ≤ Btot → lo_p kb = hi_p kb → (lo_p kb - kb) % 2 ≠ 0 →
     S_lo_p kb = S_hi_p kb ∧ minSum3 B1 0 B3 kb < S_lo_p kb ∧ S_hi_p kb < maxSum3 B1 0 B3 kb ∧
     (S_lo_p kb - kb) % 2 = 1 := by
   intro kb hkbB heq hodd; have hmn_le : minSum3 B1 0 B3 kb ≤ lo_p kb := le_max_right _ _
   have hmx_ge : hi_p kb ≤ maxSum3 B1 0 B3 kb := min_le_right _ _
   have hmn_lt : minSum3 B1 0 B3 kb < lo_p kb := by
     have hev := hmn_even kb hkbB
     by_contra hge
     have h1 : minSum3 B1 0 B3 kb = lo_p kb := by clear * - hge hmn_le; omega
     rw [← h1] at hodd; clear * - hev hodd; omega
   have hmx_gt : hi_p kb < maxSum3 B1 0 B3 kb := by
     have hev := hmx_even kb hkbB
     by_contra hge
     have h1 : hi_p kb = maxSum3 B1 0 B3 kb := by clear * - hge hmx_ge; omega
     rw [heq, h1] at hodd; clear * - hev hodd; omega
   dsimp only [lo_p, hi_p] at heq hmn_lt hmx_gt hodd; clear * - heq hmn_lt hmx_gt hodd; omega
 by_cases hp_ok1 : lo_p kmin_p < hi_p kmin_p ∨ (lo_p kmin_p - kmin_p) % 2 = 0
 · have hv := hval_p kmin_p le_rfl hle_p
   have hkb1 : 1 ≤ kmin_p := le_trans (le_max_left _ _) hlo_p
   have hkbB : kmin_p ≤ Btot := le_trans hle_p (le_trans hhi_p (min_le_left _ _))
   have hkbk1 : kmin_p ≤ k1p := le_trans hle_p (le_trans hhi_p (min_le_right _ _))
   have hkbC : k1p - kmin_p + 1 ≤ Ctot := by
     have h1 : k1p + 1 - Ctot ≤ kmin_p := le_trans (le_max_right _ _) hlo_p; clear * - h1 hkbk1; omega
   exact htry_kb p q kmin_p (Or.inl ⟨rfl, rfl⟩) hkb1 hkbB hkbk1 hkbC (Or.inr hq_ge8) hv.1 hp_ok1
 · by_cases hp_lt : kmin_p < kmax_p
   · by_cases hp_ok2 : lo_p (kmin_p + 1) < hi_p (kmin_p + 1) ∨
         (lo_p (kmin_p + 1) - (kmin_p + 1)) % 2 = 0
     · have hle1 : kmin_p + 1 ≤ kmax_p := by clear * - hp_lt; omega
       have hv := hval_p (kmin_p + 1) (Nat.le_succ _) hle1; have hkb1 : 1 ≤ kmin_p + 1 := Nat.succ_le_succ (Nat.zero_le _)
       have hkbB : kmin_p + 1 ≤ Btot := le_trans hle1 (le_trans hhi_p (min_le_left _ _))
       have hkbk1 : kmin_p + 1 ≤ k1p := le_trans hle1 (le_trans hhi_p (min_le_right _ _))
       have hkbC : k1p - (kmin_p + 1) + 1 ≤ Ctot := by
         have h1 : k1p + 1 - Ctot ≤ kmin_p := le_trans (le_max_right _ _) hlo_p; clear * - h1 hkbk1; omega
       exact htry_kb p q (kmin_p + 1) (Or.inl ⟨rfl, rfl⟩) hkb1 hkbB hkbk1 hkbC (Or.inr hq_ge8) hv.1 hp_ok2
     · exfalso
       push Not at hp_ok1 hp_ok2; have hle1 : kmin_p + 1 ≤ kmax_p := by clear * - hp_lt; omega
       have hv0 := hval_p kmin_p le_rfl hle_p; have hv1 := hval_p (kmin_p + 1) (Nat.le_succ _) hle1
       have hkb0B : kmin_p ≤ Btot := le_trans hle_p (le_trans hhi_p (min_le_left _ _))
       have hkb1B : kmin_p + 1 ≤ Btot := le_trans hle1 (le_trans hhi_p (min_le_left _ _))
       have ht0 := htight_odd kmin_p hkb0B (le_antisymm hv0.1 hp_ok1.1) hp_ok1.2
       have ht1 := htight_odd (kmin_p + 1) hkb1B (le_antisymm hv1.1 hp_ok2.1) hp_ok2.2; have hS0 := ht0.1; have hS1 := ht1.1
       have hodd0 := ht0.2.2.2; have hodd1 := ht1.2.2.2
       have hS0_gt : kmin_p < S_lo_p kmin_p := lt_of_le_of_lt (hmn_ge_kb kmin_p) ht0.2.1
       have hS1_gt : kmin_p + 1 < S_lo_p (kmin_p + 1) := lt_of_le_of_lt (hmn_ge_kb (kmin_p + 1)) ht1.2.1
       have hkb1_k1 : kmin_p + 1 ≤ k1p := le_trans hle1 (le_trans hhi_p (min_le_right _ _))
       dsimp only [S_lo_p, S_hi_p] at hS0 hS1 hodd0 hodd1 hS0_gt hS1_gt
       clear * - hS0 hS1 hodd0 hodd1 hS0_gt hS1_gt hkb1B hC2_eq hkb1_k1 hs2 hC2_ge6; omega
   · have hkm_eq : kmin_p = kmax_p := by clear * - hle_p hp_lt; omega
     push Not at hp_ok1; have hv_p := hval_p kmin_p le_rfl hle_p
     have hkbB : kmin_p ≤ Btot := le_trans hle_p (le_trans hhi_p (min_le_left _ _))
     have hkb1 : 1 ≤ kmin_p := le_trans (le_max_left _ _) hlo_p
     have hkbk1 : kmin_p ≤ k1p := le_trans hle_p (le_trans hhi_p (min_le_right _ _))
     have htp := htight_odd kmin_p hkbB (le_antisymm hv_p.1 hp_ok1.1) hp_ok1.2
     have hSp_eq : S_lo_p kmin_p = S_hi_p kmin_p := htp.1; have hmn_lt_S : minSum3 B1 0 B3 kmin_p < S_lo_p kmin_p := htp.2.1
     have hS_lt_mx : S_hi_p kmin_p < maxSum3 B1 0 B3 kmin_p := htp.2.2.1
     have hS_odd : (S_lo_p kmin_p - kmin_p) % 2 = 1 := htp.2.2.2
     have hS_gt_kb : kmin_p < S_lo_p kmin_p := lt_of_le_of_lt (hmn_ge_kb kmin_p) hmn_lt_S
     have hd_b20 : d = 4 * B1 + 3 * C1 + 6 * s + 3 := by
       clear * - hBsum hB3_eq; omega
     have h2k1_le : 2 * k1p ≤ 4 * B1 + 3 * C1 + 5 * s - 7 := by
       dsimp only [k1p]; clear * - hp6 hpq hd hd_b20; omega
     rw [← hkm_eq] at hedge_max_p
     by_cases hC1_0 : C1 = 0
     · have hS_val : S_lo_p kmin_p = 1 + 2 * (k1p - kmin_p) := by
         dsimp only [S_lo_p, S_hi_p] at hSp_eq ⊢; clear * - hSp_eq hC1_0; omega
       have hS_range : k1p ≤ 1 + 2 * (k1p - kmin_p) ∧ 1 + 2 * (k1p - kmin_p) ≤ k1p + s := by
         have := hv_p.2; clear * - this hC1_0; omega
       have hkmin_ev : kmin_p % 2 = 0 := by clear * - hS_val hS_odd hkbk1; omega
       have hkmin_ge2 : 2 ≤ kmin_p := by clear * - hkb1 hkmin_ev; omega
       have hS_gt_k1 : k1p + 1 ≤ 1 + 2 * (k1p - kmin_p) := by
         by_contra hlt
         have hSk1 : 1 + 2 * (k1p - kmin_p) = k1p := by clear * - hlt hS_range; omega
         have hne_lo : kmin_p ≠ kb_lo_p := by
           dsimp only [kb_lo_p, k1p]; clear * - hkmin_ge2 htot hCtot_def hC2_eq hp6 hpq hs2; omega
         have hedge := hedge_min_p.resolve_left hne_lo
         have hnot1 : ¬ (k1p + s + C1 < 1 + 2 * (k1p - (kmin_p - 1))) := by
           clear * - hSk1 hkbk1 hkmin_ge2 hs2; omega
         have hmx_lt : maxSum3 B1 0 B3 (kmin_p - 1) < S_lo_p (kmin_p - 1) := hedge.resolve_left hnot1
         have hSlo_prev : S_lo_p (kmin_p - 1) = k1p + 2 := by
           dsimp only [S_lo_p]; clear * - hSk1 hkbk1 hkmin_ge2 hC1_0; omega
         rw [hSlo_prev] at hmx_lt; simp only [maxSum3, min_lt_iff] at hmx_lt; rcases hmx_lt with h1 | h2 | h3
         · have : p = 8 := by dsimp only [k1p] at *; clear * - h1 hSk1 hkmin_ev hkmin_ge2 hp6; omega
           exact hnot_p8 this (by clear * - hC1_def hC1_0; omega) rfl
         · clear * - h2 hSk1 hB3_ge4 hkmin_ge2; omega
         · clear * - h3 hSk1 h2k1_le hB3_eq hC1_0 hs2 hB1C1 hkmin_ge2; omega
       have hmn3_le : minSum3 B1 0 B3 kmin_p + 3 ≤ 1 + 2 * (k1p - kmin_p) := by
         have hm1 : kmin_p + 3 ≤ 1 + 2 * (k1p - kmin_p) := by
           clear * - hS_gt_k1 hkmin_ge2 hkbk1; omega
         have hm2 : 2 * kmin_p - B1 + 3 ≤ 1 + 2 * (k1p - kmin_p) := by
           clear * - hS_gt_k1 hB1C1 hC1_0 hkbk1 hkmin_ge2; omega
         have hm3 : 3 * kmin_p - 2 * B1 + 3 ≤ 1 + 2 * (k1p - kmin_p) := by
           have hne_lo : kmin_p ≠ kb_lo_p := by
             dsimp only [kb_lo_p, k1p]; clear * - hkmin_ge2 htot hCtot_def hC2_eq hp6 hpq hs2; omega
           have hedge := hedge_min_p.resolve_left hne_lo; rcases hedge with h1 | h2
           · clear * - h1 h2k1_le hC1_0 hB1C1 hs2 hkbk1 hkmin_ge2; omega
           · have hSlo_prev : S_lo_p (kmin_p - 1) = 1 + 2 * (k1p - (kmin_p - 1)) := by
               dsimp only [S_lo_p]; clear * - hS_range hC1_0 hkbk1 hkmin_ge2; omega
             change maxSum3 B1 0 B3 (kmin_p - 1) < S_lo_p (kmin_p - 1) at h2
             rw [hSlo_prev] at h2; simp only [maxSum3, min_lt_iff] at h2; rcases h2 with h2a | h2b | h2c
             · clear * - h2a hkmin_ev hB1C1 hC1_0 hkbk1 hkmin_ge2; omega
             · clear * - h2b h2k1_le hB3_eq hC1_0 hB1C1 hs2 hkbk1 hkmin_ge2; omega
             · clear * - h2c h2k1_le hB3_eq hC1_0 hB1C1 hs2 hkbk1 hkmin_ge2; omega
         simp only [minSum3]; clear * - hm1 hm2 hm3; omega
       let k1q := q - 5
       let kbq := Btot - kmin_p
       let Sq := 1 + 2 * (k1q - kbq)
       have h2Btot : 2 * Btot = k1p + k1q + 1 - s := by
         dsimp only [k1p, k1q]; clear * - htot hCtot_def hC1_0 hC2_eq hp6 hpq; omega
       have hBsum0 : B1 + 3 * B3 = k1p + k1q + s - 2 := by
         dsimp only [k1p, k1q]; clear * - hBsum hd hp6 hpq; omega
       have hSq_sum : Sq + (1 + 2 * (k1p - kmin_p)) = k1p + k1q + s + 1 := by
         dsimp only [Sq, kbq, k1p, k1q]; clear * - h2Btot hkbB hkbk1 hkb1 hp6 hpq hs2 hS_gt_k1; omega
       have hmn_compl : minSum3 B1 0 B3 kbq + maxSum3 B1 0 B3 kmin_p = B1 + 3 * B3 := by
         dsimp only [kbq]; simp only [minSum3, maxSum3]; clear * - hkbB hBtot_def; omega
       have hmx_compl : maxSum3 B1 0 B3 kbq + minSum3 B1 0 B3 kmin_p = B1 + 3 * B3 := by
         dsimp only [kbq]; simp only [minSum3, maxSum3]; clear * - hkbB hBtot_def; omega
       have hkbq_lo : 1 ≤ kbq := by
         dsimp only [kbq]; clear * - h2Btot h2k1_le hS_gt_k1 hkbk1 hBtot_def hB3_eq hC1_0 hB1C1 hs2; omega
       have hkbq_B : kbq ≤ Btot := Nat.sub_le _ _
       have hkbq_k1 : kbq ≤ k1q := by
         dsimp only [kbq, k1q]; clear * - h2Btot hkb1 hp6 hpq hs2; omega
       have hkbq_C : k1q - kbq + 1 ≤ Ctot := by
         dsimp only [kbq, k1q]; clear * - h2Btot hCtot_def hC1_0 hC2_eq hS_gt_k1 hkmin_ge2 hkbB hkbk1 hkbq_k1; omega
       have hSloq_eq : max k1q (max (1 + 2 * (k1q - kbq) - C1) (1 + (k1q - kbq))) = Sq := by
         dsimp only [Sq]; clear * - hC1_0 hSq_sum hS_range hkbq_k1; omega
       have hShiq_eq : min (k1q + s) (min (1 + 2 * (k1q - kbq)) (1 + (k1q - kbq) + C2)) = Sq := by
         dsimp only [Sq]; clear * - hC1_0 hCtot_def hSq_sum hS_gt_k1 hkbq_C hkbq_k1; omega
       have hloq_eq : max (max k1q (max (1 + 2 * (k1q - kbq) - C1) (1 + (k1q - kbq))))
           (minSum3 B1 0 B3 kbq) = Sq := by
         rw [hSloq_eq]; exact max_eq_left (by clear * - hmn_compl hBsum0 hSq_sum hSp_eq hS_val hS_lt_mx; omega)
       have hhiq_eq : min (min (k1q + s) (min (1 + 2 * (k1q - kbq)) (1 + (k1q - kbq) + C2)))
           (maxSum3 B1 0 B3 kbq) = Sq := by
         rw [hShiq_eq]; exact min_eq_left (by clear * - hmx_compl hBsum0 hSq_sum hmn3_le; omega)
       exact htry_kb q p kbq (Or.inr ⟨rfl, rfl⟩) hkbq_lo hkbq_B hkbq_k1 hkbq_C
         (Or.inl (by dsimp only [kbq]; clear * - hkmin_ge2 hkbB; omega))
         (by rw [hloq_eq, hhiq_eq])
         (Or.inr (by rw [hloq_eq]; dsimp only [Sq, kbq]; clear * - hBtot_def hB3_eq hC1_0 hkmin_ev hkbB hkbq_k1; omega))
     · have hC1_pos : 1 ≤ C1 := by clear * - hC1_0; omega
       have hS_cases : (S_lo_p kmin_p = k1p ∧ 1 + 2 * (k1p - kmin_p) = k1p) ∨
           (S_lo_p kmin_p = k1p + s ∧ 1 + 2 * (k1p - kmin_p) - C1 = k1p + s) := by
         dsimp only [S_lo_p, S_hi_p, k1p] at hSp_eq hS_gt_kb hkbk1 ⊢
         clear * - hSp_eq hS_gt_kb hC1_pos hs2 hC2_ge6 hkbB hC2_eq hkbk1 hlo_p hCtot_def; omega
       rcases hS_cases with ⟨hSk1, h2k⟩ | ⟨hSks, h2k⟩
       · have hkmin_ev : kmin_p % 2 = 0 := by clear * - hSk1 h2k hS_odd hkbk1; omega
         have hkmin_ge2 : 2 ≤ kmin_p := by clear * - hkb1 hkmin_ev; omega
         have hne_lo : kmin_p ≠ kb_lo_p := by
           dsimp only [kb_lo_p, k1p]; clear * - hkmin_ge2 htot hCtot_def hC2_eq hp6 hpq hs2; omega
         have hedge := hedge_min_p.resolve_left hne_lo
         have hnot1 : ¬ (k1p + s + C1 < 1 + 2 * (k1p - (kmin_p - 1))) := by
           clear * - h2k hkbk1 hkmin_ge2 hs2 hC1_pos; omega
         have hmx_lt : maxSum3 B1 0 B3 (kmin_p - 1) < S_lo_p (kmin_p - 1) := hedge.resolve_left hnot1
         have hSlo_prev : S_lo_p (kmin_p - 1) = max k1p (k1p + 2 - C1) := by
           dsimp only [S_lo_p]; clear * - h2k hkbk1 hkmin_ge2; omega
         rw [hSlo_prev] at hmx_lt; simp only [maxSum3, min_lt_iff] at hmx_lt
         have hp8_c1 : p = 8 ∧ C1 = 1 := by
           rcases hmx_lt with h1 | h2 | h3
           · dsimp only [k1p] at *; clear * - h1 h2k hkmin_ev hkmin_ge2 hC1_pos hp6; omega
           · clear * - h2 h2k hB3_ge4 hkmin_ge2 hC1_pos; omega
           · dsimp only [k1p] at *; clear * - h3 h2k h2k1_le hB3_eq hs2 hB1C1 hkmin_ge2 hC1_pos; omega
         rcases hp8_c1 with ⟨hp8, hC1_1⟩; have hB1_ge2 : 2 ≤ B1 := by clear * - hB1C1 hC1_1; omega
         let k1q := q - 5
         let kbq := Btot - 1
         have h2Btot : 2 * Btot = k1q + 3 - s := by
           dsimp only [k1q]; clear * - htot hCtot_def hC1_1 hC2_eq hp8 hpq; omega
         have hBsum0 : B1 + 3 * B3 = k1q + s + 1 := by
           dsimp only [k1q]; clear * - hBsum hd hp8 hpq; omega
         have hkbq_lo : 1 ≤ kbq := by dsimp only [kbq]; clear * - hBtot_def hB1_ge2 hB3_ge4; omega
         have hkbq_B : kbq ≤ Btot := Nat.sub_le _ _
         have hkbq_k1 : kbq ≤ k1q := by dsimp only [kbq, k1q]; clear * - h2Btot hp8 hpq hs2; omega
         have hkbq_C : k1q - kbq + 1 ≤ Ctot := by
           dsimp only [kbq, k1q]; clear * - h2Btot hCtot_def hC1_1 hC2_eq hs2 hBtot_def hB3_ge4; omega
         have hmn_le : minSum3 B1 0 B3 kbq ≤ k1q + s - 1 := by
           dsimp only [kbq]; simp only [minSum3, max_le_iff]
           exact ⟨by clear * - hBtot_def hB3_ge4 hBsum0; omega,
             by clear * - hBtot_def hB3_ge4 hBsum0; omega,
             by clear * - hBtot_def hBsum0 hB1_ge2; omega⟩
         have hmx_ge : k1q + s ≤ maxSum3 B1 0 B3 kbq := by
           dsimp only [kbq]; simp only [maxSum3, le_min_iff]
           exact ⟨by clear * - hBtot_def hBsum0 hB1_ge2; omega,
             by clear * - hBtot_def hBsum0 hB1_ge2; omega,
             by clear * - hBtot_def hBsum0; omega⟩
         have hSloq : max k1q (max (1 + 2 * (k1q - kbq) - C1) (1 + (k1q - kbq))) = k1q + s - 1 := by
           dsimp only [kbq, k1q]; clear * - h2Btot hC1_1 hs2 hkbq_k1 hkbq_lo hp8 hpq; omega
         have hShiq : min (k1q + s) (min (1 + 2 * (k1q - kbq)) (1 + (k1q - kbq) + C2)) = k1q + s := by
           dsimp only [kbq, k1q]; clear * - h2Btot hC1_1 hC2_eq hCtot_def hs2 hkbq_C hkbq_k1 hkbq_lo hp8 hpq; omega
         have hloq : max (max k1q (max (1 + 2 * (k1q - kbq) - C1) (1 + (k1q - kbq))))
             (minSum3 B1 0 B3 kbq) = k1q + s - 1 := by
           rw [hSloq]; exact max_eq_left hmn_le
         have hhiq : min (min (k1q + s) (min (1 + 2 * (k1q - kbq)) (1 + (k1q - kbq) + C2)))
             (maxSum3 B1 0 B3 kbq) = k1q + s := by
           rw [hShiq]; exact min_eq_left hmx_ge
         exact htry_kb q p kbq (Or.inr ⟨rfl, rfl⟩) hkbq_lo hkbq_B hkbq_k1 hkbq_C
           (Or.inl (by dsimp only [kbq]; clear * - hBtot_def hB1_ge2 hB3_ge4; omega))
           (by rw [hloq, hhiq]; clear * - hs2; omega) (Or.inl (by rw [hloq, hhiq]; clear * - hs2; omega))
       · exfalso
         have hne_hi : kmin_p ≠ kb_hi_p := by
           dsimp only [kb_hi_p, k1p]; have : 2 * Btot = p + q - C1 - s - 9 := by clear * - htot hCtot_def hC2_eq; omega
           clear * - h2k hs2 hC1_pos this hp6 hpq; omega
         have hkmin_lt_B : kmin_p < Btot := by
           have hle : kmin_p ≤ kb_hi_p := le_trans hle_p hhi_p
           dsimp only [kb_hi_p] at hne_hi hle; clear * - hne_hi hle hkbk1 hkbB; omega
         have hkmin_lt_k1 : kmin_p < k1p := by
           have hle : kmin_p ≤ kb_hi_p := le_trans hle_p hhi_p
           dsimp only [kb_hi_p] at hne_hi hle; clear * - hne_hi hle hkbk1 hkbB; omega
         have hedge := hedge_max_p.resolve_left hne_hi
         have hnot1 : ¬ (1 + 2 * (k1p - (kmin_p + 1)) < k1p) := by
           clear * - h2k hs2 hC1_pos hkmin_lt_k1; omega
         have hnot2 : ¬ (1 + (k1p - (kmin_p + 1)) + C2 < k1p) := by
           clear * - hkmin_lt_B hC2_eq hs2 hkmin_lt_k1; omega
         have hmn_gt : S_hi_p (kmin_p + 1) < minSum3 B1 0 B3 (kmin_p + 1) :=
           (hedge.resolve_left hnot1).resolve_left hnot2
         have hShi_ge : k1p + s - 1 ≤ S_hi_p (kmin_p + 1) := by
           dsimp only [S_hi_p]; simp only [le_min_iff]
           exact ⟨by clear * - hs2; omega, by clear * - h2k hs2 hC1_pos hkmin_lt_k1; omega,
             by clear * - hkmin_lt_B hC2_eq hkmin_lt_k1; omega⟩
         have hmn_le : minSum3 B1 0 B3 (kmin_p + 1) ≤ k1p + s - 1 := by
           simp only [minSum3, max_le_iff]
           exact ⟨by clear * - hkmin_lt_k1 hs2; omega,
             by clear * - h2k hB1_pos hs2 hC1_pos hkmin_lt_k1; omega,
             by clear * - h2k h2k1_le hB1_pos hB1C1 hs2 hC1_pos hkmin_lt_k1; omega⟩
         clear * - hmn_gt hShi_ge hmn_le; omega

/-- Part D subcase D3: `p ≥ 6` and `¬(p = 8 ∧ c₁ = 1 ∧ b₂ = 0)`, via 2-glue onto `base_M3`. -/
private lemma h1_eq3_d3 {d p q s b₁ b₂ b₃ c₁ c₂ : ℕ} {b c : Multiset ℕ}
   (hp6 : 6 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_eq : b = replicate b₁ 1 + replicate b₂ 2 + replicate b₃ 3)
   (hc_eq : c = replicate c₁ 1 + replicate c₂ 2)
   (hb_sum' : b₁ + 2 * b₂ + 3 * b₃ = d) (hc_sum' : c₁ + 2 * c₂ = d)
   (hb₁_pos : 1 ≤ b₁) (hc₁_pos : 1 ≤ c₁) (hones' : 4 ≤ b₁ + c₁)
   (hc₂_eq : c₂ = b₁ + b₂ + b₃ + s) (_hb₃_eq : b₃ = b₁ + c₁ + 2 * s)
   (hnot_p8 : p = 8 → c₁ = 1 → b₂ = 0 → False) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 obtain ⟨B1, hB1_def⟩ : ∃ n, n = b₁ := ⟨_, rfl⟩; obtain ⟨B2, hB2_def⟩ : ∃ n, n = b₂ := ⟨_, rfl⟩
 obtain ⟨B3, hB3_def⟩ : ∃ n, n + 4 = b₃ := ⟨b₃ - 4, by omega⟩
 obtain ⟨C1, hC1_def⟩ : ∃ n, n + 1 = c₁ := ⟨c₁ - 1, by omega⟩
 obtain ⟨C2, hC2_def⟩ : ∃ n, n + 5 = c₂ := ⟨c₂ - 5, by omega⟩
 obtain ⟨Btot, hBtot_def⟩ : ∃ n, n = B1 + B2 + B3 := ⟨_, rfl⟩; obtain ⟨Ctot, hCtot_def⟩ : ∃ n, n = C1 + C2 := ⟨_, rfl⟩
 have hB1_pos : 1 ≤ B1 := by omega
 have hB3_ge4 : 4 ≤ B3 := by omega
 have hC2_ge6 : 6 ≤ C2 := by omega
 have htot : Btot + Ctot + 10 = p + q := by omega
 have hBsum : B1 + 2 * B2 + 3 * B3 + 12 = d := by omega
 have hC2_eq' : C2 + 1 = Btot + s := by omega
 have hB1C1 : 3 ≤ B1 + C1 := by omega
 have hB3_eq' : B3 + 3 = B1 + C1 + 2 * s := by omega
 by_cases hB2_pos : 1 ≤ B2
 · have hhelly_p := eq3_d3_hl (d := d) (p := p) (q := q) (s := s)
     (B1 := B1) (B2 := B2) (B3 := B3) (C1 := C1) (C2 := C2) (Btot := Btot) (Ctot := Ctot)
     hp6 hpq hs2 hd hB1_pos hB3_ge4 hC2_ge6 hBtot_def hCtot_def htot hBsum hC2_eq' hB1C1 hB3_eq'
   dsimp only at hhelly_p; rcases hhelly_p with ⟨kmin, kmax, hmin_lo, hmin_le, hmax_hi, hvalid, _, _⟩
   have hv := hvalid kmin le_rfl hmin_le
   let k1p := p - 5
   let S_lo := max k1p (max (1 + 2 * (k1p - kmin) - C1) (1 + (k1p - kmin)))
   let S_hi := min (k1p + s) (min (1 + 2 * (k1p - kmin)) (1 + (k1p - kmin) + C2))
   let S := max S_lo (minSum3 B1 B2 B3 kmin)
   have hS_le_hi : S ≤ min S_hi (maxSum3 B1 B2 B3 kmin) := hv.1; have hSlo_le : S_lo ≤ S := le_max_left _ _
   have hmn_le : minSum3 B1 B2 B3 kmin ≤ S := le_max_right _ _; have hShi_ge : S ≤ S_hi := le_trans hS_le_hi (min_le_left _ _)
   have hmx_ge : S ≤ maxSum3 B1 B2 B3 kmin := le_trans hS_le_hi (min_le_right _ _); dsimp only [S_lo, S_hi] at hSlo_le hShi_ge
   simp only [max_le_iff, le_min_iff] at hSlo_le hShi_ge; have hkmin_lo : 1 ≤ kmin := le_trans (le_max_left _ _) hmin_lo
   have hkmin_B : kmin ≤ Btot := le_trans hmin_le (le_trans hmax_hi (min_le_left _ _))
   have hkmin_k1 : kmin ≤ p - 5 := le_trans hmin_le (le_trans hmax_hi (min_le_right _ _))
   have hkmin_C : p - 5 - kmin + 1 ≤ Ctot := by
     have := le_trans (le_max_right _ _) hmin_lo; clear * - this hkmin_k1; omega
   rcases ex_sp123 (m1 := B1) (m2 := B2) (m3 := B3) (k := kmin) (S := S)
     (by clear * - hkmin_B hBtot_def; omega) hmn_le hmx_ge (by intro h0; clear * - h0 hB2_pos; omega)
     with ⟨x1, x2, x3, hx1, hx2, hx3, hxc, hxs⟩
   by_cases hgcd : x1 < B1 ∨ x3 < B3 ∨ 1 + 2 * (p - 5 - kmin) - S < C1
   · exact eq3_d3_g2 hp6 hpq hs2 hd hb_eq hc_eq hb_sum' hc_sum'
       hB1_def hB2_def hB3_def hC1_def hC2_def hBtot_def hCtot_def htot (Or.inl ⟨rfl, rfl⟩)
       hkmin_lo hkmin_B hkmin_k1 hkmin_C
       hSlo_le.1 hShi_ge.1 hSlo_le.2.2 hShi_ge.2.2 (by clear * - hSlo_le; omega) hShi_ge.2.1
       hx1 hx2 hx3 hxc hxs hgcd
   · push Not at hgcd
     have hx1_eq : x1 = B1 := by clear * - hx1 hgcd; omega
     have hx3_eq : x3 = B3 := by clear * - hx3 hgcd; omega
     have hy1_eq : 1 + 2 * (p - 5 - kmin) - S = C1 := by clear * - hSlo_le hgcd; dsimp only [k1p] at hSlo_le; omega
     have hx2_le : x2 + 2 ≤ B2 := by
       have hrem_sum : 2 + 2 * (B2 - x2) = 2 * (C2 - (S - 1 - (p - 5 - kmin))) := by
         clear * - hx1_eq hx3_eq hy1_eq hxs hx2 hB1_def hB2_def hB3_def hC1_def hC2_def hb_sum' hc_sum' hSlo_le hShi_ge
         dsimp only [k1p] at hSlo_le hShi_ge; omega
       have hrem_card : (B2 - x2) + (C2 - (S - 1 - (p - 5 - kmin))) = q - 5 := by
         clear * - hx1_eq hx3_eq hy1_eq hxc hx2 hBtot_def hCtot_def htot hkmin_k1 hSlo_le hShi_ge hp6 hpq
         dsimp only [k1p] at hSlo_le hShi_ge; omega
       clear * - hrem_sum hrem_card hx2 htot hBtot_def hCtot_def hB1_pos hB3_ge4 hC2_ge6 hpq; omega
     exact eq3_d3_g2 (x1 := x1 - 1) (x2 := x2 + 2) (x3 := x3 - 1) hp6 hpq hs2 hd hb_eq hc_eq hb_sum' hc_sum'
       hB1_def hB2_def hB3_def hC1_def hC2_def hBtot_def hCtot_def htot (Or.inl ⟨rfl, rfl⟩)
       hkmin_lo hkmin_B hkmin_k1 hkmin_C
       hSlo_le.1 hShi_ge.1 hSlo_le.2.2 hShi_ge.2.2 (by clear * - hSlo_le; omega) hShi_ge.2.1
       (by clear * - hx1_eq hB1_pos; omega) hx2_le (by clear * - hx3_eq hB3_ge4; omega)
       (by clear * - hxc hx1_eq hx3_eq hB1_pos hB3_ge4; omega)
       (by clear * - hxs hx1_eq hx3_eq hB1_pos hB3_ge4; omega)
       (Or.inl (by clear * - hx1_eq hB1_pos; omega))
 · have hB2_0 : B2 = 0 := by omega
   have hb2_0 : b₂ = 0 := by omega
   subst hB2_0; subst hb2_0; exact h1_eq3_d3_b20 hp6 hpq hs2 hd hb_eq hc_eq hb_sum' hc_sum'
     hB1_def hB3_def hC1_def hC2_def hBtot_def hCtot_def hB1_pos hB3_ge4 hC2_ge6
     htot hBsum hC2_eq' hB1C1 hB3_eq' hnot_p8

/-- Part D (`max(b) = 3`): covers `p = 5` (1-glue onto `base_M3`), `p = 8 ∧ c₁ = 1 ∧ b₂ = 0`
   (1-glue onto `base_M3_p8`), and all remaining `p ≥ 6` (2-glue onto `base_M3` via 1D-Helly on `kb`). -/
private lemma h1_eq3 {d p q s : ℕ} {b c : Multiset ℕ}
   (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : d = p + q + s)
   (hb_sum : b.sum = d) (hc_sum : c.sum = d) (hcard : b.card + c.card = p + q)
   (_hb_ge : s + 2 ≤ b.card) (_hbc : b.card ≤ c.card) (hc_le : c.card + 6 ≤ d)
   (hb_pos : ∀ x ∈ b, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y) (hc_le2 : ∀ y ∈ c, y ≤ 2)
   (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hones : 4 ≤ b.count 1 + c.count 1)
   (_h3b : 3 ∈ b) (hb_le3 : ∀ x ∈ b, x ≤ 3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = p ::ₘ q ::ₘ replicate s 1 ∧
     fullCycleType y = b ∧ fullCycleType z = c ∧
     x * y * z = 1 ∧ Transitive x y z := by
 obtain ⟨b₁, hb₁_def⟩ : ∃ n, n = b.count 1 := ⟨_, rfl⟩; obtain ⟨b₂, hb₂_def⟩ : ∃ n, n = b.count 2 := ⟨_, rfl⟩
 obtain ⟨b₃, hb₃_def⟩ : ∃ n, n = b.count 3 := ⟨_, rfl⟩; obtain ⟨c₁, hc₁_def⟩ : ∃ n, n = c.count 1 := ⟨_, rfl⟩
 obtain ⟨c₂, hc₂_def⟩ : ∃ n, n = c.count 2 := ⟨_, rfl⟩; have hones' : 4 ≤ b₁ + c₁ := by rw [hb₁_def, hc₁_def]; exact hones
 have hb_eq : b = replicate b₁ 1 + replicate b₂ 2 + replicate b₃ 3 := by
   rw [hb₁_def, hb₂_def, hb₃_def]; exact ms_eq_123 hb_pos hb_le3
 have hc_eq : c = replicate c₁ 1 + replicate c₂ 2 := by
   rw [hc₁_def, hc₂_def]; exact ms_eq_12 hc_pos hc_le2
 have hb_card : b.card = b₁ + b₂ + b₃ := by rw [hb_eq]; exact ms123_card b₁ b₂ b₃
 have hb_sum' : b₁ + 2 * b₂ + 3 * b₃ = d := by rw [← hb_sum, hb_eq]; exact (ms123_sum b₁ b₂ b₃).symm
 have hc_card : c.card = c₁ + c₂ := by rw [hc_eq]; exact ms12_card c₁ c₂
 have hc_sum' : c₁ + 2 * c₂ = d := by rw [← hc_sum, hc_eq]; exact (ms12_sum c₁ c₂).symm
 have hb₁_pos : 1 ≤ b₁ := by rw [hb₁_def]; exact count_pos.mpr h1b
 have hc₁_pos : 1 ≤ c₁ := by rw [hc₁_def]; exact count_pos.mpr h1c
 have hc₂_eq : c₂ = b₁ + b₂ + b₃ + s := by omega
 have hb₃_eq : b₃ = b₁ + c₁ + 2 * s := by omega
 have hb₃_ge8 : 8 ≤ b₃ := by omega
 have hc₂_ge11 : 11 ≤ c₂ := by omega
 have hd_ge25 : 25 ≤ d := by omega
 have hq_ge11 : 11 ≤ q := by omega
 clear hb_sum hc_sum hcard hc_le hones hb_card hc_card hb₁_def hb₂_def hb₃_def hc₁_def hc₂_def
 -- Case D1: p = 5 -> 1-glue onto base_M3 at u_c (w_c = 1 → 2)
 by_cases hp5_eq : p = 5
 · let d₂ := d - 10
   let b₂_sub := replicate (b₁ - 1) 1 + replicate b₂ 2 + replicate (b₃ - 3) 3
   let c₂_rem := replicate (c₁ - 1) 1 + replicate (c₂ - 5) 2
   have hT2 : HMTree d₂ (1 ::ₘ c₂_rem) b₂_sub := by
     apply univ_mTree (q - 5 + 1)
     · simp only [b₂_sub, c₂_rem, card_cons, card_add, card_replicate]; omega
     · exact cons_ne_zero
     · intro h0; have := congrArg Multiset.card h0; simp only [b₂_sub, card_add, card_replicate, card_zero] at this; omega
     · intro x hx; rcases mem_cons.mp hx with rfl | hx'
       · decide
       · exact ms12_pos x hx'
     · exact ms123_pos
     · simp only [c₂_rem, d₂, sum_cons, sum_add, sum_replicate, smul_eq_mul]; omega
     · simp only [b₂_sub, d₂, sum_add, sum_replicate, smul_eq_mul]; omega
     · have hg : ((1 ::ₘ c₂_rem) + b₂_sub).gcd = 1 :=
         gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       rw [hg, one_mul]; simp only [b₂_sub, c₂_rem, d₂, card_cons, card_add, card_replicate]; omega
   have hfb := glue_2fbc_fb (k₂ := q - 5) (by simp only [b₂_sub, c₂_rem, card_add, card_replicate]; omega) base_M3 hT2
   have hrl := hfb.toRealizable; apply real_cast (show 10 + d₂ = d by dsimp only [d₂]; omega)
   rcases hrl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
   · rw [hfx, hp5_eq, show 5 + (q - 5) = q by omega, show 0 + (d₂ - (q - 5)) = s by dsimp only [d₂]; omega]
   · rw [hfy, hb_eq]; dsimp only [b₂_sub]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp; omega
     · rcases eq_or_ne t 2 with rfl | h2
       · simp
       · rcases eq_or_ne t 3 with rfl | h3
         · simp; omega
         · simp [h1, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
   · rw [hfz, hc_eq]; dsimp only [c₂_rem]
     ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
     rcases eq_or_ne t 1 with rfl | h1
     · simp; omega
     · rcases eq_or_ne t 2 with rfl | h2
       · simp; omega
       · simp [h1, h2, Ne.symm h1, Ne.symm h2]
 -- Case D2: p = 8 ∧ c₁ = 1 ∧ b₂ = 0 -> 1-glue onto base_M3_p8 at u_b (w_b = 2 → 3)
 · by_cases hD2 : p = 8 ∧ c₁ = 1 ∧ b₂ = 0
   · rcases hD2 with ⟨hp8, hc1_1, hb2_0⟩
     let d₂ := d - 15
     let b₂_rem := replicate (b₁ - 2) 1 + replicate (b₃ - 5) 3
     let c₂_sub := replicate (c₂ - 7) 2
     have hT2 : HMTree d₂ (2 ::ₘ b₂_rem) c₂_sub := by
       apply univ_mTree (q - 7 + 1)
       · simp only [b₂_rem, c₂_sub, card_cons, card_add, card_replicate]; omega
       · exact cons_ne_zero
       · intro h0; have := congrArg Multiset.card h0; simp only [c₂_sub, card_replicate, card_zero] at this; omega
       · intro x hx; rcases mem_cons.mp hx with rfl | hx'
         · decide
         · simp only [b₂_rem, mem_add, mem_replicate] at hx'
           rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
       · intro y hy; simp only [c₂_sub, mem_replicate] at hy; rcases hy with ⟨_, rfl⟩; decide
       · simp only [b₂_rem, d₂, sum_cons, sum_add, sum_replicate, smul_eq_mul]; omega
       · simp only [c₂_sub, d₂, sum_replicate, smul_eq_mul]; omega
       · have hg : ((2 ::ₘ b₂_rem) + c₂_sub).gcd = 1 :=
           gcd_eq1_1 (mem_add.mpr (Or.inl (mem_cons_of_mem
             (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩))))))
         rw [hg, one_mul]; simp only [b₂_rem, c₂_sub, d₂, card_cons, card_add, card_replicate]; omega
     have hgl := glue_f_real (k₂ := q - 7) (by simp only [b₂_rem, c₂_sub, card_add, card_replicate]; omega) base_M3_p8 hT2
     apply real_cast (show 15 + d₂ = d by dsimp only [d₂]; omega)
     rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩; refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
     · rw [hfx, hp8, show 7 + (q - 7) = q by omega, show 0 + (d₂ - (q - 7)) = s by dsimp only [d₂]; omega]
     · rw [hfy, hb_eq, hb2_0]; dsimp only [b₂_rem]
       ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
       rcases eq_or_ne t 1 with rfl | h1
       · simp; omega
       · rcases eq_or_ne t 2 with rfl | h2
         · simp
         · rcases eq_or_ne t 3 with rfl | h3
           · simp; omega
           · simp [h1, h3, Ne.symm h1, Ne.symm h3]
     · rw [hfz, hc_eq, hc1_1]; dsimp only [c₂_sub]
       ext t; simp only [count_cons, count_add, count_replicate, count_singleton]
       rcases eq_or_ne t 1 with rfl | h1
       · simp
       · rcases eq_or_ne t 2 with rfl | h2
         · simp; omega
         · simp [h1, h2, Ne.symm h1, Ne.symm h2]
   -- Case D3: p ≥ 6 and ¬(p = 8 ∧ c₁ = 1 ∧ b₂ = 0) -> 2-glue onto base_M3
   · exact h1_eq3_d3 (by omega) hpq hs2 hd hb_eq hc_eq hb_sum' hc_sum'
       hb₁_pos hc₁_pos hones' hc₂_eq hb₃_eq (fun hp8 hc1 hb2 => hD2 ⟨hp8, hc1, hb2⟩)

/-- Complete proof of `H2.R1.H1`: one side `⊆ {1, 2}` forces `c ⊆ {1, 2}` and `3 ≤ max(b)`,
   then dispatches to Parts D (`max(b) = 3`), C (`max(b) = 4`), B (`max(b) ≥ 5, b ⊆ {1, w}`),
   and A (`max(b) ≥ 5, ¬(b ⊆ {1, w})`). -/
private theorem h1_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
 intro d hd a b c hBa hBb hBc ha4 hab hbc heuler hc_le hfilt h2a h3a h4a h1bc hones _ hside _ _ _ _
 rcases hBa with ⟨ha_pos, ha_sum, _, _⟩; rcases hBb with ⟨hb_pos, hb_sum, _, _⟩
 rcases hBc with ⟨hc_pos, hc_sum, _, _⟩; rcases h1bc with ⟨h1b, h1c⟩
 -- Extract the two cycles p ≤ q ≥ 5 and s ≥ 2 ones from `a`
 have ha_ge2 : (a.filter (2 ≤ ·)).card = 2 := hfilt
 rcases Multiset.card_eq_two.mp ha_ge2 with ⟨p0, q0, hfq⟩
 have hsplit_a : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ (2 ≤ x)) :=
   (Multiset.filter_add_not (2 ≤ ·) a).symm
 have hlt2_ones : a.filter (fun x => ¬ (2 ≤ x)) =
     replicate (a.filter (fun x => ¬ (2 ≤ x))).card 1 := by
   rw [Multiset.eq_replicate]; refine ⟨rfl, fun x hx => ?_⟩; have hx' := mem_filter.mp hx; have hxp := ha_pos x hx'.1
   omega
 set s := (a.filter (fun x => ¬ (2 ≤ x))).card
 have ha_form0 : a = p0 ::ₘ q0 ::ₘ replicate s 1 := by
   rw [hsplit_a, hfq, hlt2_ones]; simp only [Multiset.insert_eq_cons, singleton_add, Multiset.cons_add]
 have hp0_mem : p0 ∈ a := by rw [ha_form0]; exact mem_cons_self _ _
 have hq0_mem : q0 ∈ a := by rw [ha_form0]; exact mem_cons_of_mem (mem_cons_self _ _)
 have hp0_ge2 : 2 ≤ p0 := (mem_filter.mp (by rw [hfq]; simp)).2; have hq0_ge2 : 2 ≤ q0 := (mem_filter.mp (by rw [hfq]; simp)).2
 have hp0_ge5 : 5 ≤ p0 := by
   by_contra hlt
   have : p0 = 2 ∨ p0 = 3 ∨ p0 = 4 := by omega
   rcases this with rfl | rfl | rfl <;> contradiction
 have hq0_ge5 : 5 ≤ q0 := by
   by_contra hlt
   have : q0 = 2 ∨ q0 = 3 ∨ q0 = 4 := by omega
   rcases this with rfl | rfl | rfl <;> contradiction
 have hs2 : 2 ≤ s := by
   have := congrArg Multiset.card ha_form0; simp only [card_cons, card_replicate] at this; omega
 -- Order p ≤ q
 let p := min p0 q0
 let q := max p0 q0
 have hp5 : 5 ≤ p := le_min hp0_ge5 hq0_ge5; have hpq : p ≤ q := min_le_max
 have ha_form : a = p ::ₘ q ::ₘ replicate s 1 := by
   rw [ha_form0]; dsimp only [p, q]; rcases le_total p0 q0 with h | h
   · rw [min_eq_left h, max_eq_right h]
   · rw [min_eq_right h, max_eq_left h, cons_swap]
 have ha_card : a.card = s + 2 := by rw [ha_form]; simp
 have hd_eq : d = p + q + s := by
   have := congrArg Multiset.sum ha_form; simp only [sum_cons, sum_replicate, smul_eq_mul, mul_one] at this; omega
 have hcard_bc : b.card + c.card = p + q := by omega
 have hb_ge : s + 2 ≤ b.card := by omega
 -- Step 0: b ⊆ {1, 2} is impossible since b.card ≤ c.card and b.card + c.card = d - s
 have hc_le2 : ∀ y ∈ c, y ≤ 2 := by
   rcases hside with hb_le2 | hc_le2
   · exfalso
     have hb_eq12 : b = replicate (b.count 1) 1 + replicate (b.count 2) 2 :=
       ms_eq_12 hb_pos hb_le2
     have hbc1 : b.card = b.count 1 + b.count 2 := by
       conv_lhs => rw [hb_eq12]
       exact ms12_card _ _
     have hbs1 : b.count 1 + 2 * b.count 2 = d := by
       rw [← hb_sum]
       conv_rhs => rw [hb_eq12]
       exact (ms12_sum _ _).symm
     have hb1_pos : 1 ≤ b.count 1 := count_pos.mpr h1b; omega
   · exact hc_le2
 -- Extract w = max(b) and show 3 ≤ w
 have hb_ne0 : b ≠ 0 := fun h0 => by simp [h0] at h1b
 rcases ms_max_ex hb_ne0 with ⟨w, hw_mem, hw_max⟩
 have hw3 : 3 ≤ w := by
   by_contra hlt
   have hb_le2 : ∀ x ∈ b, x ≤ 2 := fun x hx => by have := hw_max x hx; omega
   have hb_eq12 : b = replicate (b.count 1) 1 + replicate (b.count 2) 2 :=
     ms_eq_12 hb_pos hb_le2
   have hbc1 : b.card = b.count 1 + b.count 2 := by
     conv_lhs => rw [hb_eq12]
     exact ms12_card _ _
   have hbs1 : b.count 1 + 2 * b.count 2 = d := by
     rw [← hb_sum]
     conv_rhs => rw [hb_eq12]
     exact (ms12_sum _ _).symm
   have hb1_pos : 1 ≤ b.count 1 := count_pos.mpr h1b; omega
 -- Dispatch on w = 3, w = 4, or w ≥ 5
 rw [ha_form]
 by_cases hw_eq3 : w = 3
 · subst hw_eq3
   exact h1_eq3 hp5 hpq hs2 hd_eq hb_sum hc_sum hcard_bc hb_ge hbc hc_le
     hb_pos hc_pos hc_le2 h1b h1c hones hw_mem hw_max
 · by_cases hw_eq4 : w = 4
   · subst hw_eq4
     exact h1_eq4 hp5 hpq hs2 hd_eq hb_sum hc_sum hcard_bc hb_ge hbc hc_le
       hb_pos hc_pos hc_le2 h1b h1c hones hw_mem hw_max
   · have hw5 : 5 ≤ w := by omega
     by_cases h1w : ∀ x ∈ b, x = 1 ∨ x = w
     · exact h1_ge5_1w hp5 hpq hs2 hd_eq hb_sum hc_sum hcard_bc hb_ge hbc hc_le
         hb_pos hc_pos hc_le2 h1b h1c hones hw_mem hw5 h1w
     · push Not at h1w
       rcases h1w with ⟨u, hu_mem, hu_ne1, hu_new⟩; have hu_pos := hb_pos u hu_mem
       have hu_le := hw_max u hu_mem; exact h1_ge5_n1w hp5 hpq hs2 hd_eq hb_sum hc_sum hcard_bc hb_ge hbc hc_le
         hb_pos hc_pos hc_le2 h1b h1c hones hw_mem hw5 hw_max ⟨u, hu_mem, by omega, by omega⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1.h1_main
