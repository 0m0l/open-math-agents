import OMAStatements.S_mo_291088

-- Problem: Disjoint union of affine subspaces contains a larger affine subspace
-- Upstream: formal-conjectures statements/mo-291088.lean:0 (declaration OMA.S_mo_291088.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation. For every d with d(n)/log n → ∞ and d(n) < n we exhibit, for one large n,
-- a partition of the cube into d-flats and a half of it whose union has no (d+1)-flat.
--   * codimension m = n - d ≤ 20: multiplexer partition (explicit).
--   * codimension m ≥ 21: blocks are the lines u = c * t over the field with 2^m elements
--     (t in an affine piece avoiding 0); two blocks of different slope are transverse, so
--     a (d0+1)-flat meets at least 2^(d0/2) slopes, and a counting argument picks the half.

open Finset

namespace MO291088

open OMA.S_mo_291088

/-- Every closed set with at least `2^j` points contains a closed subset with exactly `2^j`
points taken from a fixed family of at most `|V|^(j+1)` sets. -/
theorem gen_family {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h2 : ∀ x : V, x + x = 0) (j : ℕ) :
    ∃ F : Finset (Finset V), F.card ≤ (Fintype.card V) ^ (j + 1) ∧
      ∀ S : Finset V, (∀ x y z, x ∈ S → y ∈ S → z ∈ S → x + y + z ∈ S) → 2 ^ j ≤ S.card →
        ∃ G ∈ F, G ⊆ S ∧ G.card = 2 ^ j ∧
          (∀ x y z, x ∈ G → y ∈ G → z ∈ G → x + y + z ∈ G) := by
  induction j with
  | zero =>
    refine ⟨Finset.univ.image (fun v => ({v} : Finset V)), ?_, ?_⟩
    · calc (Finset.univ.image (fun v => ({v} : Finset V))).card
          ≤ (Finset.univ : Finset V).card := Finset.card_image_le
        _ = Fintype.card V ^ (0 + 1) := by simp
    · intro S hS hc
      have hne : S.Nonempty := Finset.card_pos.mp (by simpa using hc)
      obtain ⟨v, hv⟩ := hne
      refine ⟨{v}, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      · exact Finset.singleton_subset_iff.mpr hv
      · simp
      · intro x y z hx hy hz
        rw [Finset.mem_singleton] at hx hy hz ⊢
        rw [hx, hy, hz, h2, zero_add]
  | succ j ih =>
    obtain ⟨F, hF, hgen⟩ := ih
    refine ⟨(F ×ˢ (Finset.univ : Finset V)).image
      (fun p : Finset V × V => p.1 ∪ p.1.image (fun g => g + p.2)), ?_, ?_⟩
    · calc ((F ×ˢ (Finset.univ : Finset V)).image
            (fun p : Finset V × V => p.1 ∪ p.1.image (fun g => g + p.2))).card
          ≤ (F ×ˢ (Finset.univ : Finset V)).card := Finset.card_image_le
        _ = F.card * Fintype.card V := by rw [Finset.card_product, Finset.card_univ]
        _ ≤ Fintype.card V ^ (j + 1) * Fintype.card V := Nat.mul_le_mul_right _ hF
        _ = Fintype.card V ^ (j + 1 + 1) := (pow_succ _ _).symm
    · intro S hS hc
      have hc' : 2 ^ j ≤ S.card :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)) hc
      obtain ⟨G, hGF, hGS, hGc, hGcl⟩ := hgen S hS hc'
      have hlt : G.card < S.card := by
        rw [hGc]
        exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)) hc
      obtain ⟨q, hqS, hqG⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hGne : G.Nonempty := Finset.card_pos.mp (by rw [hGc]; positivity)
      obtain ⟨g0, hg0⟩ := hGne
      have hv2 : ∀ a : V, a + (q + g0) + (q + g0) = a := by
        intro a
        rw [add_assoc, h2, add_zero]
      have hmem : ∀ x, x ∈ G ∪ G.image (fun g => g + (q + g0)) ↔
          ∃ g ∈ G, (x = g ∨ x = g + (q + g0)) := by
        intro x
        rw [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (hx | ⟨g, hg, rfl⟩)
          · exact ⟨x, hx, Or.inl rfl⟩
          · exact ⟨g, hg, Or.inr rfl⟩
        · rintro ⟨g, hg, rfl | rfl⟩
          · exact Or.inl hg
          · exact Or.inr ⟨g, hg, rfl⟩
      have hdisj : Disjoint G (G.image (fun g => g + (q + g0))) := by
        rw [Finset.disjoint_left]
        intro x hxG hx
        obtain ⟨g, hg, hgx⟩ := Finset.mem_image.mp hx
        apply hqG
        have h3 := hGcl x g g0 hxG hg hg0
        have h4 : x + g + g0 = q := by
          rw [← hgx]
          have h5 : g + (q + g0) + g + g0 = q + (g + g) + (g0 + g0) := by abel
          rw [h5, h2, h2, add_zero, add_zero]
        rwa [h4] at h3
      refine ⟨G ∪ G.image (fun g => g + (q + g0)), ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_image.mpr
          ⟨(G, q + g0), Finset.mem_product.mpr ⟨hGF, Finset.mem_univ _⟩, rfl⟩
      · apply Finset.union_subset hGS
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        have h3 := hS g q g0 (hGS hg) hqS (hGS hg0)
        rwa [add_assoc] at h3
      · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (add_left_injective (q + g0)), hGc, pow_succ]
        ring
      · intro x y z hx hy hz
        rw [hmem] at hx hy hz ⊢
        obtain ⟨g1, hg1, h1⟩ := hx
        obtain ⟨g2, hg2, h2'⟩ := hy
        obtain ⟨g3, hg3, h3⟩ := hz
        refine ⟨g1 + g2 + g3, hGcl _ _ _ hg1 hg2 hg3, ?_⟩
        rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> rcases h3 with h3 | h3 <;>
          rw [h1, h2', h3]
        all_goals first
          | (left; abel1)
          | (right; abel1)
          | (left; refine Eq.trans ?_ (hv2 (g1 + g2 + g3)); abel1)
          | (right; refine Eq.trans ?_ (hv2 (g1 + g2 + g3 + (q + g0))); abel1)

/-- Two-colouring of a hypergraph with few large edges (counting). -/
theorem propB {X : Type*} [Fintype X] [DecidableEq X] (Cs : Finset (Finset X)) (k : ℕ)
    (hk : ∀ C ∈ Cs, k ≤ C.card) (hlt : 2 * Cs.card < 2 ^ k) :
    ∃ H : Finset X, ∀ C ∈ Cs, ¬ C ⊆ H ∧ ¬ C ⊆ Hᶜ := by
  by_contra hcon
  have hall : ∀ H : Finset X, ∃ C ∈ Cs, C ⊆ H ∨ C ⊆ Hᶜ := by
    intro H
    by_contra hH
    exact hcon ⟨H, fun C hC =>
      ⟨fun h => hH ⟨C, hC, Or.inl h⟩, fun h => hH ⟨C, hC, Or.inr h⟩⟩⟩
  have hcov : (Finset.univ : Finset (Finset X)) ⊆
      Cs.biUnion (fun C => (Cᶜ.powerset.image compl) ∪ Cᶜ.powerset) := by
    intro H _
    obtain ⟨C, hC, h⟩ := hall H
    rw [Finset.mem_biUnion]
    refine ⟨C, hC, ?_⟩
    rw [Finset.mem_union]
    rcases h with h | h
    · left
      rw [Finset.mem_image]
      exact ⟨Hᶜ, Finset.mem_powerset.mpr (Finset.compl_subset_compl.mpr h), compl_compl H⟩
    · right
      exact Finset.mem_powerset.mpr (Finset.subset_compl_comm.mp h)
  have hcard : ∀ C ∈ Cs, ((Cᶜ.powerset.image compl) ∪ Cᶜ.powerset).card
      ≤ 2 * 2 ^ (Fintype.card X - k) := by
    intro C hC
    calc ((Cᶜ.powerset.image compl) ∪ Cᶜ.powerset).card
        ≤ (Cᶜ.powerset.image compl).card + Cᶜ.powerset.card := Finset.card_union_le _ _
      _ ≤ Cᶜ.powerset.card + Cᶜ.powerset.card := Nat.add_le_add_right Finset.card_image_le _
      _ = 2 * 2 ^ (Fintype.card X - C.card) := by
          rw [Finset.card_powerset, Finset.card_compl]
          ring
      _ ≤ 2 * 2 ^ (Fintype.card X - k) :=
          Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hk C hC) _))
  have h1 : 2 ^ Fintype.card X ≤ Cs.card * (2 * 2 ^ (Fintype.card X - k)) := by
    calc 2 ^ Fintype.card X = (Finset.univ : Finset (Finset X)).card := by
          rw [Finset.card_univ, Fintype.card_finset]
      _ ≤ (Cs.biUnion (fun C => (Cᶜ.powerset.image compl) ∪ Cᶜ.powerset)).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ C ∈ Cs, ((Cᶜ.powerset.image compl) ∪ Cᶜ.powerset).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ Cs, 2 * 2 ^ (Fintype.card X - k) := Finset.sum_le_sum hcard
      _ = Cs.card * (2 * 2 ^ (Fintype.card X - k)) := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨C0, hC0, _⟩ := hall ∅
  have hkn : k ≤ Fintype.card X := le_trans (hk C0 hC0) (Finset.card_le_univ C0)
  have h2 : Cs.card * (2 * 2 ^ (Fintype.card X - k)) < 2 ^ Fintype.card X := by
    calc Cs.card * (2 * 2 ^ (Fintype.card X - k))
        = (2 * Cs.card) * 2 ^ (Fintype.card X - k) := by ring
      _ < 2 ^ k * 2 ^ (Fintype.card X - k) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ Fintype.card X := by
          rw [← pow_add]
          congr 1
          omega
  omega

/-- A closed set of points `(u, t)` with `t ≠ 0` uses many slopes `u / t`. -/
theorem slope_bound {K : Type*} [Field K] [DecidableEq K]
    (S : Finset (K × K)) (T : Finset K)
    (hcl : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x + y + z ∈ S)
    (hT : ∀ p ∈ S, p.2 ∈ T) (h0 : ∀ p ∈ S, p.2 ≠ 0) :
    S.card ≤ T.card + (S.image (fun p : K × K => p.1 / p.2)).card ^ 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : K × K → K, ∀ p, σ p = p.1 / p.2 := ⟨_, fun _ => rfl⟩
  have hfun : (fun p : K × K => p.1 / p.2) = σ := funext (fun p => (hσ p).symm)
  rw [hfun]
  obtain ⟨C, hC⟩ : ∃ C : Finset K, C = S.image σ := ⟨_, rfl⟩
  rw [← hC]
  obtain ⟨a, ha⟩ : ∃ a : K → ℕ, ∀ c, a c = (S.filter (fun p => σ p = c)).card :=
    ⟨_, fun _ => rfl⟩
  have hfib : ∀ c, ∀ p ∈ S.filter (fun p => σ p = c), p.1 = c * p.2 := by
    intro c p hp
    rw [Finset.mem_filter] at hp
    have h1 := hp.2
    rw [hσ, div_eq_iff (h0 p hp.1)] at h1
    exact h1
  have h1 : S.card = ∑ c ∈ C, a c := by
    rw [hC, Finset.card_eq_sum_card_image σ S]
    exact Finset.sum_congr rfl (fun c _ => (ha c).symm)
  have h2 : ∀ c, a c ≤ T.card := by
    intro c
    rw [ha]
    apply Finset.card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      have hp0 : p ∈ S.filter (fun p => σ p = c) := hp
      exact hT p (Finset.mem_filter.mp hp0).1
    · intro p hp q hq hpq
      have hp0 : p ∈ S.filter (fun p => σ p = c) := hp
      have hq0 : q ∈ S.filter (fun p => σ p = c) := hq
      have hpq' : p.2 = q.2 := hpq
      have hp1 := hfib c p hp0
      have hq1 := hfib c q hq0
      exact Prod.ext (by rw [hp1, hq1, hpq']) hpq'
  have h3 : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → a c * a c' ≤ S.card := by
    intro c hc c' hc' hne
    rw [hC] at hc
    obtain ⟨p0, hp0, hp0c⟩ := Finset.mem_image.mp hc
    rw [ha, ha, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun pq : (K × K) × (K × K) => pq.1 + pq.2 + p0)
    · intro pq hpq
      have hpq0 : pq ∈ (S.filter (fun p => σ p = c)) ×ˢ (S.filter (fun p => σ p = c')) := hpq
      rw [Finset.mem_product] at hpq0
      exact hcl _ _ _ (Finset.mem_filter.mp hpq0.1).1 (Finset.mem_filter.mp hpq0.2).1 hp0
    · rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' heq
      have hpq0 : (p, q) ∈ (S.filter (fun p => σ p = c)) ×ˢ (S.filter (fun p => σ p = c')) :=
        hpq
      have hpq0' : (p', q') ∈
          (S.filter (fun p => σ p = c)) ×ˢ (S.filter (fun p => σ p = c')) := hpq'
      rw [Finset.mem_product] at hpq0 hpq0'
      have heq' : p + q + p0 = p' + q' + p0 := heq
      have e := add_right_cancel heq'
      have e1 : p.1 + q.1 = p'.1 + q'.1 := congrArg Prod.fst e
      have e2 : p.2 + q.2 = p'.2 + q'.2 := congrArg Prod.snd e
      have a1 := hfib c p hpq0.1
      have a2 := hfib c' q hpq0.2
      have a3 := hfib c p' hpq0'.1
      have a4 := hfib c' q' hpq0'.2
      rw [a1, a2, a3, a4] at e1
      have hsub : c - c' ≠ 0 := sub_ne_zero.mpr hne
      have k1 : (c - c') * (p.2 - p'.2) = 0 := by linear_combination e1 - c' * e2
      have k2 : p.2 = p'.2 := by
        rcases mul_eq_zero.mp k1 with h | h
        · exact absurd h hsub
        · exact sub_eq_zero.mp h
      have k3 : q.2 = q'.2 := by
        rw [k2] at e2
        exact add_left_cancel e2
      have k4 : p = p' := Prod.ext (by rw [a1, a3, k2]) k2
      have k5 : q = q' := Prod.ext (by rw [a2, a4, k3]) k3
      rw [k4, k5]
  have e1 : ∀ c ∈ C, ∑ c' ∈ C, (S.card + if c = c' then T.card * a c else 0)
      = C.card * S.card + T.card * a c := by
    intro c hc
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq, if_pos hc]
  have key : S.card * S.card ≤ S.card * (T.card + C.card ^ 2) := by
    calc S.card * S.card = (∑ c ∈ C, a c) * (∑ c' ∈ C, a c') := by rw [← h1]
      _ = ∑ c ∈ C, ∑ c' ∈ C, a c * a c' := Finset.sum_mul_sum _ _ _ _
      _ ≤ ∑ c ∈ C, ∑ c' ∈ C, (S.card + if c = c' then T.card * a c else 0) := by
          apply Finset.sum_le_sum
          intro c hc
          apply Finset.sum_le_sum
          intro c' hc'
          by_cases hcc : c = c'
          · rw [if_pos hcc, ← hcc]
            exact le_trans (Nat.mul_le_mul_right _ (h2 c)) (Nat.le_add_left _ _)
          · rw [if_neg hcc, add_zero]
            exact h3 c hc c' hc' hcc
      _ = ∑ c ∈ C, (C.card * S.card + T.card * a c) := Finset.sum_congr rfl e1
      _ = S.card * (T.card + C.card ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← h1]
          ring
  by_cases hS : S.card = 0
  · rw [hS]
    exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_left key (Nat.pos_of_ne_zero hS)

/-- Choice of the half `H` of the slopes by counting. -/
theorem core {K : Type*} [Field K] [Fintype K] [DecidableEq K] (h2 : ∀ x : K, x + x = 0)
    (m d0 : ℕ) (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ m) (T : Finset K)
    (hT0 : (0 : K) ∉ T) (hTc : T.card ≤ 2 ^ d0)
    (hnum : (2 * m * (d0 + 2) + 1) ^ 2 < 2 ^ d0) :
    ∃ H : Finset K, 2 * H.card = 2 ^ m ∧
      ∀ S : Finset (K × K), (∀ x y z, x ∈ S → y ∈ S → z ∈ S → x + y + z ∈ S) →
        (∀ p ∈ S, p.2 ∈ T) → 2 ^ (d0 + 1) ≤ S.card → ¬ (∀ p ∈ S, p.1 / p.2 ∈ H) := by
  have h2' : ∀ x : K × K, x + x = 0 := fun x => Prod.ext (h2 x.1) (h2 x.2)
  obtain ⟨F, hFc, hgen⟩ := gen_family h2' (d0 + 1)
  rw [Fintype.card_prod, hK] at hFc
  have h3 : (2 ^ m * 2 ^ m) ^ (d0 + 1 + 1) = 2 ^ (2 * m * (d0 + 2)) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  rw [h3] at hFc
  obtain ⟨Cs, hCs⟩ : ∃ Cs : Finset (Finset K),
      Cs = (F.image (fun G => G.image (fun p : K × K => p.1 / p.2))).filter
        (fun C => 2 * m * (d0 + 2) + 2 ≤ C.card) := ⟨_, rfl⟩
  have hk : ∀ C ∈ Cs, 2 * m * (d0 + 2) + 2 ≤ C.card := by
    intro C hC
    rw [hCs] at hC
    exact (Finset.mem_filter.mp hC).2
  have hlt : 2 * Cs.card < 2 ^ (2 * m * (d0 + 2) + 2) := by
    have h1 : Cs.card ≤ F.card := by
      rw [hCs]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_image_le
    have h4 : 2 ^ (2 * m * (d0 + 2) + 2) = 4 * 2 ^ (2 * m * (d0 + 2)) := by ring
    have h5 : 0 < 2 ^ (2 * m * (d0 + 2)) := by positivity
    omega
  obtain ⟨H0, hH0⟩ := propB Cs _ hk hlt
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have hsum : H0.card + H0ᶜ.card = 2 ^ m := by
    rw [Finset.card_add_card_compl, hK]
  obtain ⟨H1, hH1, hH1c⟩ : ∃ H1 : Finset K, (∀ C ∈ Cs, ¬ C ⊆ H1) ∧ 2 ^ (m - 1) ≤ H1.card := by
    by_cases h : 2 ^ (m - 1) ≤ H0.card
    · exact ⟨H0, fun C hC => (hH0 C hC).1, h⟩
    · exact ⟨H0ᶜ, fun C hC => (hH0 C hC).2, by omega⟩
  obtain ⟨H, hHsub, hHc⟩ := Finset.exists_subset_card_eq hH1c
  refine ⟨H, by rw [hHc, h2m], ?_⟩
  intro S hcl hST hSc hall
  obtain ⟨G, hGF, hGS, hGc, hGcl⟩ := hgen S hcl hSc
  have hb := slope_bound G T hGcl (fun p hp => hST p (hGS hp))
    (fun p hp hp0 => hT0 (hp0 ▸ hST p (hGS hp)))
  have hk0 : 2 * m * (d0 + 2) + 2 ≤ (G.image (fun p : K × K => p.1 / p.2)).card := by
    by_contra hcon
    have h1 : (G.image (fun p : K × K => p.1 / p.2)).card ≤ 2 * m * (d0 + 2) + 1 := by omega
    have h4 := Nat.pow_le_pow_left h1 2
    rw [hGc] at hb
    have h5 : 2 ^ (d0 + 1) = 2 * 2 ^ d0 := by ring
    omega
  have hmemC : G.image (fun p : K × K => p.1 / p.2) ∈ Cs := by
    rw [hCs]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨G, hGF, rfl⟩, hk0⟩
  apply hH1 _ hmemC
  intro c hc
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  exact hHsub (hall p (hGS hp))

/-- From a labelling of the cube with affine fibres to a partition. -/
theorem frame {n D m : ℕ} (hn : n = m + D) {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = 2 ^ m) (κ : (Fin n → ZMod 2) → I)
    (hκ : ∀ x y z, κ x = κ y → κ y = κ z → κ (x + y + z) = κ x)
    (hfib : ∀ i, (Finset.univ.filter (fun x => κ x = i)).card ≤ 2 ^ D)
    (Hs : Finset I) (hHs : 2 * Hs.card = 2 ^ m)
    (hno : ∀ s : Finset (Fin n → ZMod 2), AffineOfDim (D + 1) s → ¬ ∀ x ∈ s, κ x ∈ Hs) :
    ¬ (∀ B : Finset (Finset (Cube n)), IsPartition D B →
        ∀ H : Finset (Finset (Cube n)), H ⊆ B → 2 * H.card = B.card →
          ∃ s : Finset (Cube n), AffineOfDim (D + 1) s ∧ s ⊆ H.biUnion id) := by
  subst hn
  intro hall
  obtain ⟨fib, hfm⟩ : ∃ fib : I → Finset (Fin (m + D) → ZMod 2),
      ∀ i, fib i = Finset.univ.filter (fun x => κ x = i) := ⟨_, fun _ => rfl⟩
  have hmemfib : ∀ i x, x ∈ fib i ↔ κ x = i := by
    intro i x
    rw [hfm, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have htot : ∑ i : I, (fib i).card = 2 ^ m * 2 ^ D := by
    have h1 : (Finset.univ : Finset (Fin (m + D) → ZMod 2)).card
        = ∑ i : I, (Finset.univ.filter (fun x => κ x = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => by simp)
    simp only [hfm]
    rw [← h1]
    simp [pow_add]
  have hcard : ∀ i, (fib i).card = 2 ^ D := by
    have hle : ∀ i ∈ (Finset.univ : Finset I), (fib i).card ≤ 2 ^ D := by
      intro i _
      rw [hfm]
      exact hfib i
    have hs : ∑ i : I, (fib i).card = ∑ _i : I, 2 ^ D := by
      rw [htot, Finset.sum_const, Finset.card_univ, hI, smul_eq_mul]
    intro i
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hs i (Finset.mem_univ i)
  have hinj : Function.Injective fib := by
    intro i j hij
    have hne : (fib i).Nonempty := Finset.card_pos.mp (by rw [hcard i]; positivity)
    obtain ⟨x, hx⟩ := hne
    have hx' : x ∈ fib j := hij ▸ hx
    exact ((hmemfib i x).mp hx).symm.trans ((hmemfib j x).mp hx')
  have hB : IsPartition D (Finset.univ.image fib) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hI]
      congr 1
      omega
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨hcard i, ?_⟩
      intro x y z hx hy hz
      rw [hmemfib] at hx hy hz ⊢
      rw [hκ x y z (hx.trans hy.symm) (hy.trans hz.symm), hx]
    · intro s hs t ht hst
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [hmemfib] at hx hx'
      exact hst (by rw [← hx, ← hx'])
    · ext x
      simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
      exact ⟨fib (κ x), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        (hmemfib _ _).mpr rfl⟩
  have hHB : Hs.image fib ⊆ Finset.univ.image fib :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hHc : 2 * (Hs.image fib).card = (Finset.univ.image fib).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, hI, hHs]
  obtain ⟨s, hs, hsub⟩ := hall _ hB _ hHB hHc
  apply hno s hs
  intro x hx
  have h1 := hsub hx
  rw [Finset.mem_biUnion] at h1
  obtain ⟨t, ht, hxt⟩ := h1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  have h2 : κ x = i := (hmemfib _ _).mp hxt
  rw [h2]
  exact hi

/-- Large codimension: slopes over the field with `2^m` elements. -/
theorem case_field (n D m d0 e : ℕ) (hn : n = m + D) (hD : D = d0 + e) (hd0 : d0 + 1 ≤ m)
    (hnum : (2 * m * (d0 + 2) + 1) ^ 2 < 2 ^ d0) :
    ¬ (∀ B : Finset (Finset (Cube n)), IsPartition D B →
        ∀ H : Finset (Finset (Cube n)), H ⊆ B → 2 * H.card = B.card →
          ∃ s : Finset (Cube n), AffineOfDim (D + 1) s ∧ s ⊆ H.biUnion id) := by
  classical
  subst hD
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by omega
  have : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm0
  have h2 : ∀ x : GaloisField 2 m, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 m) = m := GaloisField.finrank 2 hm0
  obtain ⟨E⟩ : Nonempty ((Fin n → ZMod 2) ≃ₗ[ZMod 2]
      (GaloisField 2 m × ((Fin d0 → ZMod 2) × (Fin e → ZMod 2)))) := by
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    simp [hfr]
    omega
  obtain ⟨Gq⟩ : Nonempty (GaloisField 2 m ≃ₗ[ZMod 2]
      ((Fin (d0 + 1) → ZMod 2) × (Fin (m - (d0 + 1)) → ZMod 2))) := by
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    simp [hfr]
    omega
  obtain ⟨α, hαdef⟩ : ∃ α : (Fin n → ZMod 2) → GaloisField 2 m, ∀ x, α x = (E x).1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : (Fin n → ZMod 2) → GaloisField 2 m, ∀ x, τ x =
      Gq.symm ((Fin.cons (1 : ZMod 2) (E x).2.1 : Fin (d0 + 1) → ZMod 2), 0) :=
    ⟨_, fun _ => rfl⟩
  have hα3 : ∀ x y z, α (x + y + z) = α x + α y + α z := by
    intro x y z
    simp only [hαdef, map_add, Prod.fst_add]
  have hτ3 : ∀ x y z, τ (x + y + z) = τ x + τ y + τ z := by
    intro x y z
    simp only [hτdef]
    rw [← map_add, ← map_add]
    refine congrArg _ ?_
    refine Prod.ext ?_ ?_
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h111 : (1 : ZMod 2) = 1 + 1 + 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
        simpa using h111
      · simp [map_add]
    · simp
  have hτ0 : ∀ x, τ x ≠ 0 := by
    intro x hx
    rw [hτdef] at hx
    have h1 := (LinearEquiv.map_eq_zero_iff _).mp hx
    have h3 := congrFun (congrArg Prod.fst h1) 0
    simp at h3
  have hinj : ∀ x x', τ x = τ x' → (E x).2.1 = (E x').2.1 := by
    intro x x' h
    rw [hτdef, hτdef] at h
    have h1 := congrArg Prod.fst (Gq.symm.injective h)
    funext i
    have h3 := congrFun h1 i.succ
    simpa using h3
  have hEinj : ∀ x x', α x = α x' → τ x = τ x' → (E x).2.2 = (E x').2.2 → x = x' := by
    intro x x' h1 h3 h4
    rw [hαdef, hαdef] at h1
    exact E.injective (Prod.ext h1 (Prod.ext (hinj x x' h3) h4))
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (GaloisField 2 m), T = Finset.univ.image τ := ⟨_, rfl⟩
  have hT0 : (0 : GaloisField 2 m) ∉ T := by
    intro h
    rw [hTdef] at h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact hτ0 x hx
  have hTc : T.card ≤ 2 ^ d0 := by
    have hsub : T ⊆ (Finset.univ : Finset (Fin d0 → ZMod 2)).image
        (fun a => Gq.symm ((Fin.cons (1 : ZMod 2) a : Fin (d0 + 1) → ZMod 2), 0)) := by
      intro t ht
      rw [hTdef] at ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      rw [hτdef]
      exact Finset.mem_image.mpr ⟨(E x).2.1, Finset.mem_univ _, rfl⟩
    calc T.card ≤ ((Finset.univ : Finset (Fin d0 → ZMod 2)).image
          (fun a => Gq.symm ((Fin.cons (1 : ZMod 2) a : Fin (d0 + 1) → ZMod 2), 0))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d0 → ZMod 2)).card := Finset.card_image_le
      _ = 2 ^ d0 := by simp
  obtain ⟨H, hHc, hH⟩ := core h2 m d0 (by omega) hK T hT0 hTc hnum
  refine frame hn hK (fun x => α x / τ x) ?_ ?_ H hHc ?_
  · intro x y z hxy hyz
    have hxy' : α x / τ x = α y / τ y := hxy
    have hyz' : α y / τ y = α z / τ z := hyz
    have hx : α x = α x / τ x * τ x := (div_eq_iff (hτ0 x)).mp rfl
    have hy : α y = α x / τ x * τ y := (div_eq_iff (hτ0 y)).mp hxy'.symm
    have hz : α z = α x / τ x * τ z := (div_eq_iff (hτ0 z)).mp (hxy'.trans hyz').symm
    show α (x + y + z) / τ (x + y + z) = α x / τ x
    rw [div_eq_iff (hτ0 _), hα3, hτ3]
    linear_combination hx + hy + hz
  · intro c
    calc (Finset.univ.filter (fun x => α x / τ x = c)).card
        ≤ (Finset.univ : Finset ((Fin d0 → ZMod 2) × (Fin e → ZMod 2))).card := by
          apply Finset.card_le_card_of_injOn (fun x => (E x).2)
          · intro x _
            simp
          · intro x hx x' hx' h
            have hx0 : x ∈ Finset.univ.filter (fun x => α x / τ x = c) := hx
            have hx0' : x' ∈ Finset.univ.filter (fun x => α x / τ x = c) := hx'
            have hx1 : α x / τ x = c := (Finset.mem_filter.mp hx0).2
            have hx2 : α x' / τ x' = c := (Finset.mem_filter.mp hx0').2
            have h' : (E x).2 = (E x').2 := h
            have ht : τ x = τ x' := by rw [hτdef, hτdef, h']
            have ha : α x = α x' := by
              rw [(div_eq_iff (hτ0 x)).mp hx1, (div_eq_iff (hτ0 x')).mp hx2, ht]
            exact hEinj x x' ha ht (congrArg Prod.snd h')
      _ = 2 ^ (d0 + e) := by
          rw [pow_add]
          simp
  · rintro s ⟨hsc, hscl⟩ hall
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin n → ZMod 2) → GaloisField 2 m × GaloisField 2 m,
        ∀ x, ψ x = (α x, τ x) := ⟨_, fun _ => rfl⟩
    have hcl : ∀ p q r, p ∈ s.image ψ → q ∈ s.image ψ → r ∈ s.image ψ →
        p + q + r ∈ s.image ψ := by
      intro p q r hp hq hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
      refine Finset.mem_image.mpr ⟨a + b + c, hscl a b c ha hb hc, ?_⟩
      simp only [hψ, hα3, hτ3, Prod.mk_add_mk]
    have hfibψ : ∀ p ∈ s.image ψ, (s.filter (fun x => ψ x = p)).card ≤ 2 ^ e := by
      intro p _
      calc (s.filter (fun x => ψ x = p)).card
          ≤ (Finset.univ : Finset (Fin e → ZMod 2)).card := by
            apply Finset.card_le_card_of_injOn (fun x => (E x).2.2)
            · intro x _
              simp
            · intro x hx x' hx' h
              have hx0 : x ∈ s.filter (fun x => ψ x = p) := hx
              have hx0' : x' ∈ s.filter (fun x => ψ x = p) := hx'
              have h1 : ψ x = ψ x' :=
                (Finset.mem_filter.mp hx0).2.trans (Finset.mem_filter.mp hx0').2.symm
              rw [hψ, hψ] at h1
              exact hEinj x x' (congrArg Prod.fst h1) (congrArg Prod.snd h1) h
        _ = 2 ^ e := by simp
    have hle := Finset.card_le_mul_card_image s (2 ^ e) hfibψ
    have hSc : 2 ^ (d0 + 1) ≤ (s.image ψ).card := by
      rw [hsc] at hle
      have h5 : 2 ^ (d0 + e + 1) = 2 ^ e * 2 ^ (d0 + 1) := by ring
      rw [h5] at hle
      exact Nat.le_of_mul_le_mul_left hle (by positivity)
    refine hH (s.image ψ) hcl ?_ hSc ?_
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      rw [hψ, hTdef]
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      rw [hψ]
      exact hall x hx

/-- Small codimension: the multiplexer partition. -/
theorem case_mux (n D m : ℕ) (hn : n = m + D) (hm : 1 ≤ m) (hbig : 2 ^ (m - 1) ≤ D + 1) :
    ¬ (∀ B : Finset (Finset (Cube n)), IsPartition D B →
        ∀ H : Finset (Finset (Cube n)), H ⊆ B → 2 * H.card = B.card →
          ∃ s : Finset (Cube n), AffineOfDim (D + 1) s ∧ s ⊆ H.biUnion id) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hbig
  obtain ⟨e, he⟩ : ∃ e, D + 1 = 2 ^ r + e := ⟨D + 1 - 2 ^ r, by omega⟩
  obtain ⟨E⟩ : Nonempty ((Fin n → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin r → ZMod 2) × (((Fin r → ZMod 2) → ZMod 2) × (Fin e → ZMod 2)))) := by
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    simp
    omega
  obtain ⟨a, ha⟩ : ∃ a : (Fin n → ZMod 2) → (Fin r → ZMod 2), ∀ x, a x = (E x).1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ yy : (Fin n → ZMod 2) → ((Fin r → ZMod 2) → ZMod 2),
      ∀ x, yy x = (E x).2.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ rr : (Fin n → ZMod 2) → (Fin e → ZMod 2), ∀ x, rr x = (E x).2.2 :=
    ⟨_, fun _ => rfl⟩
  have ha3 : ∀ x y z, a (x + y + z) = a x + a y + a z := by
    intro x y z
    simp only [ha, map_add, Prod.fst_add]
  have hy3 : ∀ x y z, yy (x + y + z) = yy x + yy y + yy z := by
    intro x y z
    simp only [hyy, map_add, Prod.snd_add, Prod.fst_add]
  have hE : ∀ x x', a x = a x' → yy x = yy x' → rr x = rr x' → x = x' := by
    intro x x' h1 h3 h4
    rw [ha, ha] at h1
    rw [hyy, hyy] at h3
    rw [hrr, hrr] at h4
    exact E.injective (Prod.ext h1 (Prod.ext h3 h4))
  have hz3 : ∀ c : ZMod 2, c + c + c = c := by decide
  have hI : Fintype.card ((Fin r → ZMod 2) × ZMod 2) = 2 ^ (r + 1) := by
    simp [pow_succ]
  have hHs : 2 * ((Finset.univ : Finset (Fin r → ZMod 2)) ×ˢ ({0} : Finset (ZMod 2))).card
      = 2 ^ (r + 1) := by
    simp [pow_succ, mul_comm]
  refine frame hn hI (fun x => (a x, yy x (a x))) ?_ ?_ _ hHs ?_
  · intro x y z hxy hyz
    have e1 : a x = a y := congrArg Prod.fst hxy
    have e2 : a y = a z := congrArg Prod.fst hyz
    have f1 : yy x (a x) = yy y (a y) := congrArg Prod.snd hxy
    have f2 : yy y (a y) = yy z (a z) := congrArg Prod.snd hyz
    have hax : a (x + y + z) = a x := by
      rw [ha3, ← e2, ← e1]
      funext i
      exact hz3 _
    rw [← e2, ← e1] at f2
    rw [← e1] at f1
    show (a (x + y + z), yy (x + y + z) (a (x + y + z))) = (a x, yy x (a x))
    rw [hax, hy3]
    refine Prod.ext rfl ?_
    show yy x (a x) + yy y (a x) + yy z (a x) = yy x (a x)
    rw [← f2, ← f1]
    exact hz3 _
  · rintro ⟨a0, c⟩
    calc (Finset.univ.filter (fun x => (a x, yy x (a x)) = (a0, c))).card
        ≤ (Finset.univ : Finset ((↥((Finset.univ : Finset (Fin r → ZMod 2)).erase a0)
            → ZMod 2) × (Fin e → ZMod 2))).card := by
          apply Finset.card_le_card_of_injOn (fun x =>
            ((fun b : ↥((Finset.univ : Finset (Fin r → ZMod 2)).erase a0) => yy x b.1), rr x))
          · intro x _
            simp
          · intro x hx x' hx' h
            have hx0 : x ∈ Finset.univ.filter (fun x => (a x, yy x (a x)) = (a0, c)) := hx
            have hx0' : x' ∈ Finset.univ.filter (fun x => (a x, yy x (a x)) = (a0, c)) := hx'
            have h1 := (Finset.mem_filter.mp hx0).2
            have h1' := (Finset.mem_filter.mp hx0').2
            have ax : a x = a0 := congrArg Prod.fst h1
            have ax' : a x' = a0 := congrArg Prod.fst h1'
            have cx : yy x (a x) = c := congrArg Prod.snd h1
            have cx' : yy x' (a x') = c := congrArg Prod.snd h1'
            rw [ax] at cx
            rw [ax'] at cx'
            have hy := congrArg Prod.fst h
            have hr : rr x = rr x' := congrArg Prod.snd h
            refine hE x x' (ax.trans ax'.symm) ?_ hr
            funext b
            by_cases hb : b = a0
            · rw [hb]
              exact cx.trans cx'.symm
            · exact congrFun hy ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
      _ = 2 ^ D := by
          have h5 : 0 < 2 ^ r := by positivity
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ a0), ZMod.card, Fintype.card_fin]
          rw [← pow_add]
          congr 1
          omega
  · rintro s ⟨hsc, hscl⟩ hall
    have hy0 : ∀ x ∈ s, yy x (a x) = 0 := by
      intro x hx
      have h := hall x hx
      have h' : (a x, yy x (a x)) ∈
          (Finset.univ : Finset (Fin r → ZMod 2)) ×ˢ ({0} : Finset (ZMod 2)) := h
      exact Finset.mem_singleton.mp (Finset.mem_product.mp h').2
    obtain ⟨P, hP⟩ : ∃ P : Finset (Fin r → ZMod 2), P = s.image a := ⟨_, rfl⟩
    have key : ∀ x ∈ s, ∀ x' ∈ s, a x = a x' → ∀ b ∈ P, yy x b = yy x' b := by
      intro x hx x' hx' hxx b hb
      rw [hP] at hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      have hv := hscl x x' w hx hx' hw
      have hav : a (x + x' + w) = a w := by
        rw [ha3, hxx]
        have h5 : a x' + a x' = 0 := by
          funext i
          show a x' i + a x' i = 0
          exact CharTwo.add_self_eq_zero _
        rw [h5, zero_add]
      have h0 := hy0 _ hv
      rw [hav, hy3] at h0
      have hw0 := hy0 w hw
      have h0' : yy x (a w) + yy x' (a w) + yy w (a w) = 0 := h0
      rw [hw0, add_zero] at h0'
      exact CharTwo.add_eq_zero.mp h0'
    have hcard : s.card ≤ (P ×ˢ (Finset.univ :
        Finset ((↥(Pᶜ) → ZMod 2) × (Fin e → ZMod 2)))).card := by
      apply Finset.card_le_card_of_injOn
        (fun x => (a x, ((fun b : ↥(Pᶜ) => yy x b.1), rr x)))
      · intro x hx
        have hx0 : x ∈ s := hx
        have h5 : (a x, ((fun b : ↥(Pᶜ) => yy x b.1), rr x)) ∈ P ×ˢ (Finset.univ :
            Finset ((↥(Pᶜ) → ZMod 2) × (Fin e → ZMod 2))) :=
          Finset.mem_product.mpr
            ⟨by rw [hP]; exact Finset.mem_image_of_mem a hx0, Finset.mem_univ _⟩
        exact h5
      · intro x hx x' hx' h
        have hx0 : x ∈ s := hx
        have hx0' : x' ∈ s := hx'
        have h1 : a x = a x' := congrArg Prod.fst h
        have h3 := congrArg (fun p => p.2.1) h
        have h4 : rr x = rr x' := congrArg (fun p => p.2.2) h
        refine hE x x' h1 ?_ h4
        funext b
        by_cases hb : b ∈ P
        · exact key x hx0 x' hx0' h1 b hb
        · exact congrFun h3 ⟨b, Finset.mem_compl.mpr hb⟩
    have hc2 : (Finset.univ : Finset ((↥(Pᶜ) → ZMod 2) × (Fin e → ZMod 2))).card
        = 2 ^ (2 ^ r - P.card) * 2 ^ e := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
        Finset.card_compl, ZMod.card, Fintype.card_fin]
    rw [hsc, Finset.card_product, hc2] at hcard
    have hP1 : P.card ≤ 2 ^ r := by
      have h5 := Finset.card_le_univ P
      simpa using h5
    have hlt : P.card < 2 ^ P.card := P.card.lt_two_pow_self
    have hfin : P.card * (2 ^ (2 ^ r - P.card) * 2 ^ e) < 2 ^ (D + 1) := by
      calc P.card * (2 ^ (2 ^ r - P.card) * 2 ^ e)
          < 2 ^ P.card * (2 ^ (2 ^ r - P.card) * 2 ^ e) :=
            Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 2 ^ (D + 1) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
    omega

theorem numB (k : ℕ) : (2 * (k + 21) * (k + 20 + 2) + 1) ^ 2 < 2 ^ (k + 20) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h5 : 5 * (2 * (k + 1 + 21) * (k + 1 + 20 + 2) + 1)
        ≤ 7 * (2 * (k + 21) * (k + 20 + 2) + 1) := by nlinarith [Nat.zero_le (k * k)]
    have h25 := Nat.mul_le_mul h5 h5
    have e : 2 ^ (k + 1 + 20) = 2 * 2 ^ (k + 20) := by ring
    rw [e]
    nlinarith [h25, ih]

end MO291088

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291088.main) := by
  rintro ⟨d, hgrow, N, hN⟩
  obtain ⟨N1, hN1⟩ := hgrow (5 / Real.log 2)
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, N ≤ n ∧ N1 ≤ n ∧ 2097152 ≤ n :=
    ⟨max (max N N1) 2097152, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨hdn, hall⟩ := hN n hn1
  have hlog := hN1 n hn2
  obtain ⟨D, hD⟩ : ∃ D, D = d n := ⟨_, rfl⟩
  rw [← hD] at hdn hall hlog
  have hpow : n ^ 5 ≤ 2 ^ D := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : 5 * Real.log (n : ℝ) ≤ (D : ℝ) * Real.log 2 := by
      calc 5 * Real.log (n : ℝ) = 5 / Real.log 2 * Real.log (n : ℝ) * Real.log 2 := by
            field_simp
        _ ≤ (D : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hlog hl2.le
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have h0 : 0 < n := by omega
      exact_mod_cast h0
    have h6 : Real.log ((n : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ D) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    have h7 : (n : ℝ) ^ 5 ≤ (2 : ℝ) ^ D :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h6
    exact_mod_cast h7
  obtain ⟨m, hnm, hm1⟩ : ∃ m, n = m + D ∧ 1 ≤ m := ⟨n - D, by omega, by omega⟩
  by_cases hsmall : m ≤ 20
  · refine MO291088.case_mux n D m hnm hm1 ?_ hall
    have h19 : 2 ^ (m - 1) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h19' : (2 : ℕ) ^ 19 = 524288 := by norm_num
    omega
  · by_cases hc : D + 1 ≤ m
    · refine MO291088.case_field n D m D 0 hnm (by omega) hc ?_ hall
      have h1 : 2 * m * (D + 2) + 1 ≤ 3 * n * n := by
        subst hnm
        nlinarith [Nat.zero_le (m * D), Nat.zero_le (D * D), Nat.zero_le (m * m)]
      have h3 : (2 * m * (D + 2) + 1) ^ 2 ≤ (3 * n * n) ^ 2 := Nat.pow_le_pow_left h1 2
      have h4 : (3 * n * n) ^ 2 < n ^ 5 := by
        calc (3 * n * n) ^ 2 = 9 * n ^ 4 := by ring
          _ < n * n ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = n ^ 5 := by ring
      exact lt_of_le_of_lt h3 (lt_of_lt_of_le h4 hpow)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 21 := ⟨m - 21, by omega⟩
      exact MO291088.case_field n D (k + 21) (k + 20) (D - (k + 20)) hnm (by omega) (by omega)
        (MO291088.numB k) hall
