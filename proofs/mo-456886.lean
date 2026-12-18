import OMAStatements.S_mo_456886
import Mathlib

/-!
`recover z` picks (by `Classical.epsilon`) some `a` compatible with `z`; under uniqueness it is `m`.
For the bound, a bad `x` lies in `⋃_{a ≠ m} ∏_i T_i(a)`, where `T_i(a)` is empty if `C i = 0`
and otherwise sits inside `S_d = {t | ∃ y, t^2 - y^2 = d}` with `d = (a - m)/C i ≠ 0`.
Counting the `p - 1` solutions of `t^2 - y^2 = d` (in bijection with nonzero `u = t - y`) by
fibres over `t`, each `t ∈ S_d` has two values of `y` unless `t^2 = d` (at most two such `t`),
so `2 |S_d| ≤ p + 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456886.main := by
  intro p n hp hp2 C
  classical
  have hp0 : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2le : 2 ≤ p := hp.out.two_le
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne
  have hS : ∀ d : ZMod p, d ≠ 0 →
      (Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d)).card ≤ (p + 1) / 2 := by
    intro d hd
    obtain ⟨P, hPdef⟩ : ∃ P : Finset (ZMod p × ZMod p),
        P = Finset.univ.filter (fun q : ZMod p × ZMod p => q.1 ^ 2 - q.2 ^ 2 = d) := ⟨_, rfl⟩
    obtain ⟨F, hFdef⟩ : ∃ F : Finset (ZMod p),
        F = Finset.univ.filter (fun t : ZMod p => t ^ 2 = d) := ⟨_, rfl⟩
    have hdiff : ∀ q : ZMod p × ZMod p, q.1 ^ 2 - q.2 ^ 2 = d → q.1 - q.2 ≠ 0 := by
      intro q hq h0
      apply hd
      rw [← hq, sub_eq_zero.1 h0, sub_self]
    have hP : P.card = p - 1 := by
      have hE : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [← hE, hPdef]
      apply Finset.card_nbij' (fun q => q.1 - q.2)
        (fun u => ((u + d / u) / 2, (d / u - u) / 2))
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨hdiff q hq.2, Finset.mem_univ _⟩
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_erase] at hu
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hw : u * (d / u) = d := mul_div_cancel₀ d hu.1
        show ((u + d / u) / 2) ^ 2 - ((d / u - u) / 2) ^ 2 = d
        linear_combination (4 * (2 : ZMod p)⁻¹ ^ 2) * hw + d * (2 * 2⁻¹ + 1) * h2
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        have hu := hdiff q hq.2
        have hw : d / (q.1 - q.2) = q.1 + q.2 := by
          rw [div_eq_iff hu, ← hq.2]
          ring
        show ((q.1 - q.2 + d / (q.1 - q.2)) / 2, (d / (q.1 - q.2) - (q.1 - q.2)) / 2) = q
        rw [hw]
        refine Prod.ext ?_ ?_
        · show (q.1 - q.2 + (q.1 + q.2)) / 2 = q.1
          linear_combination q.1 * h2
        · show (q.1 + q.2 - (q.1 - q.2)) / 2 = q.2
          linear_combination q.2 * h2
      · intro u _
        show (u + d / u) / 2 - (d / u - u) / 2 = u
        linear_combination u * h2
    have hF : F.card ≤ 2 := by
      rcases F.eq_empty_or_nonempty with hF0 | ⟨t0, ht0⟩
      · rw [hF0, Finset.card_empty]
        exact Nat.zero_le _
      · rw [hFdef, Finset.mem_filter] at ht0
        have hsub : F ⊆ {t0, -t0} := by
          intro t ht
          rw [hFdef, Finset.mem_filter] at ht
          have hm : (t - t0) * (t + t0) = 0 := by
            linear_combination ht.2 - ht0.2
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases mul_eq_zero.1 hm with h | h
          · exact Or.inl (sub_eq_zero.1 h)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsum : P.card = ∑ t, (P.filter (fun q => q.1 = t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    have hFsum : F.card = ∑ t, (if t ^ 2 = d then 1 else 0) := by
      rw [hFdef, Finset.card_filter]
    have hfib : ∀ t ∈ Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d),
        2 ≤ (P.filter (fun q => q.1 = t)).card + (if t ^ 2 = d then 1 else 0) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨y, hy⟩ := ht.2
      by_cases hy0 : y = 0
      · have htd : t ^ 2 = d := by
          rw [← hy, hy0]
          ring
        rw [if_pos htd]
        have hpos : 0 < (P.filter (fun q => q.1 = t)).card := by
          refine Finset.card_pos.2 ⟨(t, 0), Finset.mem_filter.2 ⟨?_, rfl⟩⟩
          rw [hPdef, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          show t ^ 2 - 0 ^ 2 = d
          rw [← htd]
          ring
        omega
      · have hne : (t, y) ≠ (t, -y) := by
          intro h
          have h' : y = -y := congrArg Prod.snd h
          apply hy0
          have h3 : (2 : ZMod p) * y = 0 := by linear_combination h'
          exact (mul_eq_zero.1 h3).resolve_left two_ne
        have hsub : ({(t, y), (t, -y)} : Finset (ZMod p × ZMod p))
            ⊆ P.filter (fun q => q.1 = t) := by
          intro q hq
          rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rw [Finset.mem_filter, hPdef, Finset.mem_filter]
          rcases hq with rfl | rfl
          · exact ⟨⟨Finset.mem_univ _, hy⟩, rfl⟩
          · refine ⟨⟨Finset.mem_univ _, ?_⟩, rfl⟩
            show t ^ 2 - (-y) ^ 2 = d
            rw [← hy]
            ring
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair_eq_two_iff.2 hne] at hc
        omega
    have key : 2 * (Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d)).card
        ≤ P.card + F.card := by
      calc 2 * (Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d)).card
          = ∑ _t ∈ Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d),
            ((P.filter (fun q => q.1 = t)).card + (if t ^ 2 = d then 1 else 0)) :=
            Finset.sum_le_sum hfib
        _ = ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d),
              (P.filter (fun q => q.1 = t)).card
            + ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ∃ y, t ^ 2 - y ^ 2 = d),
              (if t ^ 2 = d then 1 else 0) := Finset.sum_add_distrib
        _ ≤ ∑ t, (P.filter (fun q => q.1 = t)).card + ∑ t, (if t ^ 2 = d then 1 else 0) :=
            add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
              (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        _ = P.card + F.card := by rw [← hsum, ← hFsum]
    omega
  refine ⟨fun z => Classical.epsilon (fun a => ∀ i, ∃ y, a + C i * y ^ 2 = z i),
    fun m => ⟨?_, ?_⟩⟩
  · intro x hx
    exact hx _ (Classical.epsilon_spec
      (p := fun a => ∀ i, ∃ y, a + C i * y ^ 2 = m + C i * x i ^ 2) ⟨m, fun i => ⟨x i, rfl⟩⟩)
  · have hT : ∀ a : ZMod p, a ≠ m → ∀ i,
        (Finset.univ.filter (fun t : ZMod p => ∃ y, a + C i * y ^ 2 = m + C i * t ^ 2)).card
          ≤ (p + 1) / 2 := by
      intro a ha i
      by_cases hc : C i = 0
      · have h0 : Finset.univ.filter
            (fun t : ZMod p => ∃ y, a + C i * y ^ 2 = m + C i * t ^ 2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro t - ⟨y, hy⟩
          rw [hc, zero_mul, zero_mul, add_zero, add_zero] at hy
          exact ha hy
        rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      · refine (Finset.card_le_card ?_).trans
          (hS ((a - m) / C i) (div_ne_zero (sub_ne_zero.2 ha) hc))
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        obtain ⟨y, hy⟩ := ht.2
        refine ⟨Finset.mem_univ _, y, ?_⟩
        rw [eq_div_iff hc]
        linear_combination (-1 : ZMod p) * hy
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Finset.univ.filter
        (fun x : Fin n → ZMod p => ∃ a, a ≠ m ∧ OMA.S_mo_456886.compatible C x m a)
        ⊆ (Finset.univ.erase m).biUnion (fun a => Fintype.piFinset (fun i =>
          Finset.univ.filter (fun t : ZMod p => ∃ y, a + C i * y ^ 2 = m + C i * t ^ 2))) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨a, ha, hc⟩ := hx.2
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc i⟩
    have hE : (Finset.univ.erase m).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    refine (Finset.card_le_card hsub).trans ?_
    rw [← hE]
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun a ha => ?_)
    rw [Fintype.card_piFinset]
    have ha' : a ≠ m := (Finset.mem_erase.1 ha).1
    calc ∏ i, (Finset.univ.filter
          (fun t : ZMod p => ∃ y, a + C i * y ^ 2 = m + C i * t ^ 2)).card
        ≤ ((p + 1) / 2) ^ (Finset.univ : Finset (Fin n)).card :=
          Finset.prod_le_pow_card _ _ _ (fun i _ => hT a ha' i)
      _ = ((p + 1) / 2) ^ n := by rw [Finset.card_univ, Fintype.card_fin]
