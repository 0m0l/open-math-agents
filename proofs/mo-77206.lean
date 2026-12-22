import OMAStatements.S_mo_77206

/-!
Proof for MathOverflow 77206. We use the test-set approach of Conti and
Traverso (1991) and a Graver basis construction. Dickson's lemma makes the
componentwise minimal nontrivial relations finite. A minimal improving pair
must be one of them, since a decomposition of an improvement has at least
one improving summand. For termination, Dickson's lemma applied to a
hypothetical infinite run produces a negative-cost direction in the kernel.
-/

-- Credit: @fallen-blossom

open OMA.S_mo_77206

private theorem splitExp {n : ℕ} {x y : Exp n} (h : x ≤ y) :
    ∃ z : Exp n, y = x + z := by
  refine ⟨fun i => y i - x i, ?_⟩
  funext i
  exact (Nat.add_sub_of_le (h i)).symm

private theorem exp_le_add {n : ℕ} (x y : Exp n) : y ≤ x + y :=
  fun _ => Nat.le_add_left _ _

theorem OMA.solution : type_of% @OMA.S_mo_77206.main := by
  classical
  intro n B _ A
  constructor
  · let R : Set (Exp n × Exp n) := {p | A p.1 = A p.2 ∧ p.1 ≠ p.2}
    let M : Set (Exp n × Exp n) := {p | Minimal (· ∈ R) p}
    have hanti : IsAntichain (· ≤ ·) M := by
      intro p hp q hq hne hle
      exact hne (le_antisymm hle (hq.2 hp.1 hle))
    let hfin := WellQuasiOrderedLE.finite_of_isAntichain hanti
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · intro p hp
      exact (hfin.mem_toFinset.mp hp).1
    intro C _ _ _ c x y ha hc
    let I : Set (Exp n × Exp n) := {p | A p.1 = A p.2 ∧ c p.2 < c p.1}
    have hxy : (x, y) ∈ I := ⟨ha, hc⟩
    obtain ⟨⟨u, v⟩, huv, hmin⟩ :=
      (Set.isPWO_of_wellQuasiOrderedLE I).exists_le_minimal hxy
    obtain ⟨he, hi⟩ : A u = A v ∧ c v < c u := hmin.1
    refine ⟨(u, v), hfin.mem_toFinset.mpr ?_, huv.1, huv.2, hi⟩
    refine ⟨⟨he, fun h => hi.ne (congrArg c h.symm)⟩, ?_⟩
    rintro ⟨s, t⟩ ⟨hst, hne⟩ hle
    change A s = A t at hst
    change s ≠ t at hne
    by_cases h : c t < c s
    · exact hmin.2 (y := (s, t)) ⟨hst, h⟩ hle
    obtain ⟨w, hw⟩ := splitExp (show s ≤ u from hle.1)
    obtain ⟨z, hz⟩ := splitExp (show t ≤ v from hle.2)
    rw [hw, hz, map_add, map_add, hst] at he
    rw [hw, hz, map_add, map_add] at hi
    have hzw : c z < c w := by
      by_contra h'
      exact hi.not_ge (add_le_add (le_of_not_gt h) (le_of_not_gt h'))
    have hrest : (w, z) ∈ I := ⟨add_left_cancel he, hzw⟩
    have hsmall : (w, z) ≤ (u, v) := by
      rw [hw, hz]
      exact ⟨exp_le_add s w, exp_le_add t z⟩
    have hrev := hmin.2 hrest hsmall
    have heq : (w, z) = (u, v) := le_antisymm hsmall hrev
    have hw' : w = u := congrArg Prod.fst heq
    have hz' : z = v := congrArg Prod.snd heq
    have hs : s = 0 := by
      funext i
      have hsi : w i = s i + w i := congrFun (hw'.trans hw) i
      change s i = 0
      omega
    have ht : t = 0 := by
      funext i
      have hti : z i = t i + z i := congrFun (hz'.trans hz) i
      change t i = 0
      omega
    exact (hne (hs.trans ht.symm)).elim
  · intro c G hrel hcov
    have step : ∀ x y, Pivot c G x y → A y = A x ∧ c y < c x := by
      rintro x y ⟨p, hp, hc, z, rfl, rfl⟩
      rw [map_add, map_add, map_add, map_add, (hrel p hp).1]
      exact ⟨rfl, add_lt_add_left hc _⟩
    have stop : ∀ x, (¬ ∃ y, Pivot c G x y) ↔ Optimal A c x := by
      intro x
      constructor
      · intro h y hy
        by_contra hbad
        obtain ⟨p, hp, hpx, hi⟩ := hcov x y hy.symm (lt_of_not_ge hbad)
        obtain ⟨z, hz⟩ := splitExp hpx
        exact h ⟨p.2 + z, p, hp, hi, z, hz, rfl⟩
      · rintro h ⟨y, hy⟩
        exact (step x y hy).2.not_ge (h y (step x y hy).1)
    refine ⟨step, stop, ?_⟩
    by_cases hneg : ∃ p ∈ G, p.1 = 0 ∧ c p.2 < 0
    · refine Or.inl ⟨hneg, ?_⟩
      obtain ⟨p, hp, hp0, hi⟩ := hneg
      have ha : A p.2 = 0 := by rw [← (hrel p hp).1, hp0, map_zero]
      intro x k
      have iter (m : ℕ) : ∃ y, A y = A x ∧ c y ≤ c x - (m : ℤ) := by
        induction m with
        | zero => exact ⟨x, rfl, by simp⟩
        | succ m ih =>
          obtain ⟨y, hy, hcy⟩ := ih
          refine ⟨y + p.2, by rw [map_add, hy, ha, add_zero], ?_⟩
          rw [map_add]
          omega
      obtain ⟨y, hy, hcy⟩ := iter (c x - k + 1).toNat
      exact ⟨y, hy, by omega⟩
    refine Or.inr ⟨hneg, ?_⟩
    have wf : WellFounded (fun y x => Pivot c G x y) := by
      apply wellFounded_iff_isEmpty_descending_chain.mpr
      constructor
      rintro ⟨f, hf⟩
      have images (m : ℕ) : A (f m) = A (f 0) := by
        induction m with
        | zero => rfl
        | succ m ih => exact (step _ _ (hf m)).1.trans ih
      have strict : StrictAnti (fun m => c (f m)) :=
        strictAnti_nat_of_succ_lt fun m => (step _ _ (hf m)).2
      obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le f
      obtain ⟨d, hd⟩ := splitExp hle
      have ha := (images j).trans (images i).symm
      have hlt : c (f j) < c (f i) := strict hij
      rw [hd, map_add] at ha hlt
      have ha' : A d = 0 := add_left_cancel (ha.trans (add_zero _).symm)
      have hc' : c d < 0 := lt_of_add_lt_add_left (hlt.trans_eq (add_zero _).symm)
      obtain ⟨p, hp, hzero, hp'⟩ := hcov 0 d (by rw [map_zero, ha']) (by rw [map_zero]; exact hc')
      have hp0 : p.1 = 0 := by
        funext l
        exact Nat.eq_zero_of_le_zero (hzero l)
      rw [hp0, map_zero] at hp'
      exact hneg ⟨p, hp, hp0, hp'⟩
    refine ⟨wf, ?_⟩
    intro x
    induction x using wf.induction with
    | h x ih =>
      by_cases hx : ∃ y, Pivot c G x y
      · obtain ⟨y, hy⟩ := hx
        obtain ⟨z, hz, haz, hopt⟩ := ih y hy
        exact ⟨z, hz.head hy, haz.trans (step x y hy).1, hopt⟩
      · exact ⟨x, .refl, rfl, (stop x).mp hx⟩

