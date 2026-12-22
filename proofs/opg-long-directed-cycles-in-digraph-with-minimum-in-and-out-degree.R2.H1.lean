import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2

-- Step opg-long-directed-cycles-in-digraph-with-minimum-in-and-out-degree.R2.H1: hypothesis H1 of reduction opg-long-directed-cycles-in-digraph-with-minimum-in-and-out-degree.R2
-- Credit: Claude (claude-opus-5-5)
-- H1 := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],     3 ≤ Fintype.card V → IsOriented G → IsStrong G →     (∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) →     HasDirectedCycleOfLength G (Fintype.card V)

-- Camion's theorem, via Moon's cycle extension argument.  A cycle of length `k` is encoded as a
-- `k`-periodic sequence `c : ℕ → V`, injective on `[0, k)`, with an arc from `c i` to `c (i+1)`.

private lemma camion_per_mod {V : Type} {c : ℕ → V} {k : ℕ} (hP : ∀ i, c (i + k) = c i)
    (i : ℕ) : c i = c (i % k) := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  generalize i / k = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hP, ih]

private lemma camion_rot {V : Type} {c : ℕ → V} {k : ℕ} (hk : 0 < k)
    (hP : ∀ i, c (i + k) = c i)
    (hI : ∀ i j, i < k → j < k → c i = c j → i = j) (s : ℕ) :
    ∀ i j, i < k → j < k → c (i + s) = c (j + s) → i = j := by
  intro i j hi hj h
  rw [camion_per_mod hP (i + s), camion_per_mod hP (j + s)] at h
  have h1 := hI _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) h
  have h2 : i % k = j % k := Nat.ModEq.add_right_cancel' s h1
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

private lemma camion_succ_mod {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (i + 1) % (k + 1) = if i % (k + 1) = k then 0 else i % (k + 1) + 1 := by
  have hr : i % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The residues `1..k` (resp. `2..k`) of a `k`-cycle are distinct, `k` playing the role of `0`. -/
private lemma camion_inj_tail {V : Type} {c : ℕ → V} {k : ℕ} (hk : 1 ≤ k)
    (hP : ∀ i, c (i + k) = c i)
    (hI : ∀ i j, i < k → j < k → c i = c j → i = j) (i j : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (h : c i = c j) : i = j := by
  rw [camion_per_mod hP i, camion_per_mod hP j] at h
  have := hI _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
  rcases Nat.lt_or_ge i k with hi | hi <;> rcases Nat.lt_or_ge j k with hj | hj
  · rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · rw [Nat.mod_eq_of_lt hi, show j = k by omega, Nat.mod_self] at this; omega
  · rw [Nat.mod_eq_of_lt hj, show i = k by omega, Nat.mod_self] at this; omega
  · omega

/-- Insert `v` between `c 0` and `c 1`. -/
private lemma camion_insert {V : Type} (G : Digraph V) {c : ℕ → V} {k : ℕ} (hk : 1 ≤ k)
    (hP : ∀ i, c (i + k) = c i)
    (hI : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hA : ∀ i, G.Adj (c i) (c (i + 1))) (v : V) (hv : ∀ i, c i ≠ v)
    (h0 : G.Adj (c 0) v) (h1 : G.Adj v (c 1)) :
    ∃ d : ℕ → V, (∀ i, d (i + (k + 1)) = d i) ∧
      (∀ i j, i < k + 1 → j < k + 1 → d i = d j → i = j) ∧
      (∀ i, G.Adj (d i) (d (i + 1))) := by
  refine ⟨fun i => if i % (k + 1) = 0 then v else c (i % (k + 1)), ?_, ?_, ?_⟩
  · intro i
    simp only [Nat.add_mod_right]
  · intro i j hi hj h
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    split_ifs at h with h1 h2 h2
    · omega
    · exact absurd h.symm (hv _)
    · exact absurd h (hv _)
    · exact camion_inj_tail hk hP hI i j (by omega) (by omega) (by omega) (by omega) h
  · intro i
    have hs := camion_succ_mod hk i
    have hr : i % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    have hck : c k = c 0 := by simpa using hP 0
    show G.Adj (if i % (k + 1) = 0 then v else c (i % (k + 1)))
      (if (i + 1) % (k + 1) = 0 then v else c ((i + 1) % (k + 1)))
    rw [hs]
    generalize i % (k + 1) = r at hr ⊢
    by_cases hrk : r = k
    · rw [if_pos hrk, if_pos rfl, if_neg (show ¬ (r = 0) by omega), hrk, hck]
      exact h0
    · rw [if_neg hrk, if_neg (show ¬ (r + 1 = 0) by omega)]
      by_cases hr0 : r = 0
      · rw [if_pos hr0, hr0]
        exact h1
      · rw [if_neg hr0]
        exact hA r

/-- Replace `c 1` by the arc `b → a`, where `b` is dominated by the whole cycle and `a`
dominates it. -/
private lemma camion_replace {V : Type} (G : Digraph V) {c : ℕ → V} {k : ℕ} (hk : 2 ≤ k)
    (hP : ∀ i, c (i + k) = c i)
    (hI : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hA : ∀ i, G.Adj (c i) (c (i + 1))) (a b : V) (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b)
    (hab : a ≠ b) (hba : G.Adj b a) (haC : ∀ i, G.Adj a (c i)) (hCb : ∀ i, G.Adj (c i) b) :
    ∃ d : ℕ → V, (∀ i, d (i + (k + 1)) = d i) ∧
      (∀ i j, i < k + 1 → j < k + 1 → d i = d j → i = j) ∧
      (∀ i, G.Adj (d i) (d (i + 1))) := by
  refine ⟨fun i => if i % (k + 1) = 0 then b else if i % (k + 1) = 1 then a
    else c (i % (k + 1)), ?_, ?_, ?_⟩
  · intro i
    simp only [Nat.add_mod_right]
  · intro i j hi hj h
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    split_ifs at h with h1 h2 h3 h4 h3 h4 h2 h3 h4 h5 <;> first
      | omega
      | exact absurd h hab
      | exact absurd h hab.symm
      | exact absurd h.symm (hb _)
      | exact absurd h.symm (ha _)
      | exact absurd h (hb _)
      | exact absurd h (ha _)
      | exact camion_inj_tail (by omega) hP hI i j (by omega) (by omega) (by omega) (by omega) h
  · intro i
    have hs := camion_succ_mod (show 1 ≤ k by omega) i
    have hr : i % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    show G.Adj (if i % (k + 1) = 0 then b else if i % (k + 1) = 1 then a else c (i % (k + 1)))
      (if (i + 1) % (k + 1) = 0 then b else if (i + 1) % (k + 1) = 1 then a
        else c ((i + 1) % (k + 1)))
    rw [hs]
    generalize i % (k + 1) = r at hr ⊢
    by_cases hrk : r = k
    · rw [if_pos hrk, if_pos rfl, if_neg (show ¬ (r = 0) by omega),
        if_neg (show ¬ (r = 1) by omega)]
      exact hCb _
    · rw [if_neg hrk, if_neg (show ¬ (r + 1 = 0) by omega)]
      by_cases hr0 : r = 0
      · rw [if_pos hr0, hr0, if_pos (show (0 : ℕ) + 1 = 1 by rfl)]
        exact hba
      · rw [if_neg hr0]
        by_cases hr1 : r = 1
        · rw [if_pos hr1, hr1, if_neg (show ¬ ((1 : ℕ) + 1 = 1) by omega)]
          exact haC _
        · rw [if_neg hr1, if_neg (show ¬ (r + 1 = 1) by omega)]
          exact hA r

theorem OMA.solution :
    OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H1 := by
  intro V _ _ G _ hcard hor hstr htot
  classical
  -- every vertex has an out-neighbour
  have hout : ∀ x, ∃ y, G.Adj x y := by
    intro x
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    rcases Relation.ReflTransGen.cases_head (hstr x y) with h | ⟨z, hz, _⟩
    · exact absurd h.symm hy
    · exact ⟨z, hz⟩
  choose f hf using hout
  -- predicate: there is a cycle of length k
  let Q : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ c : ℕ → V, (∀ i, c (i + k) = c i) ∧
      (∀ i j, i < k → j < k → c i = c j → i = j) ∧ (∀ i, G.Adj (c i) (c (i + 1)))
  have hbound : ∀ k, Q k → k ≤ Fintype.card V := by
    rintro k ⟨_, c, _, hI, _⟩
    have hinj : Function.Injective (fun i : Fin k => c i) := by
      intro i j h
      exact Fin.ext (hI _ _ i.2 j.2 h)
    simpa using Fintype.card_le_of_injective _ hinj
  -- an initial cycle from the functional graph of `f`
  have hQ0 : ∃ k, Q k := by
    obtain ⟨x⟩ : Nonempty V := inferInstance
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
    obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ f^[i] x = f^[j] x := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, heq⟩
      · exact ⟨j, i, h, heq.symm⟩
    set y := f^[i] x with hy
    have hper : Function.IsPeriodicPt f (j - i) y := by
      show f^[j - i] (f^[i] x) = f^[i] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact heq.symm
    have hmem := Function.mk_mem_periodicPts (by omega) hper
    refine ⟨Function.minimalPeriod f y, Function.minimalPeriod_pos_of_mem_periodicPts hmem,
      fun t => f^[t] y, ?_, ?_, ?_⟩
    · intro t
      simp only
      rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
    · intro a b ha hb h
      exact Function.iterate_injOn_Iio_minimalPeriod ha hb h
    · intro t
      simp only
      rw [Function.iterate_succ_apply']
      exact hf _
  obtain ⟨k0, hk0⟩ := hQ0
  set K := Nat.findGreatest Q (Fintype.card V) with hKdef
  have hK : Q K := Nat.findGreatest_spec (hbound k0 hk0) hk0
  have hKle : K ≤ Fintype.card V := hbound K hK
  have hKeq : K = Fintype.card V := by
    by_contra hlt
    have hlt : K < Fintype.card V := lt_of_le_of_ne hKle hlt
    obtain ⟨hK1, c, hP, hI, hA⟩ := hK
    have hmax : ∀ m, Q m → m ≤ Fintype.card V → m ≤ K := fun m hm hmb =>
      Nat.le_findGreatest hmb hm
    -- a vertex outside the cycle
    have hout : ∃ v, ∀ i, c i ≠ v := by
      by_contra hno
      push Not at hno
      have hsurj : Function.Surjective (fun i : Fin K => c i) := by
        intro v
        obtain ⟨i, hi⟩ := hno v
        exact ⟨⟨i % K, Nat.mod_lt _ (by omega)⟩, by
          simp only
          rw [← camion_per_mod hP]
          exact hi⟩
      have := Fintype.card_le_of_surjective _ hsurj
      simp at this
      omega
    obtain ⟨v0, hv0⟩ := hout
    -- the cycle has length at least 3
    have hK3 : 3 ≤ K := by
      by_contra h3
      have hc1 : c 1 = c (1 % K) := camion_per_mod hP 1
      have hc2 : c 2 = c (2 % K) := camion_per_mod hP 2
      rcases (show K = 1 ∨ K = 2 by omega) with h | h
      · rw [h, Nat.mod_self] at hc1
        have := hA 0
        rw [Nat.zero_add, hc1] at this
        exact hor _ _ this this
      · rw [h, Nat.mod_self] at hc2
        have h01 := hA 0
        have h12 := hA 1
        rw [Nat.zero_add] at h01
        rw [show 1 + 1 = 2 by rfl, hc2] at h12
        exact hor _ _ h01 h12
    have hnew : Q (K + 1) := by
      by_cases hins : ∃ v, (∀ i, c i ≠ v) ∧ ∃ t, G.Adj (c t) v ∧ G.Adj v (c (t + 1))
      · obtain ⟨v, hv, t, h1, h2⟩ := hins
        obtain ⟨d, h⟩ := camion_insert G (c := fun i => c (i + t)) (k := K) hK1
          (fun i => by show c (i + K + t) = c (i + t); rw [Nat.add_right_comm, hP])
          (camion_rot (by omega) hP hI t)
          (fun i => by
            show G.Adj (c (i + t)) (c (i + 1 + t)); rw [Nat.add_right_comm]; exact hA _) v
          (fun i => hv _) (by simpa using h1) (by simpa [Nat.add_comm] using h2)
        exact ⟨by omega, d, h⟩
      · push Not at hins
        -- every outside vertex is dominated by all of the cycle or dominates all of it
        have hprop : ∀ v, (∀ i, c i ≠ v) → G.Adj (c 0) v → ∀ s, G.Adj (c s) v := by
          intro v hv h0 s
          induction s with
          | zero => exact h0
          | succ s ih =>
            rcases htot (c (s + 1)) v (hv _) with h | h
            · exact h
            · exact absurd h (hins v hv s ih)
        have hdom : ∀ v, (∀ i, c i ≠ v) → ¬ G.Adj (c 0) v → ∀ s, G.Adj v (c s) := by
          intro v hv h0 s
          rcases htot (c s) v (hv _) with h | h
          · exfalso
            apply h0
            have key : ∀ r, G.Adj (c (s + r)) v := by
              intro r
              induction r with
              | zero => exact h
              | succ r ih =>
                rcases htot (c (s + r + 1)) v (hv _) with h' | h'
                · exact h'
                · exact absurd h' (hins v hv (s + r) ih)
            have := key (K * (s + 1) - s)
            rwa [Nat.add_sub_cancel' (by nlinarith), camion_per_mod hP,
              Nat.mul_mod_right] at this
          · exact h
        -- there is an arc from the dominated part to the dominating part
        have harc : ∃ a b, (∀ i, c i ≠ a) ∧ (∀ i, c i ≠ b) ∧ ¬ G.Adj (c 0) a ∧
            G.Adj (c 0) b ∧ G.Adj b a := by
          by_contra hno
          push Not at hno
          have hcl : ∀ x, Relation.ReflTransGen G.Adj (c 0) x →
              (∃ i, c i = x) ∨ ((∀ i, c i ≠ x) ∧ G.Adj (c 0) x) := by
            intro x hx
            induction hx with
            | refl => exact Or.inl ⟨0, rfl⟩
            | @tail y z _ hyz ih =>
              by_cases hz : ∃ i, c i = z
              · exact Or.inl hz
              · push Not at hz
                refine Or.inr ⟨hz, ?_⟩
                by_contra hz0
                rcases ih with ⟨i, rfl⟩ | ⟨hy, hy0⟩
                · exact hor _ _ hyz (hdom z hz hz0 i)
                · exact hno z y hz hy hz0 hy0 hyz
          have hv0B : G.Adj (c 0) v0 := by
            rcases hcl v0 (hstr _ _) with ⟨i, hi⟩ | ⟨_, h⟩
            · exact absurd hi (hv0 i)
            · exact h
          have hcl2 : ∀ x, Relation.ReflTransGen G.Adj v0 x →
              (∀ i, c i ≠ x) ∧ G.Adj (c 0) x := by
            intro x hx
            induction hx with
            | refl => exact ⟨hv0, hv0B⟩
            | @tail y z _ hyz ih =>
              obtain ⟨hy, hy0⟩ := ih
              have hz : ∀ i, c i ≠ z := by
                rintro i rfl
                exact hor _ _ hyz (hprop y hy hy0 i)
              refine ⟨hz, ?_⟩
              by_contra hz0
              exact hno z y hz hy hz0 hy0 hyz
          exact (hcl2 (c 0) (hstr _ _)).1 0 rfl
        obtain ⟨a, b, ha, hb, ha0, hb0, hba⟩ := harc
        have hab : a ≠ b := by
          rintro rfl
          exact ha0 hb0
        obtain ⟨d, h⟩ := camion_replace G (by omega) hP hI hA a b ha hb hab hba
          (hdom a ha ha0) (hprop b hb hb0)
        exact ⟨by omega, d, h⟩
    have := hmax (K + 1) hnew (by omega)
    omega
  obtain ⟨hK1, c, hP, hI, hA⟩ := hK
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [hn]
  rw [hKeq, hn] at hP hI
  refine ⟨fun i => c i, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (hI _ _ i.2 j.2 h)
  · intro i
    simp only
    rw [coe_finRotate]
    split_ifs with h
    · have := hP 0
      rw [Nat.zero_add] at this
      rw [← this]
      have hi : (i : ℕ) = n := by rw [h, Fin.val_last]
      rw [hi]
      exact hA n
    · exact hA _
