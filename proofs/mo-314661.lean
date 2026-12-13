import OMAStatements.S_mo_314661

-- Problem: Labelled vs unlabelled random trees: a 0-1 separating property
-- Upstream: formal-conjectures statements/mo-314661.lean:0 (declaration OMA.S_mo_314661.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators Classical

noncomputable section

namespace OMA.P314661

open OMA.S_mo_314661

/-! ### Part A: Basic bounds and diagonalization -/

lemma probUnlabelled_nonneg (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) :
    0 ≤ probUnlabelled n Q := by
  unfold probUnlabelled
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => by positivity
  · exact Finset.sum_nonneg fun _ _ => by positivity

lemma probLabelled_le_one (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) :
    probLabelled n Q ≤ 1 := by
  unfold probLabelled
  by_cases h : (trees n).card = 0
  · simp [h]
  · rw [div_le_one (by positivity : (0 : ℝ) < (trees n).card)]
    exact_mod_cast Finset.card_filter_le (trees n) Q

def mkStrictThreshold (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (mkStrictThreshold N k + 1) (N (k + 1))

lemma exists_separating_of_approx
    (happrox : ∀ k : ℕ, ∃ Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop,
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)), Nonempty (G ≃g H) → (Q n G ↔ Q n H)) ∧
      ∃ N : ℕ, ∀ n ≥ N,
        probUnlabelled n (Q n) ≤ 2 / ((k : ℝ) + 1) ∧
        1 - 2 / ((k : ℝ) + 1) ≤ probLabelled n (Q n)) :
    type_of% @OMA.S_mo_314661.main := by
  classical
  choose Q hQ_inv N hN using happrox
  let M := mkStrictThreshold N
  have hM_ge : ∀ k, N k ≤ M k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge_id : ∀ k, k ≤ M k := hM_strict.id_le
  let S : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter (fun k => M k ≤ n)
  let idx : ℕ → ℕ := fun n => if h : (S n).Nonempty then (S n).max' h else 0
  have hidx_ge : ∀ k n, M k ≤ n → k ≤ idx n := by
    intro k n hkn
    have hk_le : k ≤ n := le_trans (hM_ge_id k) hkn
    have hmem : k ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hkn⟩
    have hne : (S n).Nonempty := ⟨k, hmem⟩
    simp only [idx, dif_pos hne]
    exact Finset.le_max' (S n) k hmem
  have hidx_M : ∀ n, M 0 ≤ n → N (idx n) ≤ n := by
    intro n hn
    have hmem0 : 0 ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩
    have hne : (S n).Nonempty := ⟨0, hmem0⟩
    have hmem : idx n ∈ S n := by
      simp only [idx, dif_pos hne]
      exact Finset.max'_mem (S n) hne
    exact le_trans (hM_ge (idx n)) (Finset.mem_filter.mp hmem).2
  refine ⟨fun n => Q (idx n) n, fun n G H hGH => hQ_inv (idx n) n G H hGH, Or.inr ⟨?_, ?_⟩⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨M K, fun n hn => ?_⟩
    have hM0 : M 0 ≤ n := le_trans (hM_strict.monotone (Nat.zero_le K)) hn
    have hkn : K ≤ idx n := hidx_ge K n hn
    have hbound := (hN (idx n) n (hidx_M n hM0)).2
    have hle1 := probLabelled_le_one n (Q (idx n) n)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    have h1 : 1 - probLabelled n (Q (idx n) n) ≤ 2 / ((idx n : ℝ) + 1) := by linarith
    have h2 : 2 / ((idx n : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) := by gcongr
    have h3 : 2 / ((K : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      linarith
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨M K, fun n hn => ?_⟩
    have hM0 : M 0 ≤ n := le_trans (hM_strict.monotone (Nat.zero_le K)) hn
    have hkn : K ≤ idx n := hidx_ge K n hn
    have hbound := (hN (idx n) n (hidx_M n hM0)).1
    have hnonneg := probUnlabelled_nonneg n (Q (idx n) n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have h2 : 2 / ((idx n : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) := by gcongr
    have h3 : 2 / ((K : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      linarith
    linarith

/-! ### Part E1: Burnside + Markov color bound -/

section BurnsideBound

structure Coloring (W : Type*) (k : ℕ) where
  fn : W → Fin (k + 1)

lemma Coloring.ext {W : Type*} {k : ℕ} {c₁ c₂ : Coloring W k} (h : c₁.fn = c₂.fn) :
    c₁ = c₂ := by
  cases c₁; cases c₂; congr

instance {W : Type*} [Fintype W] (k : ℕ) : Fintype (Coloring W k) :=
  Fintype.ofEquiv (W → Fin (k + 1)) ⟨Coloring.mk, Coloring.fn, fun _ => rfl, fun _ => rfl⟩

def Coloring.countZero {W : Type*} [Fintype W] {k : ℕ} (c : Coloring W k) : ℕ :=
  (Finset.univ.filter fun w : W => c.fn w = 0).card

instance {G W : Type*} [Group G] [MulAction G W] (k : ℕ) : MulAction G (Coloring W k) where
  smul g c := ⟨fun w => c.fn (g⁻¹ • w)⟩
  one_smul c := by
    apply Coloring.ext; funext w
    change c.fn ((1 : G)⁻¹ • w) = c.fn w
    simp
  mul_smul g₁ g₂ c := by
    apply Coloring.ext; funext w
    change c.fn ((g₁ * g₂)⁻¹ • w) = c.fn (g₂⁻¹ • g₁⁻¹ • w)
    rw [mul_inv_rev, mul_smul]

lemma Coloring.countZero_smul {G W : Type*} [Group G] [Fintype W] [MulAction G W] {k : ℕ}
    (g : G) (c : Coloring W k) :
    (g • c).countZero = c.countZero := by
  classical
  unfold Coloring.countZero
  apply Finset.card_bij (fun w _ => g⁻¹ • w)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact (MulAction.injective g⁻¹) h
  · intro w hw
    refine ⟨g • w, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    change c.fn (g⁻¹ • (g • w)) = 0
    simpa using hw

abbrev BadColoring (W : Type*) [Fintype W] (k : ℕ) :=
  {c : Coloring W k // Fintype.card W ≤ 2 * c.countZero}

instance {G W : Type*} [Group G] [Fintype W] [MulAction G W] (k : ℕ) :
    MulAction G (BadColoring W k) where
  smul g c := ⟨g • c.1, by rw [Coloring.countZero_smul]; exact c.2⟩
  one_smul c := Subtype.ext (one_smul G c.1)
  mul_smul g₁ g₂ c := Subtype.ext (mul_smul g₁ g₂ c.1)

lemma fixedBy_bad_card_le {G W : Type*} [Group G] [Fintype W] [MulAction G W]
    (k : ℕ) (hm : 0 < Fintype.card W) (g : G) :
    (k + 1) * Fintype.card (MulAction.fixedBy (BadColoring W k) g) ≤
      2 * Fintype.card (MulAction.fixedBy (Coloring W k) g) := by
  classical
  set FixC := Finset.univ.filter fun c : Coloring W k => g • c = c
  set FixB := Finset.univ.filter fun c : Coloring W k =>
    g • c = c ∧ Fintype.card W ≤ 2 * c.countZero
  have hcardC : Fintype.card (MulAction.fixedBy (Coloring W k) g) = FixC.card := by
    rw [Fintype.card_subtype]
    rfl
  have hcardB : Fintype.card (MulAction.fixedBy (BadColoring W k) g) = FixB.card := by
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun c _ => c.1)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FixB] at hc ⊢
      exact ⟨congrArg Subtype.val hc, c.2⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro c hc
      simp only [FixB, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨⟨c, hc.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext hc.1
  rw [hcardC, hcardB]
  suffices h : Fintype.card W * ((k + 1) * FixB.card) ≤ Fintype.card W * (2 * FixC.card) by
    exact Nat.le_of_mul_le_mul_left h hm
  have h1 : Fintype.card W * FixB.card ≤ 2 * ∑ c ∈ FixC, c.countZero := by
    calc Fintype.card W * FixB.card
        = ∑ _c ∈ FixB, Fintype.card W := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ FixB, (2 * c.countZero) := by
          apply Finset.sum_le_sum
          intro c hc
          exact (Finset.mem_filter.mp hc).2.2
      _ = 2 * ∑ c ∈ FixB, c.countZero := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ c ∈ FixC, c.countZero := by
          apply Nat.mul_le_mul_left
          apply Finset.sum_le_sum_of_subset
          intro c hc
          simp only [FixB, FixC, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc.1
  have h2 : ∀ w : W, (k + 1) * (FixC.filter fun c => c.fn w = 0).card = FixC.card := by
    intro w
    have hpart : FixC.card = ∑ j : Fin (k + 1), (FixC.filter fun c => c.fn w = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext c
        simp
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro c hc₁ hc₂
        simp only [Finset.mem_filter] at hc₁ hc₂
        exact hne (hc₁.2.symm.trans hc₂.2)
    rw [hpart]
    have heq : ∀ j : Fin (k + 1),
        (FixC.filter fun c => c.fn w = j).card = (FixC.filter fun c => c.fn w = 0).card := by
      intro j
      apply Finset.card_bij (fun c _ => (⟨fun x => Equiv.swap (0 : Fin (k + 1)) j (c.fn x)⟩ : Coloring W k))
      · intro c hc
        simp only [FixC, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        refine ⟨?_, ?_⟩
        · apply Coloring.ext
          funext x
          have hfx := congrFun (congrArg Coloring.fn hc.1) x
          exact congrArg (Equiv.swap (0 : Fin (k + 1)) j) hfx
        · rw [hc.2, Equiv.swap_apply_right]
      · intro c₁ _ c₂ _ h
        apply Coloring.ext
        funext x
        have hx := congrFun (congrArg Coloring.fn h) x
        exact (Equiv.swap (0 : Fin (k + 1)) j).injective hx
      · intro c hc
        refine ⟨⟨fun x => Equiv.swap (0 : Fin (k + 1)) j (c.fn x)⟩, ?_, ?_⟩
        · simp only [FixC, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          refine ⟨?_, ?_⟩
          · apply Coloring.ext
            funext x
            have hfx := congrFun (congrArg Coloring.fn hc.1) x
            exact congrArg (Equiv.swap (0 : Fin (k + 1)) j) hfx
          · rw [hc.2, Equiv.swap_apply_left]
        · apply Coloring.ext
          funext x
          simp
    simp [heq]
  have h3 : (k + 1) * ∑ c ∈ FixC, c.countZero = Fintype.card W * FixC.card := by
    have hswap : ∑ c ∈ FixC, c.countZero = ∑ w : W, (FixC.filter fun c => c.fn w = 0).card := by
      unfold Coloring.countZero
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc Fintype.card W * ((k + 1) * FixB.card)
      = (k + 1) * (Fintype.card W * FixB.card) := by ring
    _ ≤ (k + 1) * (2 * ∑ c ∈ FixC, c.countZero) := Nat.mul_le_mul_left _ h1
    _ = 2 * ((k + 1) * ∑ c ∈ FixC, c.countZero) := by ring
    _ = 2 * (Fintype.card W * FixC.card) := by rw [h3]
    _ = Fintype.card W * (2 * FixC.card) := by ring

lemma burnside_color_bound {G W : Type*} [Group G] [Fintype G] [Fintype W] [MulAction G W]
    (k : ℕ) (hm : 0 < Fintype.card W) :
    (k + 1) * Fintype.card (Quotient (MulAction.orbitRel G (BadColoring W k))) ≤
      2 * Fintype.card (Quotient (MulAction.orbitRel G (Coloring W k))) := by
  classical
  have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  suffices h :
      ((k + 1) * Fintype.card (Quotient (MulAction.orbitRel G (BadColoring W k)))) * Fintype.card G ≤
        (2 * Fintype.card (Quotient (MulAction.orbitRel G (Coloring W k)))) * Fintype.card G by
    exact Nat.le_of_mul_le_mul_right h hGpos
  rw [mul_assoc, mul_assoc,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (BadColoring W k),
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Coloring W k),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => fixedBy_bad_card_le k hm g

end BurnsideBound

/-! ### Part B0: Parent-function representation of rooted trees -/

section ParentTree

variable {V : Type*}

def iterParent (p : V → Option V) : ℕ → V → Option V
  | 0, v => some v
  | m + 1, v => (iterParent p m v).bind p

def IsAcyclicParent (p : V → Option V) : Prop :=
  ∀ v : V, ∃ m : ℕ, iterParent p m v = none

def graphOfParent (p : V → Option V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (p u = some v ∨ p v = some u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
lemma graphOfParent_adj (p : V → Option V) (u v : V) :
    (graphOfParent p).Adj u v ↔ u ≠ v ∧ (p u = some v ∨ p v = some u) := Iff.rfl

lemma iterParent_succ (p : V → Option V) (m : ℕ) (v : V) :
    iterParent p (m + 1) v = match p v with
      | none => none
      | some u => iterParent p m u := by
  induction m generalizing v with
  | zero =>
    simp only [iterParent, Option.bind_some]
    cases p v <;> rfl
  | succ m ih =>
    change (iterParent p (m + 1) v).bind p = _
    rw [ih]
    cases p v <;> rfl

lemma ne_of_isAcyclicParent {p : V → Option V} (hp : IsAcyclicParent p) {u : V} (h : p u = some u) :
    False := by
  obtain ⟨m, hm⟩ := hp u
  have hloop : ∀ t, iterParent p t u = some u := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [iterParent, ih, h]
  rw [hloop m] at hm
  simp at hm

lemma not_mutual_of_isAcyclicParent {p : V → Option V} (hp : IsAcyclicParent p)
    {u v : V} (huv : p u = some v) (hvu : p v = some u) : False := by
  obtain ⟨m, hm⟩ := hp u
  have hloop : ∀ t, iterParent p t u = some u ∨ iterParent p t u = some v := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rcases ih with h | h
      · right; simp [iterParent, h, huv]
      · left; simp [iterParent, h, hvu]
  rcases hloop m with h | h <;> (rw [h] at hm; simp at hm)

lemma reachable_root_of_iterParent {p : V → Option V} (hp : IsAcyclicParent p)
    {r : V} (huniq : ∀ v, p v = none → v = r) (v : V) :
    (graphOfParent p).Reachable v r := by
  obtain ⟨m, hm⟩ := hp v
  induction m generalizing v with
  | zero => simp [iterParent] at hm
  | succ m ih =>
    rw [iterParent_succ] at hm
    cases h : p v with
    | none =>
      have hvr : v = r := huniq v h
      subst hvr
      exact SimpleGraph.Reachable.refl _
    | some u =>
      rw [h] at hm
      have hne : v ≠ u := by
        rintro rfl
        exact ne_of_isAcyclicParent hp h
      have hadj : (graphOfParent p).Adj v u := (graphOfParent_adj p v u).mpr ⟨hne, Or.inl h⟩
      exact hadj.reachable.trans (ih u hm)

lemma card_edgeFinset_graphOfParent [Fintype V] [DecidableEq V] {p : V → Option V} (hp : IsAcyclicParent p)
    {r : V} (hroot : p r = none) (huniq : ∀ v, p v = none → v = r) :
    (graphOfParent p).edgeFinset.card + 1 = Fintype.card V := by
  classical
  have hbij : (graphOfParent p).edgeFinset.card = (Finset.univ.erase r).card := by
    symm
    apply Finset.card_bij (fun v _ => s(v, (p v).getD r))
    · intro v hv
      have hne : v ≠ r := (Finset.mem_erase.mp hv).1
      cases h : p v with
      | none => exact False.elim (hne (huniq v h))
      | some u =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Option.getD_some,
          graphOfParent_adj]
        have hvu : v ≠ u := by rintro rfl; exact ne_of_isAcyclicParent hp h
        exact ⟨hvu, Or.inl h⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hne₁ : v₁ ≠ r := (Finset.mem_erase.mp hv₁).1
      have hne₂ : v₂ ≠ r := (Finset.mem_erase.mp hv₂).1
      cases h₁ : p v₁ with
      | none => exact False.elim (hne₁ (huniq v₁ h₁))
      | some u₁ =>
        cases h₂ : p v₂ with
        | none => exact False.elim (hne₂ (huniq v₂ h₂))
        | some u₂ =>
          simp only [h₁, h₂, Option.getD_some, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact False.elim (not_mutual_of_isAcyclicParent hp h₁ h₂)
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, graphOfParent_adj] at he
        rcases he.2 with h | h
        · have har : a ≠ r := by rintro rfl; rw [hroot] at h; simp at h
          refine ⟨a, Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩, ?_⟩
          simp [h]
        · have hbr : b ≠ r := by rintro rfl; rw [hroot] at h; simp at h
          refine ⟨b, Finset.mem_erase.mpr ⟨hbr, Finset.mem_univ b⟩, ?_⟩
          simp [h, Sym2.eq_swap]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

lemma isTree_graphOfParent [Fintype V] [DecidableEq V] {p : V → Option V} (hp : IsAcyclicParent p)
    {r : V} (hroot : p r = none) (huniq : ∀ v, p v = none → v = r) :
    (graphOfParent p).IsTree := by
  have : Nonempty V := ⟨r⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v =>
      (reachable_root_of_iterParent hp huniq u).trans
        (reachable_root_of_iterParent hp huniq v).symm, ?_⟩
  have h := card_edgeFinset_graphOfParent hp hroot huniq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa [SimpleGraph.edgeFinset] using h

end ParentTree


/-! ### Part B: Cayley's Formula via Pitman's double counting -/

section CayleyFormula

lemma iterParent_add {V : Type*} (p : V → Option V) (m₁ m₂ : ℕ) (v : V) :
    iterParent p (m₁ + m₂) v = (iterParent p m₁ v).bind (iterParent p m₂) := by
  induction m₁ generalizing v with
  | zero => simp [iterParent]
  | succ m₁ ih =>
    rw [Nat.succ_add, iterParent_succ, iterParent_succ]
    cases h : p v with
    | none => simp
    | some u => exact ih u

lemma iterParent_none_of_le {V : Type*} {p : V → Option V} {v : V} {m₁ m₂ : ℕ}
    (h1 : iterParent p m₁ v = none) (hle : m₁ ≤ m₂) :
    iterParent p m₂ v = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterParent_add, h1]; rfl

lemma iterParent_none_of_root {V : Type*} {p : V → Option V} {v r : V} {m : ℕ}
    (hm : iterParent p m v = some r) (hr : p r = none) :
    iterParent p (m + 1) v = none := by
  change (iterParent p m v).bind p = none
  rw [hm]; exact hr

lemma existsUnique_rootOf {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p) (v : V) :
    ∃! r : V, p r = none ∧ ∃ m : ℕ, iterParent p m v = some r := by
  classical
  let m := Nat.find (hp v)
  have hm : iterParent p m v = none := Nat.find_spec (hp v)
  have hm_ne : m ≠ 0 := by intro h0; rw [h0] at hm; simp [iterParent] at hm
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hlt : iterParent p t v ≠ none := Nat.find_min (hp v) (by omega)
  cases hrt : iterParent p t v with
  | none => exact (hlt hrt).elim
  | some r =>
    have hr : p r = none := by
      have : iterParent p (t + 1) v = none := by rw [← Nat.succ_eq_add_one, ← ht]; exact hm
      change (iterParent p t v).bind p = none at this
      rw [hrt] at this
      exact this
    refine ⟨r, ⟨hr, t, hrt⟩, ?_⟩
    rintro r' ⟨hr', m', hm'⟩
    have h1 : iterParent p (t + 1) v = none := iterParent_none_of_root hrt hr
    have h2 : iterParent p (m' + 1) v = none := iterParent_none_of_root hm' hr'
    have hteq : t = m' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := iterParent_none_of_le h1 hlt'
        rw [hm'] at this; simp at this
      · have := iterParent_none_of_le h2 hgt'
        rw [hrt] at this; simp at this
    subst hteq
    rw [hrt] at hm'
    exact Option.some.inj hm'.symm

noncomputable def rootOf {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p) (v : V) : V :=
  (existsUnique_rootOf hp v).choose

lemma rootOf_isRoot {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p) (v : V) :
    p (rootOf hp v) = none :=
  (existsUnique_rootOf hp v).choose_spec.1.1

lemma exists_iterParent_rootOf {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p) (v : V) :
    ∃ m : ℕ, iterParent p m v = some (rootOf hp v) :=
  (existsUnique_rootOf hp v).choose_spec.1.2

lemma rootOf_eq_of_iterParent {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p)
    {v r : V} {m : ℕ} (hr : p r = none) (hm : iterParent p m v = some r) :
    rootOf hp v = r :=
  ((existsUnique_rootOf hp v).choose_spec.2 r ⟨hr, m, hm⟩).symm

lemma rootOf_of_none {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p)
    {v : V} (hv : p v = none) : rootOf hp v = v :=
  rootOf_eq_of_iterParent hp hv (m := 0) rfl

lemma rootOf_ne_iff {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p)
    {c r : V} (hc : p c = none) :
    rootOf hp r ≠ c ↔ ∀ m : ℕ, iterParent p m r ≠ some c := by
  constructor
  · intro hne m hm
    exact hne (rootOf_eq_of_iterParent hp hc hm)
  · intro h heq
    obtain ⟨m, hm⟩ := exists_iterParent_rootOf hp r
    rw [heq] at hm
    exact h m hm

lemma iterParent_update_of_root_ne {V : Type*} [DecidableEq V] {p : V → Option V}
    (hp : IsAcyclicParent p) {c r : V} (hc : p c = none) {x : V} (hx : rootOf hp x ≠ c) :
    ∀ m : ℕ, iterParent (Function.update p c (some r)) m x = iterParent p m x := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change (iterParent (Function.update p c (some r)) m x).bind (Function.update p c (some r)) =
      (iterParent p m x).bind p
    rw [ih]
    cases h : iterParent p m x with
    | none => rfl
    | some y =>
      have hyc : y ≠ c := by
        rintro rfl
        exact hx (rootOf_eq_of_iterParent hp hc h)
      simp [Function.update_of_ne hyc]

lemma isAcyclicParent_update {V : Type*} [DecidableEq V] {p : V → Option V}
    (hp : IsAcyclicParent p) {c r : V} (hc : p c = none) (hrc : rootOf hp r ≠ c) :
    IsAcyclicParent (Function.update p c (some r)) := by
  intro x
  by_cases hxc : rootOf hp x ≠ c
  · obtain ⟨m, hm⟩ := hp x
    exact ⟨m, by rw [iterParent_update_of_root_ne hp hc hxc m, hm]⟩
  · push Not at hxc
    obtain ⟨m₁, hm₁⟩ := exists_iterParent_rootOf hp x
    rw [hxc] at hm₁
    have hstep : iterParent (Function.update p c (some r)) m₁ x = some c := by
      clear hxc
      induction m₁ generalizing x with
      | zero => exact hm₁
      | succ m₁ ih =>
        rw [iterParent_succ] at hm₁ ⊢
        cases hpx : p x with
        | none => rw [hpx] at hm₁; simp at hm₁
        | some u =>
          have hxc' : x ≠ c := by rintro rfl; rw [hc] at hpx; simp at hpx
          rw [Function.update_of_ne hxc', hpx]
          rw [hpx] at hm₁
          exact ih u hm₁
    obtain ⟨m₂, hm₂⟩ := hp r
    refine ⟨m₁ + 1 + m₂, ?_⟩
    rw [iterParent_add, iterParent_add, hstep]
    simp only [Option.bind_some, Function.update_self, iterParent]
    rw [iterParent_update_of_root_ne hp hc hrc m₂, hm₂]

def parentOfList {n : ℕ} : List (Fin n × Fin n) → Fin n → Option (Fin n)
  | [] => fun _ => none
  | (c, r) :: L => Function.update (parentOfList L) c (some r)

noncomputable def validNext {n : ℕ} (p : Fin n → Option (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => p e.1 = none ∧ ∀ m : ℕ, iterParent p m e.2 ≠ some e.1

noncomputable def pitmanFinset (n : ℕ) : ℕ → Finset (List (Fin n × Fin n))
  | 0 => {[]}
  | m + 1 => by
    classical
    exact (pitmanFinset n m).biUnion fun L => (validNext (parentOfList L)).image fun e => e :: L

lemma mem_pitmanFinset_succ {n m : ℕ} {L : List (Fin n × Fin n)} :
    L ∈ pitmanFinset n (m + 1) ↔
      ∃ e L', L' ∈ pitmanFinset n m ∧ e ∈ validNext (parentOfList L') ∧ L = e :: L' := by
  classical
  simp only [pitmanFinset, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨L', hL', e, he, rfl⟩; exact ⟨e, L', hL', he, rfl⟩
  · rintro ⟨e, L', hL', he, rfl⟩; exact ⟨L', hL', e, he, rfl⟩

lemma pitmanFinset_props {n m : ℕ} (hm : m ≤ n) {L : List (Fin n × Fin n)}
    (hL : L ∈ pitmanFinset n m) :
    L.length = m ∧ IsAcyclicParent (parentOfList L) ∧
      (L.map Prod.fst).Nodup ∧
      (∀ e ∈ L, parentOfList L e.1 = some e.2) ∧
      (∀ v, parentOfList L v = none ↔ v ∉ L.map Prod.fst) := by
  induction m generalizing L with
  | zero =>
    simp only [pitmanFinset, Finset.mem_singleton] at hL
    subst hL
    refine ⟨rfl, fun v => ⟨1, by simp [iterParent_succ, parentOfList]⟩, List.nodup_nil, ?_, ?_⟩
    · intro e he; simp at he
    · intro v; simp [parentOfList]
  | succ m ih =>
    obtain ⟨⟨c, r⟩, L', hL', he, rfl⟩ := mem_pitmanFinset_succ.mp hL
    obtain ⟨hlen, hacyc, hnodup, hmem, hnone⟩ := ih (by omega) hL'
    have he' : parentOfList L' c = none ∧ ∀ t, iterParent (parentOfList L') t r ≠ some c := by
      classical
      simpa [validNext] using he
    have hc_not_in : c ∉ L'.map Prod.fst := (hnone c).mp he'.1
    have hrc : rootOf hacyc r ≠ c := (rootOf_ne_iff hacyc he'.1).mpr he'.2
    have hacyc' : IsAcyclicParent (parentOfList ((c, r) :: L')) :=
      isAcyclicParent_update hacyc he'.1 hrc
    refine ⟨by simp [hlen], hacyc', ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨hc_not_in, hnodup⟩
    · intro e hme
      simp only [List.mem_cons] at hme
      rcases hme with rfl | hme'
      · simp [parentOfList]
      · have hne : e.1 ≠ c := by
          intro h; subst h
          exact hc_not_in (List.mem_map.mpr ⟨e, hme', rfl⟩)
        simp only [parentOfList, Function.update_of_ne hne]
        exact hmem e hme'
    · intro v
      simp only [parentOfList, List.map_cons, List.mem_cons, not_or]
      by_cases hvc : v = c
      · subst hvc; simp
      · simp only [Function.update_of_ne hvc, hvc, not_false_eq_true, true_and]
        exact hnone v

lemma card_roots_pitman {n m : ℕ} (hm : m ≤ n) {L : List (Fin n × Fin n)}
    (hL : L ∈ pitmanFinset n m) :
    (Finset.univ.filter fun v : Fin n => parentOfList L v = none).card = n - m := by
  classical
  obtain ⟨hlen, _, hnodup, _, hnone⟩ := pitmanFinset_props hm hL
  have hcomp : (Finset.univ.filter fun v : Fin n => parentOfList L v = none) =
      Finset.univ \ (L.map Prod.fst).toFinset := by
    ext v; simp [hnone v]
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup hnodup, List.length_map, hlen]

lemma card_validNext {n : ℕ} {p : Fin n → Option (Fin n)} (hp : IsAcyclicParent p) :
    (validNext p).card = n * ((Finset.univ.filter fun v : Fin n => p v = none).card - 1) := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun v => p v = none
  have hpart : validNext p = Finset.univ.biUnion fun r : Fin n =>
      (R.erase (rootOf hp r)).image fun c => (c, r) := by
    ext ⟨c, r⟩
    simp only [validNext, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, R, Prod.mk.injEq]
    constructor
    · rintro ⟨hc, hne⟩
      refine ⟨r, c, ⟨(rootOf_ne_iff hp hc).mpr hne |>.symm, hc⟩, rfl, rfl⟩
    · rintro ⟨r', c', ⟨hne, hc⟩, rfl, rfl⟩
      exact ⟨hc, (rootOf_ne_iff hp hc).mp (Ne.symm hne)⟩
  rw [hpart, Finset.card_biUnion]
  · calc ∑ r : Fin n, ((R.erase (rootOf hp r)).image fun c => (c, r)).card
        = ∑ r : Fin n, (R.erase (rootOf hp r)).card := by
          refine Finset.sum_congr rfl fun r _ => Finset.card_image_of_injective _ ?_
          intro a b h; exact (Prod.mk.inj h).1
      _ = ∑ _r : Fin n, (R.card - 1) := by
          refine Finset.sum_congr rfl fun r _ => Finset.card_erase_of_mem ?_
          simp [R, rootOf_isRoot hp r]
      _ = n * (R.card - 1) := by simp
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).2.symm

lemma card_pitmanFinset_succ {n m : ℕ} (hm : m < n) :
    (pitmanFinset n (m + 1)).card = (pitmanFinset n m).card * (n * (n - m - 1)) := by
  classical
  change ((pitmanFinset n m).biUnion fun L => (validNext (parentOfList L)).image fun e => e :: L).card = _
  rw [Finset.card_biUnion]
  · calc ∑ L ∈ pitmanFinset n m, ((validNext (parentOfList L)).image fun e => e :: L).card
        = ∑ L ∈ pitmanFinset n m, (validNext (parentOfList L)).card := by
          refine Finset.sum_congr rfl fun L _ => Finset.card_image_of_injective _ ?_
          intro a b h; exact (List.cons.inj h).1
      _ = ∑ L ∈ pitmanFinset n m, (n * (n - m - 1)) := by
          refine Finset.sum_congr rfl fun L hL => ?_
          obtain ⟨_, hacyc, _, _, _⟩ := pitmanFinset_props (by omega) hL
          rw [card_validNext hacyc, card_roots_pitman (by omega) hL]
      _ = (pitmanFinset n m).card * (n * (n - m - 1)) := by simp
  · intro L₁ _ L₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro L h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (List.cons.inj h).2.symm

lemma card_pitmanFinset_mul_fact {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    (pitmanFinset n m).card * (n - 1 - m).factorial = n ^ m * (n - 1).factorial := by
  induction m with
  | zero => simp [pitmanFinset]
  | succ m ih =>
    have hlt : m < n := by omega
    rw [card_pitmanFinset_succ hlt]
    have hsub : n - 1 - m = (n - 1 - (m + 1)) + 1 := by omega
    have hsub2 : n - m - 1 = n - 1 - m := by omega
    calc (pitmanFinset n m).card * (n * (n - m - 1)) * (n - 1 - (m + 1)).factorial
        = n * ((pitmanFinset n m).card * ((n - 1 - (m + 1) + 1) * (n - 1 - (m + 1)).factorial)) := by
          rw [hsub2, hsub]; ring
      _ = n * ((pitmanFinset n m).card * (n - 1 - m).factorial) := by
          rw [← Nat.factorial_succ, ← hsub]
      _ = n * (n ^ m * (n - 1).factorial) := by rw [ih (by omega)]
      _ = n ^ (m + 1) * (n - 1).factorial := by rw [pow_succ']; ring

lemma card_pitmanFinset_top {n : ℕ} (hn : 1 ≤ n) :
    (pitmanFinset n (n - 1)).card = n ^ (n - 1) * (n - 1).factorial := by
  have h := card_pitmanFinset_mul_fact hn (le_refl (n - 1))
  simpa using h

noncomputable def rootedTrees (n : ℕ) : Finset (Fin n → Option (Fin n)) := by
  classical
  exact Finset.univ.filter fun p =>
    IsAcyclicParent p ∧ (Finset.univ.filter fun v : Fin n => p v = none).card = 1

lemma iterParent_mono {V : Type*} {p₁ p₂ : V → Option V}
    (hle : ∀ x y, p₁ x = some y → p₂ x = some y) :
    ∀ m x y, iterParent p₁ m x = some y → iterParent p₂ m x = some y := by
  intro m
  induction m with
  | zero => intro x y h; exact h
  | succ m ih =>
    intro x y h
    rw [iterParent_succ] at h ⊢
    cases hx : p₁ x with
    | none => rw [hx] at h; simp at h
    | some u =>
      rw [hx] at h
      rw [hle x u hx]
      exact ih u y h

lemma no_cycle_of_isAcyclicParent {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p)
    {x : V} {m : ℕ} (hm : 0 < m) (hcyc : iterParent p m x = some x) : False := by
  have hloop : ∀ q : ℕ, iterParent p (q * m) x = some x := by
    intro q
    induction q with
    | zero => simp [iterParent]
    | succ q ih =>
      rw [Nat.succ_mul, iterParent_add, ih]
      exact hcyc
  obtain ⟨t, ht⟩ := hp x
  have hle : t ≤ t * m := Nat.le_mul_of_pos_right t hm
  have := iterParent_none_of_le ht hle
  rw [hloop t] at this
  simp at this

lemma parentOfList_sub_of_nodup {n : ℕ} {p : Fin n → Option (Fin n)}
    (L : List (Fin n × Fin n)) (hnodup : (L.map Prod.fst).Nodup)
    (hsub : ∀ e ∈ L, p e.1 = some e.2) :
    ∀ v, parentOfList L v = if v ∈ L.map Prod.fst then p v else none := by
  induction L with
  | nil => intro v; simp [parentOfList]
  | cons e L ih =>
    rcases e with ⟨c, r⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    intro v
    simp only [parentOfList, List.map_cons, List.mem_cons]
    by_cases hvc : v = c
    · subst hvc
      simp only [Function.update_self, true_or, ↓reduceIte]
      exact (hsub (v, r) (List.mem_cons_self ..)).symm
    · simp only [Function.update_of_ne hvc, hvc, false_or]
      exact ih hnodup.2 (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) v

lemma mem_pitmanFinset_of_sub {n : ℕ} {p : Fin n → Option (Fin n)} (hp : IsAcyclicParent p)
    (L : List (Fin n × Fin n)) (hnodup : (L.map Prod.fst).Nodup)
    (hsub : ∀ e ∈ L, p e.1 = some e.2) :
    L ∈ pitmanFinset n L.length := by
  induction L with
  | nil => simp [pitmanFinset]
  | cons e L ih =>
    rcases e with ⟨c, r⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hL : L ∈ pitmanFinset n L.length :=
      ih hnodup.2 (fun e' he' => hsub e' (List.mem_cons_of_mem _ he'))
    have hpar := parentOfList_sub_of_nodup L hnodup.2 (fun e' he' => hsub e' (List.mem_cons_of_mem _ he'))
    rw [List.length_cons, mem_pitmanFinset_succ]
    refine ⟨(c, r), L, hL, ?_, rfl⟩
    classical
    simp only [validNext, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [hpar c, if_neg hnodup.1], ?_⟩
    intro m hm
    have hle : ∀ x y, parentOfList L x = some y → p x = some y := by
      intro x y hxy
      rw [hpar x] at hxy
      split_ifs at hxy with hx
      exact hxy
    have hpm : iterParent p m r = some c := iterParent_mono hle m r c hm
    have hpc : p c = some r := hsub (c, r) (List.mem_cons_self ..)
    have hcyc : iterParent p (m + 1) c = some c := by
      rw [iterParent_succ, hpc]; exact hpm
    exact no_cycle_of_isAcyclicParent hp (Nat.succ_pos m) hcyc

lemma card_pitman_fiber {n : ℕ} (hn : 1 ≤ n) {p : Fin n → Option (Fin n)} (hp : p ∈ rootedTrees n) :
    ((pitmanFinset n (n - 1)).filter fun L => parentOfList L = p).card = (n - 1).factorial := by
  classical
  simp only [rootedTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨hacyc, hcard1⟩
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
  have hr : p r = none := by
    have : r ∈ Finset.univ.filter (fun v : Fin n => p v = none) := by rw [hr_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have huniq : ∀ v : Fin n, p v = none → v = r := by
    intro v hv
    have : v ∈ Finset.univ.filter (fun v : Fin n => p v = none) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [hr_eq, Finset.mem_singleton] at this
    exact this
  have hcard_ne : Fintype.card { v : Fin n // v ≠ r } = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e : Fin (n - 1) ≃ { v : Fin n // v ≠ r } := (Fintype.equivFinOfCardEq hcard_ne).symm
  let f : Equiv.Perm (Fin (n - 1)) → List (Fin n × Fin n) := fun σ =>
    (List.finRange (n - 1)).map fun i => ((e (σ i)).1, (p (e (σ i)).1).getD r)
  have hf_sub : ∀ σ (x : Fin n × Fin n), x ∈ f σ → p x.1 = some x.2 := by
    intro σ x hx
    simp only [f, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    cases hv : p (e (σ i)).1 with
    | none => exact ((e (σ i)).2 (huniq _ hv)).elim
    | some u => simp
  have hf_nodup : ∀ σ, ((f σ).map Prod.fst).Nodup := by
    intro σ
    rw [List.map_map]
    refine (List.nodup_finRange (n - 1)).map ?_
    intro i j hij
    exact σ.injective (e.injective (Subtype.ext hij))
  have hf_mem : ∀ σ, f σ ∈ (pitmanFinset n (n - 1)).filter fun L => parentOfList L = p := by
    intro σ
    rw [Finset.mem_filter]
    have hlen : (f σ).length = n - 1 := by simp [f]
    refine ⟨hlen ▸ mem_pitmanFinset_of_sub hacyc (f σ) (hf_nodup σ) (hf_sub σ), ?_⟩
    funext v
    rw [parentOfList_sub_of_nodup (f σ) (hf_nodup σ) (hf_sub σ) v]
    by_cases hvr : v = r
    · subst hvr
      rw [if_neg, hr]
      simp only [f, List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp_apply, not_exists]
      intro i
      exact (e (σ i)).2
    · rw [if_pos]
      simp only [f, List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp_apply]
      refine ⟨σ.symm (e.symm ⟨v, hvr⟩), ?_⟩
      simp
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).card = (n - 1).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hperm]
  symm
  refine Finset.card_bij (fun σ _ => f σ) (fun σ _ => hf_mem σ) ?_ ?_
  · intro σ₁ _ σ₂ _ h
    ext i
    have hget : (f σ₁)[i.1]'(by simp [f]) = (f σ₂)[i.1]'(by simp [f]) := by simp [h]
    simp only [f, List.getElem_map, List.getElem_finRange, Prod.mk.injEq] at hget
    exact congrArg Fin.val (e.injective (Subtype.ext hget.1))
  · intro L hL
    rw [Finset.mem_filter] at hL
    rcases hL with ⟨hLpit, hLpar⟩
    obtain ⟨hlen, _, hnodup, hmem, _⟩ := pitmanFinset_props (by omega) hLpit
    have hne_r : ∀ i : Fin (n - 1), (L[i.1]'(by omega)).1 ≠ r := by
      intro i heq
      have h1 := hmem (L[i.1]'(by omega)) (List.getElem_mem _)
      rw [hLpar, heq, hr] at h1
      simp at h1
    let g : Fin (n - 1) → Fin (n - 1) := fun i => e.symm ⟨(L[i.1]'(by omega)).1, hne_r i⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have h1 : (L[i.1]'(by omega)).1 = (L[j.1]'(by omega)).1 :=
        congrArg Subtype.val (e.symm.injective hij)
      have h2 := List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨i.1, by simp [hlen]⟩) (a₂ := ⟨j.1, by simp [hlen]⟩)
      simp only [List.getElem_map] at h2
      exact Fin.ext (by simpa using congrArg Fin.val (h2 h1))
    let σ : Equiv.Perm (Fin (n - 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    apply List.ext_getElem (by simp [f, hlen])
    intro i hi1 hi2
    simp only [f, List.getElem_map, List.getElem_finRange]
    have hσ : (e (σ ⟨i, by simp [f] at hi1; exact hi1⟩)).1 = (L[i]'hi2).1 := by
      simp [σ, g]
    have hpL := hmem (L[i]'hi2) (List.getElem_mem hi2)
    rw [hLpar] at hpL
    exact Prod.ext hσ (by simp [hσ, hpL])

lemma card_rootedTrees {n : ℕ} (hn : 1 ≤ n) :
    (rootedTrees n).card = n ^ (n - 1) := by
  classical
  have hsum : (pitmanFinset n (n - 1)).card =
      ∑ p ∈ rootedTrees n, ((pitmanFinset n (n - 1)).filter fun L => parentOfList L = p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := parentOfList)]
    intro L hL
    obtain ⟨_, hacyc, _, _, _⟩ := pitmanFinset_props (by omega) hL
    have hcard1 := card_roots_pitman (by omega) hL
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub] at hcard1
    simp [rootedTrees, hacyc, hcard1]
  have h1 : (pitmanFinset n (n - 1)).card = (rootedTrees n).card * (n - 1).factorial := by
    rw [hsum]
    calc ∑ p ∈ rootedTrees n, ((pitmanFinset n (n - 1)).filter fun L => parentOfList L = p).card
        = ∑ _p ∈ rootedTrees n, (n - 1).factorial :=
          Finset.sum_congr rfl fun p hp => card_pitman_fiber hn hp
      _ = (rootedTrees n).card * (n - 1).factorial := by simp
  rw [card_pitmanFinset_top hn] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 1)) h1.symm

/-- Parent function of a tree `T` rooted at `r`, obtained from the first step of the unique path to `r`. -/
noncomputable def treeParent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r v : V) : Option V :=
  match (hT.existsUnique_path v r).choose with
  | .nil => none
  | @SimpleGraph.Walk.cons _ _ _ u _ _ _ => some u

lemma treeParent_self {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    treeParent T hT r r = none := by
  unfold treeParent
  have hnil : (hT.existsUnique_path r r).choose = SimpleGraph.Walk.nil :=
    ((hT.existsUnique_path r r).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
  rw [hnil]

lemma treeParent_ne_self {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    ∃ u : V, treeParent T hT r v = some u ∧ T.Adj v u ∧
      (hT.existsUnique_path u r).choose.length < (hT.existsUnique_path v r).choose.length := by
  unfold treeParent
  have hw : (hT.existsUnique_path v r).choose.IsPath := (hT.existsUnique_path v r).choose_spec.1
  generalize hp : (hT.existsUnique_path v r).choose = w at hw ⊢
  cases w with
  | nil => exact (hv rfl).elim
  | @cons _ u _ hadj w' =>
    have hw' : w'.IsPath := hw.of_cons
    have huniq : (hT.existsUnique_path u r).choose = w' :=
      ((hT.existsUnique_path u r).choose_spec.2 w' hw').symm
    refine ⟨u, rfl, hadj, ?_⟩
    rw [huniq]
    simp

lemma isAcyclicParent_treeParent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    IsAcyclicParent (treeParent T hT r) := by
  intro v
  suffices ∀ m (x : V), (hT.existsUnique_path x r).choose.length < m →
      ∃ t, iterParent (treeParent T hT r) t x = none by
    exact this ((hT.existsUnique_path v r).choose.length + 1) v (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro x hx; omega
  | succ m ih =>
    intro x hx
    by_cases hxr : x = r
    · subst hxr
      exact ⟨1, by rw [iterParent_succ, treeParent_self]⟩
    · obtain ⟨u, hpu, _, hlt⟩ := treeParent_ne_self T hT r hxr
      obtain ⟨t, ht⟩ := ih u (by omega)
      exact ⟨t + 1, by rw [iterParent_succ, hpu]; exact ht⟩

lemma graphOfParent_treeParent {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    graphOfParent (treeParent T hT r) = T := by
  classical
  have hle : graphOfParent (treeParent T hT r) ≤ T := by
    intro a b hab
    rw [graphOfParent_adj] at hab
    rcases hab.2 with h | h
    · have ha : a ≠ r := by rintro rfl; rw [treeParent_self] at h; simp at h
      obtain ⟨u, hpu, hadj, _⟩ := treeParent_ne_self T hT r ha
      rw [hpu, Option.some.injEq] at h
      subst h; exact hadj
    · have hb : b ≠ r := by rintro rfl; rw [treeParent_self] at h; simp at h
      obtain ⟨u, hpu, hadj, _⟩ := treeParent_ne_self T hT r hb
      rw [hpu, Option.some.injEq] at h
      subst h; exact hadj.symm
  have hsub : (graphOfParent (treeParent T hT r)).edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have huniq : ∀ v, treeParent T hT r v = none → v = r := by
    intro v hv
    by_contra hne
    obtain ⟨u, hpu, _, _⟩ := treeParent_ne_self T hT r hne
    rw [hpu] at hv; simp at hv
  have hcard1 : (graphOfParent (treeParent T hT r)).edgeFinset.card + 1 = Fintype.card V :=
    card_edgeFinset_graphOfParent (isAcyclicParent_treeParent T hT r) (treeParent_self T hT r) huniq
  have hcard2 : T.edgeFinset.card + 1 = Fintype.card V := by
    have := hT.card_edgeFinset
    omega
  have heq_edges : (graphOfParent (treeParent T hT r)).edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext a b
  have := Finset.ext_iff.mp heq_edges s(a, b)
  simpa [SimpleGraph.mem_edgeFinset] using this

lemma walkToRoot_exists {V : Type*} {p : V → Option V} (hp : IsAcyclicParent p)
    {r : V} (hroot : p r = none) (huniq : ∀ v, p v = none → v = r) (v : V) :
    ∃ w : (graphOfParent p).Walk v r, w.IsPath ∧
      (∀ u, p v = some u → ∃ (hadj : (graphOfParent p).Adj v u) (w' : (graphOfParent p).Walk u r),
        w = SimpleGraph.Walk.cons hadj w') := by
  classical
  suffices ∀ m (x : V), iterParent p m x = none →
      (∀ k < m, iterParent p k x ≠ none) →
      ∃ w : (graphOfParent p).Walk x r, w.IsPath ∧
        (∀ y ∈ w.support, ∃ k < m, iterParent p k x = some y) ∧
        (∀ u, p x = some u → ∃ (hadj : (graphOfParent p).Adj x u) (w' : (graphOfParent p).Walk u r),
          w = SimpleGraph.Walk.cons hadj w') by
    obtain ⟨w, hw, _, hcons⟩ := this (Nat.find (hp v)) v (Nat.find_spec (hp v))
      (fun k hk => Nat.find_min (hp v) hk)
    exact ⟨w, hw, hcons⟩
  intro m
  induction m with
  | zero => intro x hx _; simp [iterParent] at hx
  | succ m ih =>
    intro x hx hmin
    rw [iterParent_succ] at hx
    cases hpx : p x with
    | none =>
      have hxr : x = r := huniq x hpx
      subst hxr
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · intro y hy
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨0, Nat.succ_pos m, rfl⟩
      · intro u hu; simp at hu
    | some u =>
      rw [hpx] at hx
      have hmin' : ∀ k < m, iterParent p k u ≠ none := by
        intro k hk hnone
        have h1 : iterParent p (k + 1) x = none := by rw [iterParent_succ, hpx]; exact hnone
        exact hmin (k + 1) (Nat.succ_lt_succ hk) h1
      obtain ⟨w', hw', hsupp', _⟩ := ih u hx hmin'
      have hne : x ≠ u := by rintro rfl; exact ne_of_isAcyclicParent hp hpx
      have hadj : (graphOfParent p).Adj x u := (graphOfParent_adj p x u).mpr ⟨hne, Or.inl hpx⟩
      have hx_not_in : x ∉ w'.support := by
        intro hxin
        obtain ⟨k, _, hk⟩ := hsupp' x hxin
        have hcyc : iterParent p (k + 1) x = some x := by rw [iterParent_succ, hpx]; exact hk
        exact no_cycle_of_isAcyclicParent hp (Nat.succ_pos k) hcyc
      refine ⟨SimpleGraph.Walk.cons hadj w', hw'.cons hx_not_in, ?_, ?_⟩
      · intro y hy
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact ⟨0, Nat.succ_pos m, rfl⟩
        · obtain ⟨k, hkm, hk⟩ := hsupp' y hy'
          exact ⟨k + 1, Nat.succ_lt_succ hkm, by rw [iterParent_succ, hpx]; exact hk⟩
      · intro u' hu'
        cases Option.some.inj hu'
        exact ⟨hadj, w', rfl⟩

lemma treeParent_graphOfParent {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → Option V} (hp : IsAcyclicParent p)
    {r : V} (hroot : p r = none) (huniq : ∀ v, p v = none → v = r) :
    treeParent (graphOfParent p) (isTree_graphOfParent hp hroot huniq) r = p := by
  funext v
  have hT := isTree_graphOfParent hp hroot huniq
  cases hpv : p v with
  | none =>
    have hvr : v = r := huniq v hpv
    subst hvr
    exact treeParent_self (graphOfParent p) hT v
  | some u =>
    obtain ⟨w, hw, hcons⟩ := walkToRoot_exists hp hroot huniq v
    obtain ⟨hadj, w', rfl⟩ := hcons u hpv
    unfold treeParent
    have hchoose : (hT.existsUnique_path v r).choose = SimpleGraph.Walk.cons hadj w' :=
      ((hT.existsUnique_path v r).choose_spec.2 (SimpleGraph.Walk.cons hadj w') hw).symm
    rw [hchoose]

lemma card_rootedTrees_eq_card_trees_mul (n : ℕ) :
    (rootedTrees n).card = (trees n).card * n := by
  classical
  have hbij : (rootedTrees n).card = ((trees n) ×ˢ (Finset.univ : Finset (Fin n))).card := by
    symm
    refine Finset.card_bij
      (fun (x : SimpleGraph (Fin n) × Fin n) hx =>
        treeParent x.1 (by simp only [Finset.mem_product, trees, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.1) x.2)
      ?_ ?_ ?_
    · intro ⟨T, r⟩ hx
      simp only [Finset.mem_product, trees, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hT : T.IsTree := hx.1
      simp only [rootedTrees, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨isAcyclicParent_treeParent T hT r, ?_⟩
      have hfilt : (Finset.univ.filter fun v : Fin n => treeParent T hT r v = none) = {r} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hv
          by_contra hne
          obtain ⟨u, hpu, _, _⟩ := treeParent_ne_self T hT r hne
          rw [hpu] at hv; simp at hv
        · rintro rfl; exact treeParent_self T hT _
      rw [hfilt, Finset.card_singleton]
    · intro ⟨T₁, r₁⟩ hx₁ ⟨T₂, r₂⟩ hx₂ heq
      have hT₁ : T₁.IsTree := by
        simp only [Finset.mem_product, trees, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
        exact hx₁.1
      have hT₂ : T₂.IsTree := by
        simp only [Finset.mem_product, trees, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
        exact hx₂.1
      have hr : r₁ = r₂ := by
        have h1 : treeParent T₂ hT₂ r₂ r₁ = none := by
          rw [← heq]; exact treeParent_self T₁ hT₁ r₁
        by_contra hne
        obtain ⟨u, hpu, _, _⟩ := treeParent_ne_self T₂ hT₂ r₂ hne
        rw [hpu] at h1; simp at h1
      subst hr
      have hT : T₁ = T₂ := by
        rw [← graphOfParent_treeParent T₁ hT₁ r₁, ← graphOfParent_treeParent T₂ hT₂ r₁, heq]
      subst hT; rfl
    · intro p hp
      simp only [rootedTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hacyc, hcard1⟩
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr : p r = none := by
        have : r ∈ Finset.univ.filter (fun v : Fin n => p v = none) := by rw [hr_eq]; simp
        exact (Finset.mem_filter.mp this).2
      have huniq : ∀ v : Fin n, p v = none → v = r := by
        intro v hv
        have : v ∈ Finset.univ.filter (fun v : Fin n => p v = none) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hr_eq, Finset.mem_singleton] at this
        exact this
      have hT : (graphOfParent p).IsTree := isTree_graphOfParent hacyc hr huniq
      refine ⟨(graphOfParent p, r), ?_, ?_⟩
      · simp [trees, hT]
      · exact treeParent_graphOfParent hacyc hr huniq
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Cayley's formula: the number of labelled trees on `n` vertices is `n^(n-2)` for `n ≥ 1`. -/
theorem card_trees {n : ℕ} (hn : 1 ≤ n) : (trees n).card = n ^ (n - 2) := by
  have h := card_rootedTrees hn
  rw [card_rootedTrees_eq_card_trees_mul] at h
  rcases eq_or_lt_of_le hn with rfl | hge2
  · simp at h; exact h
  · have hpow : n ^ (n - 1) = n ^ (n - 2) * n := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h

end CayleyFormula


/-! ### Part D: The gadget family H_0, H_1, ..., H_k -/

section Gadgets

/-- Parent function for gadget `i : Fin (k + 1)` on `Fin (2 * k + 4)` rooted at `0`.
    - `i = 0`: path `0 - 1 - 2 - ... - (2k + 3)`.
    - `i > 0`: path `0 - 1 - ... - k` with `k + 3` leaves `k + 1, ..., 2k + 3` attached to `i`. -/
def gadgetParent (k : ℕ) (i : Fin (k + 1)) (v : Fin (2 * k + 4)) : Option (Fin (2 * k + 4)) :=
  if _ : v.1 = 0 then none
  else if i.1 = 0 then some ⟨v.1 - 1, by omega⟩
  else if v.1 ≤ k then some ⟨v.1 - 1, by omega⟩
  else some ⟨i.1, by omega⟩

def gadget (k : ℕ) (i : Fin (k + 1)) : SimpleGraph (Fin (2 * k + 4)) :=
  graphOfParent (gadgetParent k i)

lemma gadgetParent_zero_eq (k : ℕ) (v : Fin (2 * k + 4)) :
    gadgetParent k ⟨0, Nat.succ_pos k⟩ v =
      if v.1 = 0 then none else some ⟨v.1 - 1, by omega⟩ := by
  unfold gadgetParent
  by_cases h0 : v.1 = 0 <;> simp [h0]

lemma gadgetParent_pos_eq {k : ℕ} {i : Fin (k + 1)} (hi : 0 < i.1) (v : Fin (2 * k + 4)) :
    gadgetParent k i v =
      if v.1 = 0 then none
      else if v.1 ≤ k then some ⟨v.1 - 1, by omega⟩
      else some ⟨i.1, by omega⟩ := by
  unfold gadgetParent
  by_cases h0 : v.1 = 0
  · simp [h0]
  · simp [h0, Nat.ne_of_gt hi]

lemma gadgetParent_lt {k : ℕ} {i : Fin (k + 1)} {v u : Fin (2 * k + 4)}
    (h : gadgetParent k i v = some u) : u.1 < v.1 := by
  unfold gadgetParent at h
  by_cases h0 : v.1 = 0
  · simp [h0] at h
  · by_cases h1 : i.1 = 0
    · simp only [dif_neg h0, if_pos h1, Option.some.injEq] at h
      subst h; simp only; omega
    · by_cases h2 : v.1 ≤ k
      · simp only [dif_neg h0, if_neg h1, if_pos h2, Option.some.injEq] at h
        subst h; simp only; omega
      · simp only [dif_neg h0, if_neg h1, if_neg h2, Option.some.injEq] at h
        subst h; simp only; omega

lemma isAcyclicParent_gadgetParent (k : ℕ) (i : Fin (k + 1)) :
    IsAcyclicParent (gadgetParent k i) := by
  intro v
  suffices ∀ m (w : Fin (2 * k + 4)), w.1 < m → ∃ t, iterParent (gadgetParent k i) t w = none by
    exact this (v.1 + 1) v (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro w hw; omega
  | succ m ih =>
    intro w hw
    cases h : gadgetParent k i w with
    | none => exact ⟨1, by rw [iterParent_succ, h]⟩
    | some u =>
      have hlt : u.1 < w.1 := gadgetParent_lt h
      obtain ⟨t, ht⟩ := ih u (by omega)
      exact ⟨t + 1, by rw [iterParent_succ, h]; exact ht⟩

lemma gadgetParent_zero (k : ℕ) (i : Fin (k + 1)) :
    gadgetParent k i ⟨0, by omega⟩ = none := by
  simp [gadgetParent]

lemma gadgetParent_eq_none_iff (k : ℕ) (i : Fin (k + 1)) (v : Fin (2 * k + 4)) :
    gadgetParent k i v = none ↔ v = ⟨0, by omega⟩ := by
  constructor
  · intro h
    by_cases h0 : v.1 = 0
    · exact Fin.ext h0
    · exfalso
      unfold gadgetParent at h
      simp only [dif_neg h0] at h
      split_ifs at h
  · rintro rfl; exact gadgetParent_zero k i

lemma gadget_isTree (k : ℕ) (i : Fin (k + 1)) : (gadget k i).IsTree :=
  isTree_graphOfParent (isAcyclicParent_gadgetParent k i)
    (gadgetParent_zero k i)
    (fun v hv => (gadgetParent_eq_none_iff k i v).mp hv)

/-- Rooted graph isomorphism between `(G₁, r₁)` and `(G₂, r₂)`. -/
structure RootedIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (r₁ : V₁)
    (G₂ : SimpleGraph V₂) (r₂ : V₂) where
  toIso : G₁ ≃g G₂
  map_root : toIso r₁ = r₂

lemma gadget_adj_succ {k : ℕ} {i : Fin (k + 1)} {a : ℕ}
    (ha : a + 1 < 2 * k + 4) (hbound : i.1 = 0 ∨ a + 1 ≤ k) :
    (gadget k i).Adj ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
  rw [gadget, graphOfParent_adj]
  refine ⟨by intro h; have := congrArg Fin.val h; simp at this, Or.inr ?_⟩
  unfold gadgetParent
  rcases hbound with hi0 | hak
  · simp [hi0]
  · by_cases hi0 : i.1 = 0
    · simp [hi0]
    · simp [hi0, hak]

def gadgetPathWalk (k : ℕ) (i : Fin (k + 1)) :
    ∀ (m : ℕ) (hm : m < 2 * k + 4) (_ : i.1 = 0 ∨ m ≤ k),
      (gadget k i).Walk ⟨0, by omega⟩ ⟨m, hm⟩
  | 0, _, _ => SimpleGraph.Walk.nil
  | m + 1, hm, hbound =>
    (gadgetPathWalk k i m (by omega) (by rcases hbound with h | h; exact Or.inl h; exact Or.inr (by omega))).concat
      (gadget_adj_succ hm hbound)

lemma gadgetPathWalk_length (k : ℕ) (i : Fin (k + 1)) (m : ℕ) (hm : m < 2 * k + 4)
    (hbound : i.1 = 0 ∨ m ≤ k) :
    (gadgetPathWalk k i m hm hbound).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [gadgetPathWalk, SimpleGraph.Walk.length_concat]
    rw [ih]

lemma gadgetPathWalk_isPath (k : ℕ) (i : Fin (k + 1)) (m : ℕ) (hm : m < 2 * k + 4)
    (hbound : i.1 = 0 ∨ m ≤ k) :
    (gadgetPathWalk k i m hm hbound).IsPath := by
  suffices h : (gadgetPathWalk k i m hm hbound).IsPath ∧
      ∀ v ∈ (gadgetPathWalk k i m hm hbound).support, v.1 ≤ m from h.1
  induction m with
  | zero =>
    refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
    intro v hv
    simp [gadgetPathWalk] at hv
    subst hv; simp
  | succ m ih =>
    obtain ⟨hpath, hle⟩ := ih (by omega) (by rcases hbound with h | h; exact Or.inl h; exact Or.inr (by omega))
    refine ⟨?_, ?_⟩
    · simp only [gadgetPathWalk]
      apply SimpleGraph.Walk.IsPath.concat hpath
      intro hmem
      have := hle ⟨m + 1, hm⟩ hmem
      simp at this
    · intro v hv
      simp only [gadgetPathWalk, SimpleGraph.Walk.support_concat,
        List.mem_append, List.mem_singleton] at hv
      rcases hv with hmem | rfl
      · exact Nat.le_succ_of_le (hle v hmem)
      · exact le_rfl

lemma gadget0_degree_le_two (k : ℕ) (v : Fin (2 * k + 4)) :
    (gadget k ⟨0, Nat.succ_pos k⟩).degree v ≤ 2 := by
  have hsub : (gadget k ⟨0, Nat.succ_pos k⟩).neighborFinset v ⊆
      ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (2 * k + 3), by omega⟩} : Finset (Fin (2 * k + 4))) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, gadget, graphOfParent_adj] at hw
    rcases hw with ⟨hne, h1 | h2⟩
    · rw [gadgetParent_zero_eq] at h1
      by_cases h0 : v.1 = 0
      · simp [h0] at h1
      · simp only [if_neg h0, Option.some.injEq] at h1
        subst h1; simp
    · rw [gadgetParent_zero_eq] at h2
      by_cases h0 : w.1 = 0
      · simp [h0] at h2
      · simp only [if_neg h0, Option.some.injEq] at h2
        have hvw : v.1 = w.1 - 1 := by
          have := congrArg Fin.val h2; simpa using this.symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        right; apply Fin.ext; simp only; omega
  calc (gadget k ⟨0, Nat.succ_pos k⟩).degree v
      = ((gadget k ⟨0, Nat.succ_pos k⟩).neighborFinset v).card := rfl
    _ ≤ ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (2 * k + 3), by omega⟩} : Finset _).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma gadget_pos_center_degree (k : ℕ) (i : Fin (k + 1)) (hi : 0 < i.1) :
    3 ≤ (gadget k i).degree ⟨i.1, by omega⟩ := by
  let L : Finset (Fin (2 * k + 4)) := Finset.univ.filter fun w => k + 1 ≤ w.1
  have hsub : L ⊆ (gadget k i).neighborFinset ⟨i.1, by omega⟩ := by
    intro w hw
    have hwk : k + 1 ≤ w.1 := (Finset.mem_filter.mp hw).2
    rw [SimpleGraph.mem_neighborFinset, gadget, graphOfParent_adj]
    refine ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, Or.inr ?_⟩
    rw [gadgetParent_pos_eq hi]
    rw [if_neg (by omega), if_neg (by omega)]
  have hcardL : L.card = k + 3 := by
    have : L.card = (Finset.univ : Finset (Fin (k + 3))).card := by
      apply Finset.card_bij (fun w hw => ⟨w.1 - (k + 1), by
        have := (Finset.mem_filter.mp hw).2; have := w.2; omega⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ h
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        have hv := congrArg Fin.val h
        simp only at hv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨k + 1 + j.1, by omega⟩, ?_, by apply Fin.ext; simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    rw [this, Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card hsub
  change L.card ≤ (gadget k i).degree ⟨i.1, by omega⟩ at this
  omega

lemma gadget_pos_other_degree (k : ℕ) (i : Fin (k + 1)) (hi : 0 < i.1)
    (v : Fin (2 * k + 4)) (hv : v.1 ≠ i.1) :
    (gadget k i).degree v ≤ 2 := by
  by_cases hvk : k + 1 ≤ v.1
  · have hsub : (gadget k i).neighborFinset v ⊆ {⟨i.1, by omega⟩} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, gadget, graphOfParent_adj] at hw
      simp only [Finset.mem_singleton]
      rcases hw with ⟨hne, h1 | h2⟩
      · rw [gadgetParent_pos_eq hi, if_neg (by omega), if_neg (by omega), Option.some.injEq] at h1
        exact h1.symm
      · rw [gadgetParent_pos_eq hi] at h2
        by_cases hw0 : w.1 = 0
        · simp [hw0] at h2
        · by_cases hwk : w.1 ≤ k
          · simp only [if_neg hw0, if_pos hwk, Option.some.injEq] at h2
            have := congrArg Fin.val h2; simp only at this; omega
          · simp only [if_neg hw0, if_neg hwk, Option.some.injEq] at h2
            have := congrArg Fin.val h2; simp only at this; omega
    calc (gadget k i).degree v ≤ ({⟨i.1, by omega⟩} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := by simp
  · have hsub : (gadget k i).neighborFinset v ⊆
        ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) k, by omega⟩} : Finset (Fin (2 * k + 4))) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, gadget, graphOfParent_adj] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with ⟨hne, h1 | h2⟩
      · rw [gadgetParent_pos_eq hi] at h1
        by_cases hv0 : v.1 = 0
        · simp [hv0] at h1
        · simp only [if_neg hv0, if_pos (show v.1 ≤ k by omega), Option.some.injEq] at h1
          left; exact h1.symm
      · rw [gadgetParent_pos_eq hi] at h2
        by_cases hw0 : w.1 = 0
        · simp [hw0] at h2
        · by_cases hwk : w.1 ≤ k
          · simp only [if_neg hw0, if_pos hwk, Option.some.injEq] at h2
            have hvw := congrArg Fin.val h2; simp only at hvw
            right; apply Fin.ext; simp only; omega
          · simp only [if_neg hw0, if_neg hwk, Option.some.injEq] at h2
            have := congrArg Fin.val h2; simp only at this
            exact False.elim (hv this.symm)
    calc (gadget k i).degree v
        ≤ ({⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) k, by omega⟩} : Finset _).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- Gadgets `H_0, ..., H_k` are pairwise non-isomorphic as rooted trees. -/
lemma gadget_rootedIso_eq {k : ℕ} {i j : Fin (k + 1)}
    (φ : RootedIso (gadget k i) ⟨0, by omega⟩ (gadget k j) ⟨0, by omega⟩) : i = j := by
  by_cases hi : i.1 = 0
  · by_cases hj : j.1 = 0
    · exact Fin.ext (hi.trans hj.symm)
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      have hdeg := gadget_pos_center_degree k j hjpos
      have hdeg' : (gadget k i).degree (φ.toIso.symm ⟨j.1, by omega⟩) =
          (gadget k j).degree ⟨j.1, by omega⟩ := by
        have h := φ.toIso.degree_eq (φ.toIso.symm ⟨j.1, by omega⟩)
        rw [RelIso.apply_symm_apply] at h
        exact h.symm
      have hi_eq : i = ⟨0, Nat.succ_pos k⟩ := Fin.ext hi
      subst hi_eq
      have hle := gadget0_degree_le_two k (φ.toIso.symm ⟨j.1, by omega⟩)
      omega
  · by_cases hj : j.1 = 0
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
      have hdeg := gadget_pos_center_degree k i hipos
      have hdeg' := φ.toIso.degree_eq ⟨i.1, by omega⟩
      have hj_eq : j = ⟨0, Nat.succ_pos k⟩ := Fin.ext hj
      subst hj_eq
      have hle := gadget0_degree_le_two k (φ.toIso ⟨i.1, by omega⟩)
      omega
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      have hmap : φ.toIso ⟨i.1, by omega⟩ = ⟨j.1, by omega⟩ := by
        by_contra hne
        have hne' : (φ.toIso ⟨i.1, by omega⟩).1 ≠ j.1 := fun h => hne (Fin.ext h)
        have hle := gadget_pos_other_degree k j hjpos (φ.toIso ⟨i.1, by omega⟩) hne'
        have hdeg := gadget_pos_center_degree k i hipos
        have hdeg' := φ.toIso.degree_eq ⟨i.1, by omega⟩
        omega
      let p₁ := gadgetPathWalk k i i.1 (by omega) (Or.inr (by omega))
      let p₂ := gadgetPathWalk k j j.1 (by omega) (Or.inr (by omega))
      have hp₁ : p₁.IsPath := gadgetPathWalk_isPath k i i.1 (by omega) (Or.inr (by omega))
      have hp₂ : p₂.IsPath := gadgetPathWalk_isPath k j j.1 (by omega) (Or.inr (by omega))
      let q : (gadget k j).Walk ⟨0, by omega⟩ ⟨j.1, by omega⟩ :=
        (p₁.map φ.toIso.toHom).copy φ.map_root hmap
      have hq : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_copy]
        exact hp₁.map φ.toIso.injective
      have huniq := (gadget_isTree k j).existsUnique_path ⟨0, by omega⟩ ⟨j.1, by omega⟩
      have hqp : q = p₂ := huniq.unique hq hp₂
      have hlen : q.length = p₂.length := congrArg SimpleGraph.Walk.length hqp
      simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
        p₁, p₂, gadgetPathWalk_length] at hlen
      exact Fin.ext hlen

/-- `gadget k 0` has trivial rooted automorphism group. -/
lemma gadget0_rootedAut_eq_id {k : ℕ}
    (φ : RootedIso (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩
                   (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩) :
    φ.toIso = SimpleGraph.Iso.refl := by
  ext v
  let z : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let p₁ := gadgetPathWalk k z v.1 v.2 (Or.inl rfl)
  let p₂ := gadgetPathWalk k z (φ.toIso v).1 (φ.toIso v).2 (Or.inl rfl)
  have hp₁ : p₁.IsPath := gadgetPathWalk_isPath k z v.1 v.2 (Or.inl rfl)
  have hp₂ : p₂.IsPath := gadgetPathWalk_isPath k z (φ.toIso v).1 (φ.toIso v).2 (Or.inl rfl)
  let q : (gadget k z).Walk ⟨0, by omega⟩ (φ.toIso v) :=
    (p₁.map φ.toIso.toHom).copy φ.map_root rfl
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_copy]
    exact hp₁.map φ.toIso.injective
  have huniq := (gadget_isTree k z).existsUnique_path ⟨0, by omega⟩ (φ.toIso v)
  have hqp : q = p₂ := huniq.unique hq hp₂
  have hlen : q.length = p₂.length := congrArg SimpleGraph.Walk.length hqp
  simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
    p₁, p₂, gadgetPathWalk_length] at hlen
  exact hlen.symm

def permLeafFun (k : ℕ) (σ : Equiv.Perm (Fin (k + 3))) (v : Fin (2 * k + 4)) : Fin (2 * k + 4) :=
  if h : k + 1 ≤ v.1 then ⟨k + 1 + (σ ⟨v.1 - (k + 1), by omega⟩).1, by omega⟩ else v

lemma permLeafFun_of_le (k : ℕ) (σ : Equiv.Perm (Fin (k + 3))) {v : Fin (2 * k + 4)} (hv : v.1 ≤ k) :
    permLeafFun k σ v = v := by
  unfold permLeafFun; rw [dif_neg (by omega)]

lemma permLeafFun_of_ge (k : ℕ) (σ : Equiv.Perm (Fin (k + 3))) {v : Fin (2 * k + 4)} (hv : k + 1 ≤ v.1) :
    permLeafFun k σ v = ⟨k + 1 + (σ ⟨v.1 - (k + 1), by omega⟩).1, by omega⟩ := by
  unfold permLeafFun; rw [dif_pos hv]

lemma permLeafFun_ge_iff (k : ℕ) (σ : Equiv.Perm (Fin (k + 3))) (v : Fin (2 * k + 4)) :
    k + 1 ≤ (permLeafFun k σ v).1 ↔ k + 1 ≤ v.1 := by
  by_cases h : k + 1 ≤ v.1
  · rw [permLeafFun_of_ge k σ h]; exact ⟨fun _ => h, fun _ => by simp⟩
  · rw [permLeafFun_of_le k σ (by omega)]

lemma permLeafFun_symm_left (k : ℕ) (σ : Equiv.Perm (Fin (k + 3))) (v : Fin (2 * k + 4)) :
    permLeafFun k σ.symm (permLeafFun k σ v) = v := by
  by_cases h : k + 1 ≤ v.1
  · rw [permLeafFun_of_ge k σ h, permLeafFun_of_ge k σ.symm (by simp)]
    apply Fin.ext; simp only
    have hsub : (⟨k + 1 + (σ ⟨v.1 - (k + 1), by omega⟩).1 - (k + 1), by omega⟩ : Fin (k + 3)) =
        σ ⟨v.1 - (k + 1), by omega⟩ := Fin.ext (by simp)
    rw [hsub, σ.symm_apply_apply]; simp; omega
  · rw [permLeafFun_of_le k σ (by omega), permLeafFun_of_le k σ.symm (by omega)]

lemma gadgetParent_permLeafFun (k : ℕ) (i : Fin (k + 1)) (hi : 0 < i.1)
    (σ : Equiv.Perm (Fin (k + 3))) (v : Fin (2 * k + 4)) :
    gadgetParent k i (permLeafFun k σ v) = gadgetParent k i v := by
  by_cases hv : k + 1 ≤ v.1
  · rw [permLeafFun_of_ge k σ hv, gadgetParent_pos_eq hi, gadgetParent_pos_eq hi]
    rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by omega), if_neg (by omega)]
  · rw [permLeafFun_of_le k σ (by omega)]

lemma gadgetParent_pos_val_le {k : ℕ} {i : Fin (k + 1)} (hi : 0 < i.1)
    {v u : Fin (2 * k + 4)} (h : gadgetParent k i v = some u) : u.1 ≤ k := by
  rw [gadgetParent_pos_eq hi] at h
  by_cases hv0 : v.1 = 0
  · simp [hv0] at h
  · by_cases hvk : v.1 ≤ k
    · simp only [if_neg hv0, if_pos hvk, Option.some.injEq] at h
      subst h; simp only; omega
    · simp only [if_neg hv0, if_neg hvk, Option.some.injEq] at h
      subst h; simp only; omega

/-- Every permutation of the `k + 3` pendant leaves induces a rooted automorphism of `gadget k i` (`i > 0`). -/
def gadgetPosLeafPerm (k : ℕ) (i : Fin (k + 1)) (hi : 0 < i.1) (σ : Equiv.Perm (Fin (k + 3))) :
    RootedIso (gadget k i) ⟨0, by omega⟩ (gadget k i) ⟨0, by omega⟩ where
  toIso :=
    { toFun := permLeafFun k σ
      invFun := permLeafFun k σ.symm
      left_inv := permLeafFun_symm_left k σ
      right_inv := fun v => by simpa using permLeafFun_symm_left k σ.symm v
      map_rel_iff' := fun {a b} => by
        change (gadget k i).Adj (permLeafFun k σ a) (permLeafFun k σ b) ↔ (gadget k i).Adj a b
        simp only [gadget, graphOfParent_adj, gadgetParent_permLeafFun k i hi σ]
        have hinj : Function.Injective (permLeafFun k σ) :=
          Function.LeftInverse.injective (permLeafFun_symm_left k σ)
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · have hble : (permLeafFun k σ b).1 ≤ k := gadgetParent_pos_val_le hi h1
            have hb : b.1 ≤ k := by
              by_contra hbn
              have := (permLeafFun_ge_iff k σ b).mpr (by omega)
              omega
            rw [permLeafFun_of_le k σ hb] at h1
            exact ⟨fun h => hne (congrArg _ h), Or.inl h1⟩
          · have hale : (permLeafFun k σ a).1 ≤ k := gadgetParent_pos_val_le hi h2
            have ha : a.1 ≤ k := by
              by_contra han
              have := (permLeafFun_ge_iff k σ a).mpr (by omega)
              omega
            rw [permLeafFun_of_le k σ ha] at h2
            exact ⟨fun h => hne (congrArg _ h), Or.inr h2⟩
        · rintro ⟨hne, h1 | h2⟩
          · refine ⟨fun h => hne (hinj h), Or.inl ?_⟩
            rw [permLeafFun_of_le k σ (gadgetParent_pos_val_le hi h1)]
            exact h1
          · refine ⟨fun h => hne (hinj h), Or.inr ?_⟩
            rw [permLeafFun_of_le k σ (gadgetParent_pos_val_le hi h2)]
            exact h2 }
  map_root := by change permLeafFun k σ ⟨0, by omega⟩ = ⟨0, by omega⟩; exact permLeafFun_of_le k σ (Nat.zero_le k)

lemma gadgetPosLeafPerm_injective (k : ℕ) (i : Fin (k + 1)) (hi : 0 < i.1) :
    Function.Injective (fun σ : Equiv.Perm (Fin (k + 3)) => (gadgetPosLeafPerm k i hi σ).toIso) := by
  intro σ₁ σ₂ h
  ext j
  have hv : permLeafFun k σ₁ ⟨k + 1 + j.1, by omega⟩ = permLeafFun k σ₂ ⟨k + 1 + j.1, by omega⟩ := by
    have := congrFun (congrArg (fun φ : gadget k i ≃g gadget k i => (φ : Fin (2 * k + 4) → Fin (2 * k + 4))) h)
      ⟨k + 1 + j.1, by omega⟩
    simpa [gadgetPosLeafPerm] using this
  rw [permLeafFun_of_ge k σ₁ (by simp), permLeafFun_of_ge k σ₂ (by simp)] at hv
  have hval := congrArg Fin.val hv
  simp only at hval
  have hsub : (⟨k + 1 + j.1 - (k + 1), by omega⟩ : Fin (k + 3)) = j := Fin.ext (by simp)
  rw [hsub] at hval
  omega

lemma factorial_ge_two_mul (k : ℕ) : 2 * k * (k + 1) ≤ (k + 3).factorial := by
  have h1 : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
    simp [Nat.factorial_succ, mul_assoc]
  have h2 : 2 * k ≤ (k + 3) * (k + 2) := by nlinarith
  rw [h1]
  calc 2 * k * (k + 1)
      ≤ (k + 3) * (k + 2) * (k + 1) := Nat.mul_le_mul_right (k + 1) h2
    _ = (k + 3) * (k + 2) * (k + 1) * 1 := (mul_one _).symm
    _ ≤ (k + 3) * (k + 2) * (k + 1) * k.factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_pos k)

end Gadgets


/-! ### Part C: d-Limbs in Trees and Limb Replacement -/

section TreeLimbs

variable {V : Type*}

noncomputable def branch [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => (G.deleteEdges {s(u, v)}).Reachable v x

lemma mem_branch_iff [Fintype V] (G : SimpleGraph V) (u v x : V) :
    x ∈ branch G u v ↔ (G.deleteEdges {s(u, v)}).Reachable v x := by
  classical
  simp [branch]

lemma mem_branch_self [Fintype V] (G : SimpleGraph V) (u v : V) :
    v ∈ branch G u v := by
  rw [mem_branch_iff]

lemma not_reachable_deleteEdge_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : ¬ (T.deleteEdges {s(u, v)}).Reachable u v := by
  intro hreach
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hp_path : (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact p.2.support_nodup.map (fun _ _ h => h)
  have h1_path : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath := by
    exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  have heq : p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)})) =
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil := by
    have huniq := (hT.existsUnique_path u v).choose_spec.2
    rw [huniq _ hp_path, huniq _ h1_path]
  have hmem : s(u, v) ∈ (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))).edges := by
    rw [heq]; simp
  rw [SimpleGraph.Walk.edges_map] at hmem
  simp only [List.mem_map] at hmem
  obtain ⟨e, he_mem, he_eq⟩ := hmem
  have hsub : e ∈ (T.deleteEdges {s(u, v)}).edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he_mem
  have he_id : Sym2.map (⇑(SimpleGraph.Hom.ofLE (G₂ := T) (SimpleGraph.deleteEdges_le {s(u, v)}))) e = e := by
    induction e using Sym2.ind with
    | _ a b => rfl
  rw [he_id] at he_eq
  rw [he_eq] at hsub
  simp [SimpleGraph.edgeSet_deleteEdges] at hsub

lemma not_mem_branch_self_fst [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : u ∉ branch T u v := by
  rw [mem_branch_iff]
  intro h
  exact not_reachable_deleteEdge_of_isTree hT hadj h.symm

lemma disjoint_branch_swap [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : Disjoint (branch T u v) (branch T v u) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_branch_iff] at h1 h2
  rw [Sym2.eq_swap] at h2
  exact not_reachable_deleteEdge_of_isTree hT hadj (h2.trans h1.symm)

lemma mem_branch_or_swap [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (_hadj : T.Adj u v) (x : V) : x ∈ branch T u v ∨ x ∈ branch T v u := by
  have hreach : T.Reachable v x := hT.connected v x
  obtain ⟨w⟩ := hreach
  suffices ∀ {a b : V} (w : T.Walk a b), (a ∈ branch T u v ∨ a ∈ branch T v u) →
      (b ∈ branch T u v ∨ b ∈ branch T v u) by
    exact this w (Or.inl (mem_branch_self T u v))
  intro a b w
  induction w with
  | nil => exact id
  | @cons a b c hab _ ih =>
    intro ha
    apply ih
    by_cases he : s(a, b) = s(u, v)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨_, hbv⟩ | ⟨_, hbu⟩
      · rw [hbv]; exact Or.inl (mem_branch_self T u v)
      · rw [hbu]; exact Or.inr (mem_branch_self T v u)
    · have hdel : (T.deleteEdges {s(u, v)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨hab, by simpa using he⟩
      rcases ha with h1 | h2
      · left; rw [mem_branch_iff] at h1 ⊢; exact h1.trans hdel.reachable
      · right; rw [mem_branch_iff] at h2 ⊢
        rw [Sym2.eq_swap] at h2 ⊢; exact h2.trans hdel.reachable

lemma branch_card_add_swap [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    (branch T u v).card + (branch T v u).card = Fintype.card V := by
  classical
  have hunion : branch T u v ∪ branch T v u = Finset.univ := by
    ext x; simp [mem_branch_or_swap hT hadj x]
  rw [← Finset.card_union_of_disjoint (disjoint_branch_swap hT hadj), hunion, Finset.card_univ]

lemma branch_edge_iff [Fintype V] (G : SimpleGraph V) {u v a b : V}
    (hab : G.Adj a b) (hne : s(a, b) ≠ s(u, v)) :
    a ∈ branch G u v ↔ b ∈ branch G u v := by
  have hdel : (G.deleteEdges {s(u, v)}).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]; exact ⟨hab, by simpa using hne⟩
  simp only [mem_branch_iff]
  exact ⟨fun h => h.trans hdel.reachable, fun h => h.trans hdel.symm.reachable⟩

lemma branch_subset_of_not_mem [Fintype V] (G : SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (hu₁ : u₁ ∉ branch G u₂ v₂) {x : V} (hx : x ∈ branch G u₂ v₂) :
    (G.deleteEdges {s(u₁, v₁)}).Reachable v₂ x := by
  rw [mem_branch_iff] at hx
  obtain ⟨w⟩ := hx
  suffices ∀ {a b : V} (w : (G.deleteEdges {s(u₂, v₂)}).Walk a b),
      a ∈ branch G u₂ v₂ → (G.deleteEdges {s(u₁, v₁)}).Reachable a b by
    exact this w (mem_branch_self G u₂ v₂)
  intro a b w
  induction w with
  | nil => intro _; exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    intro ha
    have habG : G.Adj a b := (SimpleGraph.deleteEdges_adj ..).mp hab |>.1
    have hb : b ∈ branch G u₂ v₂ := by
      rw [mem_branch_iff] at ha ⊢; exact ha.trans hab.reachable
    have hne : s(a, b) ≠ s(u₁, v₁) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu₁ ha
      · exact hu₁ hb
    have hdel : (G.deleteEdges {s(u₁, v₁)}).Adj a b := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨habG, by simpa using hne⟩
    exact hdel.reachable.trans (ih hb)

lemma branch_disjoint_of_card_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ}
    (hd : 2 * d < Fintype.card V) {u₁ v₁ u₂ v₂ : V}
    (hadj₁ : T.Adj u₁ v₁) (hc₁ : (branch T u₁ v₁).card = d)
    (hadj₂ : T.Adj u₂ v₂) (hc₂ : (branch T u₂ v₂).card = d)
    (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    Disjoint (branch T u₁ v₁) (branch T u₂ v₂) ∧ u₁ ∉ branch T u₂ v₂ ∧ u₂ ∉ branch T u₁ v₁ := by
  have hse : s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · have := branch_card_add_swap hT hadj₁
      omega
  have hu1_not : u₁ ∉ branch T u₂ v₂ := by
    intro hu1
    have hv1 : v₁ ∈ branch T u₂ v₂ := (branch_edge_iff T hadj₁ hse).mp hu1
    by_cases hu2 : u₂ ∈ branch T u₁ v₁
    · have hv2 : v₂ ∈ branch T u₁ v₁ := (branch_edge_iff T hadj₂ hse.symm).mp hu2
      have hu1_not_swap : u₁ ∉ branch T v₂ u₂ :=
        Finset.disjoint_left.mp (disjoint_branch_swap hT hadj₂) hu1
      have hsub : branch T v₂ u₂ ⊆ branch T u₁ v₁ := by
        intro x hx
        have hr := branch_subset_of_not_mem T (v₁ := v₁) hu1_not_swap hx
        rw [mem_branch_iff] at hu2 ⊢
        exact hu2.trans hr
      have hle := Finset.card_le_card hsub
      have hadd := branch_card_add_swap hT hadj₂
      omega
    · have hsub : branch T u₁ v₁ ⊆ branch T u₂ v₂ := by
        intro x hx
        have hr := branch_subset_of_not_mem T (v₁ := v₂) hu2 hx
        rw [mem_branch_iff] at hv1 ⊢
        exact hv1.trans hr
      have hssub : branch T u₁ v₁ ⊂ branch T u₂ v₂ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => not_mem_branch_self_fst hT hadj₁ (h ▸ hu1)⟩
      have hlt := Finset.card_lt_card hssub
      omega
  have hu2_not : u₂ ∉ branch T u₁ v₁ := by
    intro hu2
    have hv2 : v₂ ∈ branch T u₁ v₁ := (branch_edge_iff T hadj₂ hse.symm).mp hu2
    have hsub : branch T u₂ v₂ ⊆ branch T u₁ v₁ := by
      intro x hx
      have hr := branch_subset_of_not_mem T (v₁ := v₁) hu1_not hx
      rw [mem_branch_iff] at hv2 ⊢
      exact hv2.trans hr
    have hssub : branch T u₂ v₂ ⊂ branch T u₁ v₁ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => not_mem_branch_self_fst hT hadj₂ (h ▸ hu2)⟩
    have hlt := Finset.card_lt_card hssub
    omega
  have hv2_swap : v₂ ∈ branch T v₁ u₁ := by
    have hv2_not : v₂ ∉ branch T u₁ v₁ := by
      intro h; exact hu2_not ((branch_edge_iff T hadj₂ hse.symm).mpr h)
    rcases mem_branch_or_swap hT hadj₁ v₂ with h | h
    · exact (hv2_not h).elim
    · exact h
  have hsub : branch T u₂ v₂ ⊆ branch T v₁ u₁ := by
    intro x hx
    have hr := branch_subset_of_not_mem T (u₁ := v₁) (v₁ := u₁) (fun h => hu1_not ((branch_edge_iff T hadj₁ hse).mpr h)) hx
    rw [mem_branch_iff] at hv2_swap ⊢
    exact hv2_swap.trans hr
  exact ⟨Finset.disjoint_of_subset_right hsub (disjoint_branch_swap hT hadj₁), hu1_not, hu2_not⟩

lemma induce_branch_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (_hadj : T.Adj u v) : (T.induce (branch T u v : Set V)).IsTree := by
  have hconn : (T.induce (branch T u v : Set V)).Connected := by
    have : Nonempty (branch T u v : Set V) := ⟨⟨v, mem_branch_self T u v⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hto : ∀ z : (branch T u v : Set V),
        (T.induce (branch T u v : Set V)).Reachable ⟨v, mem_branch_self T u v⟩ z := by
      rintro ⟨z, hz⟩
      have hrz : (T.deleteEdges {s(u, v)}).Reachable v z := (mem_branch_iff T u v z).mp hz
      obtain ⟨w⟩ := hrz
      suffices ∀ {a b : V} (w : (T.deleteEdges {s(u, v)}).Walk a b)
          (ha : a ∈ branch T u v) (hb : b ∈ branch T u v),
          (T.induce (branch T u v : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ by
        exact this w (mem_branch_self T u v) hz
      intro a b w
      induction w with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        intro ha hc
        have hb : b ∈ branch T u v := by
          rw [mem_branch_iff] at ha ⊢; exact ha.trans hab.reachable
        have hab' : (T.induce (branch T u v : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
          (SimpleGraph.deleteEdges_adj ..).mp hab |>.1
        exact hab'.reachable.trans (ih hb hc)
    exact (hto x).symm.trans (hto y)
  have hacyc : (T.induce (branch T u v : Set V)).IsAcyclic := by
    intro x c hc
    have hc' : (c.map (SimpleGraph.Embedding.induce (branch T u v : Set V)).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := T) (branch T u v : Set V)).injective
    exact hT.isAcyclic _ hc'
  exact ⟨hconn, hacyc⟩

/-- `(u, v)` is a `d`-limb edge of `G`. -/
def IsDLimbEdge [Fintype V] (G : SimpleGraph V) (d : ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ (branch G u v).card = d

/-- `(u, v)` is a `gadget k i`-limb edge of `G`. -/
def IsGadgetLimbEdge [Fintype V] (G : SimpleGraph V) (k : ℕ) (i : Fin (k + 1)) (u v : V) : Prop :=
  IsDLimbEdge G (2 * k + 4) u v ∧
    Nonempty (RootedIso (G.induce (branch G u v : Set V)) ⟨v, mem_branch_self G u v⟩
      (gadget k i) ⟨0, by omega⟩)

/-- `(u, v)` is an `H`-limb edge of `G` (for some `i : Fin (k + 1)`). -/
def IsHLimbEdge [Fintype V] (G : SimpleGraph V) (k : ℕ) (u v : V) : Prop :=
  ∃ i : Fin (k + 1), IsGadgetLimbEdge G k i u v

lemma isGadgetLimbEdge_unique_type [Fintype V] {G : SimpleGraph V} {k : ℕ} {i j : Fin (k + 1)}
    {u v : V} (hi : IsGadgetLimbEdge G k i u v) (hj : IsGadgetLimbEdge G k j u v) : i = j := by
  obtain ⟨φi⟩ := hi.2
  obtain ⟨φj⟩ := hj.2
  exact gadget_rootedIso_eq {
    toIso := φi.toIso.symm.trans φj.toIso
    map_root := by
      change φj.toIso (φi.toIso.symm ⟨0, by omega⟩) = ⟨0, by omega⟩
      rw [φi.toIso.symm_apply_eq.mpr φi.map_root.symm, φj.map_root] }

noncomputable def hLimbEdges [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => IsHLimbEdge G k e.1 e.2

noncomputable def h0LimbEdges [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => IsGadgetLimbEdge G k ⟨0, Nat.succ_pos k⟩ e.1 e.2

noncomputable def coreVerts [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ \ (hLimbEdges G k).biUnion fun e => branch G e.1 e.2

noncomputable def mCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (hLimbEdges G k).card

noncomputable def N0Count [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (h0LimbEdges G k).card

lemma mem_hLimbEdges_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {e : V × V} :
    e ∈ hLimbEdges G k ↔ IsHLimbEdge G k e.1 e.2 := by
  classical
  simp [hLimbEdges]

lemma mem_h0LimbEdges_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {e : V × V} :
    e ∈ h0LimbEdges G k ↔ IsGadgetLimbEdge G k ⟨0, Nat.succ_pos k⟩ e.1 e.2 := by
  classical
  simp only [h0LimbEdges, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_coreVerts_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {x : V} :
    x ∈ coreVerts G k ↔ ∀ e ∈ hLimbEdges G k, x ∉ branch G e.1 e.2 := by
  classical
  simp [coreVerts]

lemma hLimbEdges_adj [Fintype V] {G : SimpleGraph V} {k : ℕ} {e : V × V}
    (he : e ∈ hLimbEdges G k) : G.Adj e.1 e.2 := by
  obtain ⟨_, ⟨hadj, _⟩, _⟩ := mem_hLimbEdges_iff.mp he
  exact hadj

lemma hLimbEdges_card [Fintype V] {G : SimpleGraph V} {k : ℕ} {e : V × V}
    (he : e ∈ hLimbEdges G k) : (branch G e.1 e.2).card = 2 * k + 4 := by
  obtain ⟨_, ⟨_, hcard⟩, _⟩ := mem_hLimbEdges_iff.mp he
  exact hcard

/-- The approximating property `Q k n` for fixed `k`. -/
def Q (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  1 ≤ mCount G k ∧ mCount G k ≤ 2 * N0Count G k

lemma branch_map {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (u v : V₁) :
    branch G₂ (φ u) (φ v) = (branch G₁ u v).map φ.toEquiv.toEmbedding := by
  classical
  ext y
  rw [mem_branch_iff, Finset.mem_map]
  constructor
  · intro hy
    refine ⟨φ.symm y, ?_, by simp⟩
    rw [mem_branch_iff]
    obtain ⟨w⟩ := hy
    have hw : (G₁.deleteEdges {s(u, v)}).Reachable v (φ.symm y) := by
      let hhom : (G₂.deleteEdges {s(φ u, φ v)}) →g (G₁.deleteEdges {s(u, v)}) :=
        { toFun := φ.symm
          map_rel' := fun {a b} hab => by
            rw [SimpleGraph.deleteEdges_adj] at hab ⊢
            refine ⟨φ.symm.map_rel_iff.mpr hab.1, ?_⟩
            intro hmem
            apply hab.2
            simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨φ.symm_apply_eq.mp h1, φ.symm_apply_eq.mp h2⟩
            · right; exact ⟨φ.symm_apply_eq.mp h1, φ.symm_apply_eq.mp h2⟩ }
      have h' := (w.map hhom).reachable
      change (G₁.deleteEdges {s(u, v)}).Reachable (φ.symm (φ v)) (φ.symm y) at h'
      simpa using h'
    exact hw
  · rintro ⟨x, hx, rfl⟩
    rw [mem_branch_iff] at hx
    obtain ⟨w⟩ := hx
    let hhom : (G₁.deleteEdges {s(u, v)}) →g (G₂.deleteEdges {s(φ u, φ v)}) :=
      { toFun := φ
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          refine ⟨φ.map_rel_iff.mpr hab.1, ?_⟩
          intro hmem
          apply hab.2
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨φ.injective h1, φ.injective h2⟩
          · right; exact ⟨φ.injective h1, φ.injective h2⟩ }
    exact (w.map hhom).reachable

lemma isGadgetLimbEdge_map {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (k : ℕ) (i : Fin (k + 1)) (u v : V₁) :
    IsGadgetLimbEdge G₁ k i u v ↔ IsGadgetLimbEdge G₂ k i (φ u) (φ v) := by
  have hbr := branch_map φ u v
  have hcard : (branch G₂ (φ u) (φ v)).card = (branch G₁ u v).card := by
    rw [hbr, Finset.card_map]
  let ψ : G₁.induce (branch G₁ u v : Set V₁) ≃g G₂.induce (branch G₂ (φ u) (φ v) : Set V₂) :=
    { toFun := fun x => ⟨φ x.1, by rw [Finset.mem_coe, hbr]; exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨φ.symm y.1, by
        have hy : y.1 ∈ (branch G₁ u v).map φ.toEquiv.toEmbedding := hbr ▸ y.2
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
        have : φ.symm y.1 = x := by rw [← hxy]; simp
        rw [this]; exact hx⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} => φ.map_rel_iff }
  have hψroot : ψ ⟨v, mem_branch_self G₁ u v⟩ = ⟨φ v, mem_branch_self G₂ (φ u) (φ v)⟩ := rfl
  constructor
  · rintro ⟨⟨hadj, hc⟩, ⟨ρ⟩⟩
    refine ⟨⟨φ.map_rel_iff.mpr hadj, hcard.trans hc⟩, ⟨⟨ψ.symm.trans ρ.toIso, ?_⟩⟩⟩
    have : ψ.symm ⟨φ v, mem_branch_self G₂ (φ u) (φ v)⟩ = ⟨v, mem_branch_self G₁ u v⟩ :=
      ψ.symm_apply_eq.mpr hψroot.symm
    simp [this, ρ.map_root]
  · rintro ⟨⟨hadj, hc⟩, ⟨ρ⟩⟩
    refine ⟨⟨φ.map_rel_iff.mp hadj, hcard.symm.trans hc⟩, ⟨⟨ψ.trans ρ.toIso, ?_⟩⟩⟩
    simp [hψroot, ρ.map_root]

lemma isHLimbEdge_map {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (k : ℕ) (u v : V₁) :
    IsHLimbEdge G₁ k u v ↔ IsHLimbEdge G₂ k (φ u) (φ v) := by
  simp only [IsHLimbEdge, isGadgetLimbEdge_map φ]

lemma mCount_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (k : ℕ) :
    mCount G₁ k = mCount G₂ k := by
  classical
  refine Finset.card_bij (fun e _ => (φ e.1, φ e.2)) ?_ ?_ ?_
  · intro e he
    simp only [hLimbEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (isHLimbEdge_map φ k e.1 e.2).mp he
  · intro e₁ _ e₂ _ heq
    exact Prod.ext (φ.injective (Prod.mk.inj heq).1) (φ.injective (Prod.mk.inj heq).2)
  · intro e he
    simp only [hLimbEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨(φ.symm e.1, φ.symm e.2), ?_, by simp⟩
    simp only [hLimbEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isHLimbEdge_map φ k (φ.symm e.1) (φ.symm e.2)).mpr (by simpa using he)

lemma N0Count_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (k : ℕ) :
    N0Count G₁ k = N0Count G₂ k := by
  classical
  refine Finset.card_bij (fun e _ => (φ e.1, φ e.2)) ?_ ?_ ?_
  · intro e he
    simp only [h0LimbEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (isGadgetLimbEdge_map φ k ⟨0, Nat.succ_pos k⟩ e.1 e.2).mp he
  · intro e₁ _ e₂ _ heq
    exact Prod.ext (φ.injective (Prod.mk.inj heq).1) (φ.injective (Prod.mk.inj heq).2)
  · intro e he
    simp only [h0LimbEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨(φ.symm e.1, φ.symm e.2), ?_, by simp⟩
    simp only [h0LimbEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isGadgetLimbEdge_map φ k ⟨0, Nat.succ_pos k⟩ (φ.symm e.1) (φ.symm e.2)).mpr (by simpa using he)

lemma Q_iso_invariant (k n : ℕ) (G H : SimpleGraph (Fin n)) (hiso : Nonempty (G ≃g H)) :
    Q k n G ↔ Q k n H := by
  obtain ⟨φ⟩ := hiso
  simp only [Q, mCount_congr φ k, N0Count_congr φ k]

end TreeLimbs

section LimbReplacement

lemma isTree_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (h₁ : G₁.IsTree) : G₂.IsTree := by
  have : Nonempty V₁ := h₁.connected.nonempty
  have : Nonempty V₂ := ⟨φ (Classical.arbitrary V₁)⟩
  refine ⟨SimpleGraph.Connected.mk fun x y => ?_, fun x c hc => ?_⟩
  · obtain ⟨w⟩ := h₁.connected (φ.symm x) (φ.symm y)
    have h := (w.map φ.toHom).reachable
    simpa using h
  · have hc' : (c.map φ.symm.toHom).IsCycle := hc.map φ.symm.injective
    exact h₁.isAcyclic _ hc'

lemma hLimbEdges_disjoint {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ hLimbEdges T k) (he₂ : e₂ ∈ hLimbEdges T k) (hne : e₁ ≠ e₂) :
    Disjoint (branch T e₁.1 e₁.2) (branch T e₂.1 e₂.2) ∧
      e₁.1 ∉ branch T e₂.1 e₂.2 ∧ e₂.1 ∉ branch T e₁.1 e₁.2 := by
  have hd : 2 * (2 * k + 4) < Fintype.card (Fin n) := by simpa using hn
  exact branch_disjoint_of_card_eq hT hd (hLimbEdges_adj he₁) (hLimbEdges_card he₁)
    (hLimbEdges_adj he₂) (hLimbEdges_card he₂) hne

lemma fst_mem_coreVerts {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k) : e.1 ∈ coreVerts T k := by
  rw [mem_coreVerts_iff]
  intro e' he' hmem
  by_cases h : e = e'
  · subst h; exact not_mem_branch_self_fst hT (hLimbEdges_adj he) hmem
  · exact (hLimbEdges_disjoint hn hT he he' h).2.1 hmem

lemma snd_not_mem_coreVerts {n k : ℕ} {T : SimpleGraph (Fin n)}
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k) : e.2 ∉ coreVerts T k := by
  rw [mem_coreVerts_iff]
  intro h
  exact h e he (mem_branch_self T e.1 e.2)

lemma coreVerts_nonempty {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) : (coreVerts T k).Nonempty := by
  by_cases hE : (hLimbEdges T k).Nonempty
  · obtain ⟨e, he⟩ := hE
    exact ⟨e.1, fst_mem_coreVerts hn hT he⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [mem_coreVerts_iff]; simp [hE]

lemma mem_coreVerts_of_path {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {x y : Fin n} (hx : x ∈ coreVerts T k) (hy : y ∈ coreVerts T k)
    {w : T.Walk x y} (hw : w.IsPath) {z : Fin n} (hz : z ∈ w.support) :
    z ∈ coreVerts T k := by
  rw [mem_coreVerts_iff] at hx hy ⊢
  intro e he hz_br
  have hadj : T.Adj e.1 e.2 := hLimbEdges_adj he
  have hx_swap : x ∈ branch T e.2 e.1 := (mem_branch_or_swap hT hadj x).resolve_left (hx e he)
  have hy_swap : y ∈ branch T e.2 e.1 := (mem_branch_or_swap hT hadj y).resolve_left (hy e he)
  rw [mem_branch_iff] at hx_swap hy_swap
  have hreach : (T.deleteEdges {s(e.2, e.1)}).Reachable x y := hx_swap.symm.trans hy_swap
  obtain ⟨w'⟩ := hreach
  let p := w'.toPath
  have hp_path : (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(e.2, e.1)}))).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact p.2.support_nodup.map (fun _ _ h => h)
  have heq : w = p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(e.2, e.1)})) := by
    have huniq := (hT.existsUnique_path x y).choose_spec.2
    rw [huniq w hw, huniq _ hp_path]
  rw [heq, SimpleGraph.Walk.support_map] at hz
  simp only [List.mem_map] at hz
  obtain ⟨z', hz'_mem, rfl⟩ := hz
  have hz'_swap : z' ∈ branch T e.2 e.1 := by
    rw [mem_branch_iff]
    exact hx_swap.trans ((p.1.takeUntil z' hz'_mem).reachable)
  exact Finset.disjoint_left.mp (disjoint_branch_swap hT hadj) hz_br hz'_swap

lemma induce_coreVerts_connected {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    (T.induce (coreVerts T k : Set (Fin n))).Connected := by
  have : Nonempty (coreVerts T k : Set (Fin n)) :=
    let ⟨r, hr⟩ := coreVerts_nonempty hn hT; ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  let w := (hT.existsUnique_path x y).choose
  have hw : w.IsPath := (hT.existsUnique_path x y).choose_spec.1
  have hmem : ∀ z ∈ w.support, z ∈ coreVerts T k :=
    fun z hz => mem_coreVerts_of_path hT hx hy hw hz
  suffices ∀ {a b : Fin n} (w : T.Walk a b) (ha : a ∈ coreVerts T k) (hb : b ∈ coreVerts T k),
      (∀ z ∈ w.support, z ∈ coreVerts T k) →
      (T.induce (coreVerts T k : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ by
    exact this w hx hy hmem
  intro a b w'
  induction w' with
  | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w'' ih =>
    intro ha hc hall
    have hb : b ∈ coreVerts T k := hall b (by simp)
    have hab' : (T.induce (coreVerts T k : Set (Fin n))).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hab'.reachable.trans (ih hb hc (fun z hz => hall z (by simp [hz])))

lemma edge_trichotomy_of_isTree {n k : ℕ} {T : SimpleGraph (Fin n)}
    {a b : Fin n} (hab : T.Adj a b) :
    (a ∈ coreVerts T k ∧ b ∈ coreVerts T k) ∨
    (∃ e ∈ hLimbEdges T k, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)) ∨
    (∃ e ∈ hLimbEdges T k, a ∈ branch T e.1 e.2 ∧ b ∈ branch T e.1 e.2) := by
  by_cases ha : a ∈ coreVerts T k
  · by_cases hb : b ∈ coreVerts T k
    · exact Or.inl ⟨ha, hb⟩
    · rw [mem_coreVerts_iff] at hb; push Not at hb
      obtain ⟨e, he, hbe⟩ := hb
      by_cases hse : s(a, b) = s(e.1, e.2)
      · rw [Sym2.eq_iff] at hse
        exact Or.inr (Or.inl ⟨e, he, hse⟩)
      · have hae : a ∈ branch T e.1 e.2 := (branch_edge_iff T hab hse).mpr hbe
        exact ((mem_coreVerts_iff.mp ha) e he hae).elim
  · rw [mem_coreVerts_iff] at ha; push Not at ha
    obtain ⟨e, he, hae⟩ := ha
    by_cases hse : s(a, b) = s(e.1, e.2)
    · rw [Sym2.eq_iff] at hse
      exact Or.inr (Or.inl ⟨e, he, hse⟩)
    · have hbe : b ∈ branch T e.1 e.2 := (branch_edge_iff T hab hse).mp hae
      exact Or.inr (Or.inr ⟨e, he, hae, hbe⟩)

/-- Replace each `H`-limb of `T` by the corresponding graph `H e` on `branch T e.1 e.2`. -/
noncomputable def replaceLimbs {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (H : (Fin n × Fin n) → SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj a b :=
    a ≠ b ∧
    ((a ∈ coreVerts T k ∧ b ∈ coreVerts T k ∧ T.Adj a b) ∨
     (∃ e ∈ hLimbEdges T k, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)) ∨
     (∃ e ∈ hLimbEdges T k, a ∈ branch T e.1 e.2 ∧ b ∈ branch T e.1 e.2 ∧ (H e).Adj a b))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨ha, hb, hab⟩ | ⟨e, he, h1 | h2⟩ | ⟨e, he, ha, hb, hab⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inl ⟨e, he, Or.inr ⟨h1.2, h1.1⟩⟩)
    · exact Or.inr (Or.inl ⟨e, he, Or.inl ⟨h2.2, h2.1⟩⟩)
    · exact Or.inr (Or.inr ⟨e, he, hb, ha, hab.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma replaceLimbs_self {n k : ℕ} (T : SimpleGraph (Fin n)) :
    replaceLimbs T k (fun _ => T) = T := by
  ext a b
  simp only [replaceLimbs]
  constructor
  · rintro ⟨_, ⟨_, _, hab⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, _, _, hab⟩⟩
    · exact hab
    · exact hLimbEdges_adj he
    · exact (hLimbEdges_adj he).symm
    · exact hab
  · intro hab
    refine ⟨hab.ne, ?_⟩
    rcases edge_trichotomy_of_isTree (k := k) hab with ⟨ha, hb⟩ | h2 | ⟨e, he, ha, hb⟩
    · exact Or.inl ⟨ha, hb, hab⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨e, he, ha, hb, hab⟩)

/-- Validity of a limb replacement `H` for `T`: every `H`-limb gets a gadget `gadget k (c e)` rooted at `e.2`. -/
def IsValidReplacement {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (H : (Fin n × Fin n) → SimpleGraph (Fin n)) : Prop :=
  ∀ e ∈ hLimbEdges T k, ∃ c : Fin (k + 1),
    Nonempty (RootedIso ((H e).induce (branch T e.1 e.2 : Set (Fin n)))
      ⟨e.2, mem_branch_self T e.1 e.2⟩ (gadget k c) ⟨0, by omega⟩)

lemma isValidReplacement_self {n k : ℕ} (T : SimpleGraph (Fin n)) :
    IsValidReplacement T k (fun _ => T) := by
  intro e he
  obtain ⟨c, _, hiso⟩ := mem_hLimbEdges_iff.mp he
  exact ⟨c, hiso⟩

lemma isTree_induce_of_validReplacement {n k : ℕ} {T : SimpleGraph (Fin n)}
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H)
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k) :
    ((H e).induce (branch T e.1 e.2 : Set (Fin n))).IsTree := by
  obtain ⟨c, ⟨ρ⟩⟩ := hH e he
  exact isTree_of_iso ρ.toIso.symm (gadget_isTree k c)

lemma replaceLimbs_adj_core {n k : ℕ} (_hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (_hT : T.IsTree)
    (H : (Fin n × Fin n) → SimpleGraph (Fin n))
    {a b : Fin n} (ha : a ∈ coreVerts T k) (hb : b ∈ coreVerts T k) :
    (replaceLimbs T k H).Adj a b ↔ T.Adj a b := by
  simp only [replaceLimbs]
  constructor
  · rintro ⟨_, ⟨_, _, hab⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, hae, _, _⟩⟩
    · exact hab
    · exact (snd_not_mem_coreVerts he hb).elim
    · exact (snd_not_mem_coreVerts he ha).elim
    · exact ((mem_coreVerts_iff.mp ha) e he hae).elim
  · intro hab; exact ⟨hab.ne, Or.inl ⟨ha, hb, hab⟩⟩

lemma replaceLimbs_adj_branch {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (H : (Fin n × Fin n) → SimpleGraph (Fin n))
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k)
    {a b : Fin n} (ha : a ∈ branch T e.1 e.2) (hb : b ∈ branch T e.1 e.2) :
    (replaceLimbs T k H).Adj a b ↔ (H e).Adj a b := by
  have ha_nc : a ∉ coreVerts T k := fun h => (mem_coreVerts_iff.mp h) e he ha
  have hb_nc : b ∉ coreVerts T k := fun h => (mem_coreVerts_iff.mp h) e he hb
  simp only [replaceLimbs]
  constructor
  · rintro ⟨_, ⟨hac, _, _⟩ | ⟨e', he', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e', he', ha', _, hab⟩⟩
    · exact (ha_nc hac).elim
    · exact (ha_nc (fst_mem_coreVerts hn hT he')).elim
    · exact (hb_nc (fst_mem_coreVerts hn hT he')).elim
    · by_cases hee' : e = e'
      · subst hee'; exact hab
      · exact (Finset.disjoint_left.mp (hLimbEdges_disjoint hn hT he he' hee').1 ha ha').elim
  · intro hab; exact ⟨hab.ne, Or.inr (Or.inr ⟨e, he, ha, hb, hab⟩)⟩

lemma replaceLimbs_induce_branch {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (H : (Fin n × Fin n) → SimpleGraph (Fin n))
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k) :
    (replaceLimbs T k H).induce (branch T e.1 e.2 : Set (Fin n)) =
      (H e).induce (branch T e.1 e.2 : Set (Fin n)) := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  exact replaceLimbs_adj_branch hn hT H he ha hb

lemma replaceLimbs_connected {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H) :
    (replaceLimbs T k H).Connected := by
  obtain ⟨r₀, hr₀⟩ := coreVerts_nonempty hn hT
  have : Nonempty (Fin n) := ⟨r₀⟩
  have hcore : ∀ x ∈ coreVerts T k, (replaceLimbs T k H).Reachable r₀ x := by
    intro x hx
    obtain ⟨w⟩ := (induce_coreVerts_connected hn hT) ⟨r₀, hr₀⟩ ⟨x, hx⟩
    let hhom : (T.induce (coreVerts T k : Set (Fin n))) →g replaceLimbs T k H :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hab => (replaceLimbs_adj_core hn hT H a.2 b.2).mpr hab }
    exact (w.map hhom).reachable
  have hall : ∀ x : Fin n, (replaceLimbs T k H).Reachable r₀ x := by
    intro x
    by_cases hx : x ∈ coreVerts T k
    · exact hcore x hx
    · rw [mem_coreVerts_iff] at hx; push Not at hx
      obtain ⟨e, he, hxe⟩ := hx
      have h1 : (replaceLimbs T k H).Reachable r₀ e.1 := hcore e.1 (fst_mem_coreVerts hn hT he)
      have hene : e.1 ≠ e.2 := (hLimbEdges_adj he).ne
      have h2 : (replaceLimbs T k H).Adj e.1 e.2 := ⟨hene, Or.inr (Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩
      have htree := isTree_induce_of_validReplacement hH he
      obtain ⟨w⟩ := htree.connected ⟨e.2, mem_branch_self T e.1 e.2⟩ ⟨x, hxe⟩
      let hhom : ((H e).induce (branch T e.1 e.2 : Set (Fin n))) →g replaceLimbs T k H :=
        { toFun := Subtype.val
          map_rel' := fun {a b} hab => (replaceLimbs_adj_branch hn hT H he a.2 b.2).mpr hab }
      exact h1.trans (h2.reachable.trans (w.map hhom).reachable)
  exact SimpleGraph.Connected.mk fun x y => (hall x).symm.trans (hall y)

lemma card_edgeFinset_replaceLimbs {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H) :
    (replaceLimbs T k H).edgeFinset.card =
      (T.edgeFinset.filter fun s => ∀ x ∈ s, x ∈ coreVerts T k).card +
      ((hLimbEdges T k).image fun e => s(e.1, e.2)).card +
      (hLimbEdges T k).card * (2 * k + 3) := by
  classical
  let T' := replaceLimbs T k H
  let E_core : Finset (Sym2 (Fin n)) := T.edgeFinset.filter fun s => ∀ x ∈ s, x ∈ coreVerts T k
  let E_att : Finset (Sym2 (Fin n)) := (hLimbEdges T k).image fun e => s(e.1, e.2)
  let E_br : (Fin n × Fin n) → Finset (Sym2 (Fin n)) := fun e =>
    T'.edgeFinset.filter fun s => ∀ x ∈ s, x ∈ branch T e.1 e.2
  let E_limbs : Finset (Sym2 (Fin n)) := (hLimbEdges T k).biUnion E_br
  have hunion : T'.edgeFinset = E_core ∪ E_att ∪ E_limbs := by
    ext s
    induction s using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        E_core, E_att, E_limbs, E_br, Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      constructor
      · intro hab
        rcases hab with ⟨_, ⟨ha, hb, habT⟩ | ⟨e, he, h1 | h2⟩ | ⟨e, he, ha, hb, habH⟩⟩
        · exact Or.inl (Or.inl ⟨habT, ha, hb⟩)
        · exact Or.inl (Or.inr ⟨e, he, by rw [h1.1, h1.2]⟩)
        · exact Or.inl (Or.inr ⟨e, he, by rw [h2.1, h2.2, Sym2.eq_swap]⟩)
        · exact Or.inr ⟨e, he, ⟨habH.ne, Or.inr (Or.inr ⟨e, he, ha, hb, habH⟩)⟩, ha, hb⟩
      · rintro ((⟨habT, ha, hb⟩ | ⟨e, he, hse⟩) | ⟨e, _, hab', _, _⟩)
        · exact (replaceLimbs_adj_core hn hT H ha hb).mpr habT
        · have hene : e.1 ≠ e.2 := (hLimbEdges_adj he).ne
          rw [Sym2.eq_iff] at hse
          rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hene, Or.inr (Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩
          · exact ⟨hene.symm, Or.inr (Or.inl ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)⟩
        · exact hab'
  have hdisj1 : Disjoint E_core E_att := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [E_core, Finset.mem_filter] at hs1
    simp only [E_att, Finset.mem_image] at hs2
    obtain ⟨e, he, rfl⟩ := hs2
    exact snd_not_mem_coreVerts he (hs1.2 e.2 (by simp))
  have hdisj2 : Disjoint (E_core ∪ E_att) E_limbs := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [E_limbs, E_br, Finset.mem_biUnion, Finset.mem_filter] at hs2
    obtain ⟨e, he, _, hbr⟩ := hs2
    simp only [Finset.mem_union, E_core, E_att, Finset.mem_filter, Finset.mem_image] at hs1
    rcases hs1 with ⟨_, hcore⟩ | ⟨e', he', rfl⟩
    · have hmem : ∃ x, x ∈ s := Sym2.ind (fun a _ => ⟨a, by simp⟩) s
      obtain ⟨x, hx⟩ := hmem
      exact (mem_coreVerts_iff.mp (hcore x hx)) e he (hbr x hx)
    · exact (mem_coreVerts_iff.mp (fst_mem_coreVerts hn hT he')) e he (hbr e'.1 (by simp))
  have hdisj_limbs : (hLimbEdges T k : Set (Fin n × Fin n)).PairwiseDisjoint E_br := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [Function.onFun, Finset.disjoint_left, E_br, Finset.mem_filter]
    intro s hs1 hs2
    have hmem : ∃ x, x ∈ s := Sym2.ind (fun a _ => ⟨a, by simp⟩) s
    obtain ⟨x, hx⟩ := hmem
    exact Finset.disjoint_left.mp (hLimbEdges_disjoint hn hT he₁ he₂ hne).1 (hs1.2 x hx) (hs2.2 x hx)
  have hcard_br : ∀ e ∈ hLimbEdges T k, (E_br e).card = 2 * k + 3 := by
    intro e he
    have htree := isTree_induce_of_validReplacement hH he
    have hcardV : Fintype.card (branch T e.1 e.2 : Set (Fin n)) = 2 * k + 4 := by
      simp [hLimbEdges_card he]
    have hcardE : ((H e).induce (branch T e.1 e.2 : Set (Fin n))).edgeFinset.card = 2 * k + 3 := by
      have := htree.card_edgeFinset
      omega
    rw [← hcardE]
    symm
    refine Finset.card_bij (fun s _ => Sym2.map Subtype.val s) ?_ ?_ ?_
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at hs
        simp only [E_br, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨(replaceLimbs_adj_branch hn hT H he a.2 b.2).mpr hs, a.2, b.2⟩
    · intro s₁ _ s₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        simp only [E_br, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hs
        refine ⟨s(⟨a, hs.2.1⟩, ⟨b, hs.2.2⟩), ?_, rfl⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        exact (replaceLimbs_adj_branch hn hT H he hs.2.1 hs.2.2).mp hs.1
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_biUnion hdisj_limbs]
  have hsum : ∑ e ∈ hLimbEdges T k, (E_br e).card = (hLimbEdges T k).card * (2 * k + 3) := by
    calc ∑ e ∈ hLimbEdges T k, (E_br e).card
        = ∑ _e ∈ hLimbEdges T k, (2 * k + 3) := Finset.sum_congr rfl hcard_br
      _ = (hLimbEdges T k).card * (2 * k + 3) := by simp
  rw [hsum]

lemma replaceLimbs_isTree {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H) :
    (replaceLimbs T k H).IsTree := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨replaceLimbs_connected hn hT hH, ?_⟩
  have h1 := card_edgeFinset_replaceLimbs hn hT hH
  have h2 := card_edgeFinset_replaceLimbs hn hT (isValidReplacement_self T)
  rw [replaceLimbs_self] at h2
  have h3 := hT.card_edgeFinset
  have h4 : (replaceLimbs T k H).edgeFinset.card + 1 = Fintype.card (Fin n) := by omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa [SimpleGraph.edgeFinset] using h4

lemma replaceLimbs_branch_eq {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H)
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k) :
    branch (replaceLimbs T k H) e.1 e.2 = branch T e.1 e.2 := by
  have he_not : e.1 ∉ branch T e.1 e.2 := (mem_coreVerts_iff.mp (fst_mem_coreVerts hn hT he)) e he
  ext x
  constructor
  · intro hx
    rw [mem_branch_iff] at hx
    obtain ⟨w⟩ := hx
    suffices ∀ {a b : Fin n} (w : ((replaceLimbs T k H).deleteEdges {s(e.1, e.2)}).Walk a b),
        a ∈ branch T e.1 e.2 → b ∈ branch T e.1 e.2 by
      exact this w (mem_branch_self T e.1 e.2)
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      rw [SimpleGraph.deleteEdges_adj] at hab
      rcases hab with ⟨⟨_, hcase⟩, hne_edge⟩
      have ha_nc : a ∉ coreVerts T k := fun h => (mem_coreVerts_iff.mp h) e he ha
      rcases hcase with ⟨hac, _, _⟩ | ⟨e', he', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e', he', ha', hb', _⟩
      · exact (ha_nc hac).elim
      · exact (ha_nc (fst_mem_coreVerts hn hT he')).elim
      · by_cases hee' : e = e'
        · subst hee'
          exact (hne_edge (by simp [Sym2.eq_swap])).elim
        · have hdisj := (hLimbEdges_disjoint hn hT he he' hee').1
          exact (Finset.disjoint_left.mp hdisj ha (mem_branch_self T e'.1 e'.2)).elim
      · by_cases hee' : e = e'
        · subst hee'; exact hb'
        · exact (Finset.disjoint_left.mp (hLimbEdges_disjoint hn hT he he' hee').1 ha ha').elim
  · intro hx
    rw [mem_branch_iff]
    have htree := isTree_induce_of_validReplacement hH he
    obtain ⟨w⟩ := htree.connected ⟨e.2, mem_branch_self T e.1 e.2⟩ ⟨x, hx⟩
    let hhom : ((H e).induce (branch T e.1 e.2 : Set (Fin n))) →g
        ((replaceLimbs T k H).deleteEdges {s(e.1, e.2)}) :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨(replaceLimbs_adj_branch hn hT H he a.2 b.2).mpr hab, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
          exact ⟨fun h => by have ha' := a.2; rw [h.1] at ha'; exact he_not ha',
                 fun h => by have hb' := b.2; rw [h.2] at hb'; exact he_not hb'⟩ }
    exact (w.map hhom).reachable

lemma replaceLimbs_hLimbEdges {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H) :
    hLimbEdges (replaceLimbs T k H) k = hLimbEdges T k := by
  let T' := replaceLimbs T k H
  have hT' : T'.IsTree := replaceLimbs_isTree hn hT hH
  have hsub : hLimbEdges T k ⊆ hLimbEdges T' k := by
    intro e he
    have he_card : (branch T e.1 e.2).card = 2 * k + 4 := hLimbEdges_card he
    have he_ne : e.1 ≠ e.2 := (hLimbEdges_adj he).ne
    have hbr := replaceLimbs_branch_eq hn hT hH he
    obtain ⟨c, ⟨ρ⟩⟩ := hH e he
    rw [mem_hLimbEdges_iff]
    refine ⟨c, ⟨⟨he_ne, Or.inr (Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩, by rw [hbr, he_card]⟩, ?_⟩
    refine ⟨{
      toIso := ({
        toEquiv := Equiv.setCongr (by rw [hbr])
        map_rel_iff' := fun {a b} => by
          change (H e).Adj a.1 b.1 ↔ T'.Adj a.1 b.1
          have ha : a.1 ∈ branch T e.1 e.2 := hbr ▸ a.2
          have hb : b.1 ∈ branch T e.1 e.2 := hbr ▸ b.2
          exact (replaceLimbs_adj_branch hn hT H he ha hb).symm } : _ ≃g _).trans ρ.toIso
      map_root := by change ρ.toIso ⟨e.2, _⟩ = ⟨0, by omega⟩; exact ρ.map_root }⟩
  apply Finset.Subset.antisymm _ hsub
  intro ⟨a, b⟩ hab
  obtain ⟨c_ab, ⟨hadj', hcard'⟩, ⟨ρ_ab⟩⟩ := mem_hLimbEdges_iff.mp hab
  rcases hadj' with ⟨hne_ab, ⟨ha_c, hb_c, hadjT⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, ha_e, hb_e, _⟩⟩
  · -- Case 1: a, b ∈ coreVerts T k
    exfalso
    have hdisj_all : ∀ e ∈ hLimbEdges T k, Disjoint (branch T' a b) (branch T e.1 e.2) := by
      intro e he
      have hne_e : (a, b) ≠ e := by
        rintro rfl
        exact snd_not_mem_coreVerts he hb_c
      have h1 := (hLimbEdges_disjoint hn hT' hab (hsub he) hne_e).1
      rwa [replaceLimbs_branch_eq hn hT hH he] at h1
    have hsub_core' : branch T' a b ⊆ coreVerts T k := by
      intro x hx
      rw [mem_coreVerts_iff]
      intro e he hxe
      exact Finset.disjoint_left.mp (hdisj_all e he) hx hxe
    have hsub_core : branch T a b ⊆ coreVerts T k := by
      intro x hx
      by_contra hx_nc
      rw [mem_coreVerts_iff] at hx_nc; push Not at hx_nc
      obtain ⟨e, he, hxe⟩ := hx_nc
      have hse : s(a, b) ≠ s(e.1, e.2) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact snd_not_mem_coreVerts he hb_c
        · exact snd_not_mem_coreVerts he ha_c
      have he_adjT : T.Adj e.1 e.2 := hLimbEdges_adj he
      have he2_br : e.2 ∈ branch T a b := by
        have htree_e := induce_branch_isTree hT he_adjT
        obtain ⟨w⟩ := htree_e.connected ⟨x, hxe⟩ ⟨e.2, mem_branch_self T e.1 e.2⟩
        have ha_ne : a ∉ branch T e.1 e.2 := (mem_coreVerts_iff.mp ha_c) e he
        let hhom : (T.induce (branch T e.1 e.2 : Set (Fin n))) →g (T.deleteEdges {s(a, b)}) :=
          { toFun := Subtype.val
            map_rel' := fun {p q} hpq => by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hpq, ?_⟩
              simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
              exact ⟨fun h => by have hp' := p.2; rw [h.1] at hp'; exact ha_ne hp',
                     fun h => by have hq' := q.2; rw [h.2] at hq'; exact ha_ne hq'⟩ }
        rw [mem_branch_iff] at hx ⊢
        exact hx.trans (w.map hhom).reachable
      have he1_br : e.1 ∈ branch T a b := (branch_edge_iff T he_adjT hse.symm).mpr he2_br
      have he1_c : e.1 ∈ coreVerts T k := fst_mem_coreVerts hn hT he
      rw [mem_branch_iff] at he1_br
      obtain ⟨w⟩ := he1_br
      let p := w.toPath
      have hp_path : (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(a, b)}))).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact p.2.support_nodup.map (fun _ _ h => h)
      have hp_core : ∀ z ∈ p.1.support, z ∈ coreVerts T k := by
        intro z hz
        have hz' : z ∈ (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(a, b)}))).support := by
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map.mpr ⟨z, hz, rfl⟩
        exact mem_coreVerts_of_path hT hb_c he1_c hp_path hz'
      have he1_br' : e.1 ∈ branch T' a b := by
        rw [mem_branch_iff]
        suffices ∀ {p₁ p₂ : Fin n} (w : (T.deleteEdges {s(a, b)}).Walk p₁ p₂),
            (∀ z ∈ w.support, z ∈ coreVerts T k) →
            (T'.deleteEdges {s(a, b)}).Reachable p₁ p₂ by
          exact this p.1 hp_core
        intro p₁ p₂ w'
        induction w' with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons p₁ p₂ p₃ hpq _ ih =>
          intro hall
          have hp₁ : p₁ ∈ coreVerts T k := hall p₁ (by simp)
          have hp₂ : p₂ ∈ coreVerts T k := hall p₂ (by simp)
          rw [SimpleGraph.deleteEdges_adj] at hpq
          have hpq' : (T'.deleteEdges {s(a, b)}).Adj p₁ p₂ := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨(replaceLimbs_adj_core hn hT H hp₁ hp₂).mpr hpq.1, hpq.2⟩
          exact hpq'.reachable.trans (ih (fun z hz => hall z (by simp [hz])))
      have he_adj' : T'.Adj e.1 e.2 :=
        ⟨he_adjT.ne, Or.inr (Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩
      have he2_br' : e.2 ∈ branch T' a b := (branch_edge_iff T' he_adj' hse.symm).mp he1_br'
      exact snd_not_mem_coreVerts he (hsub_core' he2_br')
    have hbr_eq : branch T' a b = branch T a b := by
      ext x
      constructor
      · intro hx
        rw [mem_branch_iff] at hx ⊢
        obtain ⟨w⟩ := hx
        suffices ∀ {p₁ p₂ : Fin n} (w : (T'.deleteEdges {s(a, b)}).Walk p₁ p₂),
            p₁ ∈ branch T' a b → (T.deleteEdges {s(a, b)}).Reachable p₁ p₂ by
          exact this w (mem_branch_self T' a b)
        intro p₁ p₂ w'
        induction w' with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons p₁ p₂ p₃ hpq _ ih =>
          intro hp₁_br
          have hp₂_br : p₂ ∈ branch T' a b := by
            rw [mem_branch_iff] at hp₁_br ⊢; exact hp₁_br.trans hpq.reachable
          rw [SimpleGraph.deleteEdges_adj] at hpq
          have hpqT : (T.deleteEdges {s(a, b)}).Adj p₁ p₂ := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨(replaceLimbs_adj_core hn hT H (hsub_core' hp₁_br) (hsub_core' hp₂_br)).mp hpq.1, hpq.2⟩
          exact hpqT.reachable.trans (ih hp₂_br)
      · intro hx
        rw [mem_branch_iff] at hx ⊢
        obtain ⟨w⟩ := hx
        suffices ∀ {p₁ p₂ : Fin n} (w : (T.deleteEdges {s(a, b)}).Walk p₁ p₂),
            p₁ ∈ branch T a b → (T'.deleteEdges {s(a, b)}).Reachable p₁ p₂ by
          exact this w (mem_branch_self T a b)
        intro p₁ p₂ w'
        induction w' with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons p₁ p₂ p₃ hpq _ ih =>
          intro hp₁_br
          have hp₂_br : p₂ ∈ branch T a b := by
            rw [mem_branch_iff] at hp₁_br ⊢; exact hp₁_br.trans hpq.reachable
          rw [SimpleGraph.deleteEdges_adj] at hpq
          have hpq' : (T'.deleteEdges {s(a, b)}).Adj p₁ p₂ := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨(replaceLimbs_adj_core hn hT H (hsub_core hp₁_br) (hsub_core hp₂_br)).mpr hpq.1, hpq.2⟩
          exact hpq'.reachable.trans (ih hp₂_br)
    have hab_T : (a, b) ∈ hLimbEdges T k := by
      rw [mem_hLimbEdges_iff]
      refine ⟨c_ab, ⟨hadjT, hbr_eq ▸ hcard'⟩, ⟨{
        toIso := ({
          toEquiv := Equiv.setCongr (by rw [hbr_eq])
          map_rel_iff' := fun {p q} => by
            change T'.Adj p.1 q.1 ↔ T.Adj p.1 q.1
            exact replaceLimbs_adj_core hn hT H (hsub_core p.2) (hsub_core q.2) } : _ ≃g _).trans ρ_ab.toIso
        map_root := by change ρ_ab.toIso ⟨b, _⟩ = ⟨0, by omega⟩; exact ρ_ab.map_root }⟩⟩
    exact snd_not_mem_coreVerts hab_T hb_c
  · -- Case 2a: (a, b) = (e.1, e.2)
    exact he
  · -- Case 2b: (a, b) = (e.2, e.1)
    exfalso
    have he' := hsub he
    have hadd := branch_card_add_swap hT' (hLimbEdges_adj he')
    have he_card' := hLimbEdges_card he'
    simp only [Fintype.card_fin] at hadd
    dsimp only at hcard'
    omega
  · -- Case 3: a, b ∈ branch T e.1 e.2
    exfalso
    have hne_e : (a, b) ≠ e := by
      intro h; subst h
      exact (mem_coreVerts_iff.mp (fst_mem_coreVerts hn hT he)) _ he ha_e
    have hdisj := (hLimbEdges_disjoint hn hT' hab (hsub he) hne_e).1
    rw [replaceLimbs_branch_eq hn hT hH he] at hdisj
    exact Finset.disjoint_left.mp hdisj (mem_branch_self T' a b) hb_e

lemma replaceLimbs_coreVerts {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H) :
    coreVerts (replaceLimbs T k H) k = coreVerts T k := by
  ext x
  simp only [mem_coreVerts_iff, replaceLimbs_hLimbEdges hn hT hH]
  exact forall₂_congr fun e he => by rw [replaceLimbs_branch_eq hn hT hH he]

end LimbReplacement



/-! ### Part E2: Unlabelled Upper Bound via Recoloring & Burnside -/

section UnlabelledBound

abbrev TreeType (n : ℕ) := { G : SimpleGraph (Fin n) // G.IsTree }

def isoSetoid (n : ℕ) : Setoid (TreeType n) where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

abbrev UnlabTree (n : ℕ) := Quotient (isoSetoid n)

def liftIsoProp {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (hP : ∀ G H, Nonempty (G ≃g H) → (P G ↔ P H)) : UnlabTree n → Prop :=
  Quotient.lift (fun T => P T.1) (fun G H h => propext (hP G.1 H.1 h))

lemma classSize_congr {n : ℕ} {G H : SimpleGraph (Fin n)} (hiso : Nonempty (G ≃g H)) :
    classSize G = classSize H := by
  classical
  unfold classSize
  congr 1
  ext K
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun ⟨φ⟩ => ⟨hiso.some.symm.trans φ⟩, fun ⟨φ⟩ => ⟨hiso.some.trans φ⟩⟩

lemma classSize_pos_of_isTree {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    0 < classSize G := by
  classical
  unfold classSize
  refine Finset.card_pos.mpr ⟨G, Finset.mem_filter.mpr ⟨?_, ⟨SimpleGraph.Iso.refl⟩⟩⟩
  simp [trees, hG]

lemma sum_inv_classSize_eq_card_quotient (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (hP : ∀ G H, Nonempty (G ≃g H) → (P G ↔ P H)) :
    (∑ G ∈ (trees n).filter P, (1 : ℝ) / (classSize G : ℝ)) =
      ((Finset.univ.filter fun q : UnlabTree n => liftIsoProp P hP q).card : ℝ) := by
  classical
  have h1 : (∑ G ∈ (trees n).filter P, (1 : ℝ) / (classSize G : ℝ)) =
      ∑ T ∈ Finset.univ.filter (fun T : TreeType n => P T.1), (1 : ℝ) / (classSize T.1 : ℝ) := by
    symm
    refine Finset.sum_bij (fun T _ => T.1) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simp [trees, T.2, hT]
    · intro T₁ _ T₂ _ h; exact Subtype.ext h
    · intro G hG
      simp only [Finset.mem_filter, trees, Finset.mem_univ, true_and] at hG
      exact ⟨⟨G, hG.1⟩, by simp [hG.2], rfl⟩
    · intro _ _; rfl
  rw [h1]
  let S : Finset (UnlabTree n) := Finset.univ.filter fun q => liftIsoProp P hP q
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (isoSetoid n)) (t := S)]
  · have hfib : ∀ q ∈ S,
        (∑ T ∈ (Finset.univ.filter fun T : TreeType n => P T.1).filter
            (fun T => Quotient.mk (isoSetoid n) T = q), (1 : ℝ) / (classSize T.1 : ℝ)) = 1 := by
      intro q hq
      induction q using Quotient.inductionOn with
      | _ T₀ =>
        have hP0 : P T₀.1 := (Finset.mem_filter.mp hq).2
        have hconst : ∀ T ∈ (Finset.univ.filter fun T : TreeType n => P T.1).filter
            (fun T => Quotient.mk (isoSetoid n) T = Quotient.mk (isoSetoid n) T₀),
            (1 : ℝ) / (classSize T.1 : ℝ) = (1 : ℝ) / (classSize T₀.1 : ℝ) := by
          intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          have hiso : Nonempty (T.1 ≃g T₀.1) := Quotient.exact hT.2
          rw [classSize_congr hiso]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.filter fun T : TreeType n => P T.1).filter
            (fun T => Quotient.mk (isoSetoid n) T = Quotient.mk (isoSetoid n) T₀)).card =
            classSize T₀.1 := by
          unfold classSize
          refine Finset.card_bij (fun T _ => T.1) ?_ ?_ ?_
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have hiso : Nonempty (T.1 ≃g T₀.1) := Quotient.exact hT.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩, ⟨hiso.some.symm⟩⟩
          · intro T₁ _ T₂ _ h; exact Subtype.ext h
          · intro G hG
            simp only [Finset.mem_filter, trees, Finset.mem_univ, true_and] at hG
            have hiso : Nonempty (G ≃g T₀.1) := ⟨hG.2.some.symm⟩
            refine ⟨⟨G, hG.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(hP G T₀.1 hiso).mpr hP0, Quotient.sound hiso⟩
        rw [hcard]
        have hpos : (classSize T₀.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos_of_isTree T₀.2).ne'
        field_simp
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, mul_one]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩

lemma probUnlabelled_eq_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (hP : ∀ G H, Nonempty (G ≃g H) → (P G ↔ P H)) :
    probUnlabelled n P =
      ((Finset.univ.filter fun q : UnlabTree n => liftIsoProp P hP q).card : ℝ) /
        (Fintype.card (UnlabTree n) : ℝ) := by
  unfold probUnlabelled
  rw [sum_inv_classSize_eq_card_quotient n P hP]
  have hden := sum_inv_classSize_eq_card_quotient n (fun _ => True) (fun _ _ _ => Iff.rfl)
  have hden' : (∑ G ∈ trees n, (1 : ℝ) / (classSize G : ℝ)) = (Fintype.card (UnlabTree n) : ℝ) := by
    have hcard : (Finset.univ.filter fun q : UnlabTree n =>
        liftIsoProp (fun _ => True) (fun _ _ _ => Iff.rfl) q).card = Fintype.card (UnlabTree n) := by
      rw [show (Finset.univ.filter fun q : UnlabTree n =>
          liftIsoProp (fun _ => True) (fun _ _ _ => Iff.rfl) q) = Finset.univ by
        ext q
        induction q using Quotient.inductionOn with
        | _ T =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact trivial]
      exact Finset.card_univ
    rw [← hcard, ← hden]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext G; simp
  rw [hden']

/-- Replacing limbs of an already-replaced tree gives the same graph as replacing the original tree. -/
lemma replaceLimbs_replaceLimbs {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H₁ H₂ : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH₁ : IsValidReplacement T k H₁) :
    replaceLimbs (replaceLimbs T k H₁) k H₂ = replaceLimbs T k H₂ := by
  let T' := replaceLimbs T k H₁
  have hE : hLimbEdges T' k = hLimbEdges T k := replaceLimbs_hLimbEdges hn hT hH₁
  have hC : coreVerts T' k = coreVerts T k := replaceLimbs_coreVerts hn hT hH₁
  ext a b
  change (replaceLimbs T' k H₂).Adj a b ↔ (replaceLimbs T k H₂).Adj a b
  simp only [replaceLimbs, hE, hC]
  refine and_congr_right fun _ => ?_
  refine or_congr ?_ (or_congr Iff.rfl ?_)
  · exact and_congr_right fun ha => and_congr_right fun hb => replaceLimbs_adj_core hn hT H₁ ha hb
  · exact exists_congr fun e => and_congr_right fun he => by
      rw [replaceLimbs_branch_eq hn hT hH₁ he]

lemma mem_coreVerts_map {n k : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) (x : Fin n) :
    φ x ∈ coreVerts G₂ k ↔ x ∈ coreVerts G₁ k := by
  simp only [mem_coreVerts_iff]
  constructor
  · intro h e he hx
    have he' : (φ e.1, φ e.2) ∈ hLimbEdges G₂ k := by
      rw [mem_hLimbEdges_iff] at he ⊢
      exact (isHLimbEdge_map φ k e.1 e.2).mp he
    have hx' : φ x ∈ branch G₂ (φ e.1) (φ e.2) := by
      rw [branch_map φ]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    exact h (φ e.1, φ e.2) he' hx'
  · intro h e' he' hx'
    let e : Fin n × Fin n := (φ.symm e'.1, φ.symm e'.2)
    have he : e ∈ hLimbEdges G₁ k := by
      rw [mem_hLimbEdges_iff] at he' ⊢
      exact (isHLimbEdge_map φ k e.1 e.2).mpr (by simpa [e] using he')
    have hx : x ∈ branch G₁ e.1 e.2 := by
      have hbr : branch G₂ e'.1 e'.2 = (branch G₁ e.1 e.2).map φ.toEquiv.toEmbedding := by
        simpa [e] using branch_map φ e.1 e.2
      rw [hbr, Finset.mem_map] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact (φ.injective hyx) ▸ hy
    exact h e he hx

lemma existsUnique_branch_of_not_core {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {x : Fin n} (hx : x ∉ coreVerts T k) :
    ∃! e : Fin n × Fin n, e ∈ hLimbEdges T k ∧ x ∈ branch T e.1 e.2 := by
  rw [mem_coreVerts_iff] at hx
  push Not at hx
  obtain ⟨e, he, hxe⟩ := hx
  refine ⟨e, ⟨he, hxe⟩, ?_⟩
  rintro e' ⟨he', hxe'⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hLimbEdges_disjoint hn hT he' he hne).1 hxe' hxe

/-- Master gluing lemma: given an isomorphism `ψ : T₁ ≃g T₂` and matching rooted isomorphisms on
    each `H`-limb branch between `H₁ e` and `H₂ (ψ e)`, glue them into an isomorphism
    `replaceLimbs T₁ k H₁ ≃g replaceLimbs T₂ k H₂` agreeing with `ψ` on the core and limb roots. -/
lemma glueReplaceIso {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T₁ T₂ : SimpleGraph (Fin n)} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {H₁ H₂ : (Fin n × Fin n) → SimpleGraph (Fin n)}
    (ψ : T₁ ≃g T₂)
    (hmatch : ∀ (e : Fin n × Fin n), e ∈ hLimbEdges T₁ k →
      Nonempty (RootedIso
        ((H₁ e).induce (branch T₁ e.1 e.2 : Set (Fin n))) ⟨e.2, mem_branch_self T₁ e.1 e.2⟩
        ((H₂ (ψ e.1, ψ e.2)).induce (branch T₂ (ψ e.1) (ψ e.2) : Set (Fin n)))
          ⟨ψ e.2, mem_branch_self T₂ (ψ e.1) (ψ e.2)⟩)) :
    ∃ Φ : replaceLimbs T₁ k H₁ ≃g replaceLimbs T₂ k H₂,
      (∀ x ∈ coreVerts T₁ k, Φ x = ψ x) ∧
      (∀ e ∈ hLimbEdges T₁ k, Φ e.2 = ψ e.2) := by
  classical
  let ρ : ∀ (e : Fin n × Fin n) (_ : e ∈ hLimbEdges T₁ k),
      RootedIso
        ((H₁ e).induce (branch T₁ e.1 e.2 : Set (Fin n))) ⟨e.2, mem_branch_self T₁ e.1 e.2⟩
        ((H₂ (ψ e.1, ψ e.2)).induce (branch T₂ (ψ e.1) (ψ e.2) : Set (Fin n)))
          ⟨ψ e.2, mem_branch_self T₂ (ψ e.1) (ψ e.2)⟩ :=
    fun e he => (hmatch e he).some
  have hE_map : ∀ e : Fin n × Fin n, e ∈ hLimbEdges T₁ k ↔ (ψ e.1, ψ e.2) ∈ hLimbEdges T₂ k := by
    intro e
    simp only [mem_hLimbEdges_iff]
    exact isHLimbEdge_map ψ k e.1 e.2
  let f : Fin n → Fin n := fun x =>
    if hx : x ∈ coreVerts T₁ k then ψ x
    else
      let h := existsUnique_branch_of_not_core hn hT₁ hx
      ((ρ h.choose h.choose_spec.1.1).toIso ⟨x, h.choose_spec.1.2⟩).1
  let g : Fin n → Fin n := fun y =>
    if hy : y ∈ coreVerts T₂ k then ψ.symm y
    else
      let h := existsUnique_branch_of_not_core hn hT₂ hy
      let e : Fin n × Fin n := (ψ.symm h.choose.1, ψ.symm h.choose.2)
      have he : e ∈ hLimbEdges T₁ k := (hE_map e).mpr (by simpa [e] using h.choose_spec.1.1)
      have hy_br : y ∈ branch T₂ (ψ e.1) (ψ e.2) := by simpa [e] using h.choose_spec.1.2
      ((ρ e he).toIso.symm ⟨y, hy_br⟩).1
  have hf_core : ∀ x ∈ coreVerts T₁ k, f x = ψ x := fun x hx => dif_pos hx
  have hf_branch : ∀ (e : Fin n × Fin n) (he : e ∈ hLimbEdges T₁ k) (x : Fin n)
      (hx : x ∈ branch T₁ e.1 e.2),
      f x = ((ρ e he).toIso ⟨x, hx⟩).1 := by
    intro e he x hx
    have hx_nc : x ∉ coreVerts T₁ k := fun hc => (mem_coreVerts_iff.mp hc) e he hx
    simp only [f, dif_neg hx_nc]
    have hch : (existsUnique_branch_of_not_core hn hT₁ hx_nc).choose = e :=
      ((existsUnique_branch_of_not_core hn hT₁ hx_nc).choose_spec.2 e ⟨he, hx⟩).symm
    have hcongr : ∀ (e₁ e₂ : Fin n × Fin n) (he₁ : e₁ ∈ hLimbEdges T₁ k) (he₂ : e₂ ∈ hLimbEdges T₁ k)
        (hx₁ : x ∈ branch T₁ e₁.1 e₁.2) (hx₂ : x ∈ branch T₁ e₂.1 e₂.2),
        e₁ = e₂ → ((ρ e₁ he₁).toIso ⟨x, hx₁⟩).1 = ((ρ e₂ he₂).toIso ⟨x, hx₂⟩).1 := by
      rintro e₁ _ he₁ he₂ hx₁ hx₂ rfl; rfl
    exact hcongr _ e
      (existsUnique_branch_of_not_core hn hT₁ hx_nc).choose_spec.1.1 he
      (existsUnique_branch_of_not_core hn hT₁ hx_nc).choose_spec.1.2 hx hch
  have hg_core : ∀ y ∈ coreVerts T₂ k, g y = ψ.symm y := fun y hy => dif_pos hy
  have hg_branch : ∀ (e : Fin n × Fin n) (he : e ∈ hLimbEdges T₁ k) (y : Fin n)
      (hy : y ∈ branch T₂ (ψ e.1) (ψ e.2)),
      g y = ((ρ e he).toIso.symm ⟨y, hy⟩).1 := by
    intro e he y hy
    have he2 : (ψ e.1, ψ e.2) ∈ hLimbEdges T₂ k := (hE_map e).mp he
    have hy_nc : y ∉ coreVerts T₂ k := fun hc => (mem_coreVerts_iff.mp hc) (ψ e.1, ψ e.2) he2 hy
    simp only [g, dif_neg hy_nc]
    have hch : (existsUnique_branch_of_not_core hn hT₂ hy_nc).choose = (ψ e.1, ψ e.2) :=
      ((existsUnique_branch_of_not_core hn hT₂ hy_nc).choose_spec.2 (ψ e.1, ψ e.2) ⟨he2, hy⟩).symm
    have he_eq : (ψ.symm (existsUnique_branch_of_not_core hn hT₂ hy_nc).choose.1,
        ψ.symm (existsUnique_branch_of_not_core hn hT₂ hy_nc).choose.2) = e := by
      rw [hch]; ext <;> simp
    have hcongr : ∀ (e₁ e₂ : Fin n × Fin n) (he₁ : e₁ ∈ hLimbEdges T₁ k) (he₂ : e₂ ∈ hLimbEdges T₁ k)
        (hy₁ : y ∈ branch T₂ (ψ e₁.1) (ψ e₁.2)) (hy₂ : y ∈ branch T₂ (ψ e₂.1) (ψ e₂.2)),
        e₁ = e₂ → ((ρ e₁ he₁).toIso.symm ⟨y, hy₁⟩).1 = ((ρ e₂ he₂).toIso.symm ⟨y, hy₂⟩).1 := by
      rintro e₁ _ he₁ he₂ hy₁ hy₂ rfl; rfl
    exact hcongr _ e
      ((hE_map _).mpr (by
        have hc := (existsUnique_branch_of_not_core hn hT₂ hy_nc).choose_spec.1.1
        simpa using hc))
      he
      (by
        have hc := (existsUnique_branch_of_not_core hn hT₂ hy_nc).choose_spec.1.2
        simpa using hc)
      hy he_eq
  have hgf : ∀ x, g (f x) = x := by
    intro x
    by_cases hx : x ∈ coreVerts T₁ k
    · rw [hf_core x hx, hg_core (ψ x) ((mem_coreVerts_map ψ x).mpr hx)]
      simp
    · obtain ⟨e, ⟨he, hxe⟩, _⟩ := existsUnique_branch_of_not_core hn hT₁ hx
      rw [hf_branch e he x hxe]
      have hmem : ((ρ e he).toIso ⟨x, hxe⟩).1 ∈ branch T₂ (ψ e.1) (ψ e.2) :=
        ((ρ e he).toIso ⟨x, hxe⟩).2
      rw [hg_branch e he _ hmem]
      exact congrArg Subtype.val ((ρ e he).toIso.symm_apply_apply ⟨x, hxe⟩)
  have hfg : ∀ y, f (g y) = y := by
    intro y
    by_cases hy : y ∈ coreVerts T₂ k
    · rw [hg_core y hy, hf_core (ψ.symm y) ((mem_coreVerts_map ψ (ψ.symm y)).mp (by simpa using hy))]
      simp
    · obtain ⟨e', ⟨he', hye'⟩, _⟩ := existsUnique_branch_of_not_core hn hT₂ hy
      let e : Fin n × Fin n := (ψ.symm e'.1, ψ.symm e'.2)
      have he : e ∈ hLimbEdges T₁ k := (hE_map e).mpr (by simpa [e] using he')
      have hye : y ∈ branch T₂ (ψ e.1) (ψ e.2) := by simpa [e] using hye'
      rw [hg_branch e he y hye]
      have hmem : ((ρ e he).toIso.symm ⟨y, hye⟩).1 ∈ branch T₁ e.1 e.2 :=
        ((ρ e he).toIso.symm ⟨y, hye⟩).2
      rw [hf_branch e he _ hmem]
      exact congrArg Subtype.val ((ρ e he).toIso.apply_symm_apply ⟨y, hye⟩)
  have hf_root : ∀ e ∈ hLimbEdges T₁ k, f e.2 = ψ e.2 := by
    intro e he
    rw [hf_branch e he e.2 (mem_branch_self T₁ e.1 e.2)]
    exact congrArg Subtype.val (ρ e he).map_root
  have hf_core_iff : ∀ x, f x ∈ coreVerts T₂ k ↔ x ∈ coreVerts T₁ k := by
    intro x
    by_cases hx : x ∈ coreVerts T₁ k
    · rw [hf_core x hx]; exact ⟨fun _ => hx, fun _ => (mem_coreVerts_map ψ x).mpr hx⟩
    · obtain ⟨e, ⟨he, hxe⟩, _⟩ := existsUnique_branch_of_not_core hn hT₁ hx
      rw [hf_branch e he x hxe]
      have hmem : ((ρ e he).toIso ⟨x, hxe⟩).1 ∈ branch T₂ (ψ e.1) (ψ e.2) :=
        ((ρ e he).toIso ⟨x, hxe⟩).2
      have hnc : ((ρ e he).toIso ⟨x, hxe⟩).1 ∉ coreVerts T₂ k :=
        fun hc => (mem_coreVerts_iff.mp hc) (ψ e.1, ψ e.2) ((hE_map e).mp he) hmem
      exact ⟨fun h => (hnc h).elim, fun h => (hx h).elim⟩
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hgf
  have hrel : ∀ a b, (replaceLimbs T₂ k H₂).Adj (f a) (f b) ↔ (replaceLimbs T₁ k H₁).Adj a b := by
    intro a b
    simp only [replaceLimbs]
    refine and_congr (by exact ⟨fun h hab => h (congrArg f hab), fun h hfab => h (hf_inj hfab)⟩) ?_
    constructor
    · rintro (⟨hfa, hfb, hab⟩ | ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨e', he', hfa, hfb, hab⟩)
      · have ha : a ∈ coreVerts T₁ k := (hf_core_iff a).mp hfa
        have hb : b ∈ coreVerts T₁ k := (hf_core_iff b).mp hfb
        rw [hf_core a ha, hf_core b hb, ψ.map_rel_iff] at hab
        exact Or.inl ⟨ha, hb, hab⟩
      · let e : Fin n × Fin n := (ψ.symm e'.1, ψ.symm e'.2)
        have he : e ∈ hLimbEdges T₁ k := (hE_map e).mpr (by simpa [e] using he')
        have ha : a = e.1 := hf_inj (by rw [h1, hf_core e.1 (fst_mem_coreVerts hn hT₁ he)]; simp [e])
        have hb : b = e.2 := hf_inj (by rw [h2, hf_root e he]; simp [e])
        exact Or.inr (Or.inl ⟨e, he, Or.inl ⟨ha, hb⟩⟩)
      · let e : Fin n × Fin n := (ψ.symm e'.1, ψ.symm e'.2)
        have he : e ∈ hLimbEdges T₁ k := (hE_map e).mpr (by simpa [e] using he')
        have ha : a = e.2 := hf_inj (by rw [h1, hf_root e he]; simp [e])
        have hb : b = e.1 := hf_inj (by rw [h2, hf_core e.1 (fst_mem_coreVerts hn hT₁ he)]; simp [e])
        exact Or.inr (Or.inl ⟨e, he, Or.inr ⟨ha, hb⟩⟩)
      · let e : Fin n × Fin n := (ψ.symm e'.1, ψ.symm e'.2)
        have he : e ∈ hLimbEdges T₁ k := (hE_map e).mpr (by simpa [e] using he')
        have hfa' : f a ∈ branch T₂ (ψ e.1) (ψ e.2) := by simpa [e] using hfa
        have hfb' : f b ∈ branch T₂ (ψ e.1) (ψ e.2) := by simpa [e] using hfb
        have ha_eq : a = ((ρ e he).toIso.symm ⟨f a, hfa'⟩).1 := by
          rw [← hg_branch e he (f a) hfa', hgf]
        have hb_eq : b = ((ρ e he).toIso.symm ⟨f b, hfb'⟩).1 := by
          rw [← hg_branch e he (f b) hfb', hgf]
        have ha : a ∈ branch T₁ e.1 e.2 := ha_eq ▸ ((ρ e he).toIso.symm ⟨f a, hfa'⟩).2
        have hb : b ∈ branch T₁ e.1 e.2 := hb_eq ▸ ((ρ e he).toIso.symm ⟨f b, hfb'⟩).2
        have hab1 : (H₁ e).Adj a b := by
          have := (ρ e he).toIso.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
          change (H₂ (ψ e.1, ψ e.2)).Adj ((ρ e he).toIso ⟨a, ha⟩).1 ((ρ e he).toIso ⟨b, hb⟩).1 ↔
            (H₁ e).Adj a b at this
          rw [← hf_branch e he a ha, ← hf_branch e he b hb] at this
          exact this.mp (by simpa [e] using hab)
        exact Or.inr (Or.inr ⟨e, he, ha, hb, hab1⟩)
    · rintro (⟨ha, hb, hab⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, ha, hb, hab⟩)
      · exact Or.inl ⟨(hf_core_iff a).mpr ha, (hf_core_iff b).mpr hb,
          by rw [hf_core a ha, hf_core b hb]; exact ψ.map_rel_iff.mpr hab⟩
      · refine Or.inr (Or.inl ⟨(ψ e.1, ψ e.2), (hE_map e).mp he, Or.inl ?_⟩)
        exact ⟨hf_core e.1 (fst_mem_coreVerts hn hT₁ he), hf_root e he⟩
      · refine Or.inr (Or.inl ⟨(ψ e.1, ψ e.2), (hE_map e).mp he, Or.inr ?_⟩)
        exact ⟨hf_root e he, hf_core e.1 (fst_mem_coreVerts hn hT₁ he)⟩
      · refine Or.inr (Or.inr ⟨(ψ e.1, ψ e.2), (hE_map e).mp he, ?_, ?_, ?_⟩)
        · rw [hf_branch e he a ha]; exact ((ρ e he).toIso ⟨a, ha⟩).2
        · rw [hf_branch e he b hb]; exact ((ρ e he).toIso ⟨b, hb⟩).2
        · rw [hf_branch e he a ha, hf_branch e he b hb]
          exact ((ρ e he).toIso.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)).mpr hab
  exact ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, map_rel_iff' := fun {a b} => hrel a b },
    hf_core, hf_root⟩


/-! #### Recoloring, Automorphism Action, Core Equivalence, and Unlabelled Bound -/

abbrev LimbSet {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) :=
  { e : Fin n × Fin n // e ∈ hLimbEdges T k }

noncomputable def limbEquiv {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (e : Fin n × Fin n) (he : e ∈ hLimbEdges T k) :
    Fin (2 * k + 4) ≃ (branch T e.1 e.2 : Set (Fin n)) :=
  (mem_hLimbEdges_iff.mp he).choose_spec.2.some.toIso.toEquiv.symm

lemma limbEquiv_zero {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (e : Fin n × Fin n) (he : e ∈ hLimbEdges T k) :
    limbEquiv T k e he ⟨0, by omega⟩ = ⟨e.2, mem_branch_self T e.1 e.2⟩ := by
  unfold limbEquiv
  let ρ := (mem_hLimbEdges_iff.mp he).choose_spec.2.some
  change ρ.toIso.toEquiv.symm ⟨0, by omega⟩ = ⟨e.2, mem_branch_self T e.1 e.2⟩
  exact ρ.toIso.toEquiv.symm_apply_eq.mpr ρ.map_root.symm

def transportGadget {n k : ℕ} (S : Finset (Fin n))
    (φ : Fin (2 * k + 4) ≃ (S : Set (Fin n))) (c : Fin (k + 1)) : SimpleGraph (Fin n) where
  Adj a b := ∃ (ha : a ∈ S) (hb : b ∈ S), (gadget k c).Adj (φ.symm ⟨a, ha⟩) (φ.symm ⟨b, hb⟩)
  symm := ⟨fun _ _ ⟨ha, hb, hab⟩ => ⟨hb, ha, hab.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => (gadget k c).loopless.irrefl _ h⟩

def transportGadget_rootedIso {n k : ℕ} (S : Finset (Fin n))
    (φ : Fin (2 * k + 4) ≃ (S : Set (Fin n))) (c : Fin (k + 1))
    {r : Fin n} (hr : r ∈ S) (hφ0 : φ ⟨0, by omega⟩ = ⟨r, hr⟩) :
    RootedIso ((transportGadget S φ c).induce (S : Set (Fin n))) ⟨r, hr⟩
      (gadget k c) ⟨0, by omega⟩ where
  toIso :=
    { toEquiv := φ.symm
      map_rel_iff' := fun {a b} => by
        change (gadget k c).Adj (φ.symm a) (φ.symm b) ↔
          ∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), (gadget k c).Adj (φ.symm ⟨a.1, ha⟩) (φ.symm ⟨b.1, hb⟩)
        constructor
        · intro h; exact ⟨a.2, b.2, h⟩
        · rintro ⟨_, _, h⟩; exact h }
  map_root := φ.symm_apply_eq.mpr hφ0.symm

noncomputable def recolorH {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (c : LimbSet T k → Fin (k + 1)) :
    (Fin n × Fin n) → SimpleGraph (Fin n) := fun e => by
  classical
  exact if he : e ∈ hLimbEdges T k then
    transportGadget (branch T e.1 e.2) (limbEquiv T k e he) (c ⟨e, he⟩)
  else ⊥

noncomputable def recolorGraph {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (c : LimbSet T k → Fin (k + 1)) : SimpleGraph (Fin n) :=
  replaceLimbs T k (recolorH T k c)

lemma recolorH_rootedIso {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (c : LimbSet T k → Fin (k + 1))
    (e : Fin n × Fin n) (he : e ∈ hLimbEdges T k) :
    Nonempty (RootedIso ((recolorH T k c e).induce (branch T e.1 e.2 : Set (Fin n)))
      ⟨e.2, mem_branch_self T e.1 e.2⟩ (gadget k (c ⟨e, he⟩)) ⟨0, by omega⟩) := by
  classical
  simp only [recolorH, dif_pos he]
  exact ⟨transportGadget_rootedIso (branch T e.1 e.2) (limbEquiv T k e he) (c ⟨e, he⟩)
    (mem_branch_self T e.1 e.2) (limbEquiv_zero T k e he)⟩

lemma recolorH_isValid {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    (c : LimbSet T k → Fin (k + 1)) :
    IsValidReplacement T k (recolorH T k c) := fun e he =>
  ⟨c ⟨e, he⟩, recolorH_rootedIso T k c e he⟩

lemma recolorGraph_isTree {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (c : LimbSet T k → Fin (k + 1)) :
    (recolorGraph T k c).IsTree :=
  replaceLimbs_isTree hn hT (recolorH_isValid T k c)

lemma recolorGraph_hLimbEdges {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (c : LimbSet T k → Fin (k + 1)) :
    hLimbEdges (recolorGraph T k c) k = hLimbEdges T k :=
  replaceLimbs_hLimbEdges hn hT (recolorH_isValid T k c)

lemma recolorGraph_isGadgetLimbEdge {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (c : LimbSet T k → Fin (k + 1))
    {e : Fin n × Fin n} (he : e ∈ hLimbEdges T k) (i : Fin (k + 1)) :
    IsGadgetLimbEdge (recolorGraph T k c) k i e.1 e.2 ↔ i = c ⟨e, he⟩ := by
  have hbr : branch (recolorGraph T k c) e.1 e.2 = branch T e.1 e.2 :=
    replaceLimbs_branch_eq hn hT (recolorH_isValid T k c) he
  have hge_c : IsGadgetLimbEdge (recolorGraph T k c) k (c ⟨e, he⟩) e.1 e.2 := by
    obtain ⟨ρ⟩ := recolorH_rootedIso T k c e he
    refine ⟨⟨⟨(hLimbEdges_adj he).ne, Or.inr (Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩,
      by rw [hbr]; exact hLimbEdges_card he⟩, ⟨{
        toIso := ({
          toEquiv := Equiv.setCongr (by rw [hbr])
          map_rel_iff' := fun {a b} => by
            change (recolorH T k c e).Adj a.1 b.1 ↔ (recolorGraph T k c).Adj a.1 b.1
            exact (replaceLimbs_adj_branch hn hT (recolorH T k c) he (hbr ▸ a.2) (hbr ▸ b.2)).symm
          } : _ ≃g _).trans ρ.toIso
        map_root := by change ρ.toIso ⟨e.2, _⟩ = ⟨0, by omega⟩; exact ρ.map_root }⟩⟩
  constructor
  · intro hi; exact isGadgetLimbEdge_unique_type hi hge_c
  · rintro rfl; exact hge_c

lemma recolorGraph_N0Count {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (c : LimbSet T k → Fin (k + 1)) :
    N0Count (recolorGraph T k c) k = (Coloring.mk c).countZero := by
  classical
  unfold N0Count Coloring.countZero
  refine Finset.card_bij (fun e he => (⟨e, by
    rw [mem_h0LimbEdges_iff] at he
    have he' : e ∈ hLimbEdges (recolorGraph T k c) k := mem_hLimbEdges_iff.mpr ⟨⟨0, Nat.succ_pos k⟩, he⟩
    rwa [recolorGraph_hLimbEdges hn hT c] at he'⟩ : LimbSet T k)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_h0LimbEdges_iff] at he
    have heT : e ∈ hLimbEdges T k := by
      have : e ∈ hLimbEdges (recolorGraph T k c) k := mem_hLimbEdges_iff.mpr ⟨⟨0, Nat.succ_pos k⟩, he⟩
      rwa [recolorGraph_hLimbEdges hn hT c] at this
    exact ((recolorGraph_isGadgetLimbEdge hn hT c heT ⟨0, Nat.succ_pos k⟩).mp he).symm
  · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨w.1, ?_, Subtype.ext rfl⟩
    rw [mem_h0LimbEdges_iff]
    exact (recolorGraph_isGadgetLimbEdge hn hT c w.2 ⟨0, Nat.succ_pos k⟩).mpr hw.symm

lemma recolorGraph_Q_iff {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hm : 0 < (hLimbEdges T k).card)
    (c : LimbSet T k → Fin (k + 1)) :
    Q k n (recolorGraph T k c) ↔
      Fintype.card (LimbSet T k) ≤ 2 * (Coloring.mk c).countZero := by
  simp only [Q, mCount, recolorGraph_hLimbEdges hn hT c, recolorGraph_N0Count hn hT c]
  have hcard : Fintype.card (LimbSet T k) = (hLimbEdges T k).card :=
    Fintype.card_coe (hLimbEdges T k)
  rw [hcard]
  exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩

noncomputable def limbColor {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) :
    LimbSet T k → Fin (k + 1) :=
  fun e => (mem_hLimbEdges_iff.mp e.2).choose

lemma recolorGraph_self_iso {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    Nonempty (recolorGraph T k (limbColor T k) ≃g T) := by
  have hmatch : ∀ (e : Fin n × Fin n), e ∈ hLimbEdges T k →
      Nonempty (RootedIso
        ((recolorH T k (limbColor T k) e).induce (branch T e.1 e.2 : Set (Fin n)))
          ⟨e.2, mem_branch_self T e.1 e.2⟩
        ((T).induce (branch T e.1 e.2 : Set (Fin n)))
          ⟨e.2, mem_branch_self T e.1 e.2⟩) := by
    intro e he
    obtain ⟨ρ₁⟩ := recolorH_rootedIso T k (limbColor T k) e he
    obtain ⟨ρ₂⟩ := (mem_hLimbEdges_iff.mp he).choose_spec.2
    exact ⟨{
      toIso := ρ₁.toIso.trans ρ₂.toIso.symm
      map_root := by
        change ρ₂.toIso.symm (ρ₁.toIso ⟨e.2, _⟩) = ⟨e.2, _⟩
        rw [ρ₁.map_root]
        exact ρ₂.toIso.symm_apply_eq.mpr ρ₂.map_root.symm }⟩
  obtain ⟨Φ, _, _⟩ := glueReplaceIso hn hT hT (H₁ := recolorH T k (limbColor T k)) (H₂ := fun _ => T)
    SimpleGraph.Iso.refl hmatch
  rw [replaceLimbs_self] at Φ
  exact ⟨Φ⟩

lemma recolorGraph_iso_of_iso {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T₁ T₂ : SimpleGraph (Fin n)} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (ψ : T₁ ≃g T₂) (c₂ : LimbSet T₂ k → Fin (k + 1)) :
    Nonempty (recolorGraph T₁ k (fun e => c₂ ⟨(ψ e.1.1, ψ e.1.2),
      mem_hLimbEdges_iff.mpr ((isHLimbEdge_map ψ k e.1.1 e.1.2).mp (mem_hLimbEdges_iff.mp e.2))⟩) ≃g
      recolorGraph T₂ k c₂) := by
  let c₁ : LimbSet T₁ k → Fin (k + 1) := fun e =>
    c₂ ⟨(ψ e.1.1, ψ e.1.2),
      mem_hLimbEdges_iff.mpr ((isHLimbEdge_map ψ k e.1.1 e.1.2).mp (mem_hLimbEdges_iff.mp e.2))⟩
  have hmatch : ∀ (e : Fin n × Fin n), e ∈ hLimbEdges T₁ k →
      Nonempty (RootedIso
        ((recolorH T₁ k c₁ e).induce (branch T₁ e.1 e.2 : Set (Fin n)))
          ⟨e.2, mem_branch_self T₁ e.1 e.2⟩
        ((recolorH T₂ k c₂ (ψ e.1, ψ e.2)).induce (branch T₂ (ψ e.1) (ψ e.2) : Set (Fin n)))
          ⟨ψ e.2, mem_branch_self T₂ (ψ e.1) (ψ e.2)⟩) := by
    intro e he
    have he₂ : (ψ e.1, ψ e.2) ∈ hLimbEdges T₂ k :=
      mem_hLimbEdges_iff.mpr ((isHLimbEdge_map ψ k e.1 e.2).mp (mem_hLimbEdges_iff.mp he))
    obtain ⟨ρ₁⟩ := recolorH_rootedIso T₁ k c₁ e he
    obtain ⟨ρ₂⟩ := recolorH_rootedIso T₂ k c₂ (ψ e.1, ψ e.2) he₂
    exact ⟨{
      toIso := ρ₁.toIso.trans ρ₂.toIso.symm
      map_root := by
        change ρ₂.toIso.symm (ρ₁.toIso ⟨e.2, _⟩) = ⟨ψ e.2, _⟩
        rw [ρ₁.map_root]
        exact ρ₂.toIso.symm_apply_eq.mpr ρ₂.map_root.symm }⟩
  obtain ⟨Φ, _, _⟩ := glueReplaceIso hn hT₁ hT₂ ψ hmatch
  exact ⟨Φ⟩

lemma recolorGraph_recolorGraph_iso {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (c₁ : LimbSet T k → Fin (k + 1))
    (c₂ : LimbSet (recolorGraph T k c₁) k → Fin (k + 1)) :
    Nonempty (recolorGraph (recolorGraph T k c₁) k c₂ ≃g
      recolorGraph T k (fun e => c₂ ⟨e.1, (recolorGraph_hLimbEdges hn hT c₁).symm ▸ e.2⟩)) := by
  let c₂' : LimbSet T k → Fin (k + 1) :=
    fun e => c₂ ⟨e.1, (recolorGraph_hLimbEdges hn hT c₁).symm ▸ e.2⟩
  have hrr : recolorGraph (recolorGraph T k c₁) k c₂ =
      replaceLimbs T k (recolorH (recolorGraph T k c₁) k c₂) :=
    replaceLimbs_replaceLimbs hn hT (recolorH_isValid T k c₁)
  rw [hrr]
  have hmatch : ∀ (e : Fin n × Fin n), e ∈ hLimbEdges T k →
      Nonempty (RootedIso
        ((recolorH (recolorGraph T k c₁) k c₂ e).induce (branch T e.1 e.2 : Set (Fin n)))
          ⟨e.2, mem_branch_self T e.1 e.2⟩
        ((recolorH T k c₂' e).induce (branch T e.1 e.2 : Set (Fin n)))
          ⟨e.2, mem_branch_self T e.1 e.2⟩) := by
    intro e he
    have he1 : e ∈ hLimbEdges (recolorGraph T k c₁) k := (recolorGraph_hLimbEdges hn hT c₁).symm ▸ he
    have hbr : branch (recolorGraph T k c₁) e.1 e.2 = branch T e.1 e.2 :=
      replaceLimbs_branch_eq hn hT (recolorH_isValid T k c₁) he
    obtain ⟨ρ₁⟩ := recolorH_rootedIso (recolorGraph T k c₁) k c₂ e he1
    obtain ⟨ρ₂⟩ := recolorH_rootedIso T k c₂' e he
    let i0 : ((recolorH (recolorGraph T k c₁) k c₂ e).induce (branch T e.1 e.2 : Set (Fin n))) ≃g
        ((recolorH (recolorGraph T k c₁) k c₂ e).induce (branch (recolorGraph T k c₁) e.1 e.2 : Set (Fin n))) :=
      { toEquiv := (Equiv.setCongr (by rw [hbr])).symm, map_rel_iff' := fun {_ _} => Iff.rfl }
    refine ⟨{
      toIso := (i0.trans ρ₁.toIso).trans ρ₂.toIso.symm
      map_root := by
        apply Subtype.ext
        simp only [RelIso.trans_apply]
        have h0 : i0 ⟨e.2, mem_branch_self T e.1 e.2⟩ = ⟨e.2, mem_branch_self (recolorGraph T k c₁) e.1 e.2⟩ := rfl
        rw [h0, ρ₁.map_root, ρ₂.toIso.symm_apply_eq.mpr ρ₂.map_root.symm] }⟩
  obtain ⟨Φ, _, _⟩ := glueReplaceIso hn hT hT SimpleGraph.Iso.refl hmatch
  exact ⟨Φ⟩

/-- Graph automorphism subgroup of `G` inside `Equiv.Perm (Fin n)`. -/
def graphAutSubgroup {n : ℕ} (G : SimpleGraph (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | ∀ a b, G.Adj (σ a) (σ b) ↔ G.Adj a b }
  mul_mem' := fun {σ₁ σ₂} h₁ h₂ a b => (h₁ (σ₂ a) (σ₂ b)).trans (h₂ a b)
  one_mem' := fun _ _ => Iff.rfl
  inv_mem' := fun {σ} h a b => by
    have := h (σ⁻¹ a) (σ⁻¹ b)
    simpa using this.symm

def graphAutSubgroup.toIso {n : ℕ} {G : SimpleGraph (Fin n)} (g : graphAutSubgroup G) : G ≃g G where
  toEquiv := g.1
  map_rel_iff' := g.2 _ _

def graphAutSubgroup.ofIso {n : ℕ} {G : SimpleGraph (Fin n)} (φ : G ≃g G) : graphAutSubgroup G :=
  ⟨φ.toEquiv, fun _ _ => φ.map_rel_iff⟩

noncomputable abbrev baseAutAction {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T₀ : SimpleGraph (Fin n)} (hT₀ : T₀.IsTree) :
    MulAction (graphAutSubgroup (recolorGraph T₀ k (fun _ : LimbSet T₀ k => (0 : Fin (k + 1)))))
      (LimbSet T₀ k) where
  smul g w := ⟨(g.1 w.1.1, g.1 w.1.2), by
    have hE := recolorGraph_hLimbEdges hn hT₀ (fun _ : LimbSet T₀ k => (0 : Fin (k + 1)))
    have hw : w.1 ∈ hLimbEdges (recolorGraph T₀ k (fun _ : LimbSet T₀ k => (0 : Fin (k + 1)))) k :=
      hE.symm ▸ w.2
    have hgw : (g.1 w.1.1, g.1 w.1.2) ∈ hLimbEdges (recolorGraph T₀ k (fun _ : LimbSet T₀ k => (0 : Fin (k + 1)))) k :=
      mem_hLimbEdges_iff.mpr ((isHLimbEdge_map (graphAutSubgroup.toIso g) k w.1.1 w.1.2).mp (mem_hLimbEdges_iff.mp hw))
    rw [hE] at hgw; exact hgw⟩
  one_smul w := Subtype.ext (Prod.ext rfl rfl)
  mul_smul g₁ g₂ w := Subtype.ext (Prod.ext rfl rfl)

lemma recolorGraph_branch_eq {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (c : LimbSet T k → Fin (k + 1))
    {u v : Fin n} (he : (u, v) ∈ hLimbEdges T k) :
    branch (recolorGraph T k c) u v = branch T u v :=
  replaceLimbs_branch_eq hn hT (recolorH_isValid T k c) he

lemma recolorH_match_of_branch_eq {n k : ℕ}
    {T₀ G₁ G₂ : SimpleGraph (Fin n)}
    (c₁ c₂ : LimbSet T₀ k → Fin (k + 1))
    {u₁ v₁ u₂ v₂ : Fin n} (he₁ : (u₁, v₁) ∈ hLimbEdges T₀ k) (he₂ : (u₂, v₂) ∈ hLimbEdges T₀ k)
    (hc : c₁ ⟨(u₁, v₁), he₁⟩ = c₂ ⟨(u₂, v₂), he₂⟩)
    (hbr₁ : branch G₁ u₁ v₁ = branch T₀ u₁ v₁)
    (hbr₂ : branch G₂ u₂ v₂ = branch T₀ u₂ v₂) :
    Nonempty (RootedIso
      ((recolorH T₀ k c₁ (u₁, v₁)).induce (branch G₁ u₁ v₁ : Set (Fin n)))
        ⟨v₁, mem_branch_self G₁ u₁ v₁⟩
      ((recolorH T₀ k c₂ (u₂, v₂)).induce (branch G₂ u₂ v₂ : Set (Fin n)))
        ⟨v₂, mem_branch_self G₂ u₂ v₂⟩) := by
  obtain ⟨ρ₁⟩ := recolorH_rootedIso T₀ k c₁ (u₁, v₁) he₁
  obtain ⟨ρ₂⟩ := recolorH_rootedIso T₀ k c₂ (u₂, v₂) he₂
  let i1 : (recolorH T₀ k c₁ (u₁, v₁)).induce (branch G₁ u₁ v₁ : Set (Fin n)) ≃g
      (recolorH T₀ k c₁ (u₁, v₁)).induce (branch T₀ u₁ v₁ : Set (Fin n)) :=
    { toEquiv := Equiv.setCongr (by rw [hbr₁]), map_rel_iff' := fun {_ _} => Iff.rfl }
  let ig : gadget k (c₁ ⟨(u₁, v₁), he₁⟩) ≃g gadget k (c₂ ⟨(u₂, v₂), he₂⟩) :=
    { toEquiv := Equiv.refl _, map_rel_iff' := fun {_ _} => by rw [hc]; rfl }
  let i2 : (recolorH T₀ k c₂ (u₂, v₂)).induce (branch T₀ u₂ v₂ : Set (Fin n)) ≃g
      (recolorH T₀ k c₂ (u₂, v₂)).induce (branch G₂ u₂ v₂ : Set (Fin n)) :=
    { toEquiv := (Equiv.setCongr (by rw [hbr₂])).symm, map_rel_iff' := fun {_ _} => Iff.rfl }
  refine ⟨{
    toIso := ((i1.trans ρ₁.toIso).trans ig).trans (ρ₂.toIso.symm.trans i2)
    map_root := by
      apply Subtype.ext
      simp only [RelIso.trans_apply]
      have h1 : i1 ⟨v₁, mem_branch_self G₁ u₁ v₁⟩ = ⟨v₁, mem_branch_self T₀ u₁ v₁⟩ := rfl
      have h2 : ig ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
      rw [h1, ρ₁.map_root, h2, ρ₂.toIso.symm_apply_eq.mpr ρ₂.map_root.symm]
      rfl }⟩

lemma recolorGraph_iso_iff_orbit {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T₀ : SimpleGraph (Fin n)} (hT₀ : T₀.IsTree)
    (c₁ c₂ : Coloring (LimbSet T₀ k) k) :
    let _ : MulAction _ (LimbSet T₀ k) := baseAutAction hn hT₀
    Nonempty (recolorGraph T₀ k c₁.fn ≃g recolorGraph T₀ k c₂.fn) ↔
      ∃ g : graphAutSubgroup (recolorGraph T₀ k (fun _ : LimbSet T₀ k => (0 : Fin (k + 1)))),
        g • c₁ = c₂ := by
  let _ : MulAction _ (LimbSet T₀ k) := baseAutAction hn hT₀
  let c₀ : LimbSet T₀ k → Fin (k + 1) := fun _ => 0
  let T_base := recolorGraph T₀ k c₀
  have hT_base : T_base.IsTree := recolorGraph_isTree hn hT₀ c₀
  have hE_base : hLimbEdges T_base k = hLimbEdges T₀ k := recolorGraph_hLimbEdges hn hT₀ c₀
  have hbr_base : ∀ e ∈ hLimbEdges T₀ k, branch T_base e.1 e.2 = branch T₀ e.1 e.2 :=
    fun e he => replaceLimbs_branch_eq hn hT₀ (recolorH_isValid T₀ k c₀) he
  have hrep : ∀ c : LimbSet T₀ k → Fin (k + 1),
      recolorGraph T₀ k c = replaceLimbs T_base k (recolorH T₀ k c) :=
    fun c => (replaceLimbs_replaceLimbs hn hT₀ (recolorH_isValid T₀ k c₀)).symm
  constructor
  · rintro ⟨ψ⟩
    have hT₁ : (recolorGraph T₀ k c₁.fn).IsTree := recolorGraph_isTree hn hT₀ c₁.fn
    have hT₂ : (recolorGraph T₀ k c₂.fn).IsTree := recolorGraph_isTree hn hT₀ c₂.fn
    have hE₁ : hLimbEdges (recolorGraph T₀ k c₁.fn) k = hLimbEdges T₀ k := recolorGraph_hLimbEdges hn hT₀ c₁.fn
    have hE₂ : hLimbEdges (recolorGraph T₀ k c₂.fn) k = hLimbEdges T₀ k := recolorGraph_hLimbEdges hn hT₀ c₂.fn
    have hψE : ∀ e : Fin n × Fin n, e ∈ hLimbEdges T₀ k → (ψ e.1, ψ e.2) ∈ hLimbEdges T₀ k := by
      intro e he
      have he1 : e ∈ hLimbEdges (recolorGraph T₀ k c₁.fn) k := hE₁.symm ▸ he
      have he2 : (ψ e.1, ψ e.2) ∈ hLimbEdges (recolorGraph T₀ k c₂.fn) k :=
        mem_hLimbEdges_iff.mpr ((isHLimbEdge_map ψ k e.1 e.2).mp (mem_hLimbEdges_iff.mp he1))
      exact hE₂ ▸ he2
    have hψc : ∀ (e : Fin n × Fin n) (he : e ∈ hLimbEdges T₀ k),
        c₂.fn ⟨(ψ e.1, ψ e.2), hψE e he⟩ = c₁.fn ⟨e, he⟩ := by
      intro e he
      have h1 : IsGadgetLimbEdge (recolorGraph T₀ k c₁.fn) k (c₁.fn ⟨e, he⟩) e.1 e.2 :=
        (recolorGraph_isGadgetLimbEdge hn hT₀ c₁.fn he _).mpr rfl
      have h2 : IsGadgetLimbEdge (recolorGraph T₀ k c₂.fn) k (c₁.fn ⟨e, he⟩) (ψ e.1) (ψ e.2) :=
        (isGadgetLimbEdge_map ψ k (c₁.fn ⟨e, he⟩) e.1 e.2).mp h1
      exact ((recolorGraph_isGadgetLimbEdge hn hT₀ c₂.fn (hψE e he) _).mp h2).symm
    have hmatch : ∀ (e : Fin n × Fin n), e ∈ hLimbEdges (recolorGraph T₀ k c₁.fn) k →
        Nonempty (RootedIso
          ((recolorH T₀ k c₀ e).induce (branch (recolorGraph T₀ k c₁.fn) e.1 e.2 : Set (Fin n)))
            ⟨e.2, mem_branch_self (recolorGraph T₀ k c₁.fn) e.1 e.2⟩
          ((recolorH T₀ k c₀ (ψ e.1, ψ e.2)).induce
            (branch (recolorGraph T₀ k c₂.fn) (ψ e.1) (ψ e.2) : Set (Fin n)))
            ⟨ψ e.2, mem_branch_self (recolorGraph T₀ k c₂.fn) (ψ e.1) (ψ e.2)⟩) := by
      rintro ⟨u, v⟩ he1
      have he : (u, v) ∈ hLimbEdges T₀ k := hE₁ ▸ he1
      have he2 : (ψ u, ψ v) ∈ hLimbEdges T₀ k := hψE (u, v) he
      exact recolorH_match_of_branch_eq c₀ c₀ he he2 rfl
        (recolorGraph_branch_eq hn hT₀ c₁.fn he)
        (recolorGraph_branch_eq hn hT₀ c₂.fn he2)
    obtain ⟨Φ, hΦ_core, hΦ_root⟩ := glueReplaceIso hn hT₁ hT₂ ψ hmatch
    have hL1 : replaceLimbs (recolorGraph T₀ k c₁.fn) k (recolorH T₀ k c₀) = T_base :=
      replaceLimbs_replaceLimbs hn hT₀ (recolorH_isValid T₀ k c₁.fn)
    have hL2 : replaceLimbs (recolorGraph T₀ k c₂.fn) k (recolorH T₀ k c₀) = T_base :=
      replaceLimbs_replaceLimbs hn hT₀ (recolorH_isValid T₀ k c₂.fn)
    let Φ' : T_base ≃g T_base :=
      { toEquiv := Φ.toEquiv
        map_rel_iff' := fun {a b} => by
          conv_lhs => rw [← hL2]
          conv_rhs => rw [← hL1]
          exact Φ.map_rel_iff }
    let g : graphAutSubgroup T_base := graphAutSubgroup.ofIso Φ'
    refine ⟨g, ?_⟩
    apply Coloring.ext; funext w
    have hg_eq : ∀ u : LimbSet T₀ k, (g • u).1 = (ψ u.1.1, ψ u.1.2) := by
      intro u
      have hu1 : u.1 ∈ hLimbEdges (recolorGraph T₀ k c₁.fn) k := hE₁.symm ▸ u.2
      have hfst : u.1.1 ∈ coreVerts (recolorGraph T₀ k c₁.fn) k :=
        (replaceLimbs_coreVerts hn hT₀ (recolorH_isValid T₀ k c₁.fn)).symm ▸ fst_mem_coreVerts hn hT₀ u.2
      exact Prod.ext (hΦ_core u.1.1 hfst) (hΦ_root u.1 hu1)
    have hinv := hψc (g⁻¹ • w).1 (g⁻¹ • w).2
    have hgw : (ψ (g⁻¹ • w).1.1, ψ (g⁻¹ • w).1.2) = w.1 := by
      have h1 := hg_eq (g⁻¹ • w)
      rw [smul_inv_smul] at h1
      exact h1.symm
    change c₁.fn (g⁻¹ • w) = c₂.fn w
    rw [← hinv]
    congr 1
    exact Subtype.ext hgw
  · rintro ⟨g, hg⟩
    rw [hrep c₁.fn, hrep c₂.fn]
    have hmatch : ∀ (e : Fin n × Fin n), e ∈ hLimbEdges T_base k →
        Nonempty (RootedIso
          ((recolorH T₀ k c₁.fn e).induce (branch T_base e.1 e.2 : Set (Fin n)))
            ⟨e.2, mem_branch_self T_base e.1 e.2⟩
          ((recolorH T₀ k c₂.fn ((graphAutSubgroup.toIso g) e.1, (graphAutSubgroup.toIso g) e.2)).induce
            (branch T_base ((graphAutSubgroup.toIso g) e.1) ((graphAutSubgroup.toIso g) e.2) : Set (Fin n)))
            ⟨(graphAutSubgroup.toIso g) e.2, mem_branch_self T_base ((graphAutSubgroup.toIso g) e.1) ((graphAutSubgroup.toIso g) e.2)⟩) := by
      rintro ⟨u, v⟩ he_base
      have he : (u, v) ∈ hLimbEdges T₀ k := hE_base ▸ he_base
      let w : LimbSet T₀ k := ⟨(u, v), he⟩
      have hgw : (g • w).1 = ((graphAutSubgroup.toIso g) u, (graphAutSubgroup.toIso g) v) := rfl
      have he2 : ((graphAutSubgroup.toIso g) u, (graphAutSubgroup.toIso g) v) ∈ hLimbEdges T₀ k := hgw ▸ (g • w).2
      have hc_eq : c₂.fn ⟨((graphAutSubgroup.toIso g) u, (graphAutSubgroup.toIso g) v), he2⟩ = c₁.fn w := by
        have h1 : (g • c₁).fn (g • w) = c₂.fn (g • w) := congrFun (congrArg Coloring.fn hg) (g • w)
        change c₁.fn (g⁻¹ • (g • w)) = c₂.fn (g • w) at h1
        rw [inv_smul_smul] at h1
        exact h1.symm
      exact recolorH_match_of_branch_eq c₁.fn c₂.fn he he2 hc_eq.symm
        (hbr_base (u, v) he)
        (hbr_base ((graphAutSubgroup.toIso g) u, (graphAutSubgroup.toIso g) v) he2)
    obtain ⟨Φ, _, _⟩ := glueReplaceIso hn hT_base hT_base (graphAutSubgroup.toIso g) hmatch
    exact ⟨Φ⟩

/-- Same-core relation on `TreeType n`. -/
def sameCoreRel (k n : ℕ) (T₁ T₂ : TreeType n) : Prop :=
  ∃ c : LimbSet T₁.1 k → Fin (k + 1), Nonempty (recolorGraph T₁.1 k c ≃g T₂.1)

lemma sameCoreRel_refl {k n : ℕ} (hn : 2 * (2 * k + 4) < n) (T : TreeType n) :
    sameCoreRel k n T T :=
  ⟨limbColor T.1 k, recolorGraph_self_iso hn T.2⟩

lemma sameCoreRel_trans {k n : ℕ} (hn : 2 * (2 * k + 4) < n) {T₁ T₂ T₃ : TreeType n}
    (h12 : sameCoreRel k n T₁ T₂) (h23 : sameCoreRel k n T₂ T₃) :
    sameCoreRel k n T₁ T₃ := by
  obtain ⟨c₁, ⟨ψ₁⟩⟩ := h12
  obtain ⟨c₂, ⟨ψ₂⟩⟩ := h23
  obtain ⟨ψ₃⟩ := recolorGraph_iso_of_iso hn (recolorGraph_isTree hn T₁.2 c₁) T₂.2 ψ₁ c₂
  obtain ⟨ψ₄⟩ := recolorGraph_recolorGraph_iso hn T₁.2 c₁
    (fun e => c₂ ⟨(ψ₁ e.1.1, ψ₁ e.1.2),
      mem_hLimbEdges_iff.mpr ((isHLimbEdge_map ψ₁ k e.1.1 e.1.2).mp (mem_hLimbEdges_iff.mp e.2))⟩)
  exact ⟨_, ⟨ψ₄.symm.trans (ψ₃.trans ψ₂)⟩⟩

lemma sameCoreRel_symm {k n : ℕ} (hn : 2 * (2 * k + 4) < n) {T₁ T₂ : TreeType n}
    (h12 : sameCoreRel k n T₁ T₂) : sameCoreRel k n T₂ T₁ := by
  obtain ⟨c₁, ⟨ψ₁⟩⟩ := h12
  let c_back : LimbSet (recolorGraph T₁.1 k c₁) k → Fin (k + 1) :=
    fun e => limbColor T₁.1 k ⟨e.1, (recolorGraph_hLimbEdges hn T₁.2 c₁) ▸ e.2⟩
  obtain ⟨ψ_rr⟩ := recolorGraph_recolorGraph_iso hn T₁.2 c₁ c_back
  obtain ⟨ψ_self⟩ := recolorGraph_self_iso hn T₁.2
  have h1 : Nonempty (recolorGraph (recolorGraph T₁.1 k c₁) k c_back ≃g T₁.1) :=
    ⟨ψ_rr.trans ψ_self⟩
  obtain ⟨ψ_iso⟩ := recolorGraph_iso_of_iso hn T₂.2 (recolorGraph_isTree hn T₁.2 c₁) ψ₁.symm c_back
  exact ⟨_, ⟨ψ_iso.trans h1.some⟩⟩

lemma sameCoreRel_congr {k n : ℕ} (hn : 2 * (2 * k + 4) < n) {T₁ T₁' T₂ T₂' : TreeType n}
    (h1 : Nonempty (T₁.1 ≃g T₁'.1)) (h2 : Nonempty (T₂.1 ≃g T₂'.1)) :
    sameCoreRel k n T₁ T₂ ↔ sameCoreRel k n T₁' T₂' := by
  have himp : ∀ {A A' B B' : TreeType n}, Nonempty (A.1 ≃g A'.1) → Nonempty (B.1 ≃g B'.1) →
      sameCoreRel k n A B → sameCoreRel k n A' B' := by
    intro A A' B B' ⟨φA⟩ ⟨φB⟩ ⟨c, ⟨ψ⟩⟩
    obtain ⟨ρ⟩ := recolorGraph_iso_of_iso hn A'.2 A.2 φA.symm c
    exact ⟨_, ⟨ρ.trans (ψ.trans φB)⟩⟩
  exact ⟨himp h1 h2, himp ⟨h1.some.symm⟩ ⟨h2.some.symm⟩⟩

def sameCoreSetoid (k n : ℕ) (hn : 2 * (2 * k + 4) < n) : Setoid (UnlabTree n) where
  r := Quotient.lift₂ (sameCoreRel k n)
    (fun _ _ _ _ h1 h2 => propext (sameCoreRel_congr hn h1 h2))
  iseqv :=
    ⟨fun q => Quotient.inductionOn q fun T => sameCoreRel_refl hn T,
     fun {q₁ q₂} h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ h => sameCoreRel_symm hn h) h,
     fun {q₁ q₂ q₃} h12 h23 =>
       Quotient.inductionOn₃ q₁ q₂ q₃ (fun _ _ _ h12 h23 => sameCoreRel_trans hn h12 h23) h12 h23⟩

/-- Main unlabelled upper bound: for every `n > 2 * (2 * k + 4)`,
    `probUnlabelled n (Q k n) ≤ 2 / (k + 1)`. -/
theorem probUnlabelled_Q_le (k n : ℕ) (hn : 2 * (2 * k + 4) < n) :
    probUnlabelled n (Q k n) ≤ (2 : ℝ) / ((k : ℝ) + 1) := by
  have hQ_inv := Q_iso_invariant k n
  rw [probUnlabelled_eq_card_div n (Q k n) hQ_inv]
  let hm_inv : ∀ G H : SimpleGraph (Fin n), Nonempty (G ≃g H) → (1 ≤ mCount G k ↔ 1 ≤ mCount H k) :=
    fun _ _ ⟨φ⟩ => by rw [mCount_congr φ k]
  let S_Q : Finset (UnlabTree n) := Finset.univ.filter fun q => liftIsoProp (Q k n) hQ_inv q
  let S_m : Finset (UnlabTree n) := Finset.univ.filter fun q => liftIsoProp (fun G => 1 ≤ mCount G k) hm_inv q
  let CS := sameCoreSetoid k n hn
  let K_m : Finset (Quotient CS) := S_m.image (Quotient.mk CS)
  have hSQ_sub : S_Q ⊆ S_m := by
    intro q hq
    induction q using Quotient.inductionOn with
    | _ T =>
      have hQT : Q k n T.1 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQT.1⟩
  have hpart_Q : S_Q.card = ∑ κ ∈ K_m, (S_Q.filter fun q => Quotient.mk CS q = κ).card :=
    Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ (hSQ_sub hq))
  have hpart_m : S_m.card = ∑ κ ∈ K_m, (S_m.filter fun q => Quotient.mk CS q = κ).card :=
    Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
  have hfiber_le : ∀ κ ∈ K_m,
      (k + 1) * (S_Q.filter fun q => Quotient.mk CS q = κ).card ≤
        2 * (S_m.filter fun q => Quotient.mk CS q = κ).card := by
    intro κ hκ
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hκ
    induction q₀ using Quotient.inductionOn with
    | _ T₀ =>
      have hm₀ : 0 < (hLimbEdges T₀.1 k).card := (Finset.mem_filter.mp hq₀).2
      let W := LimbSet T₀.1 k
      let c₀ : W → Fin (k + 1) := fun _ => 0
      let G := graphAutSubgroup (recolorGraph T₀.1 k c₀)
      let _ : MulAction G W := baseAutAction hn T₀.2
      have hmW : 0 < Fintype.card W := by simpa [W] using hm₀
      have hburn := burnside_color_bound (G := G) (W := W) k hmW
      let toU : Coloring W k → UnlabTree n := fun c =>
        Quotient.mk (isoSetoid n) ⟨recolorGraph T₀.1 k c.fn, recolorGraph_isTree hn T₀.2 c.fn⟩
      have htoU_orb : ∀ c₁ c₂ : Coloring W k,
          toU c₁ = toU c₂ ↔ (MulAction.orbitRel G (Coloring W k)).r c₁ c₂ := by
        intro c₁ c₂
        dsimp only [toU]
        rw [Quotient.eq]
        change Nonempty (recolorGraph T₀.1 k c₁.fn ≃g recolorGraph T₀.1 k c₂.fn) ↔
          ∃ g : G, g • c₂ = c₁
        have h := recolorGraph_iso_iff_orbit hn T₀.2 c₁ c₂
        exact h.trans ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
                       fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩
      let fC : Quotient (MulAction.orbitRel G (Coloring W k)) → UnlabTree n :=
        Quotient.lift toU (fun c₁ c₂ h => (htoU_orb c₁ c₂).mpr h)
      have hfC_inj : Function.Injective fC := by
        intro x y hxy
        induction x using Quotient.inductionOn with
        | _ c₁ =>
          induction y using Quotient.inductionOn with
          | _ c₂ =>
            exact Quotient.sound ((htoU_orb c₁ c₂).mp hxy)
      have hcard_m : Fintype.card (Quotient (MulAction.orbitRel G (Coloring W k))) =
          (S_m.filter fun q => Quotient.mk CS q = Quotient.mk CS (Quotient.mk (isoSetoid n) T₀)).card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun x _ => fC x) ?_ (fun _ _ _ _ h => hfC_inj h) ?_
        · intro x _
          induction x using Quotient.inductionOn with
          | _ c =>
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change 1 ≤ mCount (recolorGraph T₀.1 k c.fn) k
              rw [mCount, recolorGraph_hLimbEdges hn T₀.2 c.fn]; exact hm₀
            · apply Quotient.sound
              exact sameCoreRel_symm hn ⟨c.fn, ⟨SimpleGraph.Iso.refl⟩⟩
        · intro q hq
          rw [Finset.mem_filter] at hq
          induction q using Quotient.inductionOn with
          | _ T =>
            have hrel : sameCoreRel k n T₀ T := sameCoreRel_symm hn (Quotient.exact hq.2)
            obtain ⟨c, hiso⟩ := hrel
            refine ⟨Quotient.mk _ (Coloring.mk c), Finset.mem_univ _, ?_⟩
            exact Quotient.sound hiso
      let fB : Quotient (MulAction.orbitRel G (BadColoring W k)) → UnlabTree n :=
        Quotient.lift (fun c => toU c.1) (fun c₁ c₂ h => by
          apply (htoU_orb c₁.1 c₂.1).mpr
          obtain ⟨g, hg⟩ := h
          exact ⟨g, congrArg Subtype.val hg⟩)
      have hfB_inj : Function.Injective fB := by
        intro x y hxy
        induction x using Quotient.inductionOn with
        | _ c₁ =>
          induction y using Quotient.inductionOn with
          | _ c₂ =>
            apply Quotient.sound
            obtain ⟨g, hg⟩ := (htoU_orb c₁.1 c₂.1).mp hxy
            exact ⟨g, Subtype.ext hg⟩
      have hcard_Q : Fintype.card (Quotient (MulAction.orbitRel G (BadColoring W k))) =
          (S_Q.filter fun q => Quotient.mk CS q = Quotient.mk CS (Quotient.mk (isoSetoid n) T₀)).card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun x _ => fB x) ?_ (fun _ _ _ _ h => hfB_inj h) ?_
        · intro x _
          induction x using Quotient.inductionOn with
          | _ c =>
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact (recolorGraph_Q_iff hn T₀.2 hm₀ c.1.fn).mpr c.2
            · apply Quotient.sound
              exact sameCoreRel_symm hn ⟨c.1.fn, ⟨SimpleGraph.Iso.refl⟩⟩
        · intro q hq
          rw [Finset.mem_filter] at hq
          induction q using Quotient.inductionOn with
          | _ T =>
            have hrel : sameCoreRel k n T₀ T := sameCoreRel_symm hn (Quotient.exact hq.2)
            obtain ⟨c, hiso⟩ := hrel
            have hQT : Q k n T.1 := (Finset.mem_filter.mp hq.1).2
            have hQc : Q k n (recolorGraph T₀.1 k c) := (Q_iso_invariant k n _ _ hiso).mpr hQT
            have hbad : Fintype.card W ≤ 2 * (Coloring.mk c).countZero :=
              (recolorGraph_Q_iff hn T₀.2 hm₀ c).mp hQc
            refine ⟨Quotient.mk _ ⟨Coloring.mk c, hbad⟩, Finset.mem_univ _, ?_⟩
            exact Quotient.sound hiso
      rw [← hcard_Q, ← hcard_m]
      exact hburn
  have hnat : (k + 1) * S_Q.card ≤ 2 * Fintype.card (UnlabTree n) := by
    calc (k + 1) * S_Q.card
        = ∑ κ ∈ K_m, (k + 1) * (S_Q.filter fun q => Quotient.mk CS q = κ).card := by
          rw [hpart_Q, Finset.mul_sum]
      _ ≤ ∑ κ ∈ K_m, 2 * (S_m.filter fun q => Quotient.mk CS q = κ).card :=
          Finset.sum_le_sum hfiber_le
      _ = 2 * S_m.card := by rw [← Finset.mul_sum, ← hpart_m]
      _ ≤ 2 * Fintype.card (UnlabTree n) := Nat.mul_le_mul_left 2 (Finset.card_le_univ S_m)
  have hden_pos : (0 : ℝ) < (Fintype.card (UnlabTree n) : ℝ) := by
    have htree_pos : 0 < (trees n).card := by
      rw [card_trees (by omega)]
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    obtain ⟨T, hT⟩ := Finset.card_pos.mp htree_pos
    simp only [trees, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have : Nonempty (UnlabTree n) := ⟨Quotient.mk (isoSetoid n) ⟨T, hT⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hden_pos hk_pos]
  have hreal : ((k : ℝ) + 1) * (S_Q.card : ℝ) ≤ 2 * (Fintype.card (UnlabTree n) : ℝ) := by
    exact_mod_cast hnat
  linarith

end UnlabelledBound



/-! ### Part F1: Labelled Upper Bound on Bad-Ratio Trees (`m ≥ 1 ∧ 2 * N_0 < m`) -/

section LabelledFiberBound

def pullbackGraph {V₁ V₂ : Type*} (G : SimpleGraph V₂) (f : V₁ ≃ V₂) : SimpleGraph V₁ where
  Adj a b := G.Adj (f a) (f b)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

def transportGraph {n k : ℕ} (S : Finset (Fin n))
    (φ : Fin (2 * k + 4) ≃ (S : Set (Fin n))) (H : SimpleGraph (Fin (2 * k + 4))) :
    SimpleGraph (Fin n) where
  Adj a b := ∃ (ha : a ∈ S) (hb : b ∈ S), H.Adj (φ.symm ⟨a, ha⟩) (φ.symm ⟨b, hb⟩)
  symm := ⟨fun _ _ ⟨ha, hb, hab⟩ => ⟨hb, ha, hab.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => H.loopless.irrefl _ h⟩

noncomputable def gadgetOrb (k : ℕ) (i : Fin (k + 1)) : Finset (SimpleGraph (Fin (2 * k + 4))) := by
  classical
  exact Finset.univ.filter fun H => Nonempty (RootedIso H ⟨0, by omega⟩ (gadget k i) ⟨0, by omega⟩)

noncomputable def allGadgetOrb (k : ℕ) : Finset (SimpleGraph (Fin (2 * k + 4))) := by
  classical
  exact Finset.univ.filter fun H =>
    ∃ i : Fin (k + 1), Nonempty (RootedIso H ⟨0, by omega⟩ (gadget k i) ⟨0, by omega⟩)

lemma mem_gadgetOrb_iff {k : ℕ} {i : Fin (k + 1)} {H : SimpleGraph (Fin (2 * k + 4))} :
    H ∈ gadgetOrb k i ↔ Nonempty (RootedIso H ⟨0, by omega⟩ (gadget k i) ⟨0, by omega⟩) := by
  simp only [gadgetOrb, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_allGadgetOrb_iff {k : ℕ} {H : SimpleGraph (Fin (2 * k + 4))} :
    H ∈ allGadgetOrb k ↔
      ∃ i : Fin (k + 1), Nonempty (RootedIso H ⟨0, by omega⟩ (gadget k i) ⟨0, by omega⟩) := by
  simp only [allGadgetOrb, Finset.mem_filter, Finset.mem_univ, true_and]

lemma gadgetOrb_disjoint {k : ℕ} {i j : Fin (k + 1)} (hne : i ≠ j) :
    Disjoint (gadgetOrb k i) (gadgetOrb k j) := by
  rw [Finset.disjoint_left]
  intro H hi hj
  obtain ⟨ρi⟩ := mem_gadgetOrb_iff.mp hi
  obtain ⟨ρj⟩ := mem_gadgetOrb_iff.mp hj
  apply hne
  exact gadget_rootedIso_eq {
    toIso := ρi.toIso.symm.trans ρj.toIso
    map_root := by
      change ρj.toIso (ρi.toIso.symm ⟨0, by omega⟩) = ⟨0, by omega⟩
      rw [ρi.toIso.symm_apply_eq.mpr ρi.map_root.symm, ρj.map_root] }

noncomputable def rootedPerms (k : ℕ) : Finset (Equiv.Perm (Fin (2 * k + 4))) := by
  classical
  exact Finset.univ.filter fun σ => σ ⟨0, by omega⟩ = ⟨0, by omega⟩

lemma card_gadgetOrb_zero (k : ℕ) :
    (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card = (rootedPerms k).card := by
  classical
  symm
  refine Finset.card_bij (fun σ _ => pullbackGraph (gadget k ⟨0, Nat.succ_pos k⟩) σ) ?_ ?_ ?_
  · intro σ hσ
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Finset.mem_filter.mp hσ).2
    rw [mem_gadgetOrb_iff]
    exact ⟨{
      toIso := { toEquiv := σ, map_rel_iff' := fun {_ _} => Iff.rfl }
      map_root := hσ0 }⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hσ₁0 : σ₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Finset.mem_filter.mp hσ₁).2
    have hσ₂0 : σ₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Finset.mem_filter.mp hσ₂).2
    let ρ : RootedIso (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩
        (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩ :=
      { toIso :=
          { toEquiv := σ₁.symm.trans σ₂
            map_rel_iff' := fun {a b} => by
              change (gadget k ⟨0, Nat.succ_pos k⟩).Adj (σ₂ (σ₁.symm a)) (σ₂ (σ₁.symm b)) ↔
                (gadget k ⟨0, Nat.succ_pos k⟩).Adj a b
              have h1 := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (σ₁.symm a)) (σ₁.symm b)
              simp only [pullbackGraph, Equiv.apply_symm_apply] at h1
              exact h1.symm.to_iff }
        map_root := by
          change σ₂ (σ₁.symm ⟨0, by omega⟩) = ⟨0, by omega⟩
          rw [σ₁.symm_apply_eq.mpr hσ₁0.symm, hσ₂0] }
    apply Equiv.ext
    intro v
    have h : ρ.toIso (σ₁ v) = (SimpleGraph.Iso.refl : gadget k ⟨0, Nat.succ_pos k⟩ ≃g _) (σ₁ v) :=
      congrArg (fun φ : gadget k ⟨0, Nat.succ_pos k⟩ ≃g _ => φ (σ₁ v)) (gadget0_rootedAut_eq_id ρ)
    change σ₂ (σ₁.symm (σ₁ v)) = σ₁ v at h
    simpa using h.symm
  · intro H hH
    obtain ⟨ρ⟩ := mem_gadgetOrb_iff.mp hH
    refine ⟨ρ.toIso.toEquiv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.map_root⟩, ?_⟩
    ext a b
    exact ρ.toIso.map_rel_iff

lemma card_gadgetOrb_pos_le (k : ℕ) (i : Fin (k + 1)) (hi : 0 < i.1) :
    (k + 3).factorial * (gadgetOrb k i).card ≤ (rootedPerms k).card := by
  classical
  let f : Equiv.Perm (Fin (2 * k + 4)) → SimpleGraph (Fin (2 * k + 4)) :=
    fun σ => pullbackGraph (gadget k i) σ
  have hmaps : ∀ σ ∈ rootedPerms k, f σ ∈ gadgetOrb k i := by
    intro σ hσ
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Finset.mem_filter.mp hσ).2
    rw [mem_gadgetOrb_iff]
    exact ⟨{
      toIso := { toEquiv := σ, map_rel_iff' := fun {_ _} => Iff.rfl }
      map_root := hσ0 }⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ H ∈ gadgetOrb k i, (k + 3).factorial ≤ ((rootedPerms k).filter fun σ => f σ = H).card := by
    intro H hH
    obtain ⟨ρ⟩ := mem_gadgetOrb_iff.mp hH
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin (k + 3)))).card = (k + 3).factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hperm]
    refine Finset.card_le_card_of_injOn
      (fun τ : Equiv.Perm (Fin (k + 3)) => ρ.toIso.toEquiv.trans (gadgetPosLeafPerm k i hi τ).toIso.toEquiv)
      ?_ ?_
    · intro τ _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (gadgetPosLeafPerm k i hi τ).toIso (ρ.toIso ⟨0, by omega⟩) = ⟨0, by omega⟩
        rw [ρ.map_root, (gadgetPosLeafPerm k i hi τ).map_root]
      · ext a b
        change (gadget k i).Adj ((gadgetPosLeafPerm k i hi τ).toIso (ρ.toIso a))
          ((gadgetPosLeafPerm k i hi τ).toIso (ρ.toIso b)) ↔ H.Adj a b
        rw [(gadgetPosLeafPerm k i hi τ).toIso.map_rel_iff, ρ.toIso.map_rel_iff]
    · intro τ₁ _ τ₂ _ heq
      apply gadgetPosLeafPerm_injective k i hi
      apply RelIso.ext
      intro v
      have h1 := congrArg (fun (σ : Equiv.Perm (Fin (2 * k + 4))) => σ (ρ.toIso.symm v)) heq
      simpa using h1
  calc (k + 3).factorial * (gadgetOrb k i).card
      = ∑ _H ∈ gadgetOrb k i, (k + 3).factorial := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ H ∈ gadgetOrb k i, ((rootedPerms k).filter fun σ => f σ = H).card := Finset.sum_le_sum hfib

lemma badOrb_card_le (k : ℕ) :
    2 * (k + 1) * (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card ≤
      (allGadgetOrb k).card := by
  classical
  let posIdx : Finset (Fin (k + 1)) := Finset.univ.erase ⟨0, Nat.succ_pos k⟩
  have hpart : allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩ = posIdx.biUnion (gadgetOrb k) := by
    ext H
    simp only [Finset.mem_sdiff, mem_allGadgetOrb_iff, mem_gadgetOrb_iff, Finset.mem_biUnion,
      posIdx, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨i, hi⟩, h0⟩
      refine ⟨i, ?_, hi⟩
      rintro rfl; exact h0 hi
    · rintro ⟨i, hne, hi⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      intro h0
      exact Finset.disjoint_left.mp (gadgetOrb_disjoint hne) (mem_gadgetOrb_iff.mpr hi)
        (mem_gadgetOrb_iff.mpr h0)
  have hdisj : (posIdx : Set (Fin (k + 1))).PairwiseDisjoint (gadgetOrb k) :=
    fun _ _ _ _ hne => gadgetOrb_disjoint hne
  have hcard_pos : (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card =
      ∑ i ∈ posIdx, (gadgetOrb k i).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hpos_card : posIdx.card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hmul : (k + 3).factorial * (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card ≤
      k * (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card := by
    rw [hcard_pos, Finset.mul_sum]
    calc ∑ i ∈ posIdx, (k + 3).factorial * (gadgetOrb k i).card
        ≤ ∑ _i ∈ posIdx, (rootedPerms k).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne : i ≠ ⟨0, Nat.succ_pos k⟩ := (Finset.mem_erase.mp hi).1
          have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
          exact card_gadgetOrb_pos_le k i hpos
      _ = k * (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card := by
          rw [Finset.sum_const, smul_eq_mul, hpos_card, card_gadgetOrb_zero]
  have hsub : gadgetOrb k ⟨0, Nat.succ_pos k⟩ ⊆ allGadgetOrb k := by
    intro H hH
    rw [mem_allGadgetOrb_iff]
    exact ⟨⟨0, Nat.succ_pos k⟩, mem_gadgetOrb_iff.mp hH⟩
  have hle0 : (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card ≤ (allGadgetOrb k).card :=
    Finset.card_le_card hsub
  have hfact := factorial_ge_two_mul k
  have hkey : (k + 3).factorial * (2 * (k + 1) * (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card) ≤
      (k + 3).factorial * (allGadgetOrb k).card := by
    calc (k + 3).factorial * (2 * (k + 1) * (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card)
        = 2 * (k + 1) * ((k + 3).factorial * (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card) := by ring
      _ ≤ 2 * (k + 1) * (k * (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card) := Nat.mul_le_mul_left _ hmul
      _ = (2 * k * (k + 1)) * (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card := by ring
      _ ≤ (k + 3).factorial * (gadgetOrb k ⟨0, Nat.succ_pos k⟩).card := Nat.mul_le_mul_right _ hfact
      _ ≤ (k + 3).factorial * (allGadgetOrb k).card := Nat.mul_le_mul_left _ hle0
  exact Nat.le_of_mul_le_mul_left hkey (Nat.factorial_pos (k + 3))

/-- Pure product Markov inequality on `W → A`. -/
lemma prod_markov_bound {W A : Type*} [Fintype W] [Fintype A] [DecidableEq W]
    (B : Finset A) (k : ℕ) (hW : 0 < Fintype.card W) (hA : 0 < Fintype.card A)
    (hB : 2 * (k + 1) * B.card ≤ Fintype.card A) :
    (k + 1) * (Finset.univ.filter fun x : W → A =>
      Fintype.card W ≤ 2 * (Finset.univ.filter fun w : W => x w ∈ B).card).card ≤
      Fintype.card (W → A) := by
  classical
  let Bad := Finset.univ.filter fun x : W → A =>
    Fintype.card W ≤ 2 * (Finset.univ.filter fun w : W => x w ∈ B).card
  have h1 : Fintype.card W * Bad.card ≤
      2 * ∑ x : W → A, (Finset.univ.filter fun w : W => x w ∈ B).card := by
    calc Fintype.card W * Bad.card
        = ∑ _x ∈ Bad, Fintype.card W := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Bad, 2 * (Finset.univ.filter fun w : W => x w ∈ B).card :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ = 2 * ∑ x ∈ Bad, (Finset.univ.filter fun w : W => x w ∈ B).card := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ x : W → A, (Finset.univ.filter fun w : W => x w ∈ B).card :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hcoord : ∀ w : W,
      (Finset.univ.filter fun x : W → A => x w ∈ B).card * Fintype.card A =
        B.card * Fintype.card (W → A) := by
    intro w
    let e := Equiv.piSplitAt w (fun _ : W => A)
    have hcard_filt : (Finset.univ.filter fun x : W → A => x w ∈ B).card =
        B.card * Fintype.card ({u : W // u ≠ w} → A) := by
      have hbij : (Finset.univ.filter fun x : W → A => x w ∈ B).card =
          (B ×ˢ (Finset.univ : Finset ({u : W // u ≠ w} → A))).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : (e (e.symm p)).1 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
          change (e.symm p) w ∈ B
          rw [show (e.symm p) w = (e (e.symm p)).1 from rfl, h1]
          exact (Finset.mem_product.mp hp).1
      rw [hbij, Finset.card_product, Finset.card_univ]
    have hcard_tot : Fintype.card (W → A) =
        Fintype.card A * Fintype.card ({u : W // u ≠ w} → A) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr e
    rw [hcard_filt, hcard_tot]
    ring
  have hcoord_le : ∀ w : W,
      2 * (k + 1) * (Finset.univ.filter fun x : W → A => x w ∈ B).card ≤ Fintype.card (W → A) := by
    intro w
    have h : (2 * (k + 1) * (Finset.univ.filter fun x : W → A => x w ∈ B).card) * Fintype.card A ≤
        Fintype.card (W → A) * Fintype.card A := by
      calc (2 * (k + 1) * (Finset.univ.filter fun x : W → A => x w ∈ B).card) * Fintype.card A
          = 2 * (k + 1) * ((Finset.univ.filter fun x : W → A => x w ∈ B).card * Fintype.card A) := by ring
        _ = (2 * (k + 1) * B.card) * Fintype.card (W → A) := by rw [hcoord w]; ring
        _ ≤ Fintype.card A * Fintype.card (W → A) := Nat.mul_le_mul_right _ hB
        _ = Fintype.card (W → A) * Fintype.card A := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h hA
  have hswap : ∑ x : W → A, (Finset.univ.filter fun w : W => x w ∈ B).card =
      ∑ w : W, (Finset.univ.filter fun x : W → A => x w ∈ B).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hfinal : Fintype.card W * ((k + 1) * Bad.card) ≤ Fintype.card W * Fintype.card (W → A) := by
    calc Fintype.card W * ((k + 1) * Bad.card)
        = (k + 1) * (Fintype.card W * Bad.card) := by ring
      _ ≤ (k + 1) * (2 * ∑ x : W → A, (Finset.univ.filter fun w : W => x w ∈ B).card) :=
          Nat.mul_le_mul_left _ h1
      _ = ∑ w : W, 2 * (k + 1) * (Finset.univ.filter fun x : W → A => x w ∈ B).card := by
          rw [hswap, ← mul_assoc, mul_comm (k + 1) 2, Finset.mul_sum]
      _ ≤ ∑ _w : W, Fintype.card (W → A) := Finset.sum_le_sum fun w _ => hcoord_le w
      _ = Fintype.card W * Fintype.card (W → A) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_left hfinal hW

/-- Labelled core key for partitioning labelled trees with `m ≥ 1`. -/
noncomputable def labCoreKey {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) :
    SimpleGraph (Fin n) × Finset (Fin n × Fin n) × ((Fin n × Fin n) → Finset (Fin n)) := by
  classical
  exact (replaceLimbs T k (fun _ => ⊥), hLimbEdges T k,
    fun e => if e ∈ hLimbEdges T k then branch T e.1 e.2 else ∅)

lemma labCoreKey_replaceLimbs {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {H : (Fin n × Fin n) → SimpleGraph (Fin n)} (hH : IsValidReplacement T k H) :
    labCoreKey (replaceLimbs T k H) k = labCoreKey T k := by
  classical
  simp only [labCoreKey, replaceLimbs_replaceLimbs hn hT hH, replaceLimbs_hLimbEdges hn hT hH]
  congr 1; congr 1
  funext e
  split_ifs with he
  · exact replaceLimbs_branch_eq hn hT hH he
  · rfl

lemma eq_replaceLimbs_of_labCoreKey_eq {n k : ℕ} (hn : 2 * (2 * k + 4) < n)
    {T₀ T : SimpleGraph (Fin n)} (hT₀ : T₀.IsTree) (hT : T.IsTree)
    (hkey : labCoreKey T k = labCoreKey T₀ k) :
    T = replaceLimbs T₀ k (fun _ => T) := by
  classical
  have h1 : replaceLimbs T k (fun _ => ⊥) = replaceLimbs T₀ k (fun _ => ⊥) :=
    congrArg Prod.fst hkey
  have hE : hLimbEdges T k = hLimbEdges T₀ k :=
    congrArg (fun x => x.2.1) hkey
  have hbr : ∀ e ∈ hLimbEdges T₀ k, branch T e.1 e.2 = branch T₀ e.1 e.2 := by
    intro e he
    have hf := congrFun (congrArg (fun x => x.2.2) hkey) e
    simp only [labCoreKey, hE, if_pos he] at hf
    exact hf
  have hC : coreVerts T k = coreVerts T₀ k := by
    ext x
    simp only [mem_coreVerts_iff, hE]
    exact forall₂_congr fun e he => by rw [hbr e he]
  conv_lhs => rw [← replaceLimbs_self (k := k) T]
  ext a b
  simp only [replaceLimbs, hE, hC]
  refine and_congr_right fun _ => or_congr ?_ (or_congr Iff.rfl ?_)
  · refine and_congr_right fun ha => and_congr_right fun hb => ?_
    have haT : a ∈ coreVerts T k := hC.symm ▸ ha
    have hbT : b ∈ coreVerts T k := hC.symm ▸ hb
    rw [← replaceLimbs_adj_core hn hT (fun _ => ⊥) haT hbT, h1,
        replaceLimbs_adj_core hn hT₀ (fun _ => ⊥) ha hb]
  · exact exists_congr fun e => and_congr_right fun he => by rw [hbr e he]

set_option maxHeartbeats 400000 in
/-- Labelled upper bound on bad-ratio trees: for all `n > 2 * (2 * k + 4)`,
    `(k + 1) * |{T ∈ trees n | 1 ≤ m(T) ∧ 2 * N_0(T) < m(T)}| ≤ (trees n).card`. -/
theorem card_labelled_bad_ratio_le (k n : ℕ) (hn : 2 * (2 * k + 4) < n) :
    (k + 1) * ((trees n).filter fun T => 1 ≤ mCount T k ∧ 2 * N0Count T k < mCount T k).card ≤
      (trees n).card := by
  let S_m := (trees n).filter fun T => 1 ≤ mCount T k
  let S_bad := (trees n).filter fun T => 1 ≤ mCount T k ∧ 2 * N0Count T k < mCount T k
  let Keys := S_m.image (fun T => labCoreKey T k)
  have hbad_sub : S_bad ⊆ S_m := fun T hT => by
    simp only [S_bad, S_m, Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hT.2.1⟩
  have hpart_bad : S_bad.card = ∑ κ ∈ Keys, (S_bad.filter fun T => labCoreKey T k = κ).card :=
    Finset.card_eq_sum_card_fiberwise fun T hT => Finset.mem_image_of_mem _ (hbad_sub hT)
  have hpart_m : S_m.card = ∑ κ ∈ Keys, (S_m.filter fun T => labCoreKey T k = κ).card :=
    Finset.card_eq_sum_card_fiberwise fun T hT => Finset.mem_image_of_mem _ hT
  have hfiber : ∀ κ ∈ Keys,
      (k + 1) * (S_bad.filter fun T => labCoreKey T k = κ).card ≤
        (S_m.filter fun T => labCoreKey T k = κ).card := by
    intro κ hκ
    obtain ⟨T₀, hT₀_mem, rfl⟩ := Finset.mem_image.mp hκ
    have hT₀ : T₀.IsTree := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀_mem).1).2
    have hm₀ : 1 ≤ (hLimbEdges T₀ k).card := (Finset.mem_filter.mp hT₀_mem).2
    let W := LimbSet T₀ k
    let A := { H : SimpleGraph (Fin (2 * k + 4)) // H ∈ allGadgetOrb k }
    let B : Finset A := Finset.univ.filter fun a => a.1 ∉ gadgetOrb k ⟨0, Nat.succ_pos k⟩
    have hW_pos : 0 < Fintype.card W := by simpa [W] using hm₀
    have hA_card : Fintype.card A = (allGadgetOrb k).card := Fintype.card_coe (allGadgetOrb k)
    have hA_pos : 0 < Fintype.card A := by
      rw [hA_card]
      refine Finset.card_pos.mpr ⟨gadget k ⟨0, Nat.succ_pos k⟩, ?_⟩
      rw [mem_allGadgetOrb_iff]
      exact ⟨⟨0, Nat.succ_pos k⟩, ⟨{ toIso := SimpleGraph.Iso.refl, map_root := rfl }⟩⟩
    have hB_card : B.card = (allGadgetOrb k \ gadgetOrb k ⟨0, Nat.succ_pos k⟩).card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_sdiff.mpr ⟨a.2, ha⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro H hH
        rw [Finset.mem_sdiff] at hH
        exact ⟨⟨H, hH.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH.2⟩, rfl⟩
    have hB_le : 2 * (k + 1) * B.card ≤ Fintype.card A := by
      rw [hB_card, hA_card]; exact badOrb_card_le k
    let mkH : (W → A) → (Fin n × Fin n) → SimpleGraph (Fin n) := fun x e =>
      if he : e ∈ hLimbEdges T₀ k then
        transportGraph (branch T₀ e.1 e.2) (limbEquiv T₀ k e he) (x ⟨e, he⟩).1
      else ⊥
    let mkT : (W → A) → SimpleGraph (Fin n) := fun x => replaceLimbs T₀ k (mkH x)
    have hvalid : ∀ x : W → A, IsValidReplacement T₀ k (mkH x) := by
      intro x e he
      obtain ⟨i, ⟨ρ⟩⟩ := mem_allGadgetOrb_iff.mp (x ⟨e, he⟩).2
      refine ⟨i, ⟨{
        toIso := ({
          toEquiv := (limbEquiv T₀ k e he).symm
          map_rel_iff' := fun {a b} => by
            change (x ⟨e, he⟩).1.Adj ((limbEquiv T₀ k e he).symm a) ((limbEquiv T₀ k e he).symm b) ↔
              (mkH x e).Adj a.1 b.1
            simp only [mkH, dif_pos he, transportGraph]
            exact ⟨fun h => ⟨a.2, b.2, h⟩, fun ⟨_, _, h⟩ => h⟩ } : _ ≃g _).trans ρ.toIso
        map_root := by
          change ρ.toIso ((limbEquiv T₀ k e he).symm ⟨e.2, mem_branch_self T₀ e.1 e.2⟩) = ⟨0, by omega⟩
          rw [(limbEquiv T₀ k e he).symm_apply_eq.mpr (limbEquiv_zero T₀ k e he).symm, ρ.map_root] }⟩⟩
    have hmkT_inj : Function.Injective mkT := by
      intro x₁ x₂ h
      funext w
      apply Subtype.ext
      ext u v
      let φ := limbEquiv T₀ k w.1 w.2
      have h1 : (mkT x₁).Adj (φ u).1 (φ v).1 ↔ (mkT x₂).Adj (φ u).1 (φ v).1 := by rw [h]
      change (replaceLimbs T₀ k (mkH x₁)).Adj (φ u).1 (φ v).1 ↔
          (replaceLimbs T₀ k (mkH x₂)).Adj (φ u).1 (φ v).1 at h1
      rw [replaceLimbs_adj_branch hn hT₀ (mkH x₁) w.2 (φ u).2 (φ v).2,
          replaceLimbs_adj_branch hn hT₀ (mkH x₂) w.2 (φ u).2 (φ v).2] at h1
      simp only [mkH, dif_pos w.2, transportGraph] at h1
      simpa [φ] using h1
    have hmkT_mem : ∀ x : W → A, mkT x ∈ S_m.filter fun T => labCoreKey T k = labCoreKey T₀ k := by
      intro x
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, labCoreKey_replaceLimbs hn hT₀ (hvalid x)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, replaceLimbs_isTree hn hT₀ (hvalid x)⟩
      · rw [mCount, replaceLimbs_hLimbEdges hn hT₀ (hvalid x)]; exact hm₀
    have hmkT_surj : ∀ T ∈ S_m.filter fun T => labCoreKey T k = labCoreKey T₀ k,
        ∃ x : W → A, mkT x = T := by
      intro T hT_mem
      have hT : T.IsTree := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT_mem).1).1).2
      have hkey : labCoreKey T k = labCoreKey T₀ k := (Finset.mem_filter.mp hT_mem).2
      have hE : hLimbEdges T k = hLimbEdges T₀ k := congrArg (fun x => x.2.1) hkey
      have hbr : ∀ e ∈ hLimbEdges T₀ k, branch T e.1 e.2 = branch T₀ e.1 e.2 := by
        intro e he
        have hf := congrFun (congrArg (fun x => x.2.2) hkey) e
        simp only [labCoreKey, hE, if_pos he] at hf
        exact hf
      let x : W → A := fun w =>
        let φ := limbEquiv T₀ k w.1 w.2
        let Hw : SimpleGraph (Fin (2 * k + 4)) :=
          { Adj := fun a b => T.Adj (φ a).1 (φ b).1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun _ h => T.loopless.irrefl _ h⟩ }
        ⟨Hw, by
          rw [mem_allGadgetOrb_iff]
          have hwT : w.1 ∈ hLimbEdges T k := hE.symm ▸ w.2
          obtain ⟨i, _, ⟨ρ⟩⟩ := mem_hLimbEdges_iff.mp hwT
          refine ⟨i, ⟨{
            toIso := ({
              toEquiv := φ.trans (Equiv.setCongr (by rw [hbr w.1 w.2]))
              map_rel_iff' := fun {_ _} => Iff.rfl } : _ ≃g _).trans ρ.toIso
            map_root := by
              change ρ.toIso ⟨(φ ⟨0, by omega⟩).1, _⟩ = ⟨0, by omega⟩
              have h0 : (φ ⟨0, by omega⟩).1 = w.1.2 := congrArg Subtype.val (limbEquiv_zero T₀ k w.1 w.2)
              have hsub : (⟨(φ ⟨0, by omega⟩).1, (by rw [hbr w.1 w.2]; exact (φ ⟨0, by omega⟩).2)⟩ :
                  (branch T w.1.1 w.1.2 : Set (Fin n))) = ⟨w.1.2, mem_branch_self T w.1.1 w.1.2⟩ :=
                Subtype.ext h0
              rw [hsub]; exact ρ.map_root }⟩⟩⟩
      refine ⟨x, ?_⟩
      rw [eq_replaceLimbs_of_labCoreKey_eq hn hT₀ hT hkey]
      ext a b
      simp only [mkT, replaceLimbs]
      refine and_congr_right fun _ => or_congr Iff.rfl (or_congr Iff.rfl ?_)
      refine exists_congr fun e => and_congr_right fun he =>
        and_congr_right fun ha => and_congr_right fun hb => ?_
      simp only [mkH, dif_pos he, transportGraph, x]
      constructor
      · rintro ⟨_, _, h⟩; simpa using h
      · intro h; refine ⟨ha, hb, ?_⟩; simpa using h
    have hcard_m : (S_m.filter fun T => labCoreKey T k = labCoreKey T₀ k).card =
        Fintype.card (W → A) := by
      rw [← Finset.card_univ]
      symm
      exact Finset.card_bij (fun x _ => mkT x) (fun x _ => hmkT_mem x)
        (fun _ _ _ _ h => hmkT_inj h) (fun T hT => by obtain ⟨x, rfl⟩ := hmkT_surj T hT; exact ⟨x, Finset.mem_univ _, rfl⟩)
    have hN0_eq : ∀ x : W → A,
        N0Count (mkT x) k + (Finset.univ.filter fun w : W => x w ∈ B).card = Fintype.card W := by
      intro x
      have h0 : N0Count (mkT x) k = (Finset.univ.filter fun w : W => x w ∉ B).card := by
        unfold N0Count
        refine Finset.card_bij (fun e he => (⟨e, by
          have he' : e ∈ hLimbEdges (mkT x) k :=
            mem_hLimbEdges_iff.mpr ⟨⟨0, Nat.succ_pos k⟩, mem_h0LimbEdges_iff.mp he⟩
          rwa [replaceLimbs_hLimbEdges hn hT₀ (hvalid x)] at he'⟩ : W)) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_not]
          have heT0 : e ∈ hLimbEdges T₀ k := by
            have : e ∈ hLimbEdges (mkT x) k :=
              mem_hLimbEdges_iff.mpr ⟨⟨0, Nat.succ_pos k⟩, mem_h0LimbEdges_iff.mp he⟩
            rwa [replaceLimbs_hLimbEdges hn hT₀ (hvalid x)] at this
          have hbr := replaceLimbs_branch_eq hn hT₀ (hvalid x) heT0
          obtain ⟨_, ⟨ρ⟩⟩ := mem_h0LimbEdges_iff.mp he
          rw [mem_gadgetOrb_iff]
          let φ := limbEquiv T₀ k e heT0
          refine ⟨{
            toIso := ({
              toEquiv := φ.trans (Equiv.setCongr (by rw [hbr]))
              map_rel_iff' := fun {a b} => by
                change (mkT x).Adj (φ a).1 (φ b).1 ↔ (x ⟨e, heT0⟩).1.Adj a b
                rw [replaceLimbs_adj_branch hn hT₀ (mkH x) heT0 (φ a).2 (φ b).2]
                simp only [mkH, dif_pos heT0, transportGraph]
                exact ⟨fun ⟨_, _, h⟩ => by simpa [φ] using h, fun h => ⟨(φ a).2, (φ b).2, by simpa [φ] using h⟩⟩ } : _ ≃g _).trans ρ.toIso
            map_root := by
              change ρ.toIso ⟨(φ ⟨0, by omega⟩).1, _⟩ = ⟨0, by omega⟩
              have h0' : (φ ⟨0, by omega⟩).1 = e.2 := congrArg Subtype.val (limbEquiv_zero T₀ k e heT0)
              have hsub : (⟨(φ ⟨0, by omega⟩).1, (by rw [hbr]; exact (φ ⟨0, by omega⟩).2)⟩ :
                  (branch (mkT x) e.1 e.2 : Set (Fin n))) = ⟨e.2, mem_branch_self (mkT x) e.1 e.2⟩ :=
                Subtype.ext h0'
              rw [hsub]; exact ρ.map_root }⟩
        · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_not] at hw
          refine ⟨w.1, ?_, Subtype.ext rfl⟩
          rw [mem_h0LimbEdges_iff]
          obtain ⟨ρ⟩ := mem_gadgetOrb_iff.mp hw
          have hbr := replaceLimbs_branch_eq hn hT₀ (hvalid x) w.2
          let φ := limbEquiv T₀ k w.1 w.2
          refine ⟨⟨⟨(hLimbEdges_adj w.2).ne, Or.inr (Or.inl ⟨w.1, w.2, Or.inl ⟨rfl, rfl⟩⟩)⟩,
            by rw [hbr]; exact hLimbEdges_card w.2⟩, ⟨{
              toIso := ({
                toEquiv := (Equiv.setCongr (by rw [hbr])).trans φ.symm
                map_rel_iff' := fun {a b} => by
                  change (x w).1.Adj (φ.symm ⟨a.1, hbr ▸ a.2⟩) (φ.symm ⟨b.1, hbr ▸ b.2⟩) ↔
                    (mkT x).Adj a.1 b.1
                  rw [replaceLimbs_adj_branch hn hT₀ (mkH x) w.2 (hbr ▸ a.2) (hbr ▸ b.2)]
                  simp only [mkH, dif_pos w.2, transportGraph]
                  exact ⟨fun h => ⟨hbr ▸ a.2, hbr ▸ b.2, h⟩, fun ⟨_, _, h⟩ => h⟩ } : _ ≃g _).trans ρ.toIso
              map_root := by
                change ρ.toIso (φ.symm ⟨w.1.2, mem_branch_self T₀ w.1.1 w.1.2⟩) = ⟨0, by omega⟩
                rw [φ.symm_apply_eq.mpr (limbEquiv_zero T₀ k w.1 w.2).symm, ρ.map_root] }⟩⟩
      rw [h0, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      rw [show (Finset.univ.filter fun w : W => x w ∉ B) ∪ (Finset.univ.filter fun w : W => x w ∈ B) = Finset.univ by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (em _).symm]
      exact Finset.card_univ
    have hbij : (S_bad.filter fun T => labCoreKey T k = labCoreKey T₀ k).card =
        (Finset.univ.filter fun x : W → A => 2 * N0Count (mkT x) k < Fintype.card W).card := by
      symm
      refine Finset.card_bij (fun x _ => mkT x) ?_ (fun _ _ _ _ h => hmkT_inj h) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hm_mem := hmkT_mem x
        rw [Finset.mem_filter] at hm_mem ⊢
        refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm_mem.1).1,
          (Finset.mem_filter.mp hm_mem.1).2, ?_⟩, hm_mem.2⟩
        rw [mCount, replaceLimbs_hLimbEdges hn hT₀ (hvalid x)]
        simpa [W] using hx
      · intro T hT
        have hTm : T ∈ S_m.filter fun T => labCoreKey T k = labCoreKey T₀ k := by
          rw [Finset.mem_filter] at hT ⊢; exact ⟨hbad_sub hT.1, hT.2⟩
        obtain ⟨x, rfl⟩ := hmkT_surj T hTm
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hlt : 2 * N0Count (mkT x) k < mCount (mkT x) k :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2.2
        rw [mCount, replaceLimbs_hLimbEdges hn hT₀ (hvalid x)] at hlt
        simpa [W] using hlt
    rw [hcard_m]
    refine le_trans ?_ (prod_markov_bound B k hW_pos hA_pos hB_le)
    refine Nat.mul_le_mul_left _ ?_
    rw [hbij]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hsum := hN0_eq x
    have hle_B : Fintype.card W ≤ 2 * (Finset.univ.filter fun w : W => x w ∈ B).card := by omega
    refine le_trans hle_B (Nat.mul_le_mul_left 2 (le_of_eq (congrArg Finset.card ?_)))
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc (k + 1) * S_bad.card
      = ∑ κ ∈ Keys, (k + 1) * (S_bad.filter fun T => labCoreKey T k = κ).card := by
        rw [hpart_bad, Finset.mul_sum]
    _ ≤ ∑ κ ∈ Keys, (S_m.filter fun T => labCoreKey T k = κ).card := Finset.sum_le_sum hfiber
    _ = S_m.card := hpart_m.symm
    _ ≤ (trees n).card := Finset.card_le_card (Finset.filter_subset _ _)

end LabelledFiberBound


/-! ### Part F2: Second-Moment Bound on `N_0 = 0` and Labelled Lower Bound on `Q` -/

section LabelledZeroBound

/-- Cayley's formula on an arbitrary finite type `α` of cardinality at least 1. -/
lemma card_trees_fintype {α : Type*} [Fintype α] [DecidableEq α] (h : 1 ≤ Fintype.card α) :
    (Finset.univ.filter fun G : SimpleGraph α => G.IsTree).card =
      (Fintype.card α) ^ (Fintype.card α - 2) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← card_trees h]
  unfold trees
  refine Finset.card_bij
    (fun G _ => ({
      Adj := fun a b => G.Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ hab => hab.symm⟩
      loopless := ⟨fun _ ha => G.loopless.irrefl _ ha⟩ } : SimpleGraph (Fin (Fintype.card α))))
    ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    exact isTree_of_iso { toEquiv := e, map_rel_iff' := fun {_ _} => by simp } hG
  · intro G₁ _ G₂ _ heq
    ext a b
    have h1 := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (e a)) (e b)
    simpa using h1
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
    let G : SimpleGraph α :=
      { Adj := fun a b => H.Adj (e a) (e b)
        symm := ⟨fun _ _ hab => hab.symm⟩
        loopless := ⟨fun _ ha => H.loopless.irrefl _ ha⟩ }
    refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact isTree_of_iso { toEquiv := e.symm, map_rel_iff' := fun {_ _} => by simp [G] } hH
    · ext a b; simp [G]

/-- In a tree `T` with edge `u ~ v`, the only edge crossing from `branch T u v` to its complement
    is `v ~ u`. -/
lemma edge_across_branch_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (huv : T.Adj u v) (ha : a ∈ branch T u v) (hb : b ∉ branch T u v)
    (hab : T.Adj a b) : a = v ∧ b = u := by
  by_contra hne
  have hne_edge : s(a, b) ≠ s(u, v) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_mem_branch_self_fst hT huv ha
    · exact hne ⟨rfl, rfl⟩
  have hdel : (T.deleteEdges {s(u, v)}).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hab, by simpa using hne_edge⟩
  rw [mem_branch_iff] at ha hb
  exact hb (ha.trans hdel.reachable)

/-- Any induced subgraph obtained by removing a family of branches of a tree (leaving a nonempty
    complement) is again a tree. -/
lemma induce_compl_branches_isTree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset (V × V)) (hF : ∀ e ∈ F, T.Adj e.1 e.2)
    (S : Set V) (hS_def : ∀ x, x ∈ S ↔ ∀ e ∈ F, x ∉ branch T e.1 e.2)
    (hS_ne : S.Nonempty) :
    (T.induce S).IsTree := by
  have : Nonempty S := let ⟨x, hx⟩ := hS_ne; ⟨⟨x, hx⟩⟩
  refine ⟨?_, ?_⟩
  · refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    let w := (hT.existsUnique_path x y).choose
    have hw : w.IsPath := (hT.existsUnique_path x y).choose_spec.1
    have hmem : ∀ z ∈ w.support, z ∈ S := by
      intro z hz
      rw [hS_def]
      intro e he hz_br
      have hadj : T.Adj e.1 e.2 := hF e he
      have hx_nb : x ∉ branch T e.1 e.2 := (hS_def x).mp hx e he
      have hy_nb : y ∉ branch T e.1 e.2 := (hS_def y).mp hy e he
      have hx_sw : x ∈ branch T e.2 e.1 := (mem_branch_or_swap hT hadj x).resolve_left hx_nb
      have hy_sw : y ∈ branch T e.2 e.1 := (mem_branch_or_swap hT hadj y).resolve_left hy_nb
      rw [mem_branch_iff] at hx_sw hy_sw
      obtain ⟨w'⟩ := hx_sw.symm.trans hy_sw
      let p := w'.toPath
      have hp_path : (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(e.2, e.1)}))).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact p.2.support_nodup.map (fun _ _ h => h)
      have heq : w = p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(e.2, e.1)})) := by
        have huniq := (hT.existsUnique_path x y).choose_spec.2
        rw [huniq w hw, huniq _ hp_path]
      rw [heq, SimpleGraph.Walk.support_map] at hz
      simp only [List.mem_map] at hz
      obtain ⟨z', hz'_mem, rfl⟩ := hz
      have hz'_sw : z' ∈ branch T e.2 e.1 := by
        rw [mem_branch_iff]
        exact hx_sw.trans (p.1.takeUntil z' hz'_mem).reachable
      exact Finset.disjoint_left.mp (disjoint_branch_swap hT hadj) hz_br hz'_sw
    suffices ∀ {a b : V} (w' : T.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
        (∀ z ∈ w'.support, z ∈ S) → (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ by
      exact this w hx hy hmem
    intro a b w'
    induction w' with
    | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab w'' ih =>
      intro ha hc hall
      have hb : b ∈ S := hall b (by simp)
      have hab' : (T.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hab'.reachable.trans (ih hb hc fun z hz => hall z (by simp [hz]))
  · intro v c hc
    exact hT.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := T) S).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := T) S).injective)

/-- Graph formed by attaching `m` disjoint copies of `gadget k 0` (placed via `f : Fin m × Fin d ↪ Fin n`)
    at attachment vertices `u r ∉ Set.range f` onto a remainder graph `T_rem` on `(Set.range f)ᶜ`. -/
def attachK {n : ℕ} (k m : ℕ)
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f }) : SimpleGraph (Fin n) where
  Adj a b :=
    (∃ (r : Fin m) (i j : Fin (2 * k + 4)), a = f (r, i) ∧ b = f (r, j) ∧
      (gadget k ⟨0, Nat.succ_pos k⟩).Adj i j) ∨
    (∃ (ha : a ∉ Set.range f) (hb : b ∉ Set.range f), T_rem.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (∃ r : Fin m, (a = (u r).1 ∧ b = f (r, ⟨0, by omega⟩)) ∨
      (a = f (r, ⟨0, by omega⟩) ∧ b = (u r).1))
  symm := ⟨by
    intro a b h
    rcases h with ⟨r, i, j, rfl, rfl, hij⟩ | ⟨ha, hb, hab⟩ | ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨r, j, i, rfl, rfl, hij.symm⟩
    · exact Or.inr (Or.inl ⟨hb, ha, hab.symm⟩)
    · exact Or.inr (Or.inr ⟨r, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨r, Or.inl ⟨rfl, rfl⟩⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨r, i, j, rfl, heq, hij⟩ | ⟨ha, _, haa⟩ | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hij' : i = j := congrArg Prod.snd (f.injective heq)
      subst hij'
      exact (gadget k ⟨0, Nat.succ_pos k⟩).loopless.irrefl i hij
    · exact T_rem.loopless.irrefl ⟨a, ha⟩ haa
    · exact (u r).2 ⟨(r, ⟨0, by omega⟩), h2.symm.trans h1⟩
    · exact (u r).2 ⟨(r, ⟨0, by omega⟩), h1.symm.trans h2⟩⟩

lemma attachK_adj_gadget {n k m : ℕ}
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f })
    (r : Fin m) (i j : Fin (2 * k + 4)) :
    (attachK k m f u T_rem).Adj (f (r, i)) (f (r, j)) ↔
      (gadget k ⟨0, Nat.succ_pos k⟩).Adj i j := by
  constructor
  · rintro (⟨r', i', j', h1, h2, hij⟩ | ⟨ha, _, _⟩ | ⟨r', ⟨h1, _⟩ | ⟨_, h2⟩⟩)
    · have hp1 := f.injective h1
      have hp2 := f.injective h2
      cases congrArg Prod.fst hp1
      cases congrArg Prod.snd hp1
      cases congrArg Prod.snd hp2
      exact hij
    · exact absurd ⟨(r, i), rfl⟩ ha
    · exact absurd ⟨(r, i), h1⟩ (u r').2
    · exact absurd ⟨(r, j), h2⟩ (u r').2
  · intro hij
    exact Or.inl ⟨r, i, j, rfl, rfl, hij⟩

lemma attachK_adj_rem {n k m : ℕ}
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f })
    (a b : { x : Fin n // x ∉ Set.range f }) :
    (attachK k m f u T_rem).Adj a.1 b.1 ↔ T_rem.Adj a b := by
  constructor
  · rintro (⟨r, i, _, h1, _, _⟩ | ⟨_, _, hab⟩ | ⟨r, ⟨_, h2⟩ | ⟨h1, _⟩⟩)
    · exact absurd ⟨(r, i), h1.symm⟩ a.2
    · exact hab
    · exact absurd ⟨(r, ⟨0, by omega⟩), h2.symm⟩ b.2
    · exact absurd ⟨(r, ⟨0, by omega⟩), h1.symm⟩ a.2
  · intro hab
    exact Or.inr (Or.inl ⟨a.2, b.2, hab⟩)

lemma attachK_connected {n k m : ℕ}
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f })
    (hT_rem : T_rem.IsTree)
    (hrem_ne : Nonempty { x : Fin n // x ∉ Set.range f }) :
    (attachK k m f u T_rem).Connected := by
  obtain ⟨r₀⟩ := hrem_ne
  have : Nonempty (Fin n) := ⟨r₀.1⟩
  have hreach_rem : ∀ a : { x : Fin n // x ∉ Set.range f },
      (attachK k m f u T_rem).Reachable a.1 r₀.1 := by
    intro a
    obtain ⟨w⟩ := hT_rem.connected a r₀
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact ((attachK_adj_rem f u T_rem x y).mpr hxy).reachable.trans ih
  have hreach_gad : ∀ (r : Fin m) (i : Fin (2 * k + 4)),
      (attachK k m f u T_rem).Reachable (f (r, i)) (f (r, ⟨0, by omega⟩)) := by
    intro r i
    obtain ⟨w⟩ := (gadget_isTree k ⟨0, Nat.succ_pos k⟩).connected i ⟨0, by omega⟩
    suffices ∀ {a b : Fin (2 * k + 4)}, (gadget k ⟨0, Nat.succ_pos k⟩).Walk a b →
        (attachK k m f u T_rem).Reachable (f (r, a)) (f (r, b)) by
      exact this w
    intro a b w'
    induction w' with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact ((attachK_adj_gadget f u T_rem r x y).mpr hxy).reachable.trans ih
  have hreach_all : ∀ x : Fin n, (attachK k m f u T_rem).Reachable x r₀.1 := by
    intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨⟨r, i⟩, rfl⟩ := hx
      have hbr : (attachK k m f u T_rem).Adj (f (r, ⟨0, by omega⟩)) (u r).1 :=
        Or.inr (Or.inr ⟨r, Or.inr ⟨rfl, rfl⟩⟩)
      exact (hreach_gad r i).trans (hbr.reachable.trans (hreach_rem (u r)))
    · exact hreach_rem ⟨x, hx⟩
  exact SimpleGraph.Connected.mk fun a b => (hreach_all a).trans (hreach_all b).symm

lemma card_compl_range_embedding {n m d : ℕ} (f : Fin m × Fin d ↪ Fin n) :
    Fintype.card { x : Fin n // x ∉ Set.range f } = n - m * d := by
  have h1 : Fintype.card { x : Fin n // x ∉ Set.range f } =
      (Finset.univ \ Finset.univ.image f).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x _
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
      rintro ⟨p, hp⟩
      exact x.2 ⟨p, hp⟩
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hx
      exact ⟨⟨x, fun ⟨p, hp⟩ => hx p hp⟩, Finset.mem_univ _, rfl⟩
  rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]

lemma attachK_isTree {n k m : ℕ} (hmd : m * (2 * k + 4) + 1 ≤ n)
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f })
    (hT_rem : T_rem.IsTree) :
    (attachK k m f u T_rem).IsTree := by
  have hcard_rem : Fintype.card { x : Fin n // x ∉ Set.range f } = n - m * (2 * k + 4) :=
    card_compl_range_embedding f
  have hrem_ne : Nonempty { x : Fin n // x ∉ Set.range f } := by
    rw [← Fintype.card_pos_iff]; omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨attachK_connected f u T_rem hT_rem hrem_ne, ?_⟩
  let E_gad : Fin m → Finset (Sym2 (Fin n)) := fun r =>
    (gadget k ⟨0, Nat.succ_pos k⟩).edgeFinset.image (Sym2.map fun i => f (r, i))
  let E_rem : Finset (Sym2 (Fin n)) := T_rem.edgeFinset.image (Sym2.map Subtype.val)
  let E_br : Finset (Sym2 (Fin n)) := Finset.univ.image fun r : Fin m => s((u r).1, f (r, ⟨0, by omega⟩))
  have hE_eq : (attachK k m f u T_rem).edgeFinset =
      (Finset.univ.biUnion E_gad) ∪ (E_rem ∪ E_br) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, E_gad, E_rem, E_br]
      constructor
      · rintro (⟨r, i, j, rfl, rfl, hij⟩ | ⟨ha, hb, hab⟩ | ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact Or.inl ⟨r, s(i, j), hij, by simp [Sym2.map_mk]⟩
        · exact Or.inr (Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, by simp [Sym2.map_mk]⟩)
        · exact Or.inr (Or.inr ⟨r, rfl⟩)
        · exact Or.inr (Or.inr ⟨r, Sym2.eq_swap⟩)
      · rintro (⟨r, e', he', hmap⟩ | ⟨e', he', hmap⟩ | ⟨r, heq⟩)
        · induction e' using Sym2.ind with
          | _ i j =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨r, i, j, rfl, rfl, he'⟩
            · exact Or.inl ⟨r, j, i, rfl, rfl, he'.symm⟩
        · induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨x.2, y.2, he'⟩)
            · exact Or.inr (Or.inl ⟨y.2, x.2, he'.symm⟩)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨r, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨r, Or.inr ⟨rfl, rfl⟩⟩)
  have hdisj_gad : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) E_gad := by
    intro r₁ _ r₂ _ hne
    change Disjoint (E_gad r₁) (E_gad r₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E_gad, Finset.mem_image] at he₁ he₂
    obtain ⟨e₁, _, rfl⟩ := he₁
    obtain ⟨e₂, _, hmap⟩ := he₂
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hne (congrArg Prod.fst (f.injective h1)).symm
  have hdisj_12 : Disjoint (Finset.univ.biUnion E_gad) (E_rem ∪ E_br) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E_gad, Finset.mem_image] at he1
    obtain ⟨r, e₁, _, rfl⟩ := he1
    induction e₁ using Sym2.ind with
    | _ i j =>
      simp only [Finset.mem_union, E_rem, E_br, Finset.mem_image, Finset.mem_univ, true_and] at he2
      rcases he2 with ⟨e₂, _, hmap⟩ | ⟨r', heq⟩
      · induction e₂ using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact x.2 ⟨(r, i), h1.symm⟩
          · exact x.2 ⟨(r, j), h1.symm⟩
      · simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (u r').2 ⟨(r, i), h1.symm⟩
        · exact (u r').2 ⟨(r, j), h1.symm⟩
  have hdisj_rem_br : Disjoint E_rem E_br := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E_rem, E_br, Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
    obtain ⟨e₁, _, rfl⟩ := he1
    obtain ⟨r', heq⟩ := he2
    induction e₁ using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact y.2 ⟨(r', ⟨0, by omega⟩), h2⟩
      · exact x.2 ⟨(r', ⟨0, by omega⟩), h2⟩
  have hcard_gad : ∀ r : Fin m, (E_gad r).card = 2 * k + 3 := by
    intro r
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun i j h => congrArg Prod.snd (f.injective h))]
    have hgt := (gadget_isTree k ⟨0, Nat.succ_pos k⟩).card_edgeFinset
    rw [Fintype.card_fin] at hgt
    omega
  have hcard_E_rem : E_rem.card = n - m * (2 * k + 4) - 1 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have hrt := hT_rem.card_edgeFinset
    omega
  have hcard_E_br : E_br.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact congrArg Prod.fst (f.injective h2)
      · exact absurd ⟨(r₂, ⟨0, by omega⟩), h1.symm⟩ (u r₁).2
  have hcard_total : (attachK k m f u T_rem).edgeFinset.card + 1 = Fintype.card (Fin n) := by
    rw [hE_eq, Finset.card_union_of_disjoint hdisj_12,
        Finset.card_union_of_disjoint hdisj_rem_br,
        Finset.card_biUnion hdisj_gad]
    simp only [hcard_gad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      hcard_E_rem, hcard_E_br]
    have hmul_eq : m * (2 * k + 4) = m * (2 * k + 3) + m := by ring
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa [SimpleGraph.edgeFinset] using hcard_total

lemma attachK_branch {n k m : ℕ}
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f })
    (r : Fin m) :
    branch (attachK k m f u T_rem) (u r).1 (f (r, ⟨0, by omega⟩)) =
      Finset.univ.image (fun i : Fin (2 * k + 4) => f (r, i)) := by
  ext x
  rw [mem_branch_iff, Finset.mem_image]
  constructor
  · rintro ⟨w⟩
    suffices ∀ {a b : Fin n} (w' : ((attachK k m f u T_rem).deleteEdges {s((u r).1, f (r, ⟨0, by omega⟩))}).Walk a b),
        (∃ i : Fin (2 * k + 4), a = f (r, i)) → ∃ j : Fin (2 * k + 4), b = f (r, j) by
      obtain ⟨j, rfl⟩ := this w ⟨⟨0, by omega⟩, rfl⟩
      exact ⟨j, Finset.mem_univ _, rfl⟩
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro ⟨i, rfl⟩
      apply ih
      rw [SimpleGraph.deleteEdges_adj] at hab
      rcases hab.1 with ⟨r', i', j', h1, rfl, _⟩ | ⟨ha, _, _⟩ | ⟨r', ⟨h1, _⟩ | ⟨h1, rfl⟩⟩
      · have hr' : r = r' := congrArg Prod.fst (f.injective h1)
        subst hr'
        exact ⟨j', rfl⟩
      · exact absurd ⟨(r, i), rfl⟩ ha
      · exact absurd ⟨(r, i), h1⟩ (u r').2
      · have hp := f.injective h1
        cases congrArg Prod.fst hp
        cases congrArg Prod.snd hp
        exact absurd (by simp [Sym2.eq_swap]) hab.2
  · rintro ⟨i, _, rfl⟩
    obtain ⟨w⟩ := (gadget_isTree k ⟨0, Nat.succ_pos k⟩).connected ⟨0, by omega⟩ i
    suffices ∀ {a b : Fin (2 * k + 4)}, (gadget k ⟨0, Nat.succ_pos k⟩).Walk a b →
        ((attachK k m f u T_rem).deleteEdges {s((u r).1, f (r, ⟨0, by omega⟩))}).Reachable
          (f (r, a)) (f (r, b)) by
      exact this w
    intro a b w'
    induction w' with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hadj : ((attachK k m f u T_rem).deleteEdges {s((u r).1, f (r, ⟨0, by omega⟩))}).Adj
          (f (r, a)) (f (r, b)) := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨(attachK_adj_gadget f u T_rem r a b).mpr hab, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
        exact ⟨fun ⟨h1, _⟩ => (u r).2 ⟨(r, a), h1⟩, fun ⟨_, h2⟩ => (u r).2 ⟨(r, b), h2⟩⟩
      exact hadj.reachable.trans ih

lemma attachK_mem_h0LimbEdges {n k m : ℕ}
    (f : Fin m × Fin (2 * k + 4) ↪ Fin n)
    (u : Fin m → { x : Fin n // x ∉ Set.range f })
    (T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f })
    (r : Fin m) :
    ((u r).1, f (r, ⟨0, by omega⟩)) ∈ h0LimbEdges (attachK k m f u T_rem) k := by
  rw [mem_h0LimbEdges_iff]
  have hbr := attachK_branch f u T_rem r
  refine ⟨⟨Or.inr (Or.inr ⟨r, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩, ?_⟩
  · rw [hbr, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd (f.injective h))]
    simp
  · let e_eq : Fin (2 * k + 4) ≃ (branch (attachK k m f u T_rem) (u r).1 (f (r, ⟨0, by omega⟩)) : Set (Fin n)) :=
      Equiv.ofBijective
        (fun i => ⟨f (r, i), by rw [hbr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ⟨fun i j h => congrArg Prod.snd (f.injective (congrArg Subtype.val h)),
         fun ⟨x, hx⟩ => by
           rw [Finset.mem_coe, hbr, Finset.mem_image] at hx
           obtain ⟨i, _, rfl⟩ := hx
           exact ⟨i, rfl⟩⟩
    refine ⟨{
      toIso :=
        { toEquiv := e_eq.symm
          map_rel_iff' := fun {a b} => by
            obtain ⟨i, rfl⟩ := e_eq.surjective a
            obtain ⟨j, rfl⟩ := e_eq.surjective b
            simp only [Equiv.symm_apply_apply]
            exact (attachK_adj_gadget f u T_rem r i j).symm }
      map_root := by
        change e_eq.symm ⟨f (r, ⟨0, by omega⟩), _⟩ = ⟨0, by omega⟩
        exact e_eq.symm_apply_eq.mpr rfl }⟩

/-- Factorial moment formula for `N0Count T k`:
    for `2 * (2 * k + 4) < n` and `m * (2 * k + 4) + 2 ≤ n`,
    `∑ T ∈ trees n, (N0Count T k).descFactorial m =
       n.descFactorial (m * (2 * k + 4)) * (n - m * (2 * k + 4)) ^ (n - m * (2 * k + 4) + m - 2)`. -/
theorem sum_descFactorial_N0Count {n k m : ℕ}
    (hn : 2 * (2 * k + 4) < n) (hmd : m * (2 * k + 4) + 2 ≤ n) :
    (∑ T ∈ trees n, (N0Count T k).descFactorial m) =
      n.descFactorial (m * (2 * k + 4)) *
        (n - m * (2 * k + 4)) ^ (n - m * (2 * k + 4) + m - 2) := by
  let d := 2 * k + 4
  have hmd' : m * d + 2 ≤ n := hmd
  let LHS := Σ T : TreeType n, (Fin m ↪ { e : Fin n × Fin n // e ∈ h0LimbEdges T.1 k })
  let RHS := Σ f : Fin m × Fin d ↪ Fin n,
    (Fin m → { x : Fin n // x ∉ Set.range f }) ×
    { T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f } // T_rem.IsTree }
  have hLHS : Fintype.card LHS = ∑ T ∈ trees n, (N0Count T k).descFactorial m := by
    rw [Fintype.card_sigma]
    have h1 : ∀ T : TreeType n,
        Fintype.card (Fin m ↪ { e : Fin n × Fin n // e ∈ h0LimbEdges T.1 k }) =
          (N0Count T.1 k).descFactorial m := by
      intro T
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]; rfl
    simp_rw [h1]
    refine Finset.sum_bij (fun T _ => T.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩
    · intro T₁ _ T₂ _ h; exact Subtype.ext h
    · intro G hG
      exact ⟨⟨G, (Finset.mem_filter.mp hG).2⟩, Finset.mem_univ _, rfl⟩
  have hRHS : Fintype.card RHS =
      n.descFactorial (m * d) * (n - m * d) ^ (n - m * d + m - 2) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ f : Fin m × Fin d ↪ Fin n,
        Fintype.card ((Fin m → { x : Fin n // x ∉ Set.range f }) ×
          { T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f } // T_rem.IsTree }) =
          (n - m * d) ^ (n - m * d + m - 2) := by
      intro f
      have hcard_rem : Fintype.card { x : Fin n // x ∉ Set.range f } = n - m * d :=
        card_compl_range_embedding f
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hcard_rem]
      have htrees : Fintype.card { T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f } // T_rem.IsTree } =
          (n - m * d) ^ (n - m * d - 2) := by
        rw [Fintype.card_subtype, card_trees_fintype (by rw [hcard_rem]; omega), hcard_rem]
      rw [htrees, ← pow_add]
      congr 1; omega
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin]
  rw [← hLHS, ← hRHS]
  let Φ : RHS → LHS := fun ⟨f, u, ⟨T_rem, hT_rem⟩⟩ =>
    ⟨⟨attachK k m f u T_rem, attachK_isTree (by omega) f u T_rem hT_rem⟩,
     ⟨fun r => ⟨((u r).1, f (r, ⟨0, by omega⟩)), attachK_mem_h0LimbEdges f u T_rem r⟩,
      fun r₁ r₂ h => congrArg Prod.fst (f.injective (congrArg Prod.snd (congrArg Subtype.val h)))⟩⟩
  symm
  refine Fintype.card_of_bijective (f := Φ) ⟨?_, ?_⟩
  · -- Injectivity of Φ
    rintro ⟨f₁, u₁, ⟨T₁, hT₁⟩⟩ ⟨f₂, u₂, ⟨T₂, hT₂⟩⟩ hΦ
    have hT_eq : attachK k m f₁ u₁ T₁ = attachK k m f₂ u₂ T₂ := by
      have := congrArg (fun x : LHS => x.1.1) hΦ
      exact this
    have he_eq : ∀ r : Fin m, ((u₁ r).1, f₁ (r, ⟨0, by omega⟩)) = ((u₂ r).1, f₂ (r, ⟨0, by omega⟩)) := by
      intro r
      have hval : (fun x : LHS => (x.2 r).1) (Φ ⟨f₁, u₁, ⟨T₁, hT₁⟩⟩) =
          (fun x : LHS => (x.2 r).1) (Φ ⟨f₂, u₂, ⟨T₂, hT₂⟩⟩) := by rw [hΦ]
      exact hval
    have hf_eq : f₁ = f₂ := by
      ext ⟨r, i⟩
      have hu_r : (u₁ r).1 = (u₂ r).1 := congrArg Prod.fst (he_eq r)
      have hf_r : f₁ (r, ⟨0, by omega⟩) = f₂ (r, ⟨0, by omega⟩) := congrArg Prod.snd (he_eq r)
      have hbr : Finset.univ.image (fun j : Fin d => f₁ (r, j)) =
          Finset.univ.image (fun j : Fin d => f₂ (r, j)) := by
        rw [← attachK_branch f₁ u₁ T₁ r, ← attachK_branch f₂ u₂ T₂ r, hT_eq, hu_r, hf_r]
      have hsurj : ∀ j : Fin d, ∃ j' : Fin d, f₂ (r, j') = f₁ (r, j) := by
        intro j
        have hmem : f₁ (r, j) ∈ Finset.univ.image (fun j' : Fin d => f₂ (r, j')) := by
          rw [← hbr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
        exact ⟨j', hj'⟩
      let σ_fun : Fin d → Fin d := fun j => (hsurj j).choose
      have hσ_spec : ∀ j : Fin d, f₂ (r, σ_fun j) = f₁ (r, j) := fun j => (hsurj j).choose_spec
      have hσ_inj : Function.Injective σ_fun := by
        intro j₁ j₂ h
        have h1 : f₁ (r, j₁) = f₁ (r, j₂) := by rw [← hσ_spec j₁, ← hσ_spec j₂, h]
        exact congrArg Prod.snd (f₁.injective h1)
      let ρ : RootedIso (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩
          (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩ :=
        { toIso :=
            { toEquiv := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
              map_rel_iff' := fun {a b} => by
                change (gadget k ⟨0, Nat.succ_pos k⟩).Adj (σ_fun a) (σ_fun b) ↔
                  (gadget k ⟨0, Nat.succ_pos k⟩).Adj a b
                rw [← attachK_adj_gadget f₂ u₂ T₂ r (σ_fun a) (σ_fun b), hσ_spec a, hσ_spec b,
                    ← hT_eq, attachK_adj_gadget f₁ u₁ T₁ r a b] }
          map_root := by
            change σ_fun ⟨0, by omega⟩ = ⟨0, by omega⟩
            have h0 : f₂ (r, σ_fun ⟨0, by omega⟩) = f₂ (r, ⟨0, by omega⟩) := by
              rw [hσ_spec, hf_r]
            exact congrArg Prod.snd (f₂.injective h0) }
      have hid := gadget0_rootedAut_eq_id ρ
      have hσi : σ_fun i = i := by
        have := congrArg (fun φ : gadget k ⟨0, Nat.succ_pos k⟩ ≃g _ => φ i) hid
        exact this
      rw [← hσ_spec i, hσi]
    subst hf_eq
    have hu_eq : u₁ = u₂ := by
      funext r; exact Subtype.ext (congrArg Prod.fst (he_eq r))
    subst hu_eq
    have hTrem_eq : T₁ = T₂ := by
      ext a b
      rw [← attachK_adj_rem f₁ u₁ T₁ a b, ← attachK_adj_rem f₁ u₁ T₂ a b, hT_eq]
    subst hTrem_eq
    rfl
  · -- Surjectivity of Φ
    rintro ⟨⟨T, hT⟩, e_emb⟩
    have he_h0 : ∀ r : Fin m, IsGadgetLimbEdge T k ⟨0, Nat.succ_pos k⟩ (e_emb r).1.1 (e_emb r).1.2 :=
      fun r => mem_h0LimbEdges_iff.mp (e_emb r).2
    have he_h : ∀ r : Fin m, (e_emb r).1 ∈ hLimbEdges T k :=
      fun r => mem_hLimbEdges_iff.mpr ⟨⟨0, Nat.succ_pos k⟩, he_h0 r⟩
    let ρ : ∀ r : Fin m,
        RootedIso (T.induce (branch T (e_emb r).1.1 (e_emb r).1.2 : Set (Fin n)))
          ⟨(e_emb r).1.2, mem_branch_self T _ _⟩
          (gadget k ⟨0, Nat.succ_pos k⟩) ⟨0, by omega⟩ :=
      fun r => (he_h0 r).2.some
    let f_fun : Fin m × Fin d → Fin n := fun p => ((ρ p.1).toIso.symm p.2).1
    have hf_mem : ∀ r i, f_fun (r, i) ∈ branch T (e_emb r).1.1 (e_emb r).1.2 :=
      fun r i => ((ρ r).toIso.symm i).2
    have hf_inj : Function.Injective f_fun := by
      rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
      have hr : r₁ = r₂ := by
        by_contra hne
        have he_ne : (e_emb r₁).1 ≠ (e_emb r₂).1 := fun h => hne (e_emb.injective (Subtype.ext h))
        have hdisj := hLimbEdges_disjoint hn hT (he_h r₁) (he_h r₂) he_ne
        exact Finset.disjoint_left.mp hdisj.1 (hf_mem r₁ i₁) (heq ▸ hf_mem r₂ i₂)
      subst hr
      have hi : i₁ = i₂ := (ρ r₁).toIso.symm.injective (Subtype.ext heq)
      exact Prod.ext rfl hi
    let f : Fin m × Fin d ↪ Fin n := ⟨f_fun, hf_inj⟩
    have hrange_f : ∀ x : Fin n, x ∈ Set.range f ↔ ∃ r : Fin m, x ∈ branch T (e_emb r).1.1 (e_emb r).1.2 := by
      intro x
      constructor
      · rintro ⟨⟨r, i⟩, rfl⟩; exact ⟨r, hf_mem r i⟩
      · rintro ⟨r, hx⟩
        refine ⟨(r, (ρ r).toIso ⟨x, hx⟩), ?_⟩
        change ((ρ r).toIso.symm ((ρ r).toIso ⟨x, hx⟩)).1 = x
        rw [(ρ r).toIso.symm_apply_apply]
    have hf_zero : ∀ r : Fin m, f (r, ⟨0, by omega⟩) = (e_emb r).1.2 := by
      intro r
      change ((ρ r).toIso.symm ⟨0, by omega⟩).1 = (e_emb r).1.2
      rw [(ρ r).toIso.symm_apply_eq.mpr (ρ r).map_root.symm]
    let u : Fin m → { x : Fin n // x ∉ Set.range f } := fun r =>
      ⟨(e_emb r).1.1, by
        rw [hrange_f]
        rintro ⟨r', hr'⟩
        have hc := fst_mem_coreVerts hn hT (he_h r)
        exact (mem_coreVerts_iff.mp hc) (e_emb r').1 (he_h r') hr'⟩
    have hcard_rem : Fintype.card { x : Fin n // x ∉ Set.range f } = n - m * d :=
      card_compl_range_embedding f
    have hrem_ne : (Set.range f)ᶜ.Nonempty := by
      have hpos : 0 < Fintype.card { x : Fin n // x ∉ Set.range f } := by omega
      obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨x, hx⟩
    let T_rem : SimpleGraph { x : Fin n // x ∉ Set.range f } := T.induce (Set.range f)ᶜ
    have hT_rem : T_rem.IsTree :=
      induce_compl_branches_isTree hT (Finset.univ.image fun r : Fin m => (e_emb r).1)
        (fun e he => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
          exact hLimbEdges_adj (he_h r))
        (Set.range f)ᶜ
        (fun x => by
          simp only [Set.mem_compl_iff, hrange_f, not_exists, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun h e ⟨r, hr⟩ => hr ▸ h r, fun h r => h _ ⟨r, rfl⟩⟩)
        hrem_ne
    have hT_eq : attachK k m f u T_rem = T := by
      ext a b
      by_cases ha : a ∈ Set.range f <;> by_cases hb : b ∈ Set.range f
      · obtain ⟨⟨r₁, i₁⟩, rfl⟩ := ha
        obtain ⟨⟨r₂, i₂⟩, rfl⟩ := hb
        by_cases hr : r₁ = r₂
        · subst hr
          rw [attachK_adj_gadget]
          have hrel := (ρ r₁).toIso.symm.map_rel_iff (a := i₁) (b := i₂)
          exact hrel.symm
        · constructor
          · rintro (⟨r', i', j', h1, h2, _⟩ | ⟨hna, _, _⟩ | ⟨r', ⟨h1, _⟩ | ⟨_, h2⟩⟩)
            · have hr1 := congrArg Prod.fst (f.injective h1)
              have hr2 := congrArg Prod.fst (f.injective h2)
              exact absurd (hr1.trans hr2.symm) hr
            · exact absurd ⟨(r₁, i₁), rfl⟩ hna
            · exact absurd ⟨(r₁, i₁), h1⟩ (u r').2
            · exact absurd ⟨(r₂, i₂), h2⟩ (u r').2
          · intro hab
            have he_ne : (e_emb r₁).1 ≠ (e_emb r₂).1 := fun h => hr (e_emb.injective (Subtype.ext h))
            have hnb : f (r₂, i₂) ∉ branch T (e_emb r₁).1.1 (e_emb r₁).1.2 :=
              Finset.disjoint_left.mp (hLimbEdges_disjoint hn hT (he_h r₂) (he_h r₁) he_ne.symm).1 (hf_mem r₂ i₂)
            have ⟨_, hb_eq⟩ := edge_across_branch_eq hT (hLimbEdges_adj (he_h r₁)) (hf_mem r₁ i₁) hnb hab
            have hc := fst_mem_coreVerts hn hT (he_h r₁)
            exact absurd (hb_eq ▸ hf_mem r₂ i₂) ((mem_coreVerts_iff.mp hc) (e_emb r₂).1 (he_h r₂))
      · obtain ⟨⟨r, i⟩, rfl⟩ := ha
        constructor
        · rintro (⟨r', _, j', _, h2, _⟩ | ⟨hna, _, _⟩ | ⟨r', ⟨h1, _⟩ | ⟨h1, rfl⟩⟩)
          · exact absurd ⟨(r', j'), h2.symm⟩ hb
          · exact absurd ⟨(r, i), rfl⟩ hna
          · exact absurd ⟨(r, i), h1⟩ (u r').2
          · rw [h1, hf_zero r']; exact (hLimbEdges_adj (he_h r')).symm
        · intro hab
          have hnb : b ∉ branch T (e_emb r).1.1 (e_emb r).1.2 := fun h => hb ((hrange_f b).mpr ⟨r, h⟩)
          have ⟨ha_eq, hb_eq⟩ := edge_across_branch_eq hT (hLimbEdges_adj (he_h r)) (hf_mem r i) hnb hab
          exact Or.inr (Or.inr ⟨r, Or.inr ⟨ha_eq.trans (hf_zero r).symm, hb_eq⟩⟩)
      · obtain ⟨⟨r, i⟩, rfl⟩ := hb
        constructor
        · rintro (⟨r', i', _, h1, _, _⟩ | ⟨_, hnb, _⟩ | ⟨r', ⟨rfl, h2⟩ | ⟨h1, _⟩⟩)
          · exact absurd ⟨(r', i'), h1.symm⟩ ha
          · exact absurd ⟨(r, i), rfl⟩ hnb
          · rw [h2, hf_zero r']; exact hLimbEdges_adj (he_h r')
          · exact absurd ⟨(r', ⟨0, by omega⟩), h1.symm⟩ ha
        · intro hab
          have hna : a ∉ branch T (e_emb r).1.1 (e_emb r).1.2 := fun h => ha ((hrange_f a).mpr ⟨r, h⟩)
          have ⟨hb_eq, ha_eq⟩ := edge_across_branch_eq hT (hLimbEdges_adj (he_h r)) (hf_mem r i) hna hab.symm
          exact Or.inr (Or.inr ⟨r, Or.inl ⟨ha_eq, hb_eq.trans (hf_zero r).symm⟩⟩)
      · exact attachK_adj_rem f u T_rem ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨⟨f, u, ⟨T_rem, hT_rem⟩⟩, ?_⟩
    have hLHS_ext' : ∀ (a b : LHS), a.1.1 = b.1.1 → (∀ r : Fin m, (a.2 r).1 = (b.2 r).1) → a = b := by
      rintro ⟨⟨T₁, hT₁⟩, e₁⟩ ⟨⟨T₂, hT₂⟩, e₂⟩ hTeq heq
      subst hTeq
      congr 1
      apply Function.Embedding.ext
      intro r
      exact Subtype.ext (heq r)
    exact hLHS_ext' _ _ hT_eq fun r => Prod.ext rfl (hf_zero r)

/-! #### Algebraic Paley-Zygmund Bound -/

lemma descFactorial_add_le_mul (n a b : ℕ) :
    n.descFactorial (a + b) ≤ n.descFactorial a * n.descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hle : n - (a + b) ≤ n - b := by omega
    calc (n - (a + b)) * n.descFactorial (a + b)
        ≤ (n - b) * (n.descFactorial a * n.descFactorial b) :=
          Nat.mul_le_mul hle ih
      _ = n.descFactorial a * ((n - b) * n.descFactorial b) := by ring

lemma pow_le_two_pow_mul_descFactorial {n d : ℕ} (h : 2 * d ≤ n) :
    n ^ d ≤ 2 ^ d * n.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    have h1 : n ≤ 2 * (n - d) := by omega
    have h2 : n ^ d ≤ 2 ^ d * n.descFactorial d := ih (by omega)
    calc n ^ d * n
        ≤ (2 ^ d * n.descFactorial d) * (2 * (n - d)) := Nat.mul_le_mul h2 h1
      _ = 2 ^ d * 2 * ((n - d) * n.descFactorial d) := by ring

lemma bernoulli_sub_le_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

/-- For each `k`, the labelled probability that a random tree has `N_0(T) = 0` is at most
    `1 / (k + 1)` for all sufficiently large `n`. -/
lemma descFactorial_pos_of_le {n d : ℕ} (h : d ≤ n) : 0 < n.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.descFactorial_succ]; exact Nat.mul_pos (by omega) (ih (by omega))

theorem probLabelled_N0_zero_le (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 2 * (2 * k + 4) < n ∧
      probLabelled n (fun T => N0Count T k = 0) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
  let d := 2 * k + 4
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 * ((k : ℝ) + 1) * (2 : ℝ) ^ d * Real.exp (d : ℝ))
  let N₁ := max (2 * d + 2) ((2 * d - 2) * d * (4 * (k + 1)))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : 2 * d + 2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_bern : (2 * d - 2) * d * (4 * (k + 1)) ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h2d_lt : 2 * d < n := by omega
  refine ⟨h2d_lt, ?_⟩
  -- Compute L, S1, S2
  let L : ℝ := ((trees n).card : ℝ)
  let S1 : ℝ := ∑ T ∈ trees n, (N0Count T k : ℝ)
  let S2 : ℝ := ∑ T ∈ trees n, (N0Count T k : ℝ) * ((N0Count T k : ℝ) - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_eq : L = (n : ℝ) ^ (n - 2) := by
    simp only [L, card_trees (by omega : 1 ≤ n)]; push_cast; rfl
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hS1_eq : S1 = (n.descFactorial d : ℝ) * ((n - d : ℕ) : ℝ) ^ (n - d - 1) := by
    have hnat := sum_descFactorial_N0Count (n := n) (k := k) (m := 1) h2d_lt (by omega)
    simp only [Nat.descFactorial_one, one_mul] at hnat
    have hcast : (∑ T ∈ trees n, (N0Count T k : ℝ)) =
        ((∑ T ∈ trees n, N0Count T k : ℕ) : ℝ) := by push_cast; rfl
    rw [show S1 = ∑ T ∈ trees n, (N0Count T k : ℝ) from rfl, hcast, hnat]
    have hexp : n - d + 1 - 2 = n - d - 1 := by omega
    rw [hexp]; push_cast; rfl
  have hS2_eq : S2 = (n.descFactorial (2 * d) : ℝ) * ((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d) := by
    have hnat := sum_descFactorial_N0Count (n := n) (k := k) (m := 2) h2d_lt (by omega)
    have hterm : ∀ T : SimpleGraph (Fin n),
        (N0Count T k : ℝ) * ((N0Count T k : ℝ) - 1) = (((N0Count T k).descFactorial 2 : ℕ) : ℝ) := by
      intro T
      have hdesc : (N0Count T k).descFactorial 2 = N0Count T k * (N0Count T k - 1) := by
        simp [Nat.descFactorial_succ, mul_comm]
      rw [hdesc]
      cases hN : N0Count T k with
      | zero => simp
      | succ c => simp [Nat.cast_succ]
    have hcast : S2 = ((∑ T ∈ trees n, (N0Count T k).descFactorial 2 : ℕ) : ℝ) := by
      simp only [S2, hterm]; push_cast; rfl
    rw [hcast, hnat]
    have hexp : n - 2 * d + 2 - 2 = n - 2 * d := by omega
    rw [hexp]; push_cast; rfl
  have hS1_pos : 0 < S1 := by
    rw [hS1_eq]
    have hdf : 0 < n.descFactorial d := descFactorial_pos_of_le (by omega)
    have hnd : 0 < n - d := by omega
    positivity
  -- Inequality (I1): L * S2 ≤ (1 + 1 / (2 * (k + 1))) * S1 ^ 2
  have hI1 : L * S2 ≤ (1 + 1 / (2 * ((k : ℝ) + 1))) * S1 ^ 2 := by
    rw [hL_eq, hS2_eq, hS1_eq]
    have hdf_le : (n.descFactorial (2 * d) : ℝ) ≤ (n.descFactorial d : ℝ) ^ 2 := by
      have hnat : n.descFactorial (2 * d) ≤ n.descFactorial d * n.descFactorial d := by
        rw [two_mul]; exact descFactorial_add_le_mul n d d
      rw [sq]; exact_mod_cast hnat
    have hnd_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
    have hn2d_cast : ((n - 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hprod_le : ((n - 2 * d : ℕ) : ℝ) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) ^ 2 := by
      rw [hnd_cast, hn2d_cast]; nlinarith
    have hpow_le : ((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d) * (n : ℝ) ^ (n - 2 * d) ≤
        ((n - d : ℕ) : ℝ) ^ (2 * (n - 2 * d)) := by
      rw [← mul_pow, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hprod_le (n - 2 * d)
    have hbern_bound : ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ (2 * d - 2) ≤
        1 + 1 / (2 * ((k : ℝ) + 1)) := by
      have hinv : ((n - d : ℕ) : ℝ) / (n : ℝ) = 1 - (d : ℝ) / (n : ℝ) := by
        rw [hnd_cast, sub_div, div_self hn_pos.ne']
      have hbern := bernoulli_sub_le_pow
        (x := (d : ℝ) / (n : ℝ)) (by positivity)
        (by rw [div_le_one hn_pos]; exact_mod_cast (by omega : d ≤ n)) (2 * d - 2)
      rw [← hinv] at hbern
      have hsmall : ((2 * d - 2 : ℕ) : ℝ) * ((d : ℝ) / (n : ℝ)) ≤ 1 / (4 * ((k : ℝ) + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hn_pos (by positivity)]
        have hcast_bern : (((2 * d - 2) * d * (4 * (k + 1)) : ℕ) : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr hn_bern
        push_cast at hcast_bern
        linarith
      have hlb : 1 / (1 + 1 / (2 * ((k : ℝ) + 1))) ≤ (((n - d : ℕ) : ℝ) / (n : ℝ)) ^ (2 * d - 2) := by
        have hden_pos : (0 : ℝ) < 1 + 1 / (2 * ((k : ℝ) + 1)) := by positivity
        calc 1 / (1 + 1 / (2 * ((k : ℝ) + 1)))
            ≤ 1 - 1 / (4 * ((k : ℝ) + 1)) := by
              rw [div_le_iff₀ hden_pos]
              have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have hinv_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk1
              field_simp
              nlinarith
          _ ≤ 1 - ((2 * d - 2 : ℕ) : ℝ) * ((d : ℝ) / (n : ℝ)) := by linarith
          _ ≤ (((n - d : ℕ) : ℝ) / (n : ℝ)) ^ (2 * d - 2) := hbern
      rw [show ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ (2 * d - 2) =
          1 / ((((n - d : ℕ) : ℝ) / (n : ℝ)) ^ (2 * d - 2)) by
        rw [div_pow, div_pow, one_div_div]]
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 1 / (2 * ((k : ℝ) + 1)))).mp hlb
      linarith
    have hexp_n : n - 2 = (2 * d - 2) + (n - 2 * d) := by omega
    have hexp_nd : 2 * (n - d - 1) = (2 * d - 2) + 2 * (n - 2 * d) := by omega
    have hpow_main : (n : ℝ) ^ (n - 2) * ((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d) ≤
        (1 + 1 / (2 * ((k : ℝ) + 1))) * (((n - d : ℕ) : ℝ) ^ (n - d - 1)) ^ 2 := by
      calc (n : ℝ) ^ (n - 2) * ((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d)
          = (n : ℝ) ^ (2 * d - 2) * (((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d) * (n : ℝ) ^ (n - 2 * d)) := by
            rw [hexp_n, pow_add]; ring
        _ ≤ (n : ℝ) ^ (2 * d - 2) * ((n - d : ℕ) : ℝ) ^ (2 * (n - 2 * d)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ (2 * d - 2) * ((n - d : ℕ) : ℝ) ^ (2 * (n - d - 1)) := by
            rw [div_pow, hexp_nd, pow_add]
            field_simp [hnd_pos.ne']
        _ ≤ (1 + 1 / (2 * ((k : ℝ) + 1))) * ((n - d : ℕ) : ℝ) ^ (2 * (n - d - 1)) :=
            mul_le_mul_of_nonneg_right hbern_bound (by positivity)
        _ = (1 + 1 / (2 * ((k : ℝ) + 1))) * (((n - d : ℕ) : ℝ) ^ (n - d - 1)) ^ 2 := by
            rw [mul_comm 2 (n - d - 1), pow_mul]
    calc (n : ℝ) ^ (n - 2) * ((n.descFactorial (2 * d) : ℝ) * ((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d))
        = (n.descFactorial (2 * d) : ℝ) * ((n : ℝ) ^ (n - 2) * ((n - 2 * d : ℕ) : ℝ) ^ (n - 2 * d)) := by ring
      _ ≤ (n.descFactorial d : ℝ) ^ 2 *
            ((1 + 1 / (2 * ((k : ℝ) + 1))) * (((n - d : ℕ) : ℝ) ^ (n - d - 1)) ^ 2) :=
          mul_le_mul hdf_le hpow_main (by positivity) (by positivity)
      _ = (1 + 1 / (2 * ((k : ℝ) + 1))) *
            ((n.descFactorial d : ℝ) * ((n - d : ℕ) : ℝ) ^ (n - d - 1)) ^ 2 := by ring
  -- Inequality (I2): L * S1 ≤ (1 / (2 * (k + 1))) * S1 ^ 2, i.e., 2 * (k + 1) * L ≤ S1
  have hI2 : L * S1 ≤ (1 / (2 * ((k : ℝ) + 1))) * S1 ^ 2 := by
    suffices h2kL : 2 * ((k : ℝ) + 1) * L ≤ S1 by
      have h1 : 2 * ((k : ℝ) + 1) * (L * S1) ≤ S1 ^ 2 := by
        calc 2 * ((k : ℝ) + 1) * (L * S1) = (2 * ((k : ℝ) + 1) * L) * S1 := by ring
          _ ≤ S1 * S1 := mul_le_mul_of_nonneg_right h2kL hS1_pos.le
          _ = S1 ^ 2 := (sq S1).symm
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hnd_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
    have hpow_df : (n : ℝ) ^ d ≤ (2 : ℝ) ^ d * (n.descFactorial d : ℝ) := by
      exact_mod_cast pow_le_two_pow_mul_descFactorial (n := n) (d := d) (by omega)
    have hpow_exp : (n : ℝ) ^ (n - d - 1) ≤ Real.exp (d : ℝ) * ((n - d : ℕ) : ℝ) ^ (n - d - 1) := by
      have hratio : (n : ℝ) / ((n - d : ℕ) : ℝ) ≤ Real.exp ((d : ℝ) / ((n - d : ℕ) : ℝ)) := by
        have h1 : (n : ℝ) / ((n - d : ℕ) : ℝ) = (d : ℝ) / ((n - d : ℕ) : ℝ) + 1 := by
          rw [div_add_one hnd_pos.ne', hnd_cast]; ring
        rw [h1]; exact Real.add_one_le_exp _
      have hpow1 : ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ (n - d - 1) ≤
          Real.exp (((n - d - 1 : ℕ) : ℝ) * ((d : ℝ) / ((n - d : ℕ) : ℝ))) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) hratio (n - d - 1)
      have hpow2 : Real.exp (((n - d - 1 : ℕ) : ℝ) * ((d : ℝ) / ((n - d : ℕ) : ℝ))) ≤
          Real.exp (d : ℝ) := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc, div_le_iff₀ hnd_pos]
        have hle : ((n - d - 1 : ℕ) : ℝ) ≤ ((n - d : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rw [mul_comm (d : ℝ)]
        exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg d)
      have hpow3 := hpow1.trans hpow2
      rw [div_pow, div_le_iff₀ (by positivity)] at hpow3
      linarith
    have hnL : (n : ℝ) * L ≤ (2 : ℝ) ^ d * Real.exp (d : ℝ) * S1 := by
      rw [hL_eq, hS1_eq]
      have hexp : n - 2 + 1 = d + (n - d - 1) := by omega
      calc (n : ℝ) * (n : ℝ) ^ (n - 2)
          = (n : ℝ) ^ d * (n : ℝ) ^ (n - d - 1) := by
            rw [← pow_succ', hexp, pow_add]
        _ ≤ ((2 : ℝ) ^ d * (n.descFactorial d : ℝ)) *
              (Real.exp (d : ℝ) * ((n - d : ℕ) : ℝ) ^ (n - d - 1)) :=
            mul_le_mul hpow_df hpow_exp (by positivity) (by positivity)
        _ = (2 : ℝ) ^ d * Real.exp (d : ℝ) *
              ((n.descFactorial d : ℝ) * ((n - d : ℕ) : ℝ) ^ (n - d - 1)) := by ring
    have hN2_le : 2 * ((k : ℝ) + 1) * (2 : ℝ) ^ d * Real.exp (d : ℝ) ≤ (n : ℝ) :=
      hN₂.trans (Nat.cast_le.mpr hn2)
    have hc_pos : (0 : ℝ) < (2 : ℝ) ^ d * Real.exp (d : ℝ) := by positivity
    have hmul : (2 : ℝ) ^ d * Real.exp (d : ℝ) * (2 * ((k : ℝ) + 1) * L) ≤
        (2 : ℝ) ^ d * Real.exp (d : ℝ) * S1 := by
      calc (2 : ℝ) ^ d * Real.exp (d : ℝ) * (2 * ((k : ℝ) + 1) * L)
          = (2 * ((k : ℝ) + 1) * (2 : ℝ) ^ d * Real.exp (d : ℝ)) * L := by ring
        _ ≤ (n : ℝ) * L := mul_le_mul_of_nonneg_right hN2_le hL_pos.le
        _ ≤ (2 : ℝ) ^ d * Real.exp (d : ℝ) * S1 := hnL
    exact le_of_mul_le_mul_left hmul hc_pos
  -- Combine via Cauchy-Schwarz (Paley-Zygmund)
  let P_pos := (trees n).filter fun T => 0 < N0Count T k
  let P_zero := (trees n).filter fun T => N0Count T k = 0
  have hS1_pos_sum : S1 = ∑ T ∈ P_pos, (N0Count T k : ℝ) := by
    simp only [S1, P_pos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rfl
    · have : N0Count T k = 0 := by omega
      simp [this]
  have hsum_sq : (∑ T ∈ P_pos, (N0Count T k : ℝ) ^ 2) = S2 + S1 := by
    have h1 : (∑ T ∈ P_pos, (N0Count T k : ℝ) ^ 2) = ∑ T ∈ trees n, (N0Count T k : ℝ) ^ 2 := by
      simp only [P_pos]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with h
      · rfl
      · have : N0Count T k = 0 := by omega
        simp [this]
    rw [h1]
    simp only [S2, S1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by ring
  have hCS : S1 ^ 2 ≤ (P_pos.card : ℝ) * (S2 + S1) := by
    rw [← hsum_sq, hS1_pos_sum]
    exact sq_sum_le_card_mul_sum_sq_real P_pos (fun T => (N0Count T k : ℝ))
  have hI12 : L * (S2 + S1) ≤ (1 + 1 / ((k : ℝ) + 1)) * S1 ^ 2 := by
    have hsum : 1 + 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 + 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    calc L * (S2 + S1) = L * S2 + L * S1 := by ring
      _ ≤ (1 + 1 / (2 * ((k : ℝ) + 1))) * S1 ^ 2 + (1 / (2 * ((k : ℝ) + 1))) * S1 ^ 2 :=
          add_le_add hI1 hI2
      _ = (1 + 1 / ((k : ℝ) + 1)) * S1 ^ 2 := by rw [← add_mul, hsum]
  have hL_le_pos : L ≤ (P_pos.card : ℝ) * (1 + 1 / ((k : ℝ) + 1)) := by
    have h1 : L * S1 ^ 2 ≤ ((P_pos.card : ℝ) * (1 + 1 / ((k : ℝ) + 1))) * S1 ^ 2 := by
      calc L * S1 ^ 2
          ≤ L * ((P_pos.card : ℝ) * (S2 + S1)) := mul_le_mul_of_nonneg_left hCS hL_pos.le
        _ = (P_pos.card : ℝ) * (L * (S2 + S1)) := by ring
        _ ≤ (P_pos.card : ℝ) * ((1 + 1 / ((k : ℝ) + 1)) * S1 ^ 2) :=
            mul_le_mul_of_nonneg_left hI12 (Nat.cast_nonneg _)
        _ = ((P_pos.card : ℝ) * (1 + 1 / ((k : ℝ) + 1))) * S1 ^ 2 := by ring
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hS1_pos)
  have hcard_split : (P_pos.card : ℝ) + (P_zero.card : ℝ) = L := by
    have hdisj : Disjoint P_pos P_zero :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : P_pos ∪ P_zero = trees n := by
      ext T
      simp only [P_pos, P_zero, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
      · intro hT; by_cases h0 : N0Count T k = 0
        · exact Or.inr ⟨hT, h0⟩
        · exact Or.inl ⟨hT, by omega⟩
    have hnat : P_pos.card + P_zero.card = (trees n).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    show (P_pos.card : ℝ) + (P_zero.card : ℝ) = ((trees n).card : ℝ)
    exact_mod_cast hnat
  have hres : (P_zero.card : ℝ) / L ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_iff₀ hL_pos]
    have hpos_eq : (P_pos.card : ℝ) = L - (P_zero.card : ℝ) := by linarith
    rw [hpos_eq] at hL_le_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul : (P_zero.card : ℝ) * (1 + 1 / ((k : ℝ) + 1)) ≤ L * (1 / ((k : ℝ) + 1)) := by linarith
    have h1le : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by linarith [div_nonneg zero_le_one hk_pos.le]
    calc (P_zero.card : ℝ)
        = (P_zero.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ (P_zero.card : ℝ) * (1 + 1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1le (Nat.cast_nonneg _)
      _ ≤ L * (1 / ((k : ℝ) + 1)) := hmul
      _ = 1 / ((k : ℝ) + 1) * L := by ring
  unfold probLabelled
  refine le_trans (le_of_eq (congrArg (fun s : Finset (SimpleGraph (Fin n)) =>
    (s.card : ℝ) / ((trees n).card : ℝ)) ?_)) hres
  ext T; simp only [P_zero, Finset.mem_filter]

/-- Combined labelled lower bound on `Q k n`: for every `k`, eventually
    `1 - 2 / (k + 1) ≤ probLabelled n (Q k n)`. -/
theorem probLabelled_Q_ge (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 2 * (2 * k + 4) < n ∧
      1 - (2 : ℝ) / ((k : ℝ) + 1) ≤ probLabelled n (Q k n) := by
  obtain ⟨N, hN⟩ := probLabelled_N0_zero_le k
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h2d, hzero⟩ := hN n hn
  refine ⟨h2d, ?_⟩
  have hL_pos : (0 : ℝ) < ((trees n).card : ℝ) := by
    rw [card_trees (by omega : 1 ≤ n)]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hbad_nat := card_labelled_bad_ratio_le k n h2d
  let S_Q := (trees n).filter fun T => Q k n T
  let S_zero := (trees n).filter fun T => N0Count T k = 0
  let S_bad := (trees n).filter fun T => 1 ≤ mCount T k ∧ 2 * N0Count T k < mCount T k
  have hcov : trees n ⊆ S_Q ∪ (S_zero ∪ S_bad) := by
    intro T hT
    rw [Finset.mem_union, Finset.mem_union]
    dsimp only [S_Q, S_zero, S_bad]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold Q
    by_cases hm : 1 ≤ mCount T k
    · by_cases hle : mCount T k ≤ 2 * N0Count T k
      · exact Or.inl ⟨hT, hm, hle⟩
      · exact Or.inr (Or.inr ⟨hT, hm, by omega⟩)
    · have hm0 : mCount T k = 0 := by omega
      have h0le : N0Count T k ≤ mCount T k := by
        refine Finset.card_le_card fun e he => ?_
        exact mem_hLimbEdges_iff.mpr ⟨⟨0, Nat.succ_pos k⟩, mem_h0LimbEdges_iff.mp he⟩
      exact Or.inr (Or.inl ⟨hT, by omega⟩)
  have hcard_cov : (trees n).card ≤ S_Q.card + S_zero.card + S_bad.card := by
    calc (trees n).card
        ≤ (S_Q ∪ (S_zero ∪ S_bad)).card := Finset.card_le_card hcov
      _ ≤ S_Q.card + (S_zero ∪ S_bad).card := Finset.card_union_le _ _
      _ ≤ S_Q.card + (S_zero.card + S_bad.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S_Q.card + S_zero.card + S_bad.card := (add_assoc _ _ _).symm
  have hbad_prob : (S_bad.card : ℝ) / ((trees n).card : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hL_pos (by positivity)]
    have hcast : (((k + 1) * S_bad.card : ℕ) : ℝ) ≤ ((trees n).card : ℝ) :=
      Nat.cast_le.mpr hbad_nat
    push_cast at hcast
    linarith
  have hzero_prob : (S_zero.card : ℝ) / ((trees n).card : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    unfold probLabelled at hzero
    refine le_trans (le_of_eq (congrArg (fun s : Finset (SimpleGraph (Fin n)) =>
      (s.card : ℝ) / ((trees n).card : ℝ)) ?_)) hzero
    ext T; simp only [S_zero, Finset.mem_filter]
  have hcov_real : (1 : ℝ) ≤ (S_Q.card : ℝ) / ((trees n).card : ℝ) +
      (S_zero.card : ℝ) / ((trees n).card : ℝ) + (S_bad.card : ℝ) / ((trees n).card : ℝ) := by
    rw [← add_div, ← add_div, le_div_iff₀ hL_pos, one_mul]
    exact_mod_cast hcard_cov
  have hgoal : 1 - (2 : ℝ) / ((k : ℝ) + 1) ≤ (S_Q.card : ℝ) / ((trees n).card : ℝ) := by
    have h2div : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    linarith
  unfold probLabelled
  refine le_trans hgoal (le_of_eq (congrArg (fun s : Finset (SimpleGraph (Fin n)) =>
    (s.card : ℝ) / ((trees n).card : ℝ)) ?_))
  ext T; simp only [S_Q, Finset.mem_filter]

end LabelledZeroBound


end OMA.P314661

theorem OMA.solution : type_of% @OMA.S_mo_314661.main :=
  OMA.P314661.exists_separating_of_approx fun k =>
    ⟨OMA.P314661.Q k,
     fun n G H hGH => OMA.P314661.Q_iso_invariant k n G H hGH,
     let ⟨N, hN⟩ := OMA.P314661.probLabelled_Q_ge k
     ⟨N, fun n hn =>
       let ⟨h2d, hlab⟩ := hN n hn
       ⟨OMA.P314661.probUnlabelled_Q_le k n h2d, hlab⟩⟩⟩
