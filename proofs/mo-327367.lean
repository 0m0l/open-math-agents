import OMAStatements.S_mo_327367

open scoped BigOperators

namespace OMA_mo_327367

open OMA.S_mo_327367

/-! ### Part 1: Real flow polytope, DAG cut bounds, and integrality of extreme points -/

section FlowPolytope

variable {n : ℕ} (E : EdgeSet n)

private def balanceR (x : E → ℝ) (i : Fin n) : ℝ :=
  (∑ e : E, if e.val.1 = i then x e else 0) -
  (∑ e : E, if e.val.2 = i then x e else 0)

private lemma balanceR_add (x y : E → ℝ) (i : Fin n) :
    balanceR E (x + y) i = balanceR E x i + balanceR E y i := by
  simp only [balanceR, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
  ring

private lemma balanceR_smul (c : ℝ) (x : E → ℝ) (i : Fin n) :
    balanceR E (c • x) i = c * balanceR E x i := by
  unfold balanceR
  have h1 : ∀ (p : Prop) [Decidable p] (a : ℝ), (if p then c * a else 0) = c * (if p then a else 0) := by
    intro p _ a; split_ifs <;> ring
  simp only [Pi.smul_apply, smul_eq_mul, h1, ← Finset.mul_sum]
  ring

private lemma balanceR_of_nat (f : E → ℕ) (i : Fin n) :
    balanceR E (fun e => (f e : ℝ)) i = (balance E f i : ℝ) := by
  unfold balanceR balance
  push_cast
  rfl

private lemma sum_balanceR_univ (x : E → ℝ) :
    ∑ i : Fin n, balanceR E x i = 0 := by
  unfold balanceR
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, ∑ e : E, if e.val.1 = i then x e else 0) = ∑ e : E, x e := by
    rw [Finset.sum_comm]; simp
  have h2 : (∑ i : Fin n, ∑ e : E, if e.val.2 = i then x e else 0) = ∑ e : E, x e := by
    rw [Finset.sum_comm]; simp
  rw [h1, h2, sub_self]

private lemma sum_balanceR_lt (hDAG : ∀ e ∈ E, e.1 < e.2) (x : E → ℝ) (v : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < v), balanceR E x i =
      ∑ e : E, if e.val.1 < v ∧ v ≤ e.val.2 then x e else 0 := by
  unfold balanceR
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter _)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlt : e.val.1 < e.val.2 := hDAG e.val e.2
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : e.val.1 < v
  · by_cases h2 : e.val.2 < v
    · have hnot : ¬ (v ≤ e.val.2) := not_le.mpr h2
      simp [h1, h2, hnot]
    · have hle : v ≤ e.val.2 := not_lt.mp h2
      simp [h1, h2, hle]
  · have h2 : ¬ (e.val.2 < v) := fun h => h1 (lt_trans hlt h)
    simp [h1, h2]

private lemma eq_zero_of_balanceR_eq_zero (hDAG : ∀ e ∈ E, e.1 < e.2)
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hbal : ∀ i, balanceR E x i = 0) : x = 0 := by
  funext e
  have hcut := sum_balanceR_lt E hDAG x e.val.2
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < e.val.2), balanceR E x i = 0 :=
    Finset.sum_eq_zero fun i _ => hbal i
  rw [hzero] at hcut
  have hle : x e ≤ ∑ e' : E, if e'.val.1 < e.val.2 ∧ e.val.2 ≤ e'.val.2 then x e' else 0 := by
    have h1 : (if e.val.1 < e.val.2 ∧ e.val.2 ≤ e.val.2 then x e else 0) ≤
        ∑ e' : E, if e'.val.1 < e.val.2 ∧ e.val.2 ≤ e'.val.2 then x e' else 0 :=
      Finset.single_le_sum (f := fun e' : E => if e'.val.1 < e.val.2 ∧ e.val.2 ≤ e'.val.2 then x e' else 0)
        (fun e' _ => by split_ifs <;> [exact hx e'; exact le_rfl]) (Finset.mem_univ e)
    simpa [hDAG e.val e.2, le_rfl] using h1
  show x e = 0
  linarith [hx e]

private lemma flow_le_mul_mass (hDAG : ∀ e ∈ E, e.1 < e.2) (b : Fin n → ℤ)
    {k : ℝ} (hk : 0 ≤ k) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ i, balanceR E x i = k * (b i : ℝ)) (e : E) :
    x e ≤ k * (mass b : ℝ) := by
  have hcut := sum_balanceR_lt E hDAG x e.val.2
  have hle1 : x e ≤ ∑ e' : E, if e'.val.1 < e.val.2 ∧ e.val.2 ≤ e'.val.2 then x e' else 0 := by
    have h1 : (if e.val.1 < e.val.2 ∧ e.val.2 ≤ e.val.2 then x e else 0) ≤
        ∑ e' : E, if e'.val.1 < e.val.2 ∧ e.val.2 ≤ e'.val.2 then x e' else 0 :=
      Finset.single_le_sum (f := fun e' : E => if e'.val.1 < e.val.2 ∧ e.val.2 ≤ e'.val.2 then x e' else 0)
        (fun e' _ => by split_ifs <;> [exact hx e'; exact le_rfl]) (Finset.mem_univ e)
    simpa [hDAG e.val e.2, le_rfl] using h1
  rw [← hcut] at hle1
  have hle2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < e.val.2), balanceR E x i ≤
      k * (mass b : ℝ) := by
    simp_rw [hbal, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hk
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < e.val.2), (b i : ℝ)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < e.val.2), |(b i : ℝ)| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ i : Fin n, |(b i : ℝ)| :=
          Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _
      _ = (mass b : ℝ) := by
          unfold mass
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  linarith

private lemma nat_flow_lt_bound (hDAG : ∀ e ∈ E, e.1 < e.2) (b : Fin n → ℤ)
    (k : ℕ) {f : E → ℕ} (hbal : ∀ i, balance E f i = (k : ℤ) * b i) (e : E) :
    f e < k * mass b + 1 := by
  have hreal : (f e : ℝ) ≤ (k : ℝ) * (mass b : ℝ) := by
    refine flow_le_mul_mass E hDAG b (Nat.cast_nonneg k) (fun e' => Nat.cast_nonneg _) ?_ e
    intro i
    rw [balanceR_of_nat, hbal i]
    push_cast
    rfl
  have hnat : f e ≤ k * mass b := by exact_mod_cast hreal
  omega

/-- If a nonempty edge set `S` has no vertex of incident degree 1, then there is a nonzero
zero-balance vector supported in `S`. -/
private lemma exists_nonzero_ker_of_no_leaf (hDAG : ∀ e ∈ E, e.1 < e.2)
    (S : Finset E) (hSne : S.Nonempty)
    (hdeg : ∀ v : Fin n, (S.filter fun e => e.val.1 = v ∨ e.val.2 = v).card ≠ 1) :
    ∃ d : E → ℝ, d ≠ 0 ∧ (∀ e, d e ≠ 0 → e ∈ S) ∧ ∀ i, balanceR E d i = 0 := by
  classical
  let inc (v : Fin n) : Finset E := S.filter fun e => e.val.1 = v ∨ e.val.2 = v
  let V : Finset (Fin n) := Finset.univ.filter fun v => (inc v).Nonempty
  have hVne : V.Nonempty := by
    rcases hSne with ⟨e, he⟩
    refine ⟨e.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, ?_⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩
  have hhand : 2 * S.card = ∑ v ∈ V, (inc v).card := by
    have hsum_all : ∑ v : Fin n, (inc v).card = 2 * S.card := by
      calc ∑ v : Fin n, (inc v).card
          = ∑ v : Fin n, ∑ e ∈ S, if e.val.1 = v ∨ e.val.2 = v then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              exact Finset.card_filter _ _
        _ = ∑ e ∈ S, ∑ v : Fin n, if e.val.1 = v ∨ e.val.2 = v then (1 : ℕ) else 0 :=
              Finset.sum_comm
        _ = ∑ e ∈ S, 2 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              have hne : e.val.1 ≠ e.val.2 := ne_of_lt (hDAG e.val e.2)
              have hsplit : ∀ v : Fin n,
                  (if e.val.1 = v ∨ e.val.2 = v then (1 : ℕ) else 0) =
                  (if e.val.1 = v then 1 else 0) + (if e.val.2 = v then 1 else 0) := by
                intro v
                by_cases h1 : e.val.1 = v <;> by_cases h2 : e.val.2 = v
                · exfalso; exact hne (h1.trans h2.symm)
                · simp [h1, h2]
                · simp [h1, h2]
                · simp [h1, h2]
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib]
              simp
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hsum_all]
    symm
    refine Finset.sum_subset (Finset.subset_univ V) fun v _ hv => ?_
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hv
    simp [hv]
  have hV_le_S : V.card ≤ S.card := by
    have h2 : 2 * V.card ≤ ∑ v ∈ V, (inc v).card := by
      calc 2 * V.card = ∑ _v ∈ V, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ V, (inc v).card := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hne : (inc v).Nonempty := (Finset.mem_filter.mp hv).2
            have hpos : 0 < (inc v).card := Finset.card_pos.mpr hne
            have hne1 : (inc v).card ≠ 1 := hdeg v
            omega
    omega
  -- Pick one vertex v₀ ∈ V to drop (since ∑_{v ∈ V} balanceR = 0).
  rcases hVne with ⟨v₀, hv₀⟩
  let V' : Finset (Fin n) := V.erase v₀
  have hV'_lt : V'.card < S.card := by
    have hcard : V'.card = V.card - 1 := Finset.card_erase_of_mem hv₀
    have hpos : 0 < V.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    omega
  -- Define linear map L : (S → ℝ) →ₗ[ℝ] (V' → ℝ)
  let ext (u : S → ℝ) : E → ℝ := fun e => if h : e ∈ S then u ⟨e, h⟩ else 0
  let L : (S → ℝ) →ₗ[ℝ] (V' → ℝ) :=
    { toFun := fun u v => balanceR E (ext u) v.1
      map_add' := fun u₁ u₂ => by
        funext v
        have hext : ext (u₁ + u₂) = ext u₁ + ext u₂ := by
          funext e; dsimp [ext]; split_ifs <;> simp
        rw [hext, balanceR_add]; rfl
      map_smul' := fun c u => by
        funext v
        have hext : ext (c • u) = c • ext u := by
          funext e; dsimp [ext]; split_ifs <;> simp
        rw [hext, balanceR_smul]; rfl }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hker : ∃ u : S → ℝ, u ≠ 0 ∧ L u = 0 := by
    by_contra hall
    push Not at hall
    apply hnotinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    exact hall u hu0 hu
  rcases hker with ⟨u, hu0, hLu⟩
  refine ⟨ext u, ?_, ?_, ?_⟩
  · intro heq
    apply hu0
    funext e
    have h0 := congr_fun heq e.1
    simpa [ext, e.2] using h0
  · intro e he
    by_contra hnot
    exact he (by simp [ext, hnot])
  · intro i
    have hout : ∀ j, j ∉ V → balanceR E (ext u) j = 0 := by
      intro j hj
      have hne : ∀ e ∈ S, e.val.1 ≠ j ∧ e.val.2 ≠ j := by
        intro e he
        by_contra h
        push Not at h
        apply hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩⟩
        by_cases h1 : e.val.1 = j
        · exact Or.inl h1
        · exact Or.inr (h h1)
      unfold balanceR
      have h1 : ∀ e : E, (if e.val.1 = j then ext u e else 0) = 0 := fun e => by
        dsimp [ext]; split_ifs with h1 h2
        · exact False.elim ((hne e h2).1 h1)
        · rfl
        · rfl
      have h2 : ∀ e : E, (if e.val.2 = j then ext u e else 0) = 0 := fun e => by
        dsimp [ext]; split_ifs with h1 h2
        · exact False.elim ((hne e h2).2 h1)
        · rfl
        · rfl
      simp [h1, h2]
    by_cases hiV : i ∈ V
    · by_cases hi0 : i = v₀
      · subst hi0
        have htot := sum_balanceR_univ E (ext u)
        have hsumV : ∑ j ∈ V, balanceR E (ext u) j = 0 := by
          rw [← htot]
          refine Finset.sum_subset (Finset.subset_univ V) fun j _ hj => hout j hj
        rw [← Finset.add_sum_erase V _ hv₀] at hsumV
        have hrest : ∑ j ∈ V.erase i, balanceR E (ext u) j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have := congr_fun hLu ⟨j, hj⟩
          simpa [L] using this
        linarith
      · have hi' : i ∈ V' := Finset.mem_erase.mpr ⟨hi0, hiV⟩
        have := congr_fun hLu ⟨i, hi'⟩
        simpa [L] using this
    · exact hout i hiV

private def flowVec {b : Fin n → ℤ} {k : ℕ} (f : BoundedFlow E b k) : E → ℝ :=
  fun e => ((f e).val : ℝ)

private lemma mem_convexHull_of_balanceR (hDAG : ∀ e ∈ E, e.1 < e.2) (b : Fin n → ℤ) :
    ∀ (m : ℕ) (x : E → ℝ),
      (Finset.univ.filter fun e => x e ≠ 0).card ≤ m →
      (∀ e, 0 ≤ x e) →
      (∀ i, balanceR E x i = (b i : ℝ)) →
      x ∈ convexHull ℝ ((flowVec E) '' (flows E b 1 : Set (BoundedFlow E b 1))) := by
  classical
  intro m
  induction m with
  | zero =>
    intro x hcard hx hbal
    have hx0 : ∀ e, x e = 0 := by
      intro e
      by_contra hne
      have : 0 < (Finset.univ.filter fun e => x e ≠ 0).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    have hfz : ∀ i, balance E (fun _ => 0) i = (1 : ℤ) * b i := by
      intro i
      have hb := hbal i
      have hzero : balanceR E x i = 0 := by
        simp only [balanceR, hx0, ite_self, Finset.sum_const_zero, sub_self]
      have hbi : (b i : ℝ) = 0 := by linarith
      have hbiZ : b i = 0 := by exact_mod_cast hbi
      simp [balance, hbiZ]
    let f0 : BoundedFlow E b 1 := fun _ => ⟨0, Nat.succ_pos _⟩
    have hf0 : f0 ∈ flows E b 1 := by
      simp only [flows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfz
    refine subset_convexHull ℝ _ ⟨f0, hf0, ?_⟩
    funext e; simp [flowVec, f0, hx0 e]
  | succ m ih =>
    intro x hcard hx hbal
    let Sfrac : Finset E := Finset.univ.filter fun e => ¬ ∃ z : ℤ, x e = (z : ℝ)
    by_cases hS : Sfrac.Nonempty
    · -- No vertex has incident degree 1 in Sfrac
      have hdeg : ∀ v : Fin n, (Sfrac.filter fun e => e.val.1 = v ∨ e.val.2 = v).card ≠ 1 := by
        intro v h1
        rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
        have he₀_mem : e₀ ∈ Sfrac.filter (fun e => e.val.1 = v ∨ e.val.2 = v) := by
          rw [he₀]; exact Finset.mem_singleton_self _
        have he₀S : e₀ ∈ Sfrac := (Finset.mem_filter.mp he₀_mem).1
        have he₀inc : e₀.val.1 = v ∨ e₀.val.2 = v := (Finset.mem_filter.mp he₀_mem).2
        have hnotfrac : ∀ e : E, e ≠ e₀ → (e.val.1 = v ∨ e.val.2 = v) → ∃ z : ℤ, x e = (z : ℝ) := by
          intro e hne hinc
          by_contra hnot
          have hmem : e ∈ Sfrac.filter (fun e => e.val.1 = v ∨ e.val.2 = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, hinc⟩
          rw [he₀, Finset.mem_singleton] at hmem
          exact hne hmem
        -- Compute balanceR E x v splitting off e₀
        have hint_other : ∃ z : ℤ,
            ((∑ e ∈ Finset.univ.erase e₀, if e.val.1 = v then x e else 0) -
             (∑ e ∈ Finset.univ.erase e₀, if e.val.2 = v then x e else 0)) = (z : ℝ) := by
          have hsum1 : ∃ z1 : ℤ, (∑ e ∈ Finset.univ.erase e₀, if e.val.1 = v then x e else 0) = (z1 : ℝ) := by
            have hpt : ∀ e ∈ Finset.univ.erase e₀, ∃ z : ℤ, (if e.val.1 = v then x e else 0) = (z : ℝ) := by
              intro e he
              by_cases h : e.val.1 = v
              · rcases hnotfrac e (Finset.ne_of_mem_erase he) (Or.inl h) with ⟨z, hz⟩
                exact ⟨z, by simp [h, hz]⟩
              · exact ⟨0, by simp [h]⟩
            choose f hf using hpt
            refine ⟨∑ e ∈ (Finset.univ.erase e₀).attach, f e.1 e.2, ?_⟩
            rw [Int.cast_sum, ← Finset.sum_attach (Finset.univ.erase e₀)]
            exact Finset.sum_congr rfl fun e _ => hf e.1 e.2
          have hsum2 : ∃ z2 : ℤ, (∑ e ∈ Finset.univ.erase e₀, if e.val.2 = v then x e else 0) = (z2 : ℝ) := by
            have hpt : ∀ e ∈ Finset.univ.erase e₀, ∃ z : ℤ, (if e.val.2 = v then x e else 0) = (z : ℝ) := by
              intro e he
              by_cases h : e.val.2 = v
              · rcases hnotfrac e (Finset.ne_of_mem_erase he) (Or.inr h) with ⟨z, hz⟩
                exact ⟨z, by simp [h, hz]⟩
              · exact ⟨0, by simp [h]⟩
            choose f hf using hpt
            refine ⟨∑ e ∈ (Finset.univ.erase e₀).attach, f e.1 e.2, ?_⟩
            rw [Int.cast_sum, ← Finset.sum_attach (Finset.univ.erase e₀)]
            exact Finset.sum_congr rfl fun e _ => hf e.1 e.2
          rcases hsum1 with ⟨z1, hz1⟩
          rcases hsum2 with ⟨z2, hz2⟩
          exact ⟨z1 - z2, by push_cast; linarith⟩
        rcases hint_other with ⟨z, hz⟩
        have hbalv := hbal v
        unfold balanceR at hbalv
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)] at hbalv
        have hne12 : e₀.val.1 ≠ e₀.val.2 := ne_of_lt (hDAG e₀.val e₀.2)
        have hxe₀_int : ∃ z₀ : ℤ, x e₀ = (z₀ : ℝ) := by
          rcases he₀inc with h1 | h2
          · have h2 : e₀.val.2 ≠ v := fun h => hne12 (h1.trans h.symm)
            simp only [h1, h2, ↓reduceIte] at hbalv
            exact ⟨b v - z, by push_cast; linarith⟩
          · have h1 : e₀.val.1 ≠ v := fun h => hne12 (h.trans h2.symm)
            simp only [h1, h2, ↓reduceIte] at hbalv
            exact ⟨z - b v, by push_cast; linarith⟩
        exact (Finset.mem_filter.mp he₀S).2 hxe₀_int
      rcases exists_nonzero_ker_of_no_leaf E hDAG Sfrac hS hdeg with ⟨d, hd0, hdsupp, hdbal⟩
      -- d must have both a strictly positive and a strictly negative entry
      have hpos_ex : ∃ e : E, 0 < d e := by
        by_contra hno
        push Not at hno
        have hneg : ∀ e, 0 ≤ (-d) e := fun e => by simp [hno e]
        have hbal_neg : ∀ i, balanceR E (-d) i = 0 := fun i => by
          have : (-d) = (-1 : ℝ) • d := by funext e; simp
          rw [this, balanceR_smul, hdbal i, mul_zero]
        have := eq_zero_of_balanceR_eq_zero E hDAG hneg hbal_neg
        exact hd0 (neg_eq_zero.mp this)
      have hneg_ex : ∃ e : E, d e < 0 := by
        by_contra hno
        push Not at hno
        exact hd0 (eq_zero_of_balanceR_eq_zero E hDAG hno hdbal)
      let Pset := Finset.univ.filter fun e : E => 0 < d e
      let Nset := Finset.univ.filter fun e : E => d e < 0
      have hPne : Pset.Nonempty := by
        rcases hpos_ex with ⟨e, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      have hNne : Nset.Nonempty := by
        rcases hneg_ex with ⟨e, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      rcases Finset.exists_min_image Pset (fun e => x e / d e) hPne with ⟨eP, heP, hminP⟩
      rcases Finset.exists_min_image Nset (fun e => x e / (-d e)) hNne with ⟨eN, heN, hminN⟩
      set tP : ℝ := x eP / d eP
      set tN : ℝ := x eN / (-d eN)
      have hxe_pos_of_d : ∀ e, d e ≠ 0 → 0 < x e := by
        intro e hde
        have hmem : e ∈ Sfrac := hdsupp e hde
        have hne0 : x e ≠ 0 := fun h0 => (Finset.mem_filter.mp hmem).2 ⟨0, by simp [h0]⟩
        exact lt_of_le_of_ne (hx e) (Ne.symm hne0)
      have htP_pos : 0 < tP := div_pos (hxe_pos_of_d eP (ne_of_gt (Finset.mem_filter.mp heP).2))
        (Finset.mem_filter.mp heP).2
      have htN_pos : 0 < tN := div_pos (hxe_pos_of_d eN (ne_of_lt (Finset.mem_filter.mp heN).2))
        (neg_pos.mpr (Finset.mem_filter.mp heN).2)
      let xP : E → ℝ := x + (-tP) • d
      let xN : E → ℝ := x + tN • d
      have hxP_nn : ∀ e, 0 ≤ xP e := by
        intro e
        dsimp [xP]
        by_cases h : 0 < d e
        · have hle := hminP e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hmul : tP * d e ≤ x e := (le_div_iff₀ h).mp hle
          linarith
        · push Not at h
          nlinarith [hx e]
      have hxN_nn : ∀ e, 0 ≤ xN e := by
        intro e
        dsimp [xN]
        by_cases h : d e < 0
        · have hle := hminN e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hmul : tN * (-d e) ≤ x e := (le_div_iff₀ (neg_pos.mpr h)).mp hle
          linarith
        · push Not at h
          nlinarith [hx e]
      have hxP_bal : ∀ i, balanceR E xP i = (b i : ℝ) := fun i => by
        dsimp [xP]; rw [balanceR_add, balanceR_smul, hbal i, hdbal i]; ring
      have hxN_bal : ∀ i, balanceR E xN i = (b i : ℝ) := fun i => by
        dsimp [xN]; rw [balanceR_add, balanceR_smul, hbal i, hdbal i]; ring
      have hxP_card : (Finset.univ.filter fun e => xP e ≠ 0).card ≤ m := by
        have hss : (Finset.univ.filter fun e => xP e ≠ 0) ⊂ (Finset.univ.filter fun e => x e ≠ 0) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨eP, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ne_of_gt (hxe_pos_of_d eP (ne_of_gt (Finset.mem_filter.mp heP).2))⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, xP, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, tP]
            have hdne : d eP ≠ 0 := ne_of_gt (Finset.mem_filter.mp heP).2
            field_simp [hdne]; ring
          · intro e he
            have hne := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hx0
            by_cases hd : d e = 0
            · exact hne (by simp [xP, hx0, hd])
            · exact absurd hx0 (ne_of_gt (hxe_pos_of_d e hd))
        have := Finset.card_lt_card hss
        omega
      have hxN_card : (Finset.univ.filter fun e => xN e ≠ 0).card ≤ m := by
        have hss : (Finset.univ.filter fun e => xN e ≠ 0) ⊂ (Finset.univ.filter fun e => x e ≠ 0) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨eN, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ne_of_gt (hxe_pos_of_d eN (ne_of_lt (Finset.mem_filter.mp heN).2))⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, xN, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, tN]
            have hdne : d eN ≠ 0 := ne_of_lt (Finset.mem_filter.mp heN).2
            field_simp [hdne]; ring
          · intro e he
            have hne := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hx0
            by_cases hd : d e = 0
            · exact hne (by simp [xN, hx0, hd])
            · exact absurd hx0 (ne_of_gt (hxe_pos_of_d e hd))
        have := Finset.card_lt_card hss
        omega
      have hmemP := ih xP hxP_card hxP_nn hxP_bal
      have hmemN := ih xN hxN_card hxN_nn hxN_bal
      have hsum_pos : 0 < tP + tN := add_pos htP_pos htN_pos
      have hcomb : (tN / (tP + tN)) • xP + (tP / (tP + tN)) • xN = x := by
        funext e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xP, xN]
        have hne : tP + tN ≠ 0 := ne_of_gt hsum_pos
        field_simp [hne]; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hmemP hmemN
        (div_nonneg htN_pos.le hsum_pos.le) (div_nonneg htP_pos.le hsum_pos.le)
        (by field_simp [ne_of_gt hsum_pos]; ring)
    · -- Sfrac is empty: every x e is a nonnegative integer
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hint : ∀ e : E, ∃ a : ℕ, x e = (a : ℝ) := by
        intro e
        have hnot : e ∉ Sfrac := by rw [hS]; exact Finset.notMem_empty e
        simp only [Sfrac, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        rcases hnot with ⟨z, hz⟩
        have hz0 : (0 : ℤ) ≤ z := by
          have : (0 : ℝ) ≤ (z : ℝ) := by rw [← hz]; exact hx e
          exact_mod_cast this
        exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
      choose f hf using hint
      have hbalN : ∀ i, balance E f i = (1 : ℤ) * b i := by
        intro i
        have h1 : (balance E f i : ℝ) = ((1 : ℤ) * b i : ℝ) := by
          rw [← balanceR_of_nat]
          have hfeq : (fun e => (f e : ℝ)) = x := funext fun e => (hf e).symm
          rw [hfeq, hbal i]
          simp
        exact_mod_cast h1
      let fb : BoundedFlow E b 1 := fun e => ⟨f e, nat_flow_lt_bound E hDAG b 1 hbalN e⟩
      have hfb : fb ∈ flows E b 1 := by
        simp only [flows, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbalN
      refine subset_convexHull ℝ _ ⟨fb, hfb, ?_⟩
      funext e
      exact (hf e).symm

end FlowPolytope

/-! ### Part 2: Closedness of finitely generated cones and inductive open simplicial partition -/

section ConePartition

variable {E : Type*} [Fintype E]

private abbrev ConeSpace (E : Type*) := (E → ℝ) × ℝ

private def cone (W : Finset (ConeSpace E)) : Set (ConeSpace E) :=
  {x | ∃ c : ConeSpace E → ℝ, (∀ w ∈ W, 0 ≤ c w) ∧ x = ∑ w ∈ W, c w • w}

private def openCone (σ : Finset (ConeSpace E)) : Set (ConeSpace E) :=
  {x | ∃ c : ConeSpace E → ℝ, (∀ w ∈ σ, 0 < c w) ∧ x = ∑ w ∈ σ, c w • w}

private lemma openCone_subset_cone {σ W : Finset (ConeSpace E)} (hsub : σ ⊆ W) :
    openCone σ ⊆ cone W := by
  classical
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun w => if w ∈ σ then c w else 0, fun w _ => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hc w h).le
    · exact le_rfl
  · rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w hw => by simp [hw]
    · intro w _ hw; simp [hw]

omit [Fintype E] in
private lemma cone_add_mem {W : Finset (ConeSpace E)} {x y : ConeSpace E}
    (hx : x ∈ cone W) (hy : y ∈ cone W) : x + y ∈ cone W := by
  rcases hx with ⟨c₁, h₁, rfl⟩
  rcases hy with ⟨c₂, h₂, rfl⟩
  refine ⟨fun w => c₁ w + c₂ w, fun w hw => add_nonneg (h₁ w hw) (h₂ w hw), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]

omit [Fintype E] in
private lemma cone_smul_mem {W : Finset (ConeSpace E)} {t : ℝ} (ht : 0 ≤ t)
    {x : ConeSpace E} (hx : x ∈ cone W) : t • x ∈ cone W := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun w => t * c w, fun w hw => mul_nonneg ht (hc w hw), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => (mul_smul t (c w) w).symm

omit [Fintype E] in
private lemma cone_convex (W : Finset (ConeSpace E)) : Convex ℝ (cone W) := by
  intro x hx y hy a b ha hb _
  exact cone_add_mem (cone_smul_mem ha hx) (cone_smul_mem hb hy)

omit [Fintype E] in
private lemma cone_snd_nonneg {W : Finset (ConeSpace E)} (hW : ∀ w ∈ W, w.2 = 1)
    {x : ConeSpace E} (hx : x ∈ cone W) : 0 ≤ x.2 := by
  rcases hx with ⟨c, hc, rfl⟩
  have h2 : (∑ w ∈ W, c w • w).2 = ∑ w ∈ W, c w := by
    rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun w hw => by simp [hW w hw]
  rw [h2]
  exact Finset.sum_nonneg hc

private lemma isClosed_cone {W : Finset (ConeSpace E)} (hW : ∀ w ∈ W, w.2 = 1) :
    IsClosed (cone W) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu htend
  choose c hc hcu using hu
  have hsum_eq : ∀ k, ∑ w ∈ W, c k w = (u k).2 := fun k => by
    have h2 := congr_arg Prod.snd (hcu k)
    rw [Prod.snd_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun w hw => by simp [hW w hw]
  have hbdd : ∃ M : ℝ, ∀ k, (u k).2 ≤ M := by
    have h2 : Filter.Tendsto (fun k => (u k).2) Filter.atTop (nhds x.2) :=
      continuous_snd.continuousAt.tendsto.comp htend
    rcases Filter.eventually_atTop.mp (h2.eventually (ge_mem_nhds (lt_add_one x.2))) with ⟨N, hN⟩
    let M0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k => (u k).2)
    refine ⟨max M0 (x.2 + 1), fun k => ?_⟩
    by_cases hk : N ≤ k
    · exact le_trans (hN k hk) (le_max_right _ _)
    · exact le_trans (Finset.le_sup' (f := fun k => (u k).2)
        (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
  rcases hbdd with ⟨M, hM⟩
  let K : Set (W → ℝ) := Set.univ.pi fun _ => Set.Icc 0 M
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let f : ℕ → W → ℝ := fun k w => c k w.1
  have hfK : ∀ k, f k ∈ K := fun k w _ => by
    refine ⟨hc k w.1 w.2, ?_⟩
    calc c k w.1 ≤ ∑ v ∈ W, c k v := Finset.single_le_sum (hc k) w.2
      _ = (u k).2 := hsum_eq k
      _ ≤ M := hM k
  rcases hK.tendsto_subseq hfK with ⟨c₀, hc₀K, φ, hφmono, hφtend⟩
  classical
  refine ⟨fun w => if h : w ∈ W then c₀ ⟨w, h⟩ else 0, fun w hw => by
    simp only [hw, ↓reduceDIte]; exact (hc₀K ⟨w, hw⟩ (Set.mem_univ _)).1, ?_⟩
  have hsum_tend : Filter.Tendsto (fun k => ∑ w : W, f (φ k) w • w.1) Filter.atTop
      (nhds (∑ w : W, c₀ w • w.1)) := by
    refine tendsto_finsetSum Finset.univ fun w _ => ?_
    exact ((continuous_apply w).continuousAt.tendsto.comp hφtend).smul_const w.1
  have huφ_eq : (fun k => u (φ k)) = (fun k => ∑ w : W, f (φ k) w • w.1) := by
    funext k
    rw [hcu (φ k), ← Finset.sum_attach W]
    rfl
  have hlim1 : Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds x) :=
    htend.comp hφmono.tendsto_atTop
  rw [huφ_eq] at hlim1
  have heq := tendsto_nhds_unique hlim1 hsum_tend
  rw [heq, ← Finset.sum_attach W]
  refine Finset.sum_congr rfl fun w _ => by simp [w.2]

private lemma exists_openCone_partition (W : Finset (ConeSpace E)) (hW : ∀ w ∈ W, w.2 = 1) :
    ∃ T : Finset (Finset (ConeSpace E)),
      (∀ σ ∈ T, σ ⊆ W) ∧
      (∀ σ ∈ T, LinearIndependent ℝ (Subtype.val : σ → ConeSpace E)) ∧
      (∀ σ₁ ∈ T, ∀ σ₂ ∈ T, σ₁ ≠ σ₂ → Disjoint (openCone σ₁) (openCone σ₂)) ∧
      (cone W = ⋃ σ ∈ T, openCone σ) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, ?_, ?_, ?_, ?_⟩
    · intro σ hσ; rw [Finset.mem_singleton.mp hσ]
    · intro σ hσ; rw [Finset.mem_singleton.mp hσ]; exact linearIndependent_empty_type
    · intro σ₁ h₁ σ₂ h₂ hne
      exfalso; exact hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)
    · ext x
      simp [cone, openCone]
  | insert w W hwW ih =>
    have hw1 : w.2 = 1 := hW w (Finset.mem_insert_self w W)
    have hW1 : ∀ v ∈ W, v.2 = 1 := fun v hv => hW v (Finset.mem_insert_of_mem hv)
    rcases ih hW1 with ⟨T, hTsub, hTli, hTdisj, hTcov⟩
    let Vvis : Finset (Finset (ConeSpace E)) :=
      T.filter fun σ => ∃ y ∈ openCone σ, ∀ t : ℝ, 0 < t → y + t • w ∉ cone W
    -- Lemma 1: all-or-nothing visibility on openCone σ
    have hvis_all : ∀ σ ∈ Vvis, ∀ y ∈ openCone σ, ∀ t : ℝ, 0 < t → y + t • w ∉ cone W := by
      intro σ hσ y₁ hy₁ t₁ ht₁ hmem1
      rcases (Finset.mem_filter.mp hσ).2 with ⟨y₂, hy₂, hy₂_out⟩
      rcases hy₁ with ⟨α, hα, rfl⟩
      rcases hy₂ with ⟨β, hβ, rfl⟩
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ σ, δ * α v < β v := by
        by_cases hσne : σ.Nonempty
        · rcases Finset.exists_min_image σ (fun v => β v / α v) hσne with ⟨v₀, hv₀, hv₀min⟩
          have hpos : 0 < β v₀ / α v₀ := div_pos (hβ v₀ hv₀) (hα v₀ hv₀)
          refine ⟨(β v₀ / α v₀) / 2, half_pos hpos, fun v hv => ?_⟩
          have hle := hv₀min v hv
          have hlt : (β v₀ / α v₀) / 2 < β v / α v := lt_of_lt_of_le (half_lt_self hpos) hle
          exact (lt_div_iff₀ (hα v hv)).mp hlt
        · rw [Finset.not_nonempty_iff_eq_empty] at hσne
          exact ⟨1, zero_lt_one, fun v hv => by rw [hσne] at hv; exact False.elim (Finset.notMem_empty v hv)⟩
      rcases hδ_ex with ⟨δ, hδ, hδαβ⟩
      have hz_mem : (∑ v ∈ σ, (β v - δ * α v) • v) ∈ cone W := by
        refine openCone_subset_cone (hTsub σ (Finset.mem_filter.mp hσ).1) ?_
        exact ⟨fun v => β v - δ * α v, fun v hv => sub_pos.mpr (hδαβ v hv), rfl⟩
      have hcomb : (∑ v ∈ σ, β v • v) + (δ * t₁) • w =
          (∑ v ∈ σ, (β v - δ * α v) • v) + δ • ((∑ v ∈ σ, α v • v) + t₁ • w) := by
        rw [smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib, mul_smul]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_smul, ← add_smul]
        congr 1; ring
      have hres : (∑ v ∈ σ, β v • v) + (δ * t₁) • w ∈ cone W := by
        rw [hcomb]
        exact cone_add_mem hz_mem (cone_smul_mem hδ.le hmem1)
      exact hy₂_out (δ * t₁) (mul_pos hδ ht₁) hres
    -- Lemma 2: insert w σ is linearly independent for σ ∈ Vvis
    have hvis_li : ∀ σ ∈ Vvis, LinearIndependent ℝ (fun x : ↥(insert w σ) => x.1) := by
      intro σ hσ
      have hσT : σ ∈ T := (Finset.mem_filter.mp hσ).1
      have hwσ : w ∉ σ := fun h => hwW (hTsub σ hσT h)
      have hnotspan : w ∉ Submodule.span ℝ (σ : Set (ConeSpace E)) := by
        intro hspan
        rw [Submodule.mem_span_finset] at hspan
        rcases hspan with ⟨c, _, hcsum⟩
        have hsum_eq : w = ∑ v ∈ σ, c v • v := hcsum.symm
        rcases (Finset.mem_filter.mp hσ).2 with ⟨y, hy, _⟩
        rcases hy with ⟨β, hβ, rfl⟩
        have ht_ex : ∃ t : ℝ, 0 < t ∧ ∀ v ∈ σ, 0 < β v + t * c v := by
          let negs := σ.filter fun v => c v < 0
          by_cases hne : negs.Nonempty
          · rcases Finset.exists_min_image negs (fun v => β v / (-c v)) hne with ⟨v₀, hv₀, hv₀min⟩
            have hc0 : 0 < -c v₀ := neg_pos.mpr (Finset.mem_filter.mp hv₀).2
            have hpos : 0 < β v₀ / (-c v₀) := div_pos (hβ v₀ (Finset.mem_filter.mp hv₀).1) hc0
            refine ⟨(β v₀ / (-c v₀)) / 2, half_pos hpos, fun v hv => ?_⟩
            by_cases hcv : c v < 0
            · have hle := hv₀min v (Finset.mem_filter.mpr ⟨hv, hcv⟩)
              have hlt : (β v₀ / (-c v₀)) / 2 < β v / (-c v) := lt_of_lt_of_le (half_lt_self hpos) hle
              have hmul := (lt_div_iff₀ (neg_pos.mpr hcv)).mp hlt
              linarith
            · push Not at hcv
              nlinarith [hβ v hv]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨1, zero_lt_one, fun v hv => ?_⟩
            have hcv : 0 ≤ c v := by
              by_contra hlt
              push Not at hlt
              have : v ∈ negs := Finset.mem_filter.mpr ⟨hv, hlt⟩
              rw [hne] at this
              exact Finset.notMem_empty v this
            linarith [hβ v hv]
        rcases ht_ex with ⟨t, ht, hpos⟩
        have hmem : (∑ v ∈ σ, β v • v) + t • w ∈ cone W := by
          have heq : (∑ v ∈ σ, β v • v) + t • w = ∑ v ∈ σ, (β v + t * c v) • v := by
            rw [hsum_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by rw [← mul_smul, ← add_smul]
          rw [heq]
          exact openCone_subset_cone (hTsub σ hσT) ⟨fun v => β v + t * c v, hpos, rfl⟩
        exact hvis_all σ hσ _ ⟨β, hβ, rfl⟩ t ht hmem
      have hli_σ : LinearIndependent ℝ (Subtype.val : σ → ConeSpace E) := hTli σ hσT
      rw [linearIndependent_iff']
      intro s g hsum i hi
      -- Split w out of s
      by_cases hwi : i.1 = w
      · by_contra hgw
        have hsum' : ∑ j ∈ s.erase i, g j • j.1 + g i • i.1 = 0 := by
          rw [add_comm, Finset.add_sum_erase s (fun j => g j • j.1) hi]; exact hsum
        have hw_span : w ∈ Submodule.span ℝ (σ : Set (ConeSpace E)) := by
          have hwi_eq : w = ∑ j ∈ s.erase i, (-(g j / g i)) • j.1 := by
            have hgi : g i • w = -(∑ j ∈ s.erase i, g j • j.1) := by
              calc g i • w = g i • i.1 := by rw [hwi]
                _ = -(∑ j ∈ s.erase i, g j • j.1) := eq_neg_of_add_eq_zero_right hsum'
            calc w = (g i)⁻¹ • (g i • w) := by rw [inv_smul_smul₀ hgw]
              _ = (g i)⁻¹ • (-(∑ j ∈ s.erase i, g j • j.1)) := by rw [hgi]
              _ = ∑ j ∈ s.erase i, (-(g j / g i)) • j.1 := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← neg_smul, ← mul_smul]
                  congr 1; ring
          rw [hwi_eq]
          refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
          refine Submodule.subset_span ?_
          have hjne : j.1 ≠ w := fun heq => Finset.ne_of_mem_erase hj (Subtype.ext (heq.trans hwi.symm))
          exact (Finset.mem_insert.mp j.2).resolve_left hjne
        exact hnotspan hw_span
      · -- First show coefficient of w (if present in s) is 0
        have hgw0 : ∀ j ∈ s, j.1 = w → g j = 0 := by
          intro j hj hjw
          by_contra hgj
          have hsum' : ∑ k ∈ s.erase j, g k • k.1 + g j • j.1 = 0 := by
            rw [add_comm, Finset.add_sum_erase s (fun k => g k • k.1) hj]; exact hsum
          have hw_span : w ∈ Submodule.span ℝ (σ : Set (ConeSpace E)) := by
            have hw_eq : w = ∑ k ∈ s.erase j, (-(g k / g j)) • k.1 := by
              have hgj' : g j • w = -(∑ k ∈ s.erase j, g k • k.1) := by
                calc g j • w = g j • j.1 := by rw [hjw]
                  _ = -(∑ k ∈ s.erase j, g k • k.1) := eq_neg_of_add_eq_zero_right hsum'
              calc w = (g j)⁻¹ • (g j • w) := by rw [inv_smul_smul₀ hgj]
                _ = (g j)⁻¹ • (-(∑ k ∈ s.erase j, g k • k.1)) := by rw [hgj']
                _ = ∑ k ∈ s.erase j, (-(g k / g j)) • k.1 := by
                    rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← neg_smul, ← mul_smul]; congr 1; ring
            rw [hw_eq]
            refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            have hkne : k.1 ≠ w := fun heq => Finset.ne_of_mem_erase hk (Subtype.ext (heq.trans hjw.symm))
            exact (Finset.mem_insert.mp k.2).resolve_left hkne
          exact hnotspan hw_span
        -- Restrict to σ
        let s' : Finset σ := σ.attach.filter fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ∈ s
        let g' : σ → ℝ := fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        have hsumσ : ∑ x ∈ s', g' x • x.1 = 0 := by
          rw [← hsum]
          symm
          refine Finset.sum_bij_ne_zero (fun j hj hne => ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
          · exact (Finset.mem_insert.mp j.2).resolve_left fun h =>
              hne (by rw [hgw0 j hj h, zero_smul])
          · intro j hj hne
            simp [s', hj]
          · intro j₁ _ _ j₂ _ _ heq
            exact Subtype.ext (by simpa using congr_arg Subtype.val heq)
          · intro x hx hne
            have hxmem : (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ↥(insert w σ)) ∈ s :=
              (Finset.mem_filter.mp hx).2
            exact ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, hxmem, hne, Subtype.ext rfl⟩
          · intro j _ _; rfl
        have hiσ : i.1 ∈ σ := (Finset.mem_insert.mp i.2).resolve_left hwi
        have himem : (⟨i.1, hiσ⟩ : σ) ∈ s' := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩
        exact (linearIndependent_iff'.mp hli_σ) s' g' hsumσ ⟨i.1, hiσ⟩ himem
    -- Lemma 3: covering cone (insert w W) \ cone W
    have hvis_cover : ∀ x ∈ cone (insert w W), x ∉ cone W →
        ∃ σ ∈ Vvis, x ∈ openCone (insert w σ) := by
      intro x hx hxout
      let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ x - t • w ∈ cone W}
      have hAne : A.Nonempty := by
        rcases hx with ⟨c, hc, rfl⟩
        refine ⟨c w, hc w (Finset.mem_insert_self w W), ?_⟩
        rw [Finset.sum_insert hwW, add_sub_cancel_left]
        exact ⟨c, fun v hv => hc v (Finset.mem_insert_of_mem hv), rfl⟩
      have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
      have hAclosed : IsClosed A := by
        refine isClosed_Ici.inter ?_
        have hcont : Continuous (fun t : ℝ => x - t • w) := by fun_prop
        exact (isClosed_cone hW1).preimage hcont
      set t₀ : ℝ := sInf A
      have ht₀A : t₀ ∈ A := hAclosed.csInf_mem hAne hAbdd
      have ht₀_pos : 0 < t₀ := by
        rcases lt_or_eq_of_le ht₀A.1 with hpos | heq
        · exact hpos
        · exfalso
          have hmem := ht₀A.2
          rw [← heq, zero_smul, sub_zero] at hmem
          exact hxout hmem
      set y₀ : ConeSpace E := x - t₀ • w
      have hy₀W : y₀ ∈ cone W := ht₀A.2
      rw [hTcov, Set.mem_iUnion] at hy₀W
      rcases hy₀W with ⟨σ, hy₀σ⟩
      rw [Set.mem_iUnion] at hy₀σ
      rcases hy₀σ with ⟨hσT, hy₀open⟩
      have hσvis : σ ∈ Vvis := by
        refine Finset.mem_filter.mpr ⟨hσT, ⟨y₀, hy₀open, fun t ht hmem => ?_⟩⟩
        by_cases hle : t ≤ t₀
        · have hmemA : t₀ - t ∈ A := by
            refine ⟨sub_nonneg.mpr hle, ?_⟩
            have heq : x - (t₀ - t) • w = y₀ + t • w := by
              dsimp [y₀]; rw [sub_smul]; abel
            rw [heq]; exact hmem
          have hinf := csInf_le hAbdd hmemA
          linarith
        · push Not at hle
          have hcomb : ((t - t₀) / t) • y₀ + (t₀ / t) • (y₀ + t • w) = x := by
            dsimp [y₀]
            have htne : t ≠ 0 := ne_of_gt ht
            rw [smul_add, smul_sub, smul_sub, ← mul_smul, ← mul_smul, ← mul_smul]
            have h1 : (t - t₀) / t + t₀ / t = 1 := by field_simp [htne]; ring
            have h2 : (t - t₀) / t * t₀ + t₀ / t * t₀ - t₀ / t * t = 0 := by field_simp [htne]; ring
            apply Prod.ext
            · funext e
              simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul]
              linear_combination x.1 e * h1 - w.1 e * h2
            · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
              linear_combination x.2 * h1 - w.2 * h2
          have hxW : x ∈ cone W := by
            rw [← hcomb]
            exact (cone_convex W) ht₀A.2 hmem (div_nonneg (sub_nonneg.mpr hle.le) ht.le)
              (div_nonneg ht₀_pos.le ht.le) (by field_simp [ne_of_gt ht]; ring)
          exact hxout hxW
      refine ⟨σ, hσvis, ?_⟩
      rcases hy₀open with ⟨c, hc, hy₀eq⟩
      have hwσ : w ∉ σ := fun h => hwW (hTsub σ hσT h)
      refine ⟨fun v => if v = w then t₀ else c v, fun v hv => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | hvσ
        · simp [ht₀_pos]
        · have hne : v ≠ w := fun h => hwσ (h ▸ hvσ)
          simp [hne, hc v hvσ]
      · rw [Finset.sum_insert hwσ]
        simp only [↓reduceIte]
        have hsum : ∑ v ∈ σ, (if v = w then t₀ else c v) • v = y₀ := by
          rw [hy₀eq]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : v ≠ w := fun h => hwσ (h ▸ hv)
          simp [hne]
        rw [hsum]
        dsimp [y₀]; abel
    -- Now assemble T' = T ∪ Vvis.image (insert w)
    let T' : Finset (Finset (ConeSpace E)) := T ∪ Vvis.image (insert w)
    refine ⟨T', ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      rcases Finset.mem_union.mp hτ with hτT | hτim
      · exact Finset.Subset.trans (hTsub τ hτT) (Finset.subset_insert w W)
      · rcases Finset.mem_image.mp hτim with ⟨σ, hσ, rfl⟩
        exact Finset.insert_subset_insert w (hTsub σ (Finset.mem_filter.mp hσ).1)
    · intro τ hτ
      rcases Finset.mem_union.mp hτ with hτT | hτim
      · exact hTli τ hτT
      · rcases Finset.mem_image.mp hτim with ⟨σ, hσ, rfl⟩
        exact hvis_li σ hσ
    · intro τ₁ h₁ τ₂ h₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_union.mp h₁ with h₁T | h₁im <;> rcases Finset.mem_union.mp h₂ with h₂T | h₂im
      · exact Set.disjoint_left.mp (hTdisj τ₁ h₁T τ₂ h₂T hne) hx₁ hx₂
      · rcases Finset.mem_image.mp h₂im with ⟨σ₂, hσ₂, rfl⟩
        have hwσ₂ : w ∉ σ₂ := fun h => hwW (hTsub σ₂ (Finset.mem_filter.mp hσ₂).1 h)
        rcases hx₂ with ⟨c₂, hc₂, rfl⟩
        rw [Finset.sum_insert hwσ₂, add_comm] at hx₁
        have hy₂ : (∑ v ∈ σ₂, c₂ v • v) ∈ openCone σ₂ :=
          ⟨c₂, fun v hv => hc₂ v (Finset.mem_insert_of_mem hv), rfl⟩
        have ht₂ : 0 < c₂ w := hc₂ w (Finset.mem_insert_self w σ₂)
        exact hvis_all σ₂ hσ₂ _ hy₂ (c₂ w) ht₂ (openCone_subset_cone (hTsub τ₁ h₁T) hx₁)
      · rcases Finset.mem_image.mp h₁im with ⟨σ₁, hσ₁, rfl⟩
        have hwσ₁ : w ∉ σ₁ := fun h => hwW (hTsub σ₁ (Finset.mem_filter.mp hσ₁).1 h)
        rcases hx₁ with ⟨c₁, hc₁, rfl⟩
        rw [Finset.sum_insert hwσ₁, add_comm] at hx₂
        have hy₁ : (∑ v ∈ σ₁, c₁ v • v) ∈ openCone σ₁ :=
          ⟨c₁, fun v hv => hc₁ v (Finset.mem_insert_of_mem hv), rfl⟩
        have ht₁ : 0 < c₁ w := hc₁ w (Finset.mem_insert_self w σ₁)
        exact hvis_all σ₁ hσ₁ _ hy₁ (c₁ w) ht₁ (openCone_subset_cone (hTsub τ₂ h₂T) hx₂)
      · rcases Finset.mem_image.mp h₁im with ⟨σ₁, hσ₁, rfl⟩
        rcases Finset.mem_image.mp h₂im with ⟨σ₂, hσ₂, rfl⟩
        have hσne : σ₁ ≠ σ₂ := fun h => hne (by rw [h])
        have hwσ₁ : w ∉ σ₁ := fun h => hwW (hTsub σ₁ (Finset.mem_filter.mp hσ₁).1 h)
        have hwσ₂ : w ∉ σ₂ := fun h => hwW (hTsub σ₂ (Finset.mem_filter.mp hσ₂).1 h)
        rcases hx₁ with ⟨c₁, hc₁, hx₁eq⟩
        rcases hx₂ with ⟨c₂, hc₂, hx₂eq⟩
        rw [Finset.sum_insert hwσ₁] at hx₁eq
        rw [Finset.sum_insert hwσ₂] at hx₂eq
        set y₁ := ∑ v ∈ σ₁, c₁ v • v
        set y₂ := ∑ v ∈ σ₂, c₂ v • v
        have hy₁ : y₁ ∈ openCone σ₁ := ⟨c₁, fun v hv => hc₁ v (Finset.mem_insert_of_mem hv), rfl⟩
        have hy₂ : y₂ ∈ openCone σ₂ := ⟨c₂, fun v hv => hc₂ v (Finset.mem_insert_of_mem hv), rfl⟩
        have heq : c₁ w • w + y₁ = c₂ w • w + y₂ := hx₁eq.symm.trans hx₂eq
        rcases lt_trichotomy (c₁ w) (c₂ w) with hlt | heqt | hgt
        · have hy1_eq : y₁ = y₂ + (c₂ w - c₁ w) • w := by
            rw [sub_smul]
            have h1 : y₁ = c₂ w • w + y₂ - c₁ w • w := eq_sub_of_add_eq' heq
            rw [h1]; abel
          have hy1W : y₁ ∈ cone W := openCone_subset_cone (hTsub σ₁ (Finset.mem_filter.mp hσ₁).1) hy₁
          rw [hy1_eq] at hy1W
          exact hvis_all σ₂ hσ₂ y₂ hy₂ (c₂ w - c₁ w) (sub_pos.mpr hlt) hy1W
        · have hy_eq : y₁ = y₂ := by rw [heqt] at heq; exact add_left_cancel heq
          rw [hy_eq] at hy₁
          exact Set.disjoint_left.mp
            (hTdisj σ₁ (Finset.mem_filter.mp hσ₁).1 σ₂ (Finset.mem_filter.mp hσ₂).1 hσne) hy₁ hy₂
        · have hy2_eq : y₂ = y₁ + (c₁ w - c₂ w) • w := by
            rw [sub_smul]
            have h1 : y₂ = c₁ w • w + y₁ - c₂ w • w := eq_sub_of_add_eq' heq.symm
            rw [h1]; abel
          have hy2W : y₂ ∈ cone W := openCone_subset_cone (hTsub σ₂ (Finset.mem_filter.mp hσ₂).1) hy₂
          rw [hy2_eq] at hy2W
          exact hvis_all σ₁ hσ₁ y₁ hy₁ (c₁ w - c₂ w) (sub_pos.mpr hgt) hy2W
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hx
        by_cases hxW : x ∈ cone W
        · rw [hTcov, Set.mem_iUnion] at hxW
          rcases hxW with ⟨σ, hxσ⟩
          rw [Set.mem_iUnion] at hxσ
          rcases hxσ with ⟨hσT, hxopen⟩
          exact ⟨σ, Finset.mem_union_left _ hσT, hxopen⟩
        · rcases hvis_cover x hx hxW with ⟨σ, hσvis, hxopen⟩
          exact ⟨insert w σ, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσvis), hxopen⟩
      · rintro ⟨τ, hτ, hxopen⟩
        have hτsub : τ ⊆ insert w W := by
          rcases Finset.mem_union.mp hτ with hτT | hτim
          · exact Finset.Subset.trans (hTsub τ hτT) (Finset.subset_insert w W)
          · rcases Finset.mem_image.mp hτim with ⟨σ, hσ, rfl⟩
            exact Finset.insert_subset_insert w (hTsub σ (Finset.mem_filter.mp hσ).1)
        exact openCone_subset_cone hτsub hxopen

end ConePartition

/-! ### Part 3: PowerSeries cancellation over fundamental parallelepipeds -/

section PowerSeriesEhrhart

private noncomputable def geom (w : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun m => (Polynomial.X : Polynomial ℤ) ^ (m * w)

private lemma one_sub_mul_geom (w : ℕ) :
    (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ w) * PowerSeries.X) * geom w = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases k with
  | zero =>
    simp [geom]
  | succ k =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [geom, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    rw [← pow_add, Nat.succ_mul, add_comm]
    ring

private lemma coeff_prod_geom {α : Type*} [DecidableEq α] (σ : Finset α) (w : α → ℕ) (k : ℕ) :
    PowerSeries.coeff k (∏ a ∈ σ, geom (w a)) =
      ∑ q ∈ (Finset.univ : Finset (σ → Fin (k + 1))).filter (fun q => ∑ a : σ, (q a).val = k),
        (Polynomial.X : Polynomial ℤ) ^ (∑ a : σ, (q a).val * w a.1) := by
  induction σ using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    have huniv : (Finset.univ : Finset ((∅ : Finset α) → Fin (k + 1))) = {isEmptyElim} := by
      ext q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext a; exact isEmptyElim a
    rw [huniv]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  | insert a σ haσ ih =>
    rw [Finset.prod_insert haσ, PowerSeries.coeff_mul]
    simp_rw [ih, geom, PowerSeries.coeff_mk, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp =>
        let a_val : ℕ := p.1.1
        fun x : (insert a σ : Finset α) =>
          if hx : x.1 = a then ⟨a_val, by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).1; omega⟩
          else
            let xσ : σ := ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
            ⟨(p.2 xσ).val, by
              have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).1
              have h2 := (p.2 xσ).isLt
              omega⟩)
      ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have hsum12 : p.1.1 + p.1.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp1
      have hsum2 : ∑ x : σ, (p.2 x).val = p.1.2 := (Finset.mem_filter.mp hp2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let a' : (insert a σ : Finset α) := ⟨a, Finset.mem_insert_self a σ⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a')]
      have hhead : (if h : a'.1 = a then (⟨p.1.1, by omega⟩ : Fin (k + 1))
          else ⟨0, Nat.succ_pos _⟩).val = p.1.1 := by simp [a']
      simp only [a', ↓reduceDIte]
      have htail : ∑ x ∈ Finset.univ.erase a',
          (if hx : x.1 = a then (⟨p.1.1, by omega⟩ : Fin (k + 1))
           else ⟨(p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).val, by
             have := (p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).isLt; omega⟩).val = p.1.2 := by
        trans (∑ x : σ, (p.2 x).val)
        swap; exact hsum2
        refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => Finset.ne_of_mem_erase hx (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ heq; exact Subtype.ext (by simpa using congr_arg Subtype.val heq)
        · intro y _
          refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
            Finset.mem_erase.mpr ⟨fun h => haσ (by have h' : y.1 = a := congr_arg Subtype.val h; exact h' ▸ y.2), Finset.mem_univ _⟩,
            Subtype.ext rfl⟩
        · intro x hx
          have hne : x.1 ≠ a := fun h => Finset.ne_of_mem_erase hx (Subtype.ext h)
          simp [hne]
      rw [htail, hsum12]
    · intro p₁ hp₁ p₂ hp₂ heq
      have ha1 : p₁.1.1 = p₂.1.1 := by
        have := congr_arg Fin.val (congr_fun heq ⟨a, Finset.mem_insert_self a σ⟩)
        simpa using this
      have h12_1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₁).1
      have h12_2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₂).1
      have hb1 : p₁.1.2 = p₂.1.2 := by omega
      have hfst : p₁.1 = p₂.1 := Prod.ext ha1 hb1
      cases p₁ with | mk d₁ q₁ =>
      cases p₂ with | mk d₂ q₂ =>
      dsimp only at hfst
      subst hfst
      congr 1
      funext x
      have hne : x.1 ≠ a := fun h => haσ (h ▸ x.2)
      have := congr_arg Fin.val (congr_fun heq ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
      simp only [hne, ↓reduceDIte] at this
      exact Fin.ext this
    · intro q hq
      have hqsum : ∑ x : (insert a σ : Finset α), (q x).val = k := (Finset.mem_filter.mp hq).2
      let a' : (insert a σ : Finset α) := ⟨a, Finset.mem_insert_self a σ⟩
      set m₁ : ℕ := (q a').val
      set m₂ : ℕ := k - m₁
      have hm₁_le : m₁ ≤ k := by
        rw [← hqsum]
        exact Finset.single_le_sum (f := fun x : ↥(insert a σ) => (q x).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a')
      have htail_sum : ∑ x : σ, (q ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val = m₂ := by
        have hsplit := hqsum
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a')] at hsplit
        have hbij : ∑ x ∈ Finset.univ.erase a', (q x).val =
            ∑ x : σ, (q ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val := by
          refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
            (fun h => Finset.ne_of_mem_erase hx (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ heq; exact Subtype.ext (by simpa using congr_arg Subtype.val heq)
          · intro y _
            exact ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
              Finset.mem_erase.mpr ⟨fun h => haσ (by have h' : y.1 = a := congr_arg Subtype.val h; exact h' ▸ y.2), Finset.mem_univ _⟩,
              Subtype.ext rfl⟩
          · intro _ _; rfl
        omega
      let qσ : σ → Fin (m₂ + 1) := fun x =>
        ⟨(q ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val, by
          have : (q ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val ≤ m₂ := by
            rw [← htail_sum]
            exact Finset.single_le_sum (f := fun y : σ => (q ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
          omega⟩
      refine ⟨⟨(m₁, m₂), qσ⟩, Finset.mem_sigma.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail_sum⟩⟩, ?_⟩
      funext x
      by_cases hx : x.1 = a
      · have hx' : x = a' := Subtype.ext hx
        subst hx'
        apply Fin.ext; simp [a', m₁]
      · apply Fin.ext; simp [hx, qσ]
    · intro p hp
      rw [← pow_add]
      congr 1
      let a' : (insert a σ : Finset α) := ⟨a, Finset.mem_insert_self a σ⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a')]
      simp only [a', ↓reduceDIte]
      congr 1
      refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_erase.mpr ⟨fun h => haσ (by have h' : x.1 = a := congr_arg Subtype.val h; exact h' ▸ x.2), Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ heq; exact Subtype.ext (by simpa using congr_arg Subtype.val heq)
      · intro y hy
        have hne : y.1 ≠ a := fun h => Finset.ne_of_mem_erase hy (Subtype.ext h)
        exact ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hne⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro x _
        have hne : x.1 ≠ a := fun h => haσ (h ▸ x.2)
        simp [hne]

private lemma coeff_eq_zero_of_gt_deg {R : Type*} [CommRing R] {f g : PowerSeries R} {d₁ d₂ : ℕ}
    (hf : ∀ k, d₁ < k → PowerSeries.coeff k f = 0)
    (hg : ∀ k, d₂ < k → PowerSeries.coeff k g = 0)
    {k : ℕ} (hk : d₁ + d₂ < k) :
    PowerSeries.coeff k (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : d₁ < p.1
  · rw [hf p.1 h1, zero_mul]
  · have h2 : d₂ < p.2 := by omega
    rw [hg p.2 h2, mul_zero]

private lemma coeff_prod_one_sub_eq_zero {α : Type*} [DecidableEq α] (s : Finset α)
    (c : α → Polynomial ℤ) {k : ℕ} (hk : s.card < k) :
    PowerSeries.coeff k (∏ a ∈ s, (1 - PowerSeries.C (c a) * PowerSeries.X)) = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    simp only [Finset.card_empty] at hk
    simp [Nat.ne_of_gt hk]
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    rw [Finset.card_insert_of_notMem has] at hk
    refine coeff_eq_zero_of_gt_deg (d₁ := 1) (d₂ := s.card) ?_ (fun j hj => ih hj) (by omega)
    intro j hj
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [h0, h1]

private lemma prod_one_sub_expand {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℕ) :
    (∏ a ∈ s, (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ w a) * PowerSeries.X)) =
      ∑ S ∈ s.powerset,
        PowerSeries.C (Polynomial.C ((-1 : ℤ) ^ S.card) * (Polynomial.X : Polynomial ℤ) ^ (∑ a ∈ S, w a)) *
          PowerSeries.X ^ S.card := by
  have hrew : ∀ a : α, (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ w a) * PowerSeries.X) =
      (-(PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ w a) * PowerSeries.X) + 1) := fun a => by ring
  simp_rw [hrew]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one]
  have hterm : ∀ a : α, -(PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ w a) * PowerSeries.X) =
      PowerSeries.C (Polynomial.C (-1 : ℤ) * (Polynomial.X : Polynomial ℤ) ^ w a) * PowerSeries.X := by
    intro a; simp
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, ← map_pow, Finset.prod_pow_eq_pow_sum]

/-- Clause 1 of MO 327367: weighted Ehrhart recurrence for every DAG flow polytope. -/
private lemma clause1 (n : ℕ) (E : EdgeSet n) (b : Fin n → ℤ)
    (hDAG : ∀ e ∈ E, e.1 < e.2) :
    let integralFlows := flows E b 1
    ∀ k : ℕ, integralFlows.card < k →
      (∑ S ∈ integralFlows.powerset,
        Polynomial.C ((-1 : ℤ) ^ S.card) *
        Polynomial.X ^ (∑ f ∈ S, weight f) *
        weightedCount E b (k - S.card)) = 0 := by
  classical
  intro integralFlows k hk
  -- Embed flows into ConeSpace E = (E → ℝ) × ℝ
  let ray : BoundedFlow E b 1 → ConeSpace E := fun f => (flowVec E f, 1)
  have hray_inj : Function.Injective ray := by
    intro f₁ f₂ heq
    funext e
    have h1 : ((f₁ e).val : ℝ) = ((f₂ e).val : ℝ) := congr_fun (congr_arg Prod.fst heq) e
    exact Fin.ext (by exact_mod_cast h1)
  let W : Finset (ConeSpace E) := integralFlows.image ray
  have hW1 : ∀ w ∈ W, w.2 = 1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨f, _, rfl⟩
    rfl
  rcases exists_openCone_partition W hW1 with ⟨TW, hTWsub, hTWli, hTWdisj, hTWcov⟩
  -- Pull each τ ∈ TW back to a subset σ ⊆ integralFlows
  let pull (τ : Finset (ConeSpace E)) : Finset (BoundedFlow E b 1) :=
    integralFlows.filter fun f => ray f ∈ τ
  have hpull_img : ∀ τ ∈ TW, (pull τ).image ray = τ := by
    intro τ hτ
    ext v
    simp only [Finset.mem_image, pull, Finset.mem_filter]
    constructor
    · rintro ⟨f, ⟨_, hfτ⟩, rfl⟩; exact hfτ
    · intro hv
      rcases Finset.mem_image.mp (hTWsub τ hτ hv) with ⟨f, hfF, rfl⟩
      exact ⟨f, ⟨hfF, hv⟩, rfl⟩
  have hpull_sub : ∀ τ ∈ TW, pull τ ⊆ integralFlows := fun τ _ => Finset.filter_subset _ _
  have hpull_li : ∀ τ ∈ TW, LinearIndependent ℝ (fun f : pull τ => ray f.1) := by
    intro τ hτ
    have hli := hTWli τ hτ
    let eEquiv : pull τ ≃ τ :=
      { toFun := fun f => ⟨ray f.1, (Finset.mem_filter.mp f.2).2⟩
        invFun := fun v =>
          let h := Finset.mem_image.mp (hTWsub τ hτ v.2)
          ⟨h.choose, Finset.mem_filter.mpr ⟨h.choose_spec.1, h.choose_spec.2.symm ▸ v.2⟩⟩
        left_inv := fun f => by
          apply Subtype.ext
          apply hray_inj
          exact (Finset.mem_image.mp (hTWsub τ hτ (Finset.mem_filter.mp f.2).2)).choose_spec.2
        right_inv := fun v => by
          apply Subtype.ext
          exact (Finset.mem_image.mp (hTWsub τ hτ v.2)).choose_spec.2 }
    have hcomp : (fun f : pull τ => ray f.1) = (Subtype.val : τ → ConeSpace E) ∘ eEquiv := rfl
    rw [hcomp]
    exact hli.comp eEquiv eEquiv.injective
  -- Every flow g ∈ flows E b m embeds into cone W
  let toV {m : ℕ} (g : BoundedFlow E b m) : ConeSpace E := (flowVec E g, (m : ℝ))
  have hmem_cone : ∀ (m : ℕ) (g : BoundedFlow E b m), g ∈ flows E b m → toV g ∈ cone W := by
    intro m g hg
    have hbalg : ∀ i, balance E (fun e => (g e).val) i = (m : ℤ) * b i :=
      (Finset.mem_filter.mp hg).2
    cases m with
    | zero =>
      have hg0 : flowVec E g = 0 := by
        refine eq_zero_of_balanceR_eq_zero E hDAG (fun e => Nat.cast_nonneg _) fun i => ?_
        rw [show flowVec E g = fun e => ((g e).val : ℝ) from rfl, balanceR_of_nat, hbalg i]
        simp
      refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
      simp [toV, hg0]
    | succ m =>
      set m1 : ℝ := ((m + 1 : ℕ) : ℝ)
      have hm1_pos : 0 < m1 := Nat.cast_pos.mpr (Nat.succ_pos m)
      let x : E → ℝ := m1⁻¹ • flowVec E g
      have hx_nn : ∀ e, 0 ≤ x e := fun e => mul_nonneg (inv_nonneg.mpr hm1_pos.le) (Nat.cast_nonneg _)
      have hx_bal : ∀ i, balanceR E x i = (b i : ℝ) := fun i => by
        dsimp [x]
        rw [balanceR_smul, show flowVec E g = fun e => ((g e).val : ℝ) from rfl, balanceR_of_nat, hbalg i]
        have hcast : (((m + 1 : ℕ) : ℤ) * b i : ℝ) = m1 * (b i : ℝ) := by dsimp [m1]; push_cast; rfl
        rw [Int.cast_mul, show (((m + 1 : ℕ) : ℤ) : ℝ) = m1 from by dsimp [m1]; push_cast; rfl]
        have hm1_ne : m1 ≠ 0 := ne_of_gt hm1_pos
        field_simp [hm1_ne]
      have hx_hull := mem_convexHull_of_balanceR E hDAG b (Fintype.card E) x
        (by exact Finset.card_le_univ _) hx_nn hx_bal
      rw [convexHull_eq] at hx_hull
      rcases hx_hull with ⟨ι, t, α, z, hα0, hαsum, hzmem, hcomb⟩
      -- Map each z j back to integralFlows
      have hchoose : ∀ j ∈ t, ∃ f ∈ integralFlows, flowVec E f = z j := by
        intro j hj
        rcases hzmem j hj with ⟨f, hf, hfeq⟩
        exact ⟨f, hf, hfeq⟩
      choose fz hfz_mem hfz_eq using hchoose
      let c : ConeSpace E → ℝ := fun v =>
        ∑ j ∈ t.attach, if ray (fz j.1 j.2) = v then m1 * α j.1 else 0
      refine ⟨c, fun v _ => Finset.sum_nonneg fun j _ => ?_, ?_⟩
      · split_ifs
        · exact mul_nonneg hm1_pos.le (hα0 j.1 j.2)
        · exact le_rfl
      · have hsum_c : ∑ v ∈ W, c v • v = ∑ j ∈ t.attach, (m1 * α j.1) • ray (fz j.1 j.2) := by
          simp only [c, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmemW : ray (fz j.1 j.2) ∈ W := Finset.mem_image_of_mem ray (hfz_mem j.1 j.2)
          simp only [ite_smul, zero_smul, Finset.sum_ite_eq, hmemW, ↓reduceIte]
        rw [hsum_c]
        apply Prod.ext
        · rw [Prod.fst_sum]
          have h1 : (∑ j ∈ t.attach, ((m1 * α j.1) • ray (fz j.1 j.2)).1) =
              m1 • (∑ j ∈ t, α j • z j) := by
            rw [Finset.smul_sum, ← Finset.sum_attach t]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [ray, Prod.smul_fst, hfz_eq j.1 j.2, mul_smul]
          rw [h1, show (∑ j ∈ t, α j • z j) = t.centerMass α z from by
              rw [Finset.centerMass_eq_of_sum_1 t z hαsum], hcomb]
          dsimp [toV, x]
          rw [smul_inv_smul₀ (ne_of_gt hm1_pos)]
        · rw [Prod.snd_sum]
          have h2 : (∑ j ∈ t.attach, ((m1 * α j.1) • ray (fz j.1 j.2)).2) = m1 * ∑ j ∈ t, α j := by
            rw [Finset.mul_sum, ← Finset.sum_attach t]
            refine Finset.sum_congr rfl fun j _ => by simp [ray]
          rw [h2, hαsum, mul_one]
  -- Partition flows E b m across τ ∈ TW
  let LatIn (τ : Finset (ConeSpace E)) (m : ℕ) : Finset (BoundedFlow E b m) :=
    (flows E b m).filter fun g => toV g ∈ openCone τ
  have hweight_sum : ∀ m : ℕ, weightedCount E b m =
      ∑ τ ∈ TW, ∑ g ∈ LatIn τ m, (Polynomial.X : Polynomial ℤ) ^ weight g := by
    intro m
    unfold weightedCount
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [Finset.mem_biUnion, LatIn, Finset.mem_filter]
      constructor
      · intro hg
        have hm := hmem_cone m g hg
        rw [hTWcov, Set.mem_iUnion] at hm
        rcases hm with ⟨τ, hτ⟩
        rw [Set.mem_iUnion] at hτ
        rcases hτ with ⟨hτTW, hopen⟩
        exact ⟨τ, hτTW, hg, hopen⟩
      · rintro ⟨_, _, hg, _⟩; exact hg
    · intro τ₁ h₁ τ₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      exact Set.disjoint_left.mp (hTWdisj τ₁ h₁ τ₂ h₂ hne)
        (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2
  -- Define generating series G and per-cone series F_τ
  let G : PowerSeries (Polynomial ℤ) := PowerSeries.mk fun m => weightedCount E b m
  let Fτ (τ : Finset (ConeSpace E)) : PowerSeries (Polynomial ℤ) :=
    PowerSeries.mk fun m => ∑ g ∈ LatIn τ m, (Polynomial.X : Polynomial ℤ) ^ weight g
  have hG_eq : G = ∑ τ ∈ TW, Fτ τ := by
    apply PowerSeries.ext; intro m
    simp only [G, Fτ, map_sum, PowerSeries.coeff_mk]
    exact hweight_sum m
  -- For each τ ∈ TW, show Fτ τ = Pτ * ∏ f ∈ pull τ, geom (weight f) with deg Pτ ≤ (pull τ).card
  have hFτ_factor : ∀ τ ∈ TW,
      ∃ P : PowerSeries (Polynomial ℤ),
        (∀ m, (pull τ).card < m → PowerSeries.coeff m P = 0) ∧
        Fτ τ = P * ∏ f ∈ pull τ, geom (weight f) := by
    intro τ hτ
    let σ := pull τ
    have hσimg : σ.image ray = τ := hpull_img τ hτ
    have hσli : LinearIndependent ℝ (fun f : σ => ray f.1) := hpull_li τ hτ
    -- Fundamental parallelepiped at height m
    let fund (m : ℕ) : Finset (BoundedFlow E b m) :=
      (flows E b m).filter fun g =>
        ∃ r : σ → ℝ, (∀ f : σ, 0 < r f ∧ r f ≤ 1) ∧ toV g = ∑ f : σ, r f • ray f.1
    let P : PowerSeries (Polynomial ℤ) :=
      PowerSeries.mk fun m => ∑ g ∈ fund m, (Polynomial.X : Polynomial ℤ) ^ weight g
    refine ⟨P, ?_, ?_⟩
    · intro m hm
      simp only [P, PowerSeries.coeff_mk]
      refine Finset.sum_eq_zero fun g hg => ?_
      exfalso
      rcases (Finset.mem_filter.mp hg).2 with ⟨r, hr, hgeq⟩
      have h2 := congr_arg Prod.snd hgeq
      rw [Prod.snd_sum] at h2
      have hle : (m : ℝ) ≤ (σ.card : ℝ) := by
        calc (m : ℝ) = ∑ f : σ, (r f • ray f.1).2 := h2
          _ = ∑ f : σ, r f := Finset.sum_congr rfl fun f _ => by simp [ray]
          _ ≤ ∑ _f : σ, (1 : ℝ) := Finset.sum_le_sum fun f _ => (hr f).2
          _ = (σ.card : ℝ) := by simp
      have hmle : m ≤ σ.card := by exact_mod_cast hle
      change σ.card < m at hm
      omega
    · -- Prove Fτ τ = P * ∏ f ∈ σ, geom (weight f) coefficientwise
      apply PowerSeries.ext; intro m
      rw [PowerSeries.coeff_mul]
      simp only [Fτ, P, PowerSeries.coeff_mk]
      simp_rw [coeff_prod_geom (pull τ) weight, Finset.sum_mul, Finset.mul_sum]
      -- Flatten RHS into a triple sum over (p ∈ antidiagonal m, g₀ ∈ fund p.1, q ∈ filter)
      -- Biject LatIn τ m with {(p, g₀, q)}!
      -- Helper: unique openCone coordinates for g ∈ LatIn τ m
      have hcoords : ∀ g ∈ LatIn τ m,
          ∃ lam : σ → ℝ, (∀ f : σ, 0 < lam f) ∧ toV g = ∑ f : σ, lam f • ray f.1 := by
        intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨c, hc, hceq⟩
        refine ⟨fun f => c (ray f.1), fun f => hc (ray f.1) (Finset.mem_filter.mp f.2).2, ?_⟩
        rw [hceq, ← hσimg, Finset.sum_image (fun a _ b _ h => hray_inj h), ← Finset.sum_attach σ]
        rfl
      -- Uniqueness of coordinates by hσli
      have huniq : ∀ (a₁ a₂ : σ → ℝ),
          (∑ f : σ, a₁ f • ray f.1) = (∑ f : σ, a₂ f • ray f.1) → a₁ = a₂ := by
        intro a₁ a₂ h
        funext f
        have hsub : ∑ x : σ, (a₁ x - a₂ x) • ray x.1 = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
        have hz := linearIndependent_iff'.mp hσli Finset.univ (fun x => a₁ x - a₂ x) hsub f (Finset.mem_univ f)
        linarith
      -- Rewrite RHS as single sum over Sigma
      have hrhs :
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            ∑ g₀ ∈ fund p.1,
              ∑ q ∈ (Finset.univ : Finset (σ → Fin (p.2 + 1))).filter (fun q => ∑ f : σ, (q f).val = p.2),
                (Polynomial.X : Polynomial ℤ) ^ weight g₀ *
                  (Polynomial.X : Polynomial ℤ) ^ (∑ f : σ, (q f).val * weight f.1)) =
          ∑ g ∈ LatIn τ m, (Polynomial.X : Polynomial ℤ) ^ weight g := by
        -- Convert nested sum to Sigma over (p, (g₀, q))
        let Sinner (p : ℕ × ℕ) :=
          (fund p.1) ×ˢ ((Finset.univ : Finset (σ → Fin (p.2 + 1))).filter (fun q => ∑ f : σ, (q f).val = p.2))
        have hnest :
            (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              ∑ g₀ ∈ fund p.1,
                ∑ q ∈ (Finset.univ : Finset (σ → Fin (p.2 + 1))).filter (fun q => ∑ f : σ, (q f).val = p.2),
                  (Polynomial.X : Polynomial ℤ) ^ weight g₀ *
                    (Polynomial.X : Polynomial ℤ) ^ (∑ f : σ, (q f).val * weight f.1)) =
            ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).sigma Sinner,
              (Polynomial.X : Polynomial ℤ) ^ (weight x.2.1 + ∑ f : σ, (x.2.2 f).val * weight f.1) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun g₀ _ => Finset.sum_congr rfl fun q _ => by rw [← pow_add]
        rw [hnest]
        -- Build explicit map from (p, g₀, q) to g ∈ LatIn τ m
        have hmk_bal : ∀ (x : (p : ℕ × ℕ) × (BoundedFlow E b p.1 × (σ → Fin (p.2 + 1)))),
            x ∈ (Finset.HasAntidiagonal.antidiagonal m).sigma Sinner →
            ∀ i, balance E (fun e => (x.2.1 e).val + ∑ f : σ, (x.2.2 f).val * (f.1 e).val) i = (m : ℤ) * b i := by
          intro x hx i
          rcases Finset.mem_sigma.mp hx with ⟨hp, hxq⟩
          have hp_eq : x.1.1 + x.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rcases Finset.mem_product.mp hxq with ⟨hg₀, hq⟩
          have hg₀_bal : balance E (fun e => (x.2.1 e).val) i = (x.1.1 : ℤ) * b i :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hg₀).1).2 i
          have hq_sum : ∑ f : σ, (x.2.2 f).val = x.1.2 := (Finset.mem_filter.mp hq).2
          have hf_bal : ∀ f : σ, balance E (fun e => (f.1 e).val) i = (1 : ℤ) * b i := fun f =>
            (Finset.mem_filter.mp (hpull_sub τ hτ f.2)).2 i
          have hreal : (balance E (fun e => (x.2.1 e).val + ∑ f : σ, (x.2.2 f).val * (f.1 e).val) i : ℝ) =
              ((m : ℤ) * b i : ℝ) := by
            rw [← balanceR_of_nat]
            have hfun : (fun e : E => (((x.2.1 e).val + ∑ f : σ, (x.2.2 f).val * (f.1 e).val : ℕ) : ℝ)) =
                flowVec E x.2.1 + ∑ f : σ, ((x.2.2 f).val : ℝ) • flowVec E f.1 := by
              funext e
              simp only [flowVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              push_cast; rfl
            rw [hfun, balanceR_add]
            have hsum_bal : ∀ s : Finset σ,
                balanceR E (∑ f ∈ s, ((x.2.2 f).val : ℝ) • flowVec E f.1) i =
                  (∑ f ∈ s, ((x.2.2 f).val : ℝ)) * (b i : ℝ) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp [balanceR]
              | insert f s hfs ihs =>
                rw [Finset.sum_insert hfs, balanceR_add, balanceR_smul, ihs, Finset.sum_insert hfs]
                have : balanceR E (flowVec E f.1) i = (b i : ℝ) := by
                  rw [show flowVec E f.1 = fun e => ((f.1 e).val : ℝ) from rfl, balanceR_of_nat, hf_bal f]
                  simp
                rw [this]; ring
            rw [hsum_bal Finset.univ, show flowVec E x.2.1 = fun e => ((x.2.1 e).val : ℝ) from rfl,
              balanceR_of_nat, hg₀_bal]
            have hqR : (∑ f : σ, ((x.2.2 f).val : ℝ)) = (x.1.2 : ℝ) := by
              exact_mod_cast hq_sum
            rw [hqR]
            have hmR : (m : ℝ) = (x.1.1 : ℝ) + (x.1.2 : ℝ) := by exact_mod_cast hp_eq.symm
            push_cast
            rw [hmR]; ring
          exact_mod_cast hreal
        refine Finset.sum_bij
          (fun x hx => fun e =>
            ⟨(x.2.1 e).val + ∑ f : σ, (x.2.2 f).val * (f.1 e).val,
              nat_flow_lt_bound E hDAG b m (hmk_bal x hx) e⟩)
          ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨hp, hxq⟩
          have hp_eq : x.1.1 + x.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rcases Finset.mem_product.mp hxq with ⟨hg₀, hq⟩
          have hq_sum : ∑ f : σ, (x.2.2 f).val = x.1.2 := (Finset.mem_filter.mp hq).2
          rcases (Finset.mem_filter.mp hg₀).2 with ⟨r, hr, hg₀eq⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_bal x hx⟩, ?_⟩
          have hvec : toV (fun e => ⟨(x.2.1 e).val + ∑ f : σ, (x.2.2 f).val * (f.1 e).val,
              nat_flow_lt_bound E hDAG b m (hmk_bal x hx) e⟩ : BoundedFlow E b m) =
              ∑ f : σ, (r f + ((x.2.2 f).val : ℝ)) • ray f.1 := by
            have hadd : toV (fun e => ⟨(x.2.1 e).val + ∑ f : σ, (x.2.2 f).val * (f.1 e).val,
                nat_flow_lt_bound E hDAG b m (hmk_bal x hx) e⟩ : BoundedFlow E b m) =
                toV x.2.1 + ∑ f : σ, ((x.2.2 f).val : ℝ) • ray f.1 := by
              apply Prod.ext
              · funext e
                simp only [toV, flowVec, ray, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
                  Finset.sum_apply]
                push_cast; rfl
              · simp only [toV, ray, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one]
                have hqR : (∑ f : σ, ((x.2.2 f).val : ℝ)) = (x.1.2 : ℝ) := by exact_mod_cast hq_sum
                rw [hqR]; exact_mod_cast hp_eq.symm
            rw [hadd, hg₀eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ => (add_smul _ _ _).symm
          rw [hvec]
          let cfun : ConeSpace E → ℝ := fun v => if h : v ∈ τ then
              let f : σ := ⟨(Finset.mem_image.mp (hTWsub τ hτ h)).choose,
                Finset.mem_filter.mpr ⟨(Finset.mem_image.mp (hTWsub τ hτ h)).choose_spec.1,
                  (Finset.mem_image.mp (hTWsub τ hτ h)).choose_spec.2.symm ▸ h⟩⟩
              r f + ((x.2.2 f).val : ℝ) else 0
          refine ⟨cfun, fun v hv => by
              dsimp only [cfun]; simp only [hv, ↓reduceDIte]
              exact add_pos_of_pos_of_nonneg (hr _).1 (Nat.cast_nonneg _),
            ?_⟩
          rw [← hσimg, Finset.sum_image (fun a _ b _ h => hray_inj h), ← Finset.sum_attach σ]
          refine Finset.sum_congr rfl fun f _ => ?_
          have hmemτ : ray f.1 ∈ τ := (Finset.mem_filter.mp f.2).2
          dsimp only [cfun]; simp only [hmemτ, ↓reduceDIte]
          have hfeq : f = ⟨(Finset.mem_image.mp (hTWsub τ hτ hmemτ)).choose,
              Finset.mem_filter.mpr ⟨(Finset.mem_image.mp (hTWsub τ hτ hmemτ)).choose_spec.1,
                (Finset.mem_image.mp (hTWsub τ hτ hmemτ)).choose_spec.2.symm ▸ hmemτ⟩⟩ := by
            apply Subtype.ext
            apply hray_inj
            exact (Finset.mem_image.mp (hTWsub τ hτ hmemτ)).choose_spec.2.symm
          rw [← hfeq]
        · -- Injectivity via linear independence + unique integer ceiling decomposition
          intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨hp₁, hxq₁⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨hp₂, hxq₂⟩
          rcases Finset.mem_product.mp hxq₁ with ⟨hg₁, hq₁⟩
          rcases Finset.mem_product.mp hxq₂ with ⟨hg₂, hq₂⟩
          rcases (Finset.mem_filter.mp hg₁).2 with ⟨r₁, hr₁, hg₁eq⟩
          rcases (Finset.mem_filter.mp hg₂).2 with ⟨r₂, hr₂, hg₂eq⟩
          have hp₁_eq : x₁.1.1 + x₁.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁
          have hp₂_eq : x₂.1.1 + x₂.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂
          have hq₁_sum : ∑ f : σ, (x₁.2.2 f).val = x₁.1.2 := (Finset.mem_filter.mp hq₁).2
          have hq₂_sum : ∑ f : σ, (x₂.2.2 f).val = x₂.1.2 := (Finset.mem_filter.mp hq₂).2
          have hsum_eq : (∑ f : σ, (r₁ f + ((x₁.2.2 f).val : ℝ)) • ray f.1) =
              (∑ f : σ, (r₂ f + ((x₂.2.2 f).val : ℝ)) • ray f.1) := by
            have h1 : toV (fun e => ⟨(x₁.2.1 e).val + ∑ f : σ, (x₁.2.2 f).val * (f.1 e).val,
                nat_flow_lt_bound E hDAG b m (hmk_bal x₁ hx₁) e⟩ : BoundedFlow E b m) =
                ∑ f : σ, (r₁ f + ((x₁.2.2 f).val : ℝ)) • ray f.1 := by
              have hadd : toV (fun e => ⟨(x₁.2.1 e).val + ∑ f : σ, (x₁.2.2 f).val * (f.1 e).val,
                  nat_flow_lt_bound E hDAG b m (hmk_bal x₁ hx₁) e⟩ : BoundedFlow E b m) =
                  toV x₁.2.1 + ∑ f : σ, ((x₁.2.2 f).val : ℝ) • ray f.1 := by
                apply Prod.ext
                · funext e; simp only [toV, flowVec, ray, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
                    Finset.sum_apply]; push_cast; rfl
                · simp only [toV, ray, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one]
                  rw [show (∑ f : σ, ((x₁.2.2 f).val : ℝ)) = (x₁.1.2 : ℝ) by exact_mod_cast hq₁_sum]
                  exact_mod_cast hp₁_eq.symm
              rw [hadd, hg₁eq, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun f _ => (add_smul _ _ _).symm
            have h2 : toV (fun e => ⟨(x₂.2.1 e).val + ∑ f : σ, (x₂.2.2 f).val * (f.1 e).val,
                nat_flow_lt_bound E hDAG b m (hmk_bal x₂ hx₂) e⟩ : BoundedFlow E b m) =
                ∑ f : σ, (r₂ f + ((x₂.2.2 f).val : ℝ)) • ray f.1 := by
              have hadd : toV (fun e => ⟨(x₂.2.1 e).val + ∑ f : σ, (x₂.2.2 f).val * (f.1 e).val,
                  nat_flow_lt_bound E hDAG b m (hmk_bal x₂ hx₂) e⟩ : BoundedFlow E b m) =
                  toV x₂.2.1 + ∑ f : σ, ((x₂.2.2 f).val : ℝ) • ray f.1 := by
                apply Prod.ext
                · funext e; simp only [toV, flowVec, ray, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
                    Finset.sum_apply]; push_cast; rfl
                · simp only [toV, ray, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one]
                  rw [show (∑ f : σ, ((x₂.2.2 f).val : ℝ)) = (x₂.1.2 : ℝ) by exact_mod_cast hq₂_sum]
                  exact_mod_cast hp₂_eq.symm
              rw [hadd, hg₂eq, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun f _ => (add_smul _ _ _).symm
            rw [← h1, ← h2, heq]
          have hcoord_eq := huniq _ _ hsum_eq
          have hqval_eq : ∀ f : σ, (x₁.2.2 f).val = (x₂.2.2 f).val := by
            intro f
            have hf := congr_fun hcoord_eq f
            have h1 := hr₁ f
            have h2 := hr₂ f
            have hlt1 : ((x₁.2.2 f).val : ℝ) < ((x₂.2.2 f).val : ℝ) + 1 := by linarith
            have hlt2 : ((x₂.2.2 f).val : ℝ) < ((x₁.2.2 f).val : ℝ) + 1 := by linarith
            have hn1 : (x₁.2.2 f).val < (x₂.2.2 f).val + 1 := by exact_mod_cast hlt1
            have hn2 : (x₂.2.2 f).val < (x₁.2.2 f).val + 1 := by exact_mod_cast hlt2
            omega
          have hp2_eq : x₁.1.2 = x₂.1.2 := by
            rw [← hq₁_sum, ← hq₂_sum]; exact Finset.sum_congr rfl fun f _ => hqval_eq f
          have hp1_eq : x₁.1.1 = x₂.1.1 := by omega
          have hfst : x₁.1 = x₂.1 := Prod.ext hp1_eq hp2_eq
          cases x₁ with | mk d₁ y₁ =>
          cases x₂ with | mk d₂ y₂ =>
          dsimp only at hfst
          subst hfst
          congr 1
          apply Prod.ext
          · funext e
            apply Fin.ext
            have h0 := congr_arg Fin.val (congr_fun heq e)
            dsimp only at h0
            have hs : (∑ f : σ, (y₁.2 f).val * (f.1 e).val) = ∑ f : σ, (y₂.2 f).val * (f.1 e).val :=
              Finset.sum_congr rfl fun f _ => by rw [hqval_eq f]
            omega
          · funext f; exact Fin.ext (hqval_eq f)
        · -- Surjectivity: peel q f := ⌈lam f⌉₊ - 1
          intro g hg
          rcases hcoords g hg with ⟨lam, hlam, hgeq⟩
          let qNat : σ → ℕ := fun f => ⌈lam f⌉₊ - 1
          let r : σ → ℝ := fun f => lam f - (qNat f : ℝ)
          have hr_bds : ∀ f : σ, 0 < r f ∧ r f ≤ 1 := by
            intro f
            have hceil_pos : 1 ≤ ⌈lam f⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
              intro h0
              have := Nat.ceil_eq_zero.mp h0
              linarith [hlam f])
            have hq_succ : qNat f + 1 = ⌈lam f⌉₊ := Nat.sub_add_cancel hceil_pos
            have hle1 : lam f ≤ (qNat f : ℝ) + 1 := by
              have : lam f ≤ (⌈lam f⌉₊ : ℝ) := Nat.le_ceil (lam f)
              rw [← hq_succ] at this; push_cast at this; exact this
            have hgt0 : (qNat f : ℝ) < lam f := by
              by_contra hle
              push Not at hle
              have hc : ⌈lam f⌉₊ ≤ qNat f := Nat.ceil_le.mpr hle
              omega
            exact ⟨sub_pos.mpr hgt0, by linarith⟩
          set m₂ : ℕ := ∑ f : σ, qNat f
          have hm₂_le : m₂ ≤ m := by
            have h2 := congr_arg Prod.snd hgeq
            rw [Prod.snd_sum] at h2
            have hle : (m₂ : ℝ) ≤ (m : ℝ) := by
              calc (m₂ : ℝ) = ∑ f : σ, (qNat f : ℝ) := by dsimp [m₂]; push_cast; rfl
                _ ≤ ∑ f : σ, lam f := Finset.sum_le_sum fun f _ => by linarith [(hr_bds f).1]
                _ = ∑ f : σ, (lam f • ray f.1).2 := Finset.sum_congr rfl fun f _ => by simp [ray]
                _ = (m : ℝ) := h2.symm
            exact_mod_cast hle
          set m₁ : ℕ := m - m₂
          have hsub_le : ∀ e : E, ∑ f : σ, qNat f * (f.1 e).val ≤ (g e).val := by
            intro e
            have h1 := congr_fun (congr_arg Prod.fst hgeq) e
            rw [Prod.fst_sum, Finset.sum_apply] at h1
            have hle : ((∑ f : σ, qNat f * (f.1 e).val : ℕ) : ℝ) ≤ ((g e).val : ℝ) := by
              calc ((∑ f : σ, qNat f * (f.1 e).val : ℕ) : ℝ)
                  = ∑ f : σ, (qNat f : ℝ) * ((f.1 e).val : ℝ) := by push_cast; rfl
                _ ≤ ∑ f : σ, lam f * ((f.1 e).val : ℝ) := Finset.sum_le_sum fun f _ =>
                    mul_le_mul_of_nonneg_right (by linarith [(hr_bds f).1]) (Nat.cast_nonneg _)
                _ = ((g e).val : ℝ) := by
                    simpa [toV, flowVec, ray] using h1.symm
            exact_mod_cast hle
          let g₀Nat : E → ℕ := fun e => (g e).val - ∑ f : σ, qNat f * (f.1 e).val
          have hg₀_bal : ∀ i, balance E g₀Nat i = (m₁ : ℤ) * b i := by
            intro i
            have hg_bal : balance E (fun e => (g e).val) i = (m : ℤ) * b i :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 i
            have hf_bal : ∀ f : σ, balance E (fun e => (f.1 e).val) i = (1 : ℤ) * b i := fun f =>
              (Finset.mem_filter.mp (hpull_sub τ hτ f.2)).2 i
            have hreal : (balance E g₀Nat i : ℝ) = ((m₁ : ℤ) * b i : ℝ) := by
              rw [← balanceR_of_nat]
              have hfun : (fun e => (g₀Nat e : ℝ)) =
                  flowVec E g + (-1 : ℝ) • ∑ f : σ, (qNat f : ℝ) • flowVec E f.1 := by
                funext e
                simp only [g₀Nat, flowVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
                rw [Nat.cast_sub (hsub_le e)]
                push_cast; ring
              rw [hfun, balanceR_add, balanceR_smul]
              have hsum_bal : ∀ s : Finset σ,
                  balanceR E (∑ f ∈ s, (qNat f : ℝ) • flowVec E f.1) i =
                    (∑ f ∈ s, (qNat f : ℝ)) * (b i : ℝ) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp [balanceR]
                | insert f s hfs ihs =>
                  rw [Finset.sum_insert hfs, balanceR_add, balanceR_smul, ihs, Finset.sum_insert hfs]
                  have : balanceR E (flowVec E f.1) i = (b i : ℝ) := by
                    rw [show flowVec E f.1 = fun e => ((f.1 e).val : ℝ) from rfl, balanceR_of_nat, hf_bal f]
                    simp
                  rw [this]; ring
              rw [hsum_bal Finset.univ, show flowVec E g = fun e => ((g e).val : ℝ) from rfl,
                balanceR_of_nat, hg_bal]
              have hm2R : (∑ f : σ, (qNat f : ℝ)) = (m₂ : ℝ) := by dsimp [m₂]; push_cast; rfl
              rw [hm2R]
              have hm1R : (m₁ : ℝ) = (m : ℝ) - (m₂ : ℝ) := by exact Nat.cast_sub hm₂_le
              push_cast; rw [hm1R]; ring
            exact_mod_cast hreal
          let g₀ : BoundedFlow E b m₁ := fun e => ⟨g₀Nat e, nat_flow_lt_bound E hDAG b m₁ hg₀_bal e⟩
          have hg₀_fund : g₀ ∈ fund m₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀_bal⟩,
              ⟨r, hr_bds, ?_⟩⟩
            apply Prod.ext
            · funext e
              have h1 := congr_fun (congr_arg Prod.fst hgeq) e
              rw [Prod.fst_sum, Finset.sum_apply] at h1
              simp only [toV, flowVec, g₀, g₀Nat, ray, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, r]
              rw [Nat.cast_sub (hsub_le e)]
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              have h1' : ((g e).val : ℝ) = ∑ f : σ, lam f * ((f.1 e).val : ℝ) := by
                simpa [toV, flowVec, ray] using h1
              rw [h1']; push_cast; rfl
            · have h2 := congr_arg Prod.snd hgeq
              rw [Prod.snd_sum] at h2
              simp only [toV, ray, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one, r]
              rw [Finset.sum_sub_distrib, Nat.cast_sub hm₂_le]
              have h2' : (m : ℝ) = ∑ f : σ, lam f := by simpa [toV, ray] using h2
              rw [h2']; dsimp [m₂]; push_cast; rfl
          let qFin : σ → Fin (m₂ + 1) := fun f =>
            ⟨qNat f, by
              have : qNat f ≤ m₂ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
              omega⟩
          refine ⟨⟨(m₁, m₂), (g₀, qFin)⟩, Finset.mem_sigma.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega),
            Finset.mem_product.mpr ⟨hg₀_fund, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩, ?_⟩
          funext e
          apply Fin.ext
          dsimp [g₀, g₀Nat, qFin]
          exact Nat.sub_add_cancel (hsub_le e)
        · -- Weight equality
          intro x _
          congr 1
          unfold weight
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => by rw [← Finset.mul_sum]
      exact hrhs.symm
  -- Multiply G by D := ∏ f ∈ integralFlows, (1 - C (X^weight f) * t)
  let D : PowerSeries (Polynomial ℤ) :=
    ∏ f ∈ integralFlows, (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ weight f) * PowerSeries.X)
  have hDG_zero : PowerSeries.coeff k (D * G) = 0 := by
    rw [hG_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rcases hFτ_factor τ hτ with ⟨P, hPdeg, hFτ_eq⟩
    rw [hFτ_eq]
    have hsub := hpull_sub τ hτ
    have hD_split : D =
        (∏ f ∈ integralFlows \ pull τ,
          (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ weight f) * PowerSeries.X)) *
        (∏ f ∈ pull τ,
          (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ weight f) * PowerSeries.X)) := by
      dsimp [D]
      exact (Finset.prod_sdiff hsub).symm
    have hcancel :
        (∏ f ∈ pull τ,
          (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ weight f) * PowerSeries.X)) *
        (∏ f ∈ pull τ, geom (weight f)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f _ => one_sub_mul_geom (weight f)
    have hprod_eq : D * (P * ∏ f ∈ pull τ, geom (weight f)) =
        P * (∏ f ∈ integralFlows \ pull τ,
          (1 - PowerSeries.C ((Polynomial.X : Polynomial ℤ) ^ weight f) * PowerSeries.X)) := by
      rw [hD_split]
      calc ((∏ f ∈ integralFlows \ pull τ, _) * (∏ f ∈ pull τ, _)) *
            (P * ∏ f ∈ pull τ, geom (weight f))
          = (P * (∏ f ∈ integralFlows \ pull τ, _)) *
            ((∏ f ∈ pull τ, _) * (∏ f ∈ pull τ, geom (weight f))) := by ring
        _ = P * (∏ f ∈ integralFlows \ pull τ, _) := by rw [hcancel, mul_one]
    rw [hprod_eq]
    have hcards : (pull τ).card + (integralFlows \ pull τ).card = integralFlows.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub
      omega
    exact coeff_eq_zero_of_gt_deg hPdeg
      (fun j hj => coeff_prod_one_sub_eq_zero _ _ hj) (by omega)
  -- Expand coeff k (D * G) and match the exact target sum
  have hDG_expand : PowerSeries.coeff k (D * G) =
      ∑ S ∈ integralFlows.powerset,
        Polynomial.C ((-1 : ℤ) ^ S.card) *
        Polynomial.X ^ (∑ f ∈ S, weight f) *
        weightedCount E b (k - S.card) := by
    dsimp [D]
    rw [prod_one_sub_expand, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSle : S.card ≤ k := le_trans (Finset.card_le_card (Finset.mem_powerset.mp hS)) hk.le
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [hSle, ↓reduceIte, G, PowerSeries.coeff_mk]
  rw [← hDG_expand]
  exact hDG_zero

end PowerSeriesEhrhart

/-! ### Part 4: Clause 2 — explicit triangle DAG formula -/

section TriangleClause

private lemma triangle_mass : mass triangleBalance = 2 := by
  decide

private lemma clause2 (k : ℕ) :
    (1 - Polynomial.X) * weightedCount triangleEdges triangleBalance k =
      Polynomial.X ^ k - Polynomial.X ^ (2 * k + 1) := by
  classical
  have hm : mass triangleBalance = 2 := triangle_mass
  let e01 : triangleEdges := ⟨(0, 1), by decide⟩
  let e02 : triangleEdges := ⟨(0, 2), by decide⟩
  let e12 : triangleEdges := ⟨(1, 2), by decide⟩
  have huniv : (Finset.univ : Finset triangleEdges) = {e01, e02, e12} := by decide
  have he_cases : ∀ e : triangleEdges, e = e01 ∨ e = e02 ∨ e = e12 := by
    intro e
    have : e ∈ ({e01, e02, e12} : Finset triangleEdges) := by rw [← huniv]; exact Finset.mem_univ e
    simpa using this
  let mkFlow (m : ℕ) (hmle : m ≤ k) : BoundedFlow triangleEdges triangleBalance k := fun e =>
    if e = e01 then ⟨m, by rw [hm]; omega⟩
    else if e = e12 then ⟨m, by rw [hm]; omega⟩
    else ⟨k - m, by rw [hm]; omega⟩
  have hwc : weightedCount triangleEdges triangleBalance k =
      ∑ m ∈ Finset.range (k + 1), (Polynomial.X : Polynomial ℤ) ^ (k + m) := by
    unfold weightedCount
    symm
    refine Finset.sum_bij (fun m h => mkFlow m (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))) ?_ ?_ ?_ ?_
    · intro m h
      have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      unfold balance
      rw [huniv]
      fin_cases i
      · rw [Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
            Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton,
            Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
            Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton]
        have hne1 : e02 ≠ e01 := by decide
        have hne2 : e02 ≠ e12 := by decide
        have hne3 : e12 ≠ e01 := by decide
        simp [mkFlow, triangleBalance, hne1, hne2, e01, e02, e12]
        omega
      · rw [Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
            Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton,
            Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
            Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton]
        have hne3 : e12 ≠ e01 := by decide
        simp [mkFlow, triangleBalance, hne3, e01, e02, e12]
      · rw [Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
            Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton,
            Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
            Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton]
        have hne1 : e02 ≠ e01 := by decide
        have hne2 : e02 ≠ e12 := by decide
        have hne3 : e12 ≠ e01 := by decide
        simp [mkFlow, triangleBalance, hne1, hne2, hne3, e01, e02, e12]
        omega
    · intro m₁ h₁ m₂ h₂ heq
      have := congr_arg Fin.val (congr_fun heq e01)
      simpa [mkFlow] using this
    · intro f hf
      have hbal := (Finset.mem_filter.mp hf).2
      have hb0 := hbal 0
      have hb1 := hbal 1
      unfold balance at hb0 hb1
      rw [huniv] at hb0 hb1
      rw [Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
          Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton,
          Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
          Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton] at hb0 hb1
      have he01 : e01.val = (0, 1) := rfl
      have he02 : e02.val = (0, 2) := rfl
      have he12 : e12.val = (1, 2) := rfl
      simp only [he01, he02, he12, triangleBalance] at hb0 hb1
      norm_num at hb0 hb1
      have h12 : (f e01).val = (f e12).val := by omega
      have h02 : (f e02).val = k - (f e01).val := by omega
      have hle : (f e01).val ≤ k := by omega
      refine ⟨(f e01).val, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩
      funext e
      rcases he_cases e with rfl | rfl | rfl
      · apply Fin.ext; simp [mkFlow]
      · apply Fin.ext; simp [mkFlow, e01, e02, e12, h02]
      · apply Fin.ext; simp [mkFlow, e01, e12, h12]
    · intro m h
      have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
      congr 1
      unfold weight
      rw [huniv]
      rw [Finset.sum_insert (by decide : e01 ∉ ({e02, e12} : Finset triangleEdges)),
          Finset.sum_insert (by decide : e02 ∉ ({e12} : Finset triangleEdges)), Finset.sum_singleton]
      have hne1 : e02 ≠ e01 := by decide
      have hne2 : e02 ≠ e12 := by decide
      have hne3 : e12 ≠ e01 := by decide
      simp [mkFlow, hne1, hne2, hne3]
      omega
  rw [hwc]
  have hgeom : ((1 : Polynomial ℤ) - Polynomial.X) * ∑ m ∈ Finset.range (k + 1), Polynomial.X ^ m =
      1 - Polynomial.X ^ (k + 1) := by
    rw [mul_comm]
    exact geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) (k + 1)
  have hfactor : (∑ m ∈ Finset.range (k + 1), (Polynomial.X : Polynomial ℤ) ^ (k + m)) =
      Polynomial.X ^ k * ∑ m ∈ Finset.range (k + 1), Polynomial.X ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => pow_add _ _ _
  rw [hfactor]
  calc ((1 : Polynomial ℤ) - Polynomial.X) * (Polynomial.X ^ k * ∑ m ∈ Finset.range (k + 1), Polynomial.X ^ m)
      = Polynomial.X ^ k * (((1 : Polynomial ℤ) - Polynomial.X) * ∑ m ∈ Finset.range (k + 1), Polynomial.X ^ m) := by ring
    _ = Polynomial.X ^ k * (1 - Polynomial.X ^ (k + 1)) := by rw [hgeom]
    _ = Polynomial.X ^ k - Polynomial.X ^ (2 * k + 1) := by
        rw [mul_sub, mul_one, ← pow_add]
        congr 2; omega

end TriangleClause

private lemma main_proof :
    (∀ (n : ℕ) (E : EdgeSet n) (b : Fin n → ℤ),
      (∀ e ∈ E, e.1 < e.2) →
      let integralFlows := flows E b 1
      ∀ k : ℕ, integralFlows.card < k →
        (∑ S ∈ integralFlows.powerset,
          Polynomial.C ((-1 : ℤ) ^ S.card) *
          Polynomial.X ^ (∑ f ∈ S, weight f) *
          weightedCount E b (k - S.card)) = 0) ∧
    (∀ k : ℕ, (1 - Polynomial.X) * weightedCount triangleEdges triangleBalance k =
      Polynomial.X ^ k - Polynomial.X ^ (2 * k + 1)) :=
  ⟨clause1, clause2⟩

end OMA_mo_327367

theorem OMA.solution : type_of% @OMA.S_mo_327367.main := OMA_mo_327367.main_proof
