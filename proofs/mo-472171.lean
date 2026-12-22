import OMAStatements.S_mo_472171

/-!
# A Hamiltonian path in the 15-puzzle configuration graph (MathOverflow 472171)

We prove that the solvable connected component of the `4 × 4` 15-puzzle configuration graph
(`16! / 2 = 10,461,394,380,800` vertices) contains a Hamiltonian path:
1. General double-splicing lemmas on directed cycle decompositions along disjoint 6-tuples with
   clean forward bridges, plus joining two complementary directed cycles across one chord edge.
2. An explicit graph-preserving bijection `AlternatingGroup (Fin 14) × Fin 240 ≃ solvableComponent`
   decomposing the state graph into `14! / 2` directed 240-cycles along a fixed grid 16-cycle,
   together with universal `2 × 2` plaquette 6-cycle chords at `10` pairs of cycle slots.
3. A base merge of `A_5 × Fin 240` (`14,400` vertices) into a single directed cycle using `21`
   plaquettes, followed by a uniform inductive double-splice step ascending `A_5 < A_6 < ... < A_14`
   via `42` clean plaquettes with 90-step bridges into two complementary directed cycles `S⁻, S⁺`,
   joined across one adjacent plaquette chord to yield a Hamiltonian path.
-/

namespace MO472171

open OMA.S_mo_472171

/-! ## Section 1: Directed cycle splicing and Hamiltonian path from two cycles -/

section CycleSplice

variable {α : Type*} [Fintype α] [DecidableEq α]

def SingleCycleOn (F : Equiv.Perm α) (S : Set α) : Prop :=
  (∀ x, x ∈ S ↔ F x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S, F.SameCycle x y

omit [Fintype α] [DecidableEq α] in
lemma sameCycle_of_iterate {F : Equiv.Perm α} {x y : α} {n : ℕ} (h : (F^[n]) x = y) :
    F.SameCycle x y :=
  ⟨(n : ℤ), by simpa [zpow_natCast, Equiv.Perm.coe_pow] using h⟩

omit [DecidableEq α] in
lemma exists_pos_iterate_of_sameCycle {F : Equiv.Perm α} {x y : α} (h : F.SameCycle x y) :
    ∃ n : ℕ, 0 < n ∧ (F^[n]) x = y := by
  rcases h with ⟨k, hk⟩
  have hord : 0 < orderOf F := IsOfFinOrder.orderOf_pos (isOfFinOrder_of_finite F)
  by_cases h0 : k % (orderOf F : ℤ) = 0
  · refine ⟨orderOf F, hord, ?_⟩
    have hfk : F ^ k = 1 := by
      rw [← zpow_mod_orderOf, h0, zpow_zero]
    rw [hfk, Equiv.Perm.one_apply] at hk
    subst hk
    have hp : (F ^ orderOf F) x = x := by rw [pow_orderOf_eq_one]; rfl
    rwa [Equiv.Perm.coe_pow] at hp
  · have hnn : 0 ≤ k % (orderOf F : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord.ne')
    set n : ℕ := (k % (orderOf F : ℤ)).toNat
    have hn : (n : ℤ) = k % (orderOf F : ℤ) := Int.toNat_of_nonneg hnn
    have hnpos : 0 < n := by omega
    refine ⟨n, hnpos, ?_⟩
    have hfk : F ^ k = F ^ n := by
      rw [← zpow_mod_orderOf, ← hn, zpow_natCast]
    rw [hfk] at hk
    simpa [Equiv.Perm.coe_pow] using hk

omit [Fintype α] [DecidableEq α] in
lemma mem_of_singleCycleOn_iterate {F : Equiv.Perm α} {S : Set α}
    (hS : ∀ x, x ∈ S ↔ F x ∈ S) {x : α} (hx : x ∈ S) : ∀ n : ℕ, (F^[n]) x ∈ S
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hS _).mp (mem_of_singleCycleOn_iterate hS hx n)

omit [DecidableEq α] in
lemma mem_of_singleCycleOn_sameCycle {F : Equiv.Perm α} {S : Set α}
    (hS : ∀ x, x ∈ S ↔ F x ∈ S) {x y : α} (hx : x ∈ S) (hxy : F.SameCycle x y) : y ∈ S := by
  rcases exists_pos_iterate_of_sameCycle hxy with ⟨n, _, rfl⟩
  exact mem_of_singleCycleOn_iterate hS hx n

def cycle6 (v : Fin 6 → α) : Equiv.Perm α :=
  Equiv.swap (v 0) (v 1) * Equiv.swap (v 1) (v 2) * Equiv.swap (v 2) (v 3) *
    Equiv.swap (v 3) (v 4) * Equiv.swap (v 4) (v 5)

omit [Fintype α] in
lemma cycle6_apply_at {v : Fin 6 → α} (hv : Function.Injective v) (i : Fin 6) :
    cycle6 v (v i) = v (i + 1) := by
  have hne : ∀ j k : Fin 6, j ≠ k → v j ≠ v k := fun _ _ h => hv.ne h
  fin_cases i <;>
    simp [cycle6, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne]

omit [Fintype α] in
lemma cycle6_apply_of_notMem {v : Fin 6 → α} {x : α} (hx : x ∉ Set.range v) :
    cycle6 v x = x := by
  have hne : ∀ i : Fin 6, x ≠ v i := fun i h => hx ⟨i, h.symm⟩
  simp [cycle6, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne]

def splice6 (F : Equiv.Perm α) (v : Fin 6 → α) : Equiv.Perm α :=
  F * cycle6 v

omit [Fintype α] in
lemma splice6_apply_at (F : Equiv.Perm α) {v : Fin 6 → α} (hv : Function.Injective v)
    (i : Fin 6) : splice6 F v (v i) = F (v (i + 1)) := by
  simp [splice6, Equiv.Perm.mul_apply, cycle6_apply_at hv]

omit [Fintype α] in
lemma splice6_apply_of_notMem (F : Equiv.Perm α) {v : Fin 6 → α} {x : α}
    (hx : x ∉ Set.range v) : splice6 F v x = F x := by
  simp [splice6, Equiv.Perm.mul_apply, cycle6_apply_of_notMem hx]

def doubleSplice (F : Equiv.Perm α) (a b : Fin 6 → α) : Equiv.Perm α :=
  F * cycle6 a * cycle6 b

omit [Fintype α] in
lemma doubleSplice_apply_left (F : Equiv.Perm α) {a b : Fin 6 → α}
    (ha : Function.Injective a) (hab : Disjoint (Set.range a) (Set.range b)) (i : Fin 6) :
    doubleSplice F a b (a i) = F (a (i + 1)) := by
  have hnb : a i ∉ Set.range b := Set.disjoint_left.mp hab ⟨i, rfl⟩
  simp [doubleSplice, Equiv.Perm.mul_apply, cycle6_apply_of_notMem hnb, cycle6_apply_at ha]

omit [Fintype α] in
lemma doubleSplice_apply_right (F : Equiv.Perm α) {a b : Fin 6 → α}
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b)) (i : Fin 6) :
    doubleSplice F a b (b i) = F (b (i + 1)) := by
  have hna : b (i + 1) ∉ Set.range a := Set.disjoint_right.mp hab ⟨i + 1, rfl⟩
  simp [doubleSplice, Equiv.Perm.mul_apply, cycle6_apply_at hb, cycle6_apply_of_notMem hna]

omit [Fintype α] in
lemma doubleSplice_apply_of_notMem (F : Equiv.Perm α) {a b : Fin 6 → α} {x : α}
    (hx : x ∉ Set.range a ∪ Set.range b) : doubleSplice F a b x = F x := by
  have hna : x ∉ Set.range a := fun h => hx (Or.inl h)
  have hnb : x ∉ Set.range b := fun h => hx (Or.inr h)
  simp [doubleSplice, Equiv.Perm.mul_apply, cycle6_apply_of_notMem hna, cycle6_apply_of_notMem hnb]

def HasBridge (F : Equiv.Perm α) (a b : Fin 6 → α) (i : Fin 6) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (F^[d]) (a i) = b i ∧
    ∀ k : ℕ, 0 < k → k < d → (F^[k]) (a i) ∉ Set.range a ∪ Set.range b

omit [Fintype α] [DecidableEq α] in
lemma iterate_eq_of_avoid {F G : Equiv.Perm α} {M : Set α}
    (hFG : ∀ x, x ∉ M → G x = F x) {z : α} :
    ∀ m : ℕ, (∀ k : ℕ, k < m → (F^[k]) z ∉ M) → (G^[m]) z = (F^[m]) z
  | 0, _ => rfl
  | m + 1, hav => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_eq_of_avoid hFG m (fun k hk => hav k (Nat.lt_succ_of_lt hk)),
      hFG _ (hav m (Nat.lt_succ_self m))]

omit [Fintype α] [DecidableEq α] in
lemma first_return_ne_b {F : Equiv.Perm α} {a b : Fin 6 → α}
    (hab : Disjoint (Set.range a) (Set.range b))
    (hbr : ∀ j : Fin 6, HasBridge F a b j) {i j : Fin 6} {r : ℕ}
    (hr : 0 < r) (hmin : ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i) ∉ Set.range a ∪ Set.range b) :
    (F^[r]) (b i) ≠ b j := by
  intro heq
  rcases hbr j with ⟨d, hd, hdj, havj⟩
  have hinj : ∀ t : ℕ, Function.Injective (F^[t]) := fun t => F.injective.iterate t
  rcases lt_trichotomy r d with hlt | rfl | hgt
  · have h1 : (F^[r]) ((F^[d - r]) (a j)) = (F^[r]) (b i) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hdj, heq]
    have h2 : (F^[d - r]) (a j) = b i := hinj r h1
    exact havj (d - r) (by omega) (by omega) (h2 ▸ Or.inr ⟨i, rfl⟩)
  · have h2 : a j = b i := hinj r (hdj.trans heq.symm)
    exact Set.disjoint_left.mp hab ⟨j, rfl⟩ (h2 ▸ ⟨i, rfl⟩)
  · have h1 : (F^[d]) ((F^[r - d]) (b i)) = (F^[d]) (a j) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le, heq, hdj]
    have h2 : (F^[r - d]) (b i) = a j := hinj d h1
    exact hmin (r - d) (by omega) (by omega) (h2 ▸ Or.inl ⟨j, rfl⟩)

omit [DecidableEq α] in
lemma return_arc_singleton {F : Equiv.Perm α} {a b : Fin 6 → α} {S : Set α}
    (hS : SingleCycleOn F S) (hab : Disjoint (Set.range a) (Set.range b))
    (hbr : ∀ j : Fin 6, HasBridge F a b j) {i : Fin 6}
    (hai : a i ∈ S) (honly : ∀ j : Fin 6, a j ∈ S → j = i) :
    ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i) = a i ∧
      ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i) ∉ Set.range a ∪ Set.range b := by
  classical
  rcases hbr i with ⟨d, _, hdi, _⟩
  have hbi : b i ∈ S := hdi ▸ mem_of_singleCycleOn_iterate hS.1 hai d
  have hex : ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i) ∈ Set.range a ∪ Set.range b := by
    rcases exists_pos_iterate_of_sameCycle (hS.2 _ hbi _ hai) with ⟨n, hn, hni⟩
    exact ⟨n, hn, Or.inl ⟨i, hni.symm⟩⟩
  let r := Nat.find hex
  have hr : 0 < r ∧ (F^[r]) (b i) ∈ Set.range a ∪ Set.range b := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i) ∉ Set.range a ∪ Set.range b :=
    fun k hk hlt hmem => Nat.find_min hex hlt ⟨hk, hmem⟩
  refine ⟨r, hr.1, ?_, hmin⟩
  rcases hr.2 with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hjS : a j ∈ S := hj ▸ mem_of_singleCycleOn_iterate hS.1 hbi r
    rw [← hj, honly j hjS]
  · exact False.elim (first_return_ne_b hab hbr hr.1 hmin hj.symm)

omit [DecidableEq α] in
lemma return_arc_pair {F : Equiv.Perm α} {a b : Fin 6 → α} {S : Set α}
    (hS : SingleCycleOn F S) (ha : Function.Injective a)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hbr : ∀ j : Fin 6, HasBridge F a b j) {i₁ i₂ : Fin 6} (hne : i₁ ≠ i₂)
    (h1 : a i₁ ∈ S) (h2 : a i₂ ∈ S) (honly : ∀ j : Fin 6, a j ∈ S → j = i₁ ∨ j = i₂) :
    ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i₁) = a i₂ ∧
      ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i₁) ∉ Set.range a ∪ Set.range b := by
  classical
  rcases hbr i₁ with ⟨d, hd, hdi, havi⟩
  have hbi : b i₁ ∈ S := hdi ▸ mem_of_singleCycleOn_iterate hS.1 h1 d
  have hex : ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i₁) ∈ Set.range a ∪ Set.range b := by
    rcases exists_pos_iterate_of_sameCycle (hS.2 _ hbi _ h2) with ⟨n, hn, hni⟩
    exact ⟨n, hn, Or.inl ⟨i₂, hni.symm⟩⟩
  let r := Nat.find hex
  have hr : 0 < r ∧ (F^[r]) (b i₁) ∈ Set.range a ∪ Set.range b := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i₁) ∉ Set.range a ∪ Set.range b :=
    fun k hk hlt hmem => Nat.find_min hex hlt ⟨hk, hmem⟩
  refine ⟨r, hr.1, ?_, hmin⟩
  rcases hr.2 with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hjS : a j ∈ S := hj ▸ mem_of_singleCycleOn_iterate hS.1 hbi r
    rcases honly j hjS with hj1 | hj2
    · rw [hj1] at hj
      exfalso
      have hper : (F^[d + r]) (a i₁) = a i₁ := by
        rw [Nat.add_comm, Function.iterate_add_apply, hdi, ← hj]
      have hmod : ∀ n : ℕ, (F^[n]) (a i₁) = (F^[n % (d + r)]) (a i₁) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (d + r), Nat.add_comm, Function.iterate_add_apply,
          Function.iterate_mul, Function.iterate_fixed hper]
      rcases exists_pos_iterate_of_sameCycle (hS.2 _ h1 _ h2) with ⟨n, _, hn⟩
      rw [hmod n] at hn
      set t := n % (d + r)
      have ht : t < d + r := Nat.mod_lt n (by omega)
      by_cases ht0 : t = 0
      · rw [ht0, Function.iterate_zero_apply] at hn
        exact hne (ha hn)
      · by_cases htd : t < d
        · exact havi t (by omega) htd (hn ▸ Or.inl ⟨i₂, rfl⟩)
        · by_cases hte : t = d
          · rw [hte, hdi] at hn
            exact Set.disjoint_left.mp hab ⟨i₂, rfl⟩ (hn ▸ ⟨i₁, rfl⟩)
          · have hsub : (F^[t - d]) (b i₁) = a i₂ := by
              rw [← hdi, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hn]
            exact hmin (t - d) (by omega) (by omega) (hsub ▸ Or.inl ⟨i₂, rfl⟩)
    · subst hj2; exact hj.symm
  · exact False.elim (first_return_ne_b hab hbr hr.1 hmin hj.symm)

lemma doubleSplice_merge {F : Equiv.Perm α} {a b : Fin 6 → α} {U : Set α}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hU : ∀ x, x ∈ U ↔ F x ∈ U)
    (haU : ∀ i : Fin 6, a i ∈ U)
    (hmeet : ∀ x ∈ U, ∃ i : Fin 6, F.SameCycle x (a i))
    (hbr : ∀ i : Fin 6, HasBridge F a b i)
    (π : Fin 6 → Fin 6)
    (hret : ∀ i : Fin 6, ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i) = a (π i) ∧
      ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i) ∉ Set.range a ∪ Set.range b)
    (htrans : ∀ i : Fin 6, ∃ m : ℕ, ((fun j => π (j + 2))^[m]) 0 = i) :
    SingleCycleOn (doubleSplice F a b) U := by
  classical
  set G := doubleSplice F a b
  set M := Set.range a ∪ Set.range b
  have hbU : ∀ i : Fin 6, b i ∈ U := fun i => by
    rcases hbr i with ⟨d, _, hdi, _⟩
    exact hdi ▸ mem_of_singleCycleOn_iterate hU (haU i) d
  have hGU : ∀ x, x ∈ U ↔ G x ∈ U := by
    intro x
    by_cases hx : x ∈ M
    · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [doubleSplice_apply_left F ha hab, ← hU]
        exact ⟨fun _ => haU (i + 1), fun _ => haU i⟩
      · rw [doubleSplice_apply_right F hb hab, ← hU]
        exact ⟨fun _ => hbU (i + 1), fun _ => hbU i⟩
    · rw [doubleSplice_apply_of_notMem F hx]
      exact hU x
  have hGF : ∀ x, x ∉ M → G x = F x := fun _ hx => doubleSplice_apply_of_notMem F hx
  have hab_step : ∀ i : Fin 6, G.SameCycle (a i) (b (i + 1)) := by
    intro i
    rcases hbr (i + 1) with ⟨d, hd, hdi, havi⟩
    refine sameCycle_of_iterate (n := d) ?_
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨m, rfl⟩
    rw [Function.iterate_succ_apply, doubleSplice_apply_left F ha hab,
      iterate_eq_of_avoid hGF m (fun k hk => by
        rw [← Function.iterate_succ_apply]
        exact havi (k + 1) (by omega) (by omega))]
    simpa [Function.iterate_succ_apply] using hdi
  have hba_step : ∀ i : Fin 6, G.SameCycle (b i) (a (π (i + 1))) := by
    intro i
    rcases hret (i + 1) with ⟨r, hr, hri, havi⟩
    refine sameCycle_of_iterate (n := r) ?_
    rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨m, rfl⟩
    rw [Function.iterate_succ_apply, doubleSplice_apply_right F hb hab,
      iterate_eq_of_avoid hGF m (fun k hk => by
        rw [← Function.iterate_succ_apply]
        exact havi (k + 1) (by omega) (by omega))]
    simpa [Function.iterate_succ_apply] using hri
  have haa : ∀ i : Fin 6, G.SameCycle (a i) (a (π (i + 2))) := fun i =>
    (hab_step i).trans (by simpa [add_assoc, one_add_one_eq_two] using hba_step (i + 1))
  have ha0 : ∀ i : Fin 6, G.SameCycle (a 0) (a i) := by
    intro i
    rcases htrans i with ⟨m, rfl⟩
    induction m with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (haa _)
  have hb0 : ∀ i : Fin 6, G.SameCycle (a 0) (b i) := fun i =>
    (ha0 (i - 1)).trans (by simpa using hab_step (i - 1))
  have hM0 : ∀ z ∈ M, G.SameCycle (a 0) z := by
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ha0 i
    · exact hb0 i
  have hall : ∀ x ∈ U, G.SameCycle (a 0) x := by
    intro x hxU
    by_cases hxM : x ∈ M
    · exact hM0 x hxM
    · have hex : ∃ k : ℕ, 0 < k ∧ (F.symm^[k]) x ∈ M := by
        rcases hmeet x hxU with ⟨i, hxi⟩
        rcases exists_pos_iterate_of_sameCycle hxi.symm with ⟨n, hn, hni⟩
        refine ⟨n, hn, Or.inl ⟨i, ?_⟩⟩
        have : ∀ m : ℕ, (F.symm^[m]) ((F^[m]) (a i)) = a i := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply', F.symm_apply_apply, ih]
        rw [← hni, this n]
      let k := Nat.find hex
      have hk : 0 < k ∧ (F.symm^[k]) x ∈ M := Nat.find_spec hex
      have hmin : ∀ t : ℕ, 0 < t → t < k → (F.symm^[t]) x ∉ M :=
        fun t ht hlt hmem => Nat.find_min hex hlt ⟨ht, hmem⟩
      set z := (F.symm^[k]) x
      have hzx : (F^[k]) z = x := by
        have : ∀ n : ℕ, (F^[n]) ((F.symm^[n]) x) = x := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply', F.apply_symm_apply, ih]
        exact this k
      rcases Nat.exists_eq_succ_of_ne_zero hk.1.ne' with ⟨m, hkm⟩
      have hstep : (G^[m]) (F z) = x := by
        rw [iterate_eq_of_avoid hGF m (fun t ht => by
          have heq : (F^[t]) (F z) = (F.symm^[m - t]) x := by
            apply (F.symm.injective.iterate (t + 1))
            have h1 : ∀ n (y : α), (F.symm^[n]) ((F^[n]) y) = y := by
              intro n y
              induction n with
              | zero => rfl
              | succ n ih =>
                rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                  F.symm_apply_apply, ih]
            rw [← Function.iterate_succ_apply, h1 (t + 1) z, ← Function.iterate_add_apply,
              show t + 1 + (m - t) = k by omega]
          rw [heq]
          by_cases htm : m - t = 0
          · simpa [htm] using hxM
          · exact hmin (m - t) (by omega) (by omega))]
        rw [← Function.iterate_succ_apply, ← hkm, hzx]
      rcases hk.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h1 : G (a (i - 1)) = F z := by
          rw [← hi, doubleSplice_apply_left F ha hab, sub_add_cancel]
        have h2 : (G^[m + 1]) (a (i - 1)) = x := by
          rw [Function.iterate_succ_apply, h1, hstep]
        exact (ha0 (i - 1)).trans (sameCycle_of_iterate h2)
      · have h1 : G (b (i - 1)) = F z := by
          rw [← hi, doubleSplice_apply_right F hb hab, sub_add_cancel]
        have h2 : (G^[m + 1]) (b (i - 1)) = x := by
          rw [Function.iterate_succ_apply, h1, hstep]
        exact (hb0 (i - 1)).trans (sameCycle_of_iterate h2)
  exact ⟨hGU, fun x hx y hy => (hall x hx).symm.trans (hall y hy)⟩

theorem doubleSplice_three {F : Equiv.Perm α} {a b : Fin 6 → α} (S : Fin 3 → Set α)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hS : ∀ c : Fin 3, SingleCycleOn F (S c))
    (hdisj : Pairwise fun c₁ c₂ => Disjoint (S c₁) (S c₂))
    (hmem : ∀ i : Fin 6, a i ∈ S ⟨i.val / 2, by omega⟩)
    (hbr : ∀ i : Fin 6, HasBridge F a b i) :
    SingleCycleOn (doubleSplice F a b) (⋃ c : Fin 3, S c) := by
  let π : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
  have honly : ∀ (c : Fin 3) (j : Fin 6), a j ∈ S c → j.val / 2 = c.val := by
    intro c j hj
    set cj : Fin 3 := ⟨j.val / 2, by omega⟩
    by_contra hne
    have hcj : cj ≠ c := fun h => hne (congrArg Fin.val h)
    exact Set.disjoint_left.mp (hdisj hcj) (hmem j) hj
  refine doubleSplice_merge ha hb hab
    (fun x => by simp only [Set.mem_iUnion]; exact exists_congr fun c => (hS c).1 x)
    (fun i => Set.mem_iUnion.mpr ⟨⟨i.val / 2, by omega⟩, hmem i⟩)
    (fun x hx => by
      rcases Set.mem_iUnion.mp hx with ⟨c, hxc⟩
      refine ⟨⟨2 * c.val, by omega⟩, (hS c).2 _ hxc _ ?_⟩
      convert hmem ⟨2 * c.val, by omega⟩ using 2
      ext; dsimp; omega)
    hbr π (fun i => ?_) (fun i => ?_)
  · have hpair : ∀ (c : Fin 3) (i₁ i₂ : Fin 6), i₁ ≠ i₂ →
        i₁.val / 2 = c.val → i₂.val / 2 = c.val →
        (∀ j : Fin 6, j.val / 2 = c.val → j = i₁ ∨ j = i₂) →
        ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i₁) = a i₂ ∧
          ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i₁) ∉ Set.range a ∪ Set.range b := by
      intro c i₁ i₂ hne hc₁ hc₂ htwo
      have hm₁ : a i₁ ∈ S c := by convert hmem i₁ using 2; exact Fin.ext hc₁.symm
      have hm₂ : a i₂ ∈ S c := by convert hmem i₂ using 2; exact Fin.ext hc₂.symm
      exact return_arc_pair (hS c) ha hab hbr hne hm₁ hm₂ (fun j hj => htwo j (honly c j hj))
    have h0 : ∀ j : Fin 6, j.val / 2 = 0 → j = 0 ∨ j = 1 := fun j h => by
      fin_cases j <;> simp at h ⊢
    have h1 : ∀ j : Fin 6, j.val / 2 = 1 → j = 2 ∨ j = 3 := fun j h => by
      fin_cases j <;> simp at h ⊢
    have h2 : ∀ j : Fin 6, j.val / 2 = 2 → j = 4 ∨ j = 5 := fun j h => by
      fin_cases j <;> simp at h ⊢
    fin_cases i
    · exact hpair 0 0 1 (by intro h; cases h) rfl rfl h0
    · exact hpair 0 1 0 (by intro h; cases h) rfl rfl (fun j hj => (h0 j hj).symm)
    · exact hpair 1 2 3 (by intro h; cases h) rfl rfl h1
    · exact hpair 1 3 2 (by intro h; cases h) rfl rfl (fun j hj => (h1 j hj).symm)
    · exact hpair 2 4 5 (by intro h; cases h) rfl rfl h2
    · exact hpair 2 5 4 (by intro h; cases h) rfl rfl (fun j hj => (h2 j hj).symm)
  · fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨5, rfl⟩

theorem doubleSplice_five {F : Equiv.Perm α} {a b : Fin 6 → α} (S : Fin 5 → Set α)
    (idx : Fin 6 → Fin 5) (hidx : idx = ![0, 1, 2, 3, 4, 4] ∨ idx = ![0, 4, 4, 1, 2, 3])
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hS : ∀ c : Fin 5, SingleCycleOn F (S c))
    (hdisj : Pairwise fun c₁ c₂ => Disjoint (S c₁) (S c₂))
    (hmem : ∀ i : Fin 6, a i ∈ S (idx i))
    (hbr : ∀ i : Fin 6, HasBridge F a b i) :
    SingleCycleOn (doubleSplice F a b) (⋃ c : Fin 5, S c) := by
  have honly : ∀ (c : Fin 5) (j : Fin 6), a j ∈ S c → idx j = c := by
    intro c j hj
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hmem j) hj
  have hsurj : Function.Surjective idx := by
    rcases hidx with rfl | rfl <;> intro c <;> fin_cases c
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩,
            ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨1, rfl⟩]
  have hU : ∀ x, x ∈ (⋃ c, S c) ↔ F x ∈ (⋃ c, S c) := fun x => by
    simp only [Set.mem_iUnion]; exact exists_congr fun c => (hS c).1 x
  have haU : ∀ i : Fin 6, a i ∈ ⋃ c, S c := fun i => Set.mem_iUnion.mpr ⟨idx i, hmem i⟩
  have hmeet : ∀ x ∈ ⋃ c, S c, ∃ i : Fin 6, F.SameCycle x (a i) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨c, hxc⟩
    rcases hsurj c with ⟨i, rfl⟩
    exact ⟨i, (hS (idx i)).2 _ hxc _ (hmem i)⟩
  rcases hidx with rfl | rfl
  · let π : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]
    have hs1 : ∀ (c : Fin 5) (i₀ : Fin 6),
        (∀ j : Fin 6, (![0, 1, 2, 3, 4, 4] : Fin 6 → Fin 5) j = c → j = i₀) →
        (![0, 1, 2, 3, 4, 4] : Fin 6 → Fin 5) i₀ = c →
        ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i₀) = a i₀ ∧
          ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i₀) ∉ Set.range a ∪ Set.range b :=
      fun c i₀ ho hi => return_arc_singleton (hS c) hab hbr (hi ▸ hmem i₀)
        (fun j hj => ho j (honly c j hj))
    have hp4 : ∀ j : Fin 6, (![0, 1, 2, 3, 4, 4] : Fin 6 → Fin 5) j = 4 → j = 4 ∨ j = 5 := by
      intro j h; fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
    refine doubleSplice_merge ha hb hab hU haU hmeet hbr π (fun i => ?_) (fun i => ?_)
    · fin_cases i
      · exact hs1 0 0 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact hs1 1 1 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact hs1 2 2 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact hs1 3 3 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact return_arc_pair (hS 4) ha hab hbr (by intro h; cases h) (hmem 4) (hmem 5)
          (fun j hj => hp4 j (honly 4 j hj))
      · exact return_arc_pair (hS 4) ha hab hbr (by intro h; cases h) (hmem 5) (hmem 4)
          (fun j hj => (hp4 j (honly 4 j hj)).symm)
    · fin_cases i
      exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨2, rfl⟩]
  · let π : Fin 6 → Fin 6 := ![0, 2, 1, 3, 4, 5]
    have hs1 : ∀ (c : Fin 5) (i₀ : Fin 6),
        (∀ j : Fin 6, (![0, 4, 4, 1, 2, 3] : Fin 6 → Fin 5) j = c → j = i₀) →
        (![0, 4, 4, 1, 2, 3] : Fin 6 → Fin 5) i₀ = c →
        ∃ r : ℕ, 0 < r ∧ (F^[r]) (b i₀) = a i₀ ∧
          ∀ k : ℕ, 0 < k → k < r → (F^[k]) (b i₀) ∉ Set.range a ∪ Set.range b :=
      fun c i₀ ho hi => return_arc_singleton (hS c) hab hbr (hi ▸ hmem i₀)
        (fun j hj => ho j (honly c j hj))
    have hp4 : ∀ j : Fin 6, (![0, 4, 4, 1, 2, 3] : Fin 6 → Fin 5) j = 4 → j = 1 ∨ j = 2 := by
      intro j h; fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
    refine doubleSplice_merge ha hb hab hU haU hmeet hbr π (fun i => ?_) (fun i => ?_)
    · fin_cases i
      · exact hs1 0 0 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact return_arc_pair (hS 4) ha hab hbr (by intro h; cases h) (hmem 1) (hmem 2)
          (fun j hj => hp4 j (honly 4 j hj))
      · exact return_arc_pair (hS 4) ha hab hbr (by intro h; cases h) (hmem 2) (hmem 1)
          (fun j hj => (hp4 j (honly 4 j hj)).symm)
      · exact hs1 1 3 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact hs1 2 4 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
      · exact hs1 3 5 (fun j h => by fin_cases j <;> first | rfl | cases h) rfl
    · fin_cases i
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩, ⟨3, rfl⟩]

lemma singleCycleOn_preserved {F : Equiv.Perm α} {a b : Fin 6 → α} {S : Set α}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hS : SingleCycleOn F S) (ha : ∀ i, a i ∉ S) (hb : ∀ i, b i ∉ S) :
    SingleCycleOn (doubleSplice F a b) S := by
  have hnotM : ∀ x ∈ S, x ∉ Set.range a ∪ Set.range b := by
    rintro x hx (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ha i hx
    · exact hb i hx
  have heq : ∀ x ∈ S, doubleSplice F a b x = F x := fun x hx =>
    doubleSplice_apply_of_notMem F (hnotM x hx)
  refine ⟨fun x => ?_, fun x hx y hy => ?_⟩
  · by_cases hx : x ∈ S
    · rw [heq x hx]; exact hS.1 x
    · refine ⟨fun h => False.elim (hx h), fun hGx => False.elim ?_⟩
      by_cases hxM : x ∈ Set.range a ∪ Set.range b
      · rcases hxM with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [doubleSplice_apply_left F ha_inj hab] at hGx
          exact ha (i + 1) ((hS.1 _).mpr hGx)
        · rw [doubleSplice_apply_right F hb_inj hab] at hGx
          exact hb (i + 1) ((hS.1 _).mpr hGx)
      · rw [doubleSplice_apply_of_notMem F hxM] at hGx
        exact hx ((hS.1 x).mpr hGx)
  · rcases exists_pos_iterate_of_sameCycle (hS.2 x hx y hy) with ⟨n, _, rfl⟩
    refine sameCycle_of_iterate (n := n) ?_
    exact iterate_eq_of_avoid (fun z hz => doubleSplice_apply_of_notMem F hz) n
      (fun k _ => hnotM _ (mem_of_singleCycleOn_iterate hS.1 hx k))

omit [Fintype α] [DecidableEq α] in
noncomputable def iterWalk {Γ : SimpleGraph α} (F : Equiv.Perm α) (hadj : ∀ x, Γ.Adj x (F x)) :
    ∀ (n : ℕ) (x : α), Γ.Walk x ((F^[n]) x)
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, x =>
    (SimpleGraph.Walk.cons (hadj x) (iterWalk F hadj n (F x))).copy
      rfl (Function.iterate_succ_apply F n x).symm

omit [Fintype α] [DecidableEq α] in
lemma iterWalk_support {Γ : SimpleGraph α} (F : Equiv.Perm α) (hadj : ∀ x, Γ.Adj x (F x)) :
    ∀ (n : ℕ) (x : α), (iterWalk F hadj n x).support = (List.range (n + 1)).map (fun k => (F^[k]) x)
  | 0, x => by simp [iterWalk]
  | n + 1, x => by
    rw [iterWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      iterWalk_support F hadj n (F x)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.iterate_zero_apply]
    refine congrArg (x :: ·) (List.map_congr_left fun k _ => ?_)
    simp [Function.comp, Function.iterate_succ_apply]

omit [DecidableEq α] in
lemma open_cycle_walk {Γ : SimpleGraph α} (F : Equiv.Perm α) (hadj : ∀ x, Γ.Adj x (F x))
    {S : Set α} (hS : SingleCycleOn F S) {x : α} (hx : x ∈ S) :
    ∃ m : ℕ, (F^[m]) (F x) = x ∧
      (iterWalk F hadj m (F x)).support.Nodup ∧
      ∀ z : α, z ∈ (iterWalk F hadj m (F x)).support ↔ z ∈ S := by
  classical
  have hFx : F x ∈ S := (hS.1 x).mp hx
  have hex : ∃ m : ℕ, (F^[m]) (F x) = x := by
    rcases exists_pos_iterate_of_sameCycle (hS.2 _ hFx _ hx) with ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  let m := Nat.find hex
  have hm : (F^[m]) (F x) = x := Nat.find_spec hex
  have hmin : ∀ k : ℕ, k < m → (F^[k]) (F x) ≠ x := fun k hlt => Nat.find_min hex hlt
  have hper : (F^[m + 1]) (F x) = F x := by
    rw [Function.iterate_succ_apply', hm]
  refine ⟨m, hm, ?_, ?_⟩
  · rw [iterWalk_support, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
    have h1 : (F^[a]) ((F^[b - a]) (F x)) = (F^[a]) (F x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hab]
    have h2 : (F^[b - a]) (F x) = F x := (F.injective.iterate a) h1
    rcases Nat.exists_eq_succ_of_ne_zero (show b - a ≠ 0 by omega) with ⟨t, ht⟩
    rw [ht, Function.iterate_succ_apply'] at h2
    exact hmin t (by omega) (F.injective h2)
  · intro z
    rw [iterWalk_support, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, _, rfl⟩
      exact mem_of_singleCycleOn_iterate hS.1 hFx k
    · intro hz
      rcases exists_pos_iterate_of_sameCycle (hS.2 _ hFx _ hz) with ⟨n, _, rfl⟩
      refine ⟨n % (m + 1), List.mem_range.mpr (Nat.mod_lt n (Nat.succ_pos m)), ?_⟩
      conv_rhs => rw [← Nat.div_add_mod n (m + 1), Nat.add_comm, Function.iterate_add_apply,
        Function.iterate_mul, Function.iterate_fixed hper]

theorem two_cycles_to_hamiltonian {Γ : SimpleGraph α} (F : Equiv.Perm α)
    (hadj : ∀ x, Γ.Adj x (F x)) {S₁ S₂ : Set α}
    (hcov : ∀ x : α, x ∈ S₁ ∨ x ∈ S₂) (hdisj : Disjoint S₁ S₂)
    (hS₁ : SingleCycleOn F S₁) (hS₂ : SingleCycleOn F S₂)
    {u v : α} (hu : u ∈ S₁) (hv : v ∈ S₂) (huv : Γ.Adj u v) :
    ∃ start finish : α, ∃ path : Γ.Walk start finish, path.IsHamiltonian := by
  classical
  rcases open_cycle_walk F hadj hS₁ hu with ⟨m₁, hm₁, hnd₁, hmem₁⟩
  have hFv : F.symm v ∈ S₂ := by
    have : F (F.symm v) ∈ S₂ := by simpa using hv
    exact (hS₂.1 _).mpr this
  rcases open_cycle_walk F hadj hS₂ hFv with ⟨m₂, hm₂, hnd₂, hmem₂⟩
  have hfv_eq : F (F.symm v) = v := F.apply_symm_apply v
  let w₁ : Γ.Walk (F u) u := (iterWalk F hadj m₁ (F u)).copy rfl hm₁
  let w₂ : Γ.Walk v (F.symm v) := (iterWalk F hadj m₂ (F (F.symm v))).copy hfv_eq hm₂
  have hsup₁ : w₁.support = (iterWalk F hadj m₁ (F u)).support :=
    SimpleGraph.Walk.support_copy _ _ _
  have hsup₂ : w₂.support = (iterWalk F hadj m₂ (F (F.symm v))).support :=
    SimpleGraph.Walk.support_copy _ _ _
  let path : Γ.Walk (F u) (F.symm v) := w₁.append (SimpleGraph.Walk.cons huv w₂)
  have hpsup : path.support = w₁.support ++ w₂.support := by
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
  have hnd : path.support.Nodup := by
    rw [hpsup, hsup₁, hsup₂, List.nodup_append]
    exact ⟨hnd₁, hnd₂, fun x hx₁ y hy₂ hxy =>
      Set.disjoint_left.mp hdisj ((hmem₁ x).mp hx₁) (hxy ▸ (hmem₂ y).mp hy₂)⟩
  have hall : ∀ x : α, x ∈ path.support := by
    intro x
    rw [hpsup, hsup₁, hsup₂, List.mem_append, hmem₁, hmem₂]
    exact hcov x
  refine ⟨F u, F.symm v, path, fun x => ?_⟩
  exact List.count_eq_one_of_mem hnd (hall x)

end CycleSplice

/-! ## Section 2: 15-puzzle 240-cycle parametrization and universal plaquette chords -/

def c0 : Fin 16 → Cell :=
  ![(3, 3), (2, 3), (1, 3), (0, 3), (0, 2), (1, 2), (2, 2), (2, 1),
    (1, 1), (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2)]

def c0Inv : Cell → Fin 16
  | (3, 3) => 0  | (2, 3) => 1  | (1, 3) => 2  | (0, 3) => 3
  | (0, 2) => 4  | (1, 2) => 5  | (2, 2) => 6  | (2, 1) => 7
  | (1, 1) => 8  | (0, 1) => 9  | (0, 0) => 10 | (1, 0) => 11
  | (2, 0) => 12 | (3, 0) => 13 | (3, 1) => 14 | (3, 2) => 15

def c0Equiv : Fin 16 ≃ Cell where
  toFun := c0
  invFun := c0Inv
  left_inv i := by fin_cases i <;> rfl
  right_inv c := by rcases c with ⟨r, s⟩; fin_cases r <;> fin_cases s <;> rfl

lemma c0_zero : c0 0 = blank := rfl

lemma c0_adj (r : Fin 16) : neighboringCells (c0 r) (c0 (r + 1)) := by
  fin_cases r <;> rfl

lemma c0_parity (r : Fin 16) : ((c0 r).1.val + (c0 r).2.val) % 2 = r.val % 2 := by
  fin_cases r <;> rfl

lemma adj_of_slide (x : Configuration) {c : Cell} (hc : neighboringCells (x.symm blank) c) :
    puzzleGraph.Adj x (x * Equiv.swap (x.symm blank) c) := by
  have hne : x ≠ x * Equiv.swap (x.symm blank) c := by
    intro heq
    have h1 : x (x.symm blank) = (x * Equiv.swap (x.symm blank) c) (x.symm blank) :=
      congrFun (congrArg DFunLike.coe heq) (x.symm blank)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
    have h2 : x.symm blank = c := x.injective h1
    rw [h2] at hc
    simp [neighboringCells] at hc
  exact ⟨hne, Or.inl ⟨c, hc, rfl⟩⟩

lemma fin_val_add_one {n : ℕ} (s : Fin (n + 1)) : (s + 1).val = (s.val + 1) % (n + 1) := by
  rcases n with _ | n
  · simp
  · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 1 + 1 by omega)]

lemma adj_left_mul {g x y : Configuration} (hg : g blank = blank) (h : puzzleGraph.Adj x y) :
    puzzleGraph.Adj (g * x) (g * y) := by
  have hsym : g.symm blank = blank := g.symm_apply_eq.mpr hg.symm
  have hrel : ∀ a b : Configuration,
      (∃ c, neighboringCells (a.symm blank) c ∧ b = (Equiv.swap (a.symm blank) c).trans a) →
      ∃ c, neighboringCells ((g * a).symm blank) c ∧
        g * b = (Equiv.swap ((g * a).symm blank) c).trans (g * a) := by
    rintro a b ⟨c, hc, rfl⟩
    have hhole : (g * a).symm blank = a.symm blank := by
      change a.symm (g.symm blank) = a.symm blank; rw [hsym]
    exact ⟨c, hhole ▸ hc, by rw [hhole]; exact Equiv.ext fun _ => rfl⟩
  refine ⟨fun heq => h.1 (mul_left_cancel heq), ?_⟩
  rcases h.2 with h1 | h2
  · exact Or.inl (hrel x y h1)
  · exact Or.inr (hrel y x h2)

/-- Closed-form baseline 240-cycle configurations (in `Fin 16` coordinates along `c0`). -/
def orbit16Fun (s : Fin 240) (a : Fin 16) : Fin 16 :=
  let k := s.val / 16
  let r := s.val % 16
  if a.val = r then ⟨0, by omega⟩
  else if a.val < r then ⟨(a.val + k) % 15 + 1, by omega⟩
  else ⟨(a.val - 1 + k) % 15 + 1, by omega⟩

def orbit16Inv (s : Fin 240) (b : Fin 16) : Fin 16 :=
  let k := s.val / 16
  let r := s.val % 16
  if b.val = 0 then ⟨r, by omega⟩
  else
    let d := (b.val - 1 + 15 - k) % 15
    if d < r then ⟨d, by omega⟩ else ⟨d + 1, by omega⟩

lemma orbit16Fun_val (s : Fin 240) (a : Fin 16) :
    (orbit16Fun s a).val =
      if a.val = s.val % 16 then 0
      else if a.val < s.val % 16 then (a.val + s.val / 16) % 15 + 1
      else (a.val - 1 + s.val / 16) % 15 + 1 := by
  dsimp only [orbit16Fun]; split_ifs <;> rfl

lemma orbit16Inv_val (s : Fin 240) (b : Fin 16) :
    (orbit16Inv s b).val =
      if b.val = 0 then s.val % 16
      else if (b.val - 1 + 15 - s.val / 16) % 15 < s.val % 16
        then (b.val - 1 + 15 - s.val / 16) % 15
        else (b.val - 1 + 15 - s.val / 16) % 15 + 1 := by
  dsimp only [orbit16Inv]; split_ifs <;> rfl

def orbit16 (s : Fin 240) : Equiv.Perm (Fin 16) where
  toFun := orbit16Fun s
  invFun := orbit16Inv s
  left_inv a := by
    apply Fin.ext
    rw [orbit16Inv_val, orbit16Fun_val]
    have hs := s.isLt; have ha := a.isLt
    generalize hr : s.val % 16 = r
    generalize hk : s.val / 16 = k
    have hrlt : r < 16 := by omega
    have hklt : k < 15 := by omega
    by_cases h1 : a.val = r
    · simp [h1]
    · by_cases h2 : a.val < r
      · simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
        rw [if_neg (by omega)]
        have hd : ((a.val + k) % 15 + 15 - k) % 15 = a.val := by omega
        rw [hd, if_pos h2]
      · simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
        rw [if_neg (by omega)]
        have hapos : 1 ≤ a.val := by omega
        have hd : ((a.val - 1 + k) % 15 + 15 - k) % 15 = a.val - 1 := by omega
        rw [hd]; split_ifs <;> omega
  right_inv b := by
    apply Fin.ext
    rw [orbit16Fun_val, orbit16Inv_val]
    have hs := s.isLt; have hb := b.isLt
    split_ifs <;> omega

lemma orbit16_val (s : Fin 240) (a : Fin 16) :
    (orbit16 s a).val =
      if a.val = s.val % 16 then 0
      else if a.val < s.val % 16 then (a.val + s.val / 16) % 15 + 1
      else (a.val - 1 + s.val / 16) % 15 + 1 :=
  orbit16Fun_val s a

def toConfig (q : Equiv.Perm (Fin 16)) : Configuration :=
  c0Equiv.permCongr q

lemma toConfig_mul (q₁ q₂ : Equiv.Perm (Fin 16)) :
    toConfig (q₁ * q₂) = toConfig q₁ * toConfig q₂ :=
  Equiv.ext fun c => by simp [toConfig, Equiv.Perm.mul_apply]

lemma toConfig_one : toConfig 1 = 1 :=
  Equiv.ext fun c => by simp [toConfig]

lemma toConfig_swap (r₁ r₂ : Fin 16) :
    toConfig (Equiv.swap r₁ r₂) = Equiv.swap (c0 r₁) (c0 r₂) := by
  refine Equiv.ext fun x => ?_
  change c0Equiv (Equiv.swap r₁ r₂ (c0Equiv.symm x)) = Equiv.swap (c0Equiv r₁) (c0Equiv r₂) x
  by_cases h1 : x = c0Equiv r₁
  · subst h1; simp
  · by_cases h2 : x = c0Equiv r₂
    · subst h2; simp
    · have hn1 : c0Equiv.symm x ≠ r₁ := fun h => h1 (by simpa using congrArg c0Equiv h)
      have hn2 : c0Equiv.symm x ≠ r₂ := fun h => h2 (by simpa using congrArg c0Equiv h)
      rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, c0Equiv.apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma toConfig_injective : Function.Injective toConfig :=
  c0Equiv.permCongr.injective

def orbit0 (s : Fin 240) : Configuration := toConfig (orbit16 s)

lemma orbit16_zero : orbit16 0 = 1 := by
  refine Equiv.ext fun a => Fin.ext ?_
  rw [orbit16_val]
  have hs : (0 : Fin 240).val = 0 := rfl
  rw [hs]; change _ = a.val
  have := a.isLt; split_ifs <;> omega

lemma orbit16_step (s : Fin 240) :
    orbit16 (s + 1) =
      orbit16 s * Equiv.swap ⟨s.val % 16, by omega⟩ (⟨s.val % 16, by omega⟩ + 1) := by
  refine Equiv.ext fun a => Fin.ext ?_
  have hs := s.isLt; have ha := a.isLt
  have hs1 : (s + 1).val = (s.val + 1) % 240 := fin_val_add_one s
  let r : Fin 16 := ⟨s.val % 16, by omega⟩
  have hrval : r.val = s.val % 16 := rfl
  have hr1 : (r + 1).val = (s.val % 16 + 1) % 16 := fin_val_add_one r
  rw [Equiv.Perm.mul_apply, orbit16_val, orbit16_val, hs1]
  by_cases har : a = r
  · rw [har, Equiv.swap_apply_left, hrval, hr1]; split_ifs <;> omega
  · by_cases har1 : a = r + 1
    · rw [har1, Equiv.swap_apply_right, hrval, hr1]; split_ifs <;> omega
    · have : a.val ≠ s.val % 16 := fun h => har (Fin.ext h)
      have : a.val ≠ (s.val % 16 + 1) % 16 := fun h => har1 (Fin.ext (h.trans hr1.symm))
      rw [Equiv.swap_apply_of_ne_of_ne har har1]; split_ifs <;> omega

lemma orbit0_adj_succ (s : Fin 240) : puzzleGraph.Adj (orbit0 s) (orbit0 (s + 1)) := by
  let r : Fin 16 := ⟨s.val % 16, by omega⟩
  have hhole : (orbit0 s).symm blank = c0 r := by
    apply (orbit0 s).injective
    rw [Equiv.apply_symm_apply]
    have h0 : orbit16 s r = 0 := Fin.ext (by
      rw [orbit16_val]; change (if s.val % 16 = _ then _ else _) = 0; simp)
    simp [orbit0, toConfig, show c0 r = c0Equiv r from rfl, h0, show c0Equiv 0 = blank from rfl]
  have hstep : orbit0 (s + 1) = orbit0 s * Equiv.swap ((orbit0 s).symm blank) (c0 (r + 1)) := by
    rw [orbit0, orbit16_step, toConfig_mul, toConfig_swap, hhole]; rfl
  rw [hstep]
  exact adj_of_slide (orbit0 s) (hhole ▸ c0_adj r)

lemma orbit0_sign (s : Fin 240) : Equiv.Perm.sign (orbit0 s) = (-1 : ℤˣ) ^ s.val := by
  have hgen : ∀ (n : ℕ) (hn : n < 240),
      Equiv.Perm.sign (orbit0 ⟨n, hn⟩) = (-1 : ℤˣ) ^ n := by
    intro n hn
    induction n with
    | zero =>
      change Equiv.Perm.sign (toConfig (orbit16 0)) = 1
      rw [orbit16_zero, toConfig_one, map_one]
    | succ n ih =>
      let sn : Fin 240 := ⟨n, by omega⟩
      have hns : sn + 1 = ⟨n + 1, hn⟩ := by
        ext; rw [fin_val_add_one]; dsimp [sn]; omega
      rw [← hns]
      let r : Fin 16 := ⟨sn.val % 16, by omega⟩
      have hne : r ≠ r + 1 := by
        intro h
        have := congrArg Fin.val h
        rw [fin_val_add_one] at this; dsimp [r] at this; omega
      change Equiv.Perm.sign (toConfig (orbit16 (sn + 1))) = _
      rw [orbit16_step, toConfig_mul, map_mul]
      have hih : Equiv.Perm.sign (toConfig (orbit16 sn)) = (-1 : ℤˣ) ^ n := ih (by omega)
      have hsw : Equiv.Perm.sign (toConfig (Equiv.swap r (r + 1))) = -1 := by
        dsimp [toConfig]
        rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_swap hne]
      rw [hih, hsw, pow_succ]
  exact hgen s.val s.isLt

/-- Embedding `Fin 14` into the 14 non-blank, non-`t₀` tiles in `π₀` order:
`tile16 i = (i + 10) % 15 + 1` (while `0` is `blank` and `10` is `t₀ = (0, 0)`). -/
def tile16 (i : Fin 14) : Fin 16 :=
  ⟨(i.val + 10) % 15 + 1, by omega⟩

def tile16Inv (a : Fin 16) : Option (Fin 14) :=
  if h : a.val = 0 ∨ a.val = 10 then none
  else some ⟨(a.val + 4) % 15, by have := a.isLt; omega⟩

lemma tile16Inv_of_special {a : Fin 16} (h : a.val = 0 ∨ a.val = 10) :
    tile16Inv a = none := dif_pos h

lemma tile16Inv_of_ne {a : Fin 16} (h : ¬ (a.val = 0 ∨ a.val = 10)) :
    tile16Inv a = some ⟨(a.val + 4) % 15, by have := a.isLt; omega⟩ := dif_neg h

lemma tile16Inv_tile16 (i : Fin 14) : tile16Inv (tile16 i) = some i := by
  have hi := i.isLt
  have hne : ¬ ((tile16 i).val = 0 ∨ (tile16 i).val = 10) := by dsimp [tile16]; omega
  rw [tile16Inv_of_ne hne]
  congr 1; apply Fin.ext; dsimp [tile16]; omega

lemma tile16_injective : Function.Injective tile16 := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [tile16] at this
  have hi := i.isLt; have hj := j.isLt
  exact Fin.ext (by omega)

def lift16 (p : Equiv.Perm (Fin 14)) : Equiv.Perm (Fin 16) where
  toFun a := match tile16Inv a with
    | none => a
    | some i => tile16 (p i)
  invFun a := match tile16Inv a with
    | none => a
    | some i => tile16 (p.symm i)
  left_inv a := by
    have ha := a.isLt
    by_cases h0 : a.val = 0 ∨ a.val = 10
    · dsimp; rw [tile16Inv_of_special h0, tile16Inv_of_special h0]
    · dsimp; rw [tile16Inv_of_ne h0]; dsimp
      rw [tile16Inv_tile16]; dsimp; rw [Equiv.symm_apply_apply]
      apply Fin.ext; dsimp [tile16]; omega
  right_inv a := by
    have ha := a.isLt
    by_cases h0 : a.val = 0 ∨ a.val = 10
    · dsimp; rw [tile16Inv_of_special h0, tile16Inv_of_special h0]
    · dsimp; rw [tile16Inv_of_ne h0]; dsimp
      rw [tile16Inv_tile16]; dsimp; rw [Equiv.apply_symm_apply]
      apply Fin.ext; dsimp [tile16]; omega

lemma lift16_apply_tile (p : Equiv.Perm (Fin 14)) (i : Fin 14) :
    lift16 p (tile16 i) = tile16 (p i) := by
  change (match tile16Inv (tile16 i) with | none => _ | some j => tile16 (p j)) = _
  rw [tile16Inv_tile16]

lemma lift16_of_special (p : Equiv.Perm (Fin 14)) {a : Fin 16} (h : a.val = 0 ∨ a.val = 10) :
    lift16 p a = a := by
  change (match tile16Inv a with | none => a | some j => tile16 (p j)) = a
  rw [tile16Inv_of_special h]

lemma lift16_zero (p : Equiv.Perm (Fin 14)) : lift16 p 0 = 0 := rfl
lemma lift16_ten (p : Equiv.Perm (Fin 14)) : lift16 p 10 = 10 := rfl

def lift16Hom : Equiv.Perm (Fin 14) →* Equiv.Perm (Fin 16) where
  toFun := lift16
  map_one' := by
    refine Equiv.ext fun a => ?_
    have ha := a.isLt
    by_cases h : a.val = 0 ∨ a.val = 10
    · rw [lift16_of_special 1 h]; rfl
    · have hak : a = tile16 ⟨(a.val + 4) % 15, by omega⟩ := Fin.ext (by dsimp [tile16]; omega)
      conv_lhs => rw [hak, lift16_apply_tile]
      exact hak.symm
  map_mul' p q := by
    refine Equiv.ext fun a => ?_
    have ha := a.isLt
    by_cases h : a.val = 0 ∨ a.val = 10
    · simp [Equiv.Perm.mul_apply, lift16_of_special _ h]
    · have hak : a = tile16 ⟨(a.val + 4) % 15, by omega⟩ := Fin.ext (by dsimp [tile16]; omega)
      rw [hak]; simp [Equiv.Perm.mul_apply, lift16_apply_tile]

lemma lift16_swap (i j : Fin 14) :
    lift16 (Equiv.swap i j) = Equiv.swap (tile16 i) (tile16 j) := by
  refine Equiv.ext fun a => ?_
  have ha := a.isLt
  by_cases h : a.val = 0 ∨ a.val = 10
  · have hni : a ≠ tile16 i := by
      intro he; rw [he] at h; dsimp [tile16] at h; have := i.isLt; omega
    have hnj : a ≠ tile16 j := by
      intro he; rw [he] at h; dsimp [tile16] at h; have := j.isLt; omega
    rw [lift16_of_special _ h, Equiv.swap_apply_of_ne_of_ne hni hnj]
  · let k : Fin 14 := ⟨(a.val + 4) % 15, by omega⟩
    have hak : a = tile16 k := Fin.ext (by dsimp [tile16, k]; omega)
    rw [hak, lift16_apply_tile]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
          Equiv.swap_apply_of_ne_of_ne (tile16_injective.ne hki) (tile16_injective.ne hkj)]

lemma lift16_sign (p : Equiv.Perm (Fin 14)) : Equiv.Perm.sign (lift16 p) = Equiv.Perm.sign p := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => change Equiv.Perm.sign (lift16Hom 1) = _; simp
  | swap_mul f x y hxy ih =>
    change Equiv.Perm.sign (lift16Hom (Equiv.swap x y * f)) = _
    rw [map_mul, map_mul, map_mul]
    change Equiv.Perm.sign (lift16 (Equiv.swap x y)) * Equiv.Perm.sign (lift16 f) = _
    rw [ih, lift16_swap, Equiv.Perm.sign_swap (tile16_injective.ne hxy), Equiv.Perm.sign_swap hxy]

abbrev Alt14 := {p : Equiv.Perm (Fin 14) // Equiv.Perm.sign p = 1}

instance : Group Alt14 where
  mul a b := ⟨a.1 * b.1, by simp [map_mul, a.2, b.2]⟩
  one := ⟨1, by simp⟩
  inv a := ⟨a.1⁻¹, by simp [a.2]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

abbrev State := Alt14 × Fin 240

def liftConfig (p : Alt14) : Configuration := toConfig (lift16 p.1)

lemma liftConfig_blank (p : Alt14) : liftConfig p blank = blank := rfl

lemma liftConfig_mul (p q : Alt14) : liftConfig (p * q) = liftConfig p * liftConfig q := by
  change toConfig (lift16Hom (p.1 * q.1)) = _
  rw [map_mul, toConfig_mul]; rfl

def param (x : State) : Configuration := liftConfig x.1 * orbit0 x.2

def step0 : Equiv.Perm State where
  toFun x := (x.1, x.2 + 1)
  invFun x := (x.1, x.2 - 1)
  left_inv x := by simp
  right_inv x := by simp

lemma param_adj_step0 (x : State) : puzzleGraph.Adj (param x) (param (step0 x)) :=
  adj_left_mul (liftConfig_blank x.1) (orbit0_adj_succ x.2)

lemma param_injective : Function.Injective param := by
  rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ h
  have h16 : lift16 p₁.1 * orbit16 s₁ = lift16 p₂.1 * orbit16 s₂ :=
    toConfig_injective (by simpa [param, liftConfig, orbit0, toConfig_mul] using h)
  have hr : s₁.val % 16 = s₂.val % 16 := by
    let r₁ : Fin 16 := ⟨s₁.val % 16, by omega⟩
    have h0 : orbit16 s₁ r₁ = 0 := Fin.ext (by
      rw [orbit16_val]; change (if s₁.val % 16 = _ then _ else _) = 0; simp)
    have h1 : (lift16 p₁.1 * orbit16 s₁) r₁ = 0 := by
      rw [Equiv.Perm.mul_apply, h0, lift16_zero]
    rw [h16] at h1
    have h2 : orbit16 s₂ r₁ = 0 :=
      (lift16 p₂.1).injective (h1.trans (lift16_zero p₂.1).symm)
    have h3 : (orbit16 s₂ r₁).val = 0 := congrArg Fin.val h2
    rw [orbit16_val] at h3
    change (if s₁.val % 16 = _ then _ else _) = 0 at h3
    split_ifs at h3; omega
  have hk : s₁.val / 16 = s₂.val / 16 := by
    let a : Fin 16 := (orbit16 s₁).symm 10
    have h1 : (lift16 p₁.1 * orbit16 s₁) a = 10 := by
      simp [a, Equiv.Perm.mul_apply, lift16_ten]
    rw [h16] at h1
    have h2 : orbit16 s₂ a = 10 :=
      (lift16 p₂.1).injective (h1.trans (lift16_ten p₂.1).symm)
    have h3 : (orbit16 s₁ a).val = 10 := by simp [a]
    have h4 : (orbit16 s₂ a).val = 10 := by rw [h2]; rfl
    rw [orbit16_val] at h3 h4
    have := a.isLt; have := s₁.isLt; have := s₂.isLt
    split_ifs at h3 h4 <;> omega
  have hs : s₁ = s₂ := Fin.ext (by omega)
  subst hs
  have hp16 : lift16 p₁.1 = lift16 p₂.1 := mul_right_cancel h16
  refine Prod.ext (Subtype.ext (Equiv.ext fun i => tile16_injective ?_)) rfl
  have := congrFun (congrArg DFunLike.coe hp16) (tile16 i)
  rwa [lift16_apply_tile, lift16_apply_tile] at this

/-- A 3-cycle `(a b c)` (sending `a ↦ b ↦ c ↦ a`) in `Alt14` for pairwise distinct `a, b, c`. -/
def cyc3 (a b c : Fin 14) (hab : a ≠ b) (hbc : b ≠ c) (_hac : a ≠ c) : Alt14 :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]; rfl⟩

lemma cyc3_apply (a b c : Fin 14) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x : Fin 14) :
    (cyc3 a b c hab hbc hac).1 x =
      if x = a then b else if x = b then c else if x = c then a else x := by
  by_cases hxa : x = a
  · subst hxa
    simp [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]
  · by_cases hxb : x = b
    · subst hxb
      simp [cyc3, Equiv.Perm.mul_apply, hxa, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · by_cases hxc : x = c
      · subst hxc
        simp [cyc3, Equiv.Perm.mul_apply, hxa, hxb]
      · simp [cyc3, Equiv.Perm.mul_apply, hxa, hxb, hxc, Equiv.swap_apply_of_ne_of_ne]

/-- Universal 5-tile generators `τ_m = (m-5, m-1, m-4)`, `σ_m = (m-4, m-3, m-2)` (`5 ≤ m ≤ 14`). -/
def tauAlt (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) : Alt14 :=
  cyc3 ⟨m - 5, by omega⟩ ⟨m - 1, by omega⟩ ⟨m - 4, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

def sigAlt (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) : Alt14 :=
  cyc3 ⟨m - 4, by omega⟩ ⟨m - 3, by omega⟩ ⟨m - 2, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

def eAlt (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) : Fin 6 → Alt14
  | 0 => 1
  | 1 => sigAlt m hm
  | 2 => tauAlt m hm
  | 3 => tauAlt m hm * sigAlt m hm
  | 4 => tauAlt m hm * tauAlt m hm
  | 5 => tauAlt m hm * tauAlt m hm * sigAlt m hm

def s2Slot (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6) : Fin 240 :=
  ⟨16 * (m - 2) + if j.val % 2 == 0 then 11 else 7, by split_ifs <;> omega⟩

def s3Slot (m : ℕ) (_hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6) : Fin 240 :=
  ⟨16 * ((m + 4) % 15) + if j.val % 2 == 0 then 5 else 1, by split_ifs <;> omega⟩

def v2 (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (p : Alt14) (j : Fin 6) : State :=
  (p * eAlt m hm j, s2Slot m hm j)

def v3 (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (p : Alt14) (j : Fin 6) : State :=
  (p * eAlt m hm j, s3Slot m hm j)

lemma adj_of_swap16 {q₁ q₂ : Equiv.Perm (Fin 16)} {r₁ r₂ : Fin 16}
    (hhole : q₁ r₁ = 0) (hnb : neighboringCells (c0 r₁) (c0 r₂))
    (heq : q₂ = q₁ * Equiv.swap r₁ r₂) :
    puzzleGraph.Adj (toConfig q₁) (toConfig q₂) := by
  have hh : (toConfig q₁).symm blank = c0 r₁ := by
    apply (toConfig q₁).injective
    rw [Equiv.apply_symm_apply]
    simp [toConfig, show c0 r₁ = c0Equiv r₁ from rfl, hhole, show c0Equiv 0 = blank from rfl]
  rw [heq, toConfig_mul, toConfig_swap, ← hh]
  exact adj_of_slide (toConfig q₁) (hh ▸ hnb)

def cyc3Nat (a b c x : ℕ) : ℕ :=
  if x == a then b else if x == b then c else if x == c then a else x

def eNat (m : ℕ) : Fin 6 → ℕ → ℕ
  | 0, x => x
  | 1, x => cyc3Nat (m - 4) (m - 3) (m - 2) x
  | 2, x => cyc3Nat (m - 5) (m - 1) (m - 4) x
  | 3, x => cyc3Nat (m - 5) (m - 1) (m - 4) (cyc3Nat (m - 4) (m - 3) (m - 2) x)
  | 4, x => cyc3Nat (m - 5) (m - 1) (m - 4) (cyc3Nat (m - 5) (m - 1) (m - 4) x)
  | 5, x => cyc3Nat (m - 5) (m - 1) (m - 4)
      (cyc3Nat (m - 5) (m - 1) (m - 4) (cyc3Nat (m - 4) (m - 3) (m - 2) x))

lemma eAlt_val (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6) (i : Fin 14) :
    ((eAlt m hm j).1 i).val = eNat m j i.val := by
  have hcyc : ∀ (a b c : Fin 14) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x : Fin 14),
      ((cyc3 a b c hab hbc hac).1 x).val = cyc3Nat a.val b.val c.val x.val := by
    intro a b c hab hbc hac x
    rw [cyc3_apply]; dsimp [cyc3Nat]
    by_cases h1 : x = a
    · subst h1; simp
    · have h1v : (x.val == a.val) = false := beq_false_of_ne (Fin.val_ne_of_ne h1)
      by_cases h2 : x = b
      · subst h2; simp [h1, h1v]
      · have h2v : (x.val == b.val) = false := beq_false_of_ne (Fin.val_ne_of_ne h2)
        by_cases h3 : x = c
        · subst h3; simp [h1, h2, h1v, h2v]
        · have h3v : (x.val == c.val) = false := beq_false_of_ne (Fin.val_ne_of_ne h3)
          simp [h1, h2, h3, h1v, h2v, h3v]
  have ht : ∀ x : Fin 14, ((tauAlt m hm).1 x).val = cyc3Nat (m - 5) (m - 1) (m - 4) x.val :=
    fun x => hcyc _ _ _ _ _ _ x
  have hs : ∀ x : Fin 14, ((sigAlt m hm).1 x).val = cyc3Nat (m - 4) (m - 3) (m - 2) x.val :=
    fun x => hcyc _ _ _ _ _ _ x
  fin_cases j
  · rfl
  · exact hs i
  · exact ht i
  · change ((tauAlt m hm).1 ((sigAlt m hm).1 i)).val = _; rw [ht, hs]; rfl
  · change ((tauAlt m hm).1 ((tauAlt m hm).1 i)).val = _; rw [ht, ht]; rfl
  · change ((tauAlt m hm).1 ((tauAlt m hm).1 ((sigAlt m hm).1 i))).val = _
    rw [ht, ht, hs]; rfl

def cfgNat (m : ℕ) (j : Fin 6) (s a : ℕ) : ℕ :=
  let b :=
    if a == s % 16 then 0
    else if Nat.blt a (s % 16) then (a + s / 16) % 15 + 1
    else (a - 1 + s / 16) % 15 + 1
  if (b == 0) || (b == 10) then b
  else (eNat m j ((b + 4) % 15) + 10) % 15 + 1

lemma cfgNat_eq (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6) (s : Fin 240) (a : Fin 16) :
    ((lift16 (eAlt m hm j).1 * orbit16 s) a).val = cfgNat m j s.val a.val := by
  rw [Equiv.Perm.mul_apply]
  set b := orbit16 s a
  have hb : b.val =
      if a.val == s.val % 16 then 0
      else if Nat.blt a.val (s.val % 16) then (a.val + s.val / 16) % 15 + 1
      else (a.val - 1 + s.val / 16) % 15 + 1 := by
    rw [orbit16_val]
    by_cases h1 : a.val = s.val % 16
    · simp [h1]
    · have h1b : (a.val == s.val % 16) = false := beq_false_of_ne h1
      by_cases h2 : a.val < s.val % 16
      · simp [h1, h1b, h2, Nat.blt_eq.mpr h2]
      · have h2b : Nat.blt a.val (s.val % 16) = false :=
          Bool.eq_false_iff.mpr fun h => h2 (Nat.blt_eq.mp h)
        simp [h1, h1b, h2, h2b]
  dsimp only [cfgNat]
  rw [← hb]
  by_cases h0 : b.val = 0 ∨ b.val = 10
  · rw [lift16_of_special _ h0]
    rcases h0 with h | h <;> simp [h]
  · have h0b : ((b.val == 0) || (b.val == 10)) = false := by
      simp [beq_false_of_ne (show b.val ≠ 0 by omega), beq_false_of_ne (show b.val ≠ 10 by omega)]
    rw [h0b]
    let i : Fin 14 := ⟨(b.val + 4) % 15, by have := b.isLt; omega⟩
    have hbi : b = tile16 i := Fin.ext (by have := b.isLt; dsimp [tile16, i]; omega)
    conv_lhs => rw [hbi, lift16_apply_tile]
    dsimp [tile16]; rw [eAlt_val]

def chordOkB (m : ℕ) (j : Fin 6) (s₁ s₂ r₁ r₂ : ℕ) : Bool :=
  (cfgNat m j s₁ r₁ == 0) &&
    (List.range 16).all fun a =>
      let a' := if a == r₁ then r₂ else if a == r₂ then r₁ else a
      cfgNat m (j + 1) s₂ a == cfgNat m j s₁ a'

def allChordsOkB : Bool :=
  (List.range 10).all fun d =>
    let m := d + 5
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun j =>
      let ev := j.val % 2 == 0
      let s2a := 16 * (m - 2) + if ev then 11 else 7
      let s2b := (16 * (m - 2) + (if ev then 7 else 11) + 1) % 240
      let s3a := 16 * ((m + 4) % 15) + if ev then 5 else 1
      let s3b := (16 * ((m + 4) % 15) + (if ev then 1 else 5) + 1) % 240
      chordOkB m j s2a s2b (if ev then 11 else 7) (if ev then 8 else 12) &&
        chordOkB m j s3a s3b (if ev then 5 else 1) (if ev then 2 else 6)

lemma allChordsOkB_true : allChordsOkB = true := rfl

lemma adj_of_chordOkB (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6)
    (s₁ s₂ : Fin 240) (r₁ r₂ : Fin 16) (hnb : neighboringCells (c0 r₁) (c0 r₂))
    (hok : chordOkB m j s₁.val s₂.val r₁.val r₂.val = true) :
    puzzleGraph.Adj (toConfig (lift16 (eAlt m hm j).1 * orbit16 s₁))
      (toConfig (lift16 (eAlt m hm (j + 1)).1 * orbit16 s₂)) := by
  simp only [chordOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  refine adj_of_swap16 (r₁ := r₁) (r₂ := r₂)
    (Fin.ext (by rw [cfgNat_eq, hok.1]; rfl)) hnb (Equiv.ext fun a => Fin.ext ?_)
  change ((lift16 (eAlt m hm (j + 1)).1 * orbit16 s₂) a).val =
    ((lift16 (eAlt m hm j).1 * orbit16 s₁) (Equiv.swap r₁ r₂ a)).val
  rw [cfgNat_eq, cfgNat_eq, hok.2 a.val a.isLt]
  congr 1
  by_cases h1 : a = r₁
  · subst h1; simp
  · have h1v : a.val ≠ r₁.val := Fin.val_ne_of_ne h1
    by_cases h2 : a = r₂
    · subst h2; simp [h1v]
    · simp [h1v, Fin.val_ne_of_ne h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma param_adj_v2 (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (p : Alt14) (j : Fin 6) :
    puzzleGraph.Adj (param (v2 m hm p j)) (param (step0 (v2 m hm p (j + 1)))) := by
  simp only [param, v2, step0, Equiv.coe_fn_mk, liftConfig_mul, mul_assoc]
  apply adj_left_mul (liftConfig_blank p)
  simp only [liftConfig, orbit0, ← toConfig_mul]
  have hall := allChordsOkB_true
  simp only [allChordsOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hall
  have h1 := (hall (m - 5) (by omega) j (by fin_cases j <;> simp)).1
  rw [show m - 5 + 5 = m by omega] at h1
  by_cases hj : (j.val % 2 == 0) = true
  · have hj1 : ((j + 1).val % 2 == 0) = false := by fin_cases j <;> simp_all
    refine adj_of_chordOkB m hm j _ _ 11 8 rfl ?_
    have hs1 : (s2Slot m hm j).val = 16 * (m - 2) + 11 := by simp [s2Slot, hj]
    have hs2 : (s2Slot m hm (j + 1) + 1).val = (16 * (m - 2) + 7 + 1) % 240 := by
      rw [fin_val_add_one]; simp [s2Slot, hj1]
    rw [hs1, hs2]; simpa [hj] using h1
  · have hjb : (j.val % 2 == 0) = false := Bool.eq_false_iff.mpr hj
    have hj1 : ((j + 1).val % 2 == 0) = true := by fin_cases j <;> simp_all
    refine adj_of_chordOkB m hm j _ _ 7 12 rfl ?_
    have hs1 : (s2Slot m hm j).val = 16 * (m - 2) + 7 := by simp [s2Slot, hjb]
    have hs2 : (s2Slot m hm (j + 1) + 1).val = (16 * (m - 2) + 11 + 1) % 240 := by
      rw [fin_val_add_one]; simp [s2Slot, hj1]
    rw [hs1, hs2]; simpa [hjb] using h1

lemma param_adj_v3 (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (p : Alt14) (j : Fin 6) :
    puzzleGraph.Adj (param (v3 m hm p j)) (param (step0 (v3 m hm p (j + 1)))) := by
  simp only [param, v3, step0, Equiv.coe_fn_mk, liftConfig_mul, mul_assoc]
  apply adj_left_mul (liftConfig_blank p)
  simp only [liftConfig, orbit0, ← toConfig_mul]
  have hall := allChordsOkB_true
  simp only [allChordsOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hall
  have h1 := (hall (m - 5) (by omega) j (by fin_cases j <;> simp)).2
  rw [show m - 5 + 5 = m by omega] at h1
  by_cases hj : (j.val % 2 == 0) = true
  · have hj1 : ((j + 1).val % 2 == 0) = false := by fin_cases j <;> simp_all
    refine adj_of_chordOkB m hm j _ _ 5 2 rfl ?_
    have hs1 : (s3Slot m hm j).val = 16 * ((m + 4) % 15) + 5 := by simp [s3Slot, hj]
    have hs2 : (s3Slot m hm (j + 1) + 1).val = (16 * ((m + 4) % 15) + 1 + 1) % 240 := by
      rw [fin_val_add_one]; simp [s3Slot, hj1]
    rw [hs1, hs2]; simpa [hj] using h1
  · have hjb : (j.val % 2 == 0) = false := Bool.eq_false_iff.mpr hj
    have hj1 : ((j + 1).val % 2 == 0) = true := by fin_cases j <;> simp_all
    refine adj_of_chordOkB m hm j _ _ 1 6 rfl ?_
    have hs1 : (s3Slot m hm j).val = 16 * ((m + 4) % 15) + 1 := by simp [s3Slot, hjb]
    have hs2 : (s3Slot m hm (j + 1) + 1).val = (16 * ((m + 4) % 15) + 5 + 1) % 240 := by
      rw [fin_val_add_one]; simp [s3Slot, hj1]
    rw [hs1, hs2]; simpa [hjb] using h1

/-! ### Exact equivalence `State ≃ solvableComponent` -/

def parityOk (w : Configuration) : Prop :=
  Equiv.Perm.sign w = (-1 : ℤˣ) ^ ((w.symm blank).1.val + (w.symm blank).2.val)

lemma parityOk_of_mem_solvable {w : Configuration}
    (hw : puzzleGraph.connectedComponentMk w = solvableComponent) : parityOk w := by
  have hreach : puzzleGraph.Reachable (Equiv.refl Cell) w :=
    SimpleGraph.ConnectedComponent.exact hw.symm
  rcases hreach with ⟨wk⟩
  have hstep : ∀ {a b : Configuration}, puzzleGraph.Adj a b → parityOk a → parityOk b := by
    intro a b hab ha
    have hdir : ∀ {x y : Configuration},
        (∃ c, neighboringCells (x.symm blank) c ∧ y = (Equiv.swap (x.symm blank) c).trans x) →
        Equiv.Perm.sign y = -Equiv.Perm.sign x ∧
          (((y.symm blank).1.val + (y.symm blank).2.val) % 2 ≠
            ((x.symm blank).1.val + (x.symm blank).2.val) % 2) := by
      rintro x y ⟨c, hc, rfl⟩
      set h := x.symm blank
      have hne : h ≠ c := by intro he; rw [he] at hc; simp [neighboringCells] at hc
      have hyh : ((Equiv.swap h c).trans x).symm blank = c := by
        apply ((Equiv.swap h c).trans x).injective
        simp [h]
      refine ⟨?_, ?_⟩
      · change Equiv.Perm.sign (x * Equiv.swap h c) = _
        rw [map_mul, Equiv.Perm.sign_swap hne]; simp
      · rw [hyh]; simp only [neighboringCells, Nat.dist] at hc; omega
    have hneg : ∀ m n : ℕ, m % 2 ≠ n % 2 → (-1 : ℤˣ) ^ m = -((-1 : ℤˣ) ^ n) := by
      intro m n hmn
      have hm2 : (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ (m % 2) := by
        conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]; simp
      have hn2 : (-1 : ℤˣ) ^ n = (-1 : ℤˣ) ^ (n % 2) := by
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; simp
      rw [hm2, hn2]
      have : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rcases hab.2 with h1 | h2
    · rcases hdir h1 with ⟨hs, hp⟩
      unfold parityOk at ha ⊢; rw [hs, ha, hneg _ _ hp]
    · rcases hdir h2 with ⟨hs, hp⟩
      unfold parityOk at ha ⊢
      have : Equiv.Perm.sign b = -Equiv.Perm.sign a := by rw [hs, neg_neg]
      rw [this, ha, hneg _ _ hp.symm]
  have hwalk : ∀ {u v : Configuration}, puzzleGraph.Walk u v → parityOk u → parityOk v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (hstep hab ha)
  refine hwalk wk ?_
  unfold parityOk; change Equiv.Perm.sign (1 : Configuration) = (-1 : ℤˣ) ^ (3 + 3); rfl

lemma param_surj_of_parityOk {w : Configuration} (hw : parityOk w) : ∃ x : State, param x = w := by
  let w16 : Equiv.Perm (Fin 16) := c0Equiv.trans (w.trans c0Equiv.symm)
  have hw16 : toConfig w16 = w := Equiv.ext fun c => by simp [toConfig, w16]
  set r : Fin 16 := w16.symm 0
  set a0 : Fin 16 := w16.symm 10
  have ha0r : a0 ≠ r := fun h => by
    have : (10 : Fin 16) = 0 := by simpa [a0, r] using congrArg w16 h
    cases this
  let a' : ℕ := if a0.val < r.val then a0.val else a0.val - 1
  have ha' : a' < 15 := by
    have := a0.isLt; have := r.isLt; have : a0.val ≠ r.val := Fin.val_ne_of_ne ha0r
    dsimp [a']; split_ifs <;> omega
  let k : ℕ := (9 + 15 - a') % 15
  let s : Fin 240 := ⟨16 * k + r.val, by have := r.isLt; omega⟩
  have hsk : s.val / 16 = k := by change (16 * k + r.val) / 16 = k; have := r.isLt; omega
  have hsr : s.val % 16 = r.val := by change (16 * k + r.val) % 16 = r.val; have := r.isLt; omega
  have hos_r : orbit16 s r = 0 := Fin.ext (by rw [orbit16_val, hsr]; simp)
  have hos_a0 : orbit16 s a0 = 10 := Fin.ext (by
    rw [orbit16_val, hsr, hsk]
    have : a0.val ≠ r.val := Fin.val_ne_of_ne ha0r
    change _ = 10
    split_ifs <;> (dsimp [k, a'] at *; split_ifs at * <;> omega))
  let g16 : Equiv.Perm (Fin 16) := w16 * (orbit16 s)⁻¹
  have hg0 : g16 0 = 0 := by
    have h1 : (orbit16 s)⁻¹ 0 = r := (orbit16 s).injective (by simp [hos_r])
    simp [g16, Equiv.Perm.mul_apply, h1, r]
  have hg10 : g16 10 = 10 := by
    have h1 : (orbit16 s)⁻¹ 10 = a0 := (orbit16 s).injective (by simp [hos_a0])
    simp [g16, Equiv.Perm.mul_apply, h1, a0]
  have hg_tile : ∀ i : Fin 14, ∃ j : Fin 14, g16 (tile16 i) = tile16 j := by
    intro i
    set b := g16 (tile16 i)
    have hb0 : b.val ≠ 0 := fun h => by
      have : tile16 i = 0 := g16.injective ((Fin.ext h).trans hg0.symm)
      have := congrArg Fin.val this; change (i.val + 10) % 15 + 1 = 0 at this; omega
    have hb10 : b.val ≠ 10 := fun h => by
      have : tile16 i = 10 := g16.injective ((Fin.ext h).trans hg10.symm)
      have := congrArg Fin.val this; change (i.val + 10) % 15 + 1 = 10 at this
      have := i.isLt; omega
    refine ⟨⟨(b.val + 4) % 15, by have := b.isLt; omega⟩, Fin.ext ?_⟩
    have := b.isLt; dsimp [tile16]; omega
  let pFun : Fin 14 → Fin 14 := fun i => Classical.choose (hg_tile i)
  have hpFun : ∀ i, g16 (tile16 i) = tile16 (pFun i) := fun i => Classical.choose_spec (hg_tile i)
  have hpInj : Function.Injective pFun := fun i j hij =>
    tile16_injective (g16.injective ((hpFun i).trans ((congrArg tile16 hij).trans (hpFun j).symm)))
  let p : Equiv.Perm (Fin 14) := Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hpInj)
  have hlift : lift16 p = g16 := by
    refine Equiv.ext fun b => ?_
    have hb := b.isLt
    by_cases h0 : b.val = 0
    · rw [show b = 0 from Fin.ext h0, lift16_zero, hg0]
    · by_cases h10 : b.val = 10
      · rw [show b = 10 from Fin.ext h10, lift16_ten, hg10]
      · let i : Fin 14 := ⟨(b.val + 4) % 15, by omega⟩
        have hbi : b = tile16 i := Fin.ext (by dsimp [tile16, i]; omega)
        rw [hbi, lift16_apply_tile]; exact (hpFun i).symm
  have hpsign : Equiv.Perm.sign p = 1 := by
    rw [← lift16_sign, hlift]
    have hws : toConfig g16 * orbit0 s = w := by
      simp [g16, orbit0, ← toConfig_mul, hw16]
    have h1 := congrArg Equiv.Perm.sign hws
    rw [map_mul, orbit0_sign, hw] at h1
    have hhole : w.symm blank = c0 r := by
      apply w.injective; rw [Equiv.apply_symm_apply, ← hw16]
      simp [toConfig, show c0 r = c0Equiv r from rfl, r, show c0Equiv 0 = blank from rfl]
    have hpow : (-1 : ℤˣ) ^ s.val = (-1 : ℤˣ) ^ ((w.symm blank).1.val + (w.symm blank).2.val) := by
      have hmod : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (-1 : ℤˣ) ^ (n % 2) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; simp
      rw [hmod s.val, hmod ((w.symm blank).1.val + _), hhole, c0_parity]
      congr 1; dsimp [s]; omega
    rw [hpow] at h1
    have hgs : Equiv.Perm.sign (toConfig g16) = 1 := mul_right_cancel (h1.trans (one_mul _).symm)
    simpa [toConfig, Equiv.Perm.sign_permCongr] using hgs
  refine ⟨(⟨p, hpsign⟩, s), ?_⟩
  simp [param, liftConfig, hlift, g16, orbit0, ← toConfig_mul, hw16]

lemma reachable_param_step (p : Alt14) (s₁ s₂ : Fin 240) :
    puzzleGraph.Reachable (param (p, s₁)) (param (p, s₂)) := by
  have h0 : ∀ s : Fin 240, puzzleGraph.Reachable (param (p, 0)) (param (p, s)) := by
    intro s
    have hgen : ∀ n : ℕ, (hn : n < 240) →
        puzzleGraph.Reachable (param (p, 0)) (param (p, ⟨n, hn⟩)) := by
      intro n hn
      induction n with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        have hns : (⟨n, by omega⟩ : Fin 240) + 1 = ⟨n + 1, hn⟩ := by
          ext; rw [fin_val_add_one]; dsimp; omega
        have hst : puzzleGraph.Reachable (param (p, ⟨n, by omega⟩)) (param (p, ⟨n + 1, hn⟩)) := by
          have := (param_adj_step0 (p, ⟨n, by omega⟩)).reachable
          simpa [step0, hns] using this
        exact (ih (by omega)).trans hst
    exact hgen s.val s.isLt
  exact (h0 s₁).symm.trans (h0 s₂)

lemma reachable_mul_gen (p : Alt14) (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) :
    puzzleGraph.Reachable (param (p, 0)) (param (p * sigAlt m hm, 0)) ∧
      puzzleGraph.Reachable (param (p, 0)) (param (p * tauAlt m hm, 0)) := by
  have hj0 : puzzleGraph.Reachable (param (p, 0)) (param (p * sigAlt m hm, 0)) := by
    have hadj := param_adj_v2 m hm p 0
    exact (reachable_param_step p 0 _).trans
      (hadj.reachable.trans (reachable_param_step (p * sigAlt m hm) _ 0))
  have hj1 : puzzleGraph.Reachable (param (p * sigAlt m hm, 0)) (param (p * tauAlt m hm, 0)) := by
    have hadj := param_adj_v2 m hm p 1
    exact (reachable_param_step _ 0 _).trans
      (hadj.reachable.trans (reachable_param_step (p * tauAlt m hm) _ 0))
  exact ⟨hj0, hj0.trans hj1⟩

lemma param_mem_solvable (x : State) :
    puzzleGraph.connectedComponentMk (param x) = solvableComponent := by
  let H : Subgroup (Equiv.Perm (Fin 14)) :=
    { carrier := {q | ∃ hq : Equiv.Perm.sign q = 1,
        puzzleGraph.Reachable (param (1, 0)) (param (⟨q, hq⟩, 0))}
      one_mem' := ⟨by simp, SimpleGraph.Reachable.refl _⟩
      mul_mem' := by
        rintro a b ⟨ha, hra⟩ ⟨hb, hrb⟩
        refine ⟨by simp [map_mul, ha, hb], hra.trans ?_⟩
        rcases hrb with ⟨wk⟩
        have hmul : ∀ {u v : Configuration}, puzzleGraph.Reachable u v →
            puzzleGraph.Reachable (liftConfig ⟨a, ha⟩ * u) (liftConfig ⟨a, ha⟩ * v) := by
          rintro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih =>
            exact ⟨SimpleGraph.Walk.cons (adj_left_mul (liftConfig_blank ⟨a, ha⟩) h) ih.some⟩
        have h1 := hmul ⟨wk⟩
        have hpa : liftConfig ⟨a, ha⟩ * param (1, 0) = param (⟨a, ha⟩, 0) := by
          simp [param, ← mul_assoc, ← liftConfig_mul]
        have hpab : liftConfig ⟨a, ha⟩ * param (⟨b, hb⟩, 0) =
            param (⟨a * b, by simp [map_mul, ha, hb]⟩, 0) := by
          change _ = liftConfig (⟨a, ha⟩ * ⟨b, hb⟩) * orbit0 0
          rw [liftConfig_mul, param, mul_assoc]
        rwa [hpa, hpab] at h1
      inv_mem' := by
        rintro a ⟨ha, hra⟩
        have hai : Equiv.Perm.sign a⁻¹ = 1 := by simp [ha]
        refine ⟨hai, ?_⟩
        have hmul : ∀ {u v : Configuration}, puzzleGraph.Reachable u v →
            puzzleGraph.Reachable (liftConfig ⟨a⁻¹, hai⟩ * u) (liftConfig ⟨a⁻¹, hai⟩ * v) := by
          rintro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih =>
            exact ⟨SimpleGraph.Walk.cons (adj_left_mul (liftConfig_blank ⟨a⁻¹, hai⟩) h) ih.some⟩
        have h1 := (hmul hra).symm
        have hp1 : liftConfig ⟨a⁻¹, hai⟩ * param (⟨a, ha⟩, 0) = param (1, 0) := by
          let aa : Alt14 := ⟨a, ha⟩
          let aai : Alt14 := ⟨a⁻¹, hai⟩
          have hinv : aai * aa = 1 := inv_mul_cancel aa
          change liftConfig aai * (liftConfig aa * orbit0 0) = _
          rw [← mul_assoc, ← liftConfig_mul, hinv]; rfl
        have hp2 : liftConfig ⟨a⁻¹, hai⟩ * param (1, 0) = param (⟨a⁻¹, hai⟩, 0) := by
          have hm1 : (⟨a⁻¹, hai⟩ : Alt14) * 1 = ⟨a⁻¹, hai⟩ := mul_one _
          rw [param, ← mul_assoc, ← liftConfig_mul, hm1]; rfl
        rwa [hp1, hp2] at h1 }
  have hsig : ∀ (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14), (sigAlt m hm).1 ∈ H := fun m hm =>
    ⟨(sigAlt m hm).2, by simpa using (reachable_mul_gen 1 m hm).1⟩
  have htau : ∀ (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14), (tauAlt m hm).1 ∈ H := fun m hm =>
    ⟨(tauAlt m hm).2, by simpa using (reachable_mul_gen 1 m hm).2⟩
  have hconj : ∀ {a b c d : Fin 14} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hbd : b ≠ d) (hcd : c ≠ d) (had : a ≠ d),
      (cyc3 a b c hab hbc hac).1 ∈ H → (cyc3 b c d hbc hcd hbd).1 ∈ H →
      (cyc3 a b d hab hbd had).1 ∈ H := by
    intro a b c d hab hbc hac hbd hcd had h1 h2
    set p := (cyc3 a b c hab hbc hac).1
    set q := (cyc3 b c d hbc hcd hbd).1
    have hrel : (cyc3 a b d hab hbd had).1 = q⁻¹ * p⁻¹ * q := by
      refine Equiv.ext fun z => q.injective (p.injective ?_)
      have hrhs : p (q ((q⁻¹ * p⁻¹ * q) z)) = q z := by simp [Equiv.Perm.mul_apply]
      rw [hrhs]
      have hp : ∀ u, p u = if u = a then b else if u = b then c else if u = c then a else u :=
        cyc3_apply a b c hab hbc hac
      have hq : ∀ u, q u = if u = b then c else if u = c then d else if u = d then b else u :=
        cyc3_apply b c d hbc hcd hbd
      have hr : ∀ u, (cyc3 a b d hab hbd had).1 u =
          if u = a then b else if u = b then d else if u = d then a else u :=
        cyc3_apply a b d hab hbd had
      rw [hr, hq, hp, hq]
      by_cases hza : z = a
      · subst hza; simp [hab, hac, had, hbc.symm, hac.symm]
      · by_cases hzb : z = b
        · subst hzb; simp [hza, hcd.symm, hbd.symm]
        · by_cases hzc : z = c
          · subst hzc; simp [hza, hzb, hcd, had.symm, hbd.symm, hcd.symm]
          · by_cases hzd : z = d
            · subst hzd; simp [hza, hzb, hzc, hab, hac, had]
            · simp [hza, hzb, hzc, hzd]
    rw [hrel]
    exact H.mul_mem (H.mul_mem (H.inv_mem h2) (H.inv_mem h1)) h2
  have hfn : ∀ {x y : Fin 14}, x.val ≠ y.val → x ≠ y := fun h he => h (congrArg Fin.val he)
  have hchain : ∀ r : ℕ, (hr : 3 ≤ r ∧ r ≤ 11) →
      (cyc3 2 ⟨r, by omega⟩ ⟨r + 1, by omega⟩
        (hfn (by dsimp; omega)) (hfn (by dsimp; omega)) (hfn (by dsimp; omega))).1 ∈ H := by
    intro r hr; obtain ⟨t, rfl⟩ : ∃ t, r = t + 3 := ⟨r - 3, by omega⟩
    induction t with
    | zero => exact hsig 6 (by omega)
    | succ t iht =>
      have hst : (cyc3 ⟨t + 3, by omega⟩ ⟨t + 4, by omega⟩ ⟨t + 5, by omega⟩
          (hfn (by dsimp; omega)) (hfn (by dsimp; omega)) (hfn (by dsimp; omega))).1 ∈ H :=
        hsig (t + 7) (by omega)
      have hA := hconj _ _ _ _ _ (hfn (by dsimp; omega)) (iht (by omega)) hst
      have hA' : (cyc3 2 ⟨t + 5, by omega⟩ ⟨t + 3, by omega⟩
          (hfn (by dsimp; omega)) (hfn (by dsimp; omega)) (hfn (by dsimp; omega))).1 ∈ H := by
        convert H.inv_mem hA using 1
        refine eq_inv_of_mul_eq_one_left (Equiv.ext fun z => ?_)
        rw [Equiv.Perm.mul_apply]; simp only [cyc3_apply, Fin.ext_iff]
        split_ifs <;> (try dsimp at *) <;> omega
      have hst2 : (cyc3 ⟨t + 5, by omega⟩ ⟨t + 3, by omega⟩ ⟨t + 4, by omega⟩
          (hfn (by dsimp; omega)) (hfn (by dsimp; omega)) (hfn (by dsimp; omega))).1 ∈ H := by
        convert hst using 1
        refine Equiv.ext fun z => ?_
        simp only [cyc3_apply, Fin.ext_iff]; split_ifs <;> (try dsimp at *) <;> omega
      have hB := hconj _ _ _ _ _ (hfn (by dsimp; omega)) hA' hst2
      convert H.inv_mem hB using 1
      refine eq_inv_of_mul_eq_one_left (Equiv.ext fun z => ?_)
      rw [Equiv.Perm.mul_apply]; simp only [cyc3_apply, Fin.ext_iff]
      split_ifs <;> (try dsimp at *) <;> omega
  have h12k : ∀ k : ℕ, (hk : 3 ≤ k ∧ k ≤ 12) →
      (cyc3 1 2 ⟨k, by omega⟩ (hfn (by omega))
        (hfn (by dsimp; omega)) (hfn (by dsimp; omega))).1 ∈ H := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    induction d with
    | zero => exact hsig 5 (by omega)
    | succ d ih =>
      exact hconj _ _ _ _ _ (hfn (by dsimp; omega)) (ih (by omega)) (hchain (d + 3) (by omega))
  have h12_all : ∀ k : Fin 14, (hk1 : (1 : Fin 14) ≠ k) → (hk2 : (2 : Fin 14) ≠ k) →
      (cyc3 1 2 k (hfn (by omega)) hk2 hk1).1 ∈ H := by
    have hce : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 14} (p₁ p₂ p₃ q₁ q₂ q₃)
        (h : ∀ x : ℕ, cyc3Nat a₁.val b₁.val c₁.val x = cyc3Nat a₂.val b₂.val c₂.val x),
        (cyc3 a₁ b₁ c₁ p₁ p₂ p₃).1 = (cyc3 a₂ b₂ c₂ q₁ q₂ q₃).1 := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ p₁ p₂ p₃ q₁ q₂ q₃ h
      refine Equiv.ext fun z => Fin.ext ?_
      have hcv : ∀ (a b c : Fin 14) (u v w) (y : Fin 14),
          ((cyc3 a b c u v w).1 y).val = cyc3Nat a.val b.val c.val y.val := by
        intro a b c u v w y; rw [cyc3_apply]; dsimp [cyc3Nat]
        by_cases e1 : y = a
        · subst e1; simp
        · by_cases e2 : y = b
          · subst e2; simp [e1, beq_false_of_ne (Fin.val_ne_of_ne e1)]
          · by_cases e3 : y = c
            · subst e3; simp [e1, e2, beq_false_of_ne (Fin.val_ne_of_ne e1),
                beq_false_of_ne (Fin.val_ne_of_ne e2)]
            · simp [e1, e2, e3, beq_false_of_ne (Fin.val_ne_of_ne e1),
                beq_false_of_ne (Fin.val_ne_of_ne e2), beq_false_of_ne (Fin.val_ne_of_ne e3)]
      rw [hcv, hcv, h]
    intro k hk1 hk2
    by_cases h312 : 3 ≤ k.val ∧ k.val ≤ 12
    · exact h12k k.val h312
    · have hk013 : k = 0 ∨ k = 13 := by
        have := k.isLt; have : 1 ≠ k.val := Fin.val_ne_of_ne hk1
        have : 2 ≠ k.val := Fin.val_ne_of_ne hk2
        rcases (show k.val = 0 ∨ k.val = 13 by omega) with h | h
        exacts [Or.inl (Fin.ext h), Or.inr (Fin.ext h)]
      rcases hk013 with rfl | rfl
      · have ht5 : (cyc3 4 1 0 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 ∈ H := by
          have heq : (cyc3 4 1 0 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 =
              (tauAlt 5 (by omega)).1 := hce _ _ _ _ _ _ fun x => by
            by_cases h0 : x = 0
            · subst h0; rfl
            · by_cases h1 : x = 1
              · subst h1; rfl
              · by_cases h4 : x = 4
                · subst h4; rfl
                · simp [cyc3Nat, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h4]
          rw [heq]; exact htau 5 (by omega)
        have h241 : (cyc3 2 4 1 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 ∈ H := by
          have heq : (cyc3 2 4 1 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 =
              (cyc3 1 2 4 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 :=
            hce _ _ _ _ _ _ fun x => by
              by_cases h1 : x = 1
              · subst h1; rfl
              · by_cases h2 : x = 2
                · subst h2; rfl
                · by_cases h4 : x = 4
                  · subst h4; rfl
                  · simp [cyc3Nat, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h4]
          rw [heq]; exact h12k 4 (by omega)
        have h240 := hconj _ _ _ _ _ (hfn (by omega)) h241 ht5
        exact hconj _ _ _ _ _ (hfn (by omega)) (h12k 4 (by omega)) h240
      · have ht14 : (cyc3 10 9 13 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 ∈ H := by
          convert htau 14 (by omega) using 1
          exact Equiv.ext fun z => by fin_cases z <;> rfl
        have h129 := h12k 9 (by omega)
        have h1210 := h12k 10 (by omega)
        have h2109 : (cyc3 2 10 9 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 ∈ H := by
          have heq : (cyc3 2 10 9 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 =
              ((cyc3 1 2 9 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1)⁻¹ *
                (cyc3 1 2 10 (hfn (by omega)) (hfn (by omega)) (hfn (by omega))).1 := by
            rw [eq_inv_mul_iff_mul_eq]
            exact Equiv.ext fun z => by fin_cases z <;> rfl
          rw [heq]; exact H.mul_mem (H.inv_mem h129) h1210
        have h21013 := hconj _ _ _ _ _ (hfn (by omega)) h2109 ht14
        exact hconj _ _ _ _ _ (hfn (by omega)) h1210 h21013
  have hdbl : ∀ a b : Fin 14, a ≠ b → Equiv.swap 1 2 * Equiv.swap a b ∈ H := by
    intro a b hab
    have h1x : ∀ x : Fin 14, x ≠ 1 → Equiv.swap 1 2 * Equiv.swap 1 x ∈ H := by
      intro x hx
      by_cases hx2 : x = 2
      · subst hx2; simp [H.one_mem]
      · have h := h12_all x hx.symm (Ne.symm hx2)
        have h1 : Equiv.swap 1 2 * Equiv.swap 1 x =
            ((cyc3 1 2 x (hfn (by omega)) (Ne.symm hx2) hx.symm).1)⁻¹ := by
          refine eq_inv_of_mul_eq_one_left (Equiv.ext fun z => ?_)
          change Equiv.swap 1 2 (Equiv.swap 1 x ((cyc3 1 2 x _ _ _).1 z)) = z
          rw [cyc3_apply]
          have h12 : (1 : Fin 14) ≠ 2 := hfn (by omega)
          by_cases hz1 : z = 1
          · subst hz1; rw [if_pos rfl, Equiv.swap_apply_of_ne_of_ne h12.symm (Ne.symm hx2),
              Equiv.swap_apply_right]
          · by_cases hz2 : z = 2
            · subst hz2; rw [if_neg hz1, if_pos rfl, Equiv.swap_apply_right, Equiv.swap_apply_left]
            · by_cases hzx : z = x
              · subst hzx; rw [if_neg hz1, if_neg hz2, if_pos rfl, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hz1 hz2]
              · rw [if_neg hz1, if_neg hz2, if_neg hzx, Equiv.swap_apply_of_ne_of_ne hz1 hzx,
                  Equiv.swap_apply_of_ne_of_ne hz1 hz2]
        rw [h1]; exact H.inv_mem h
    by_cases ha1 : a = 1
    · subst ha1; exact h1x b hab.symm
    · by_cases hb1 : b = 1
      · subst hb1; rw [Equiv.swap_comm a 1]; exact h1x a hab
      · have hsplit : Equiv.swap 1 2 * Equiv.swap a b =
            (Equiv.swap 1 2 * Equiv.swap 1 a) *
              (Equiv.swap 1 2 * Equiv.swap 1 b)⁻¹ *
              (Equiv.swap 1 2 * Equiv.swap 1 a) := by
          refine Equiv.ext fun z => ?_
          simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
          by_cases h1 : z = 1
          · subst h1; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha1) (Ne.symm hb1),
              Equiv.swap_apply_of_ne_of_ne ha1 hab]
          · by_cases h2 : z = a
            · subst h2; simp [Equiv.swap_apply_of_ne_of_ne hb1 hab.symm]
            · by_cases h3 : z = b
              · subst h3; simp [Equiv.swap_apply_of_ne_of_ne hb1 hab.symm]
              · simp [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h1 h3]
        rw [hsplit]
        exact H.mul_mem (H.mul_mem (h1x a ha1) (H.inv_mem (h1x b hb1))) (h1x a ha1)
  have hall_alt : ∀ q : Equiv.Perm (Fin 14),
      (Equiv.Perm.sign q = 1 → q ∈ H) ∧
      (Equiv.Perm.sign q = -1 → Equiv.swap 1 2 * q ∈ H) := by
    intro q
    induction q using Equiv.Perm.swap_induction_on with
    | one => simp [H.one_mem]
    | swap_mul f a b hab ih =>
      rw [map_mul, Equiv.Perm.sign_swap hab]
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · have hf : Equiv.Perm.sign f = -1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp_all
        have h1 : Equiv.swap 1 2 * Equiv.swap a b ∈ H := hdbl a b hab
        have h2 : (Equiv.swap 1 2 * Equiv.swap a b)⁻¹ * (Equiv.swap 1 2 * f) =
            Equiv.swap a b * f := by
          simp [mul_inv_rev, mul_assoc]
        rw [← h2]; exact H.mul_mem (H.inv_mem h1) (ih.2 hf)
      · have hf : Equiv.Perm.sign f = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp_all
        rw [← mul_assoc]
        exact H.mul_mem (hdbl a b hab) (ih.1 hf)
  rcases (hall_alt x.1.1).1 x.1.2 with ⟨_, hrx⟩
  have hr_all : puzzleGraph.Reachable (Equiv.refl Cell) (param x) := by
    have h10 : param (1, 0) = Equiv.refl Cell := by
      change toConfig (lift16Hom 1) * toConfig (orbit16 0) = 1
      rw [map_one, orbit16_zero, toConfig_one, one_mul]
    exact (h10 ▸ hrx).trans (reachable_param_step x.1 0 x.2)
  exact SimpleGraph.ConnectedComponent.sound hr_all.symm

noncomputable def stateEquiv : State ≃ solvableComponent where
  toFun x := ⟨param x, param_mem_solvable x⟩
  invFun w := Classical.choose (param_surj_of_parityOk (parityOk_of_mem_solvable w.2))
  left_inv x := param_injective
    (Classical.choose_spec
      (param_surj_of_parityOk (parityOk_of_mem_solvable (param_mem_solvable x))))
  right_inv w := Subtype.ext
    (Classical.choose_spec (param_surj_of_parityOk (parityOk_of_mem_solvable w.2)))

lemma stateEquiv_adj {x y : State} (h : puzzleGraph.Adj (param x) (param y)) :
    solvableComponent.toSimpleGraph.Adj (stateEquiv x) (stateEquiv y) := h

/-! ## Section 3: Inductive coset double-splicing from `A_5` to `A_14` -/

def inH (m : ℕ) (p : Alt14) : Prop :=
  ∀ i : Fin 14, m ≤ i.val → p.1 i = i

lemma inH_one (m : ℕ) : inH m 1 := fun _ _ => rfl

lemma inH_mul {m : ℕ} {p q : Alt14} (hp : inH m p) (hq : inH m q) : inH m (p * q) :=
  fun i hi => by change p.1 (q.1 i) = i; rw [hq i hi, hp i hi]

lemma inH_inv {m : ℕ} {p : Alt14} (hp : inH m p) : inH m p⁻¹ :=
  fun i hi => p.1.injective (by change p.1 (p.1.symm i) = p.1 i; rw [p.1.apply_symm_apply, hp i hi])

lemma inH_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p : Alt14} (hp : inH m₁ p) : inH m₂ p :=
  fun i hi => hp i (le_trans h hi)

lemma inH_lt {m : ℕ} {p : Alt14} (hp : inH m p) {i : Fin 14} (hi : i.val < m) :
    (p.1 i).val < m := by
  by_contra hge
  have hfix : p.1 (p.1 i) = p.1 i := hp (p.1 i) (by omega)
  have heq : p.1 i = i := p.1.injective hfix
  omega

lemma inH_eAlt (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) {k : ℕ} (hmk : m ≤ k) (j : Fin 6) :
    inH k (eAlt m hm j) := by
  intro i hi
  apply Fin.ext
  rw [eAlt_val]
  have hcn : ∀ a b c x : ℕ, a < m → b < m → c < m → m ≤ x → cyc3Nat a b c x = x := by
    intro a b c x ha hb hc hx
    simp [cyc3Nat, beq_false_of_ne (show x ≠ a by omega),
      beq_false_of_ne (show x ≠ b by omega), beq_false_of_ne (show x ≠ c by omega)]
  have him : m ≤ i.val := le_trans hmk hi
  fin_cases j
  · rfl
  · exact hcn _ _ _ _ (by omega) (by omega) (by omega) him
  · exact hcn _ _ _ _ (by omega) (by omega) (by omega) him
  · dsimp only [eNat]
    rw [hcn _ _ _ _ (by omega) (by omega) (by omega) him]
    exact hcn _ _ _ _ (by omega) (by omega) (by omega) him
  · dsimp only [eNat]
    rw [hcn _ _ _ _ (by omega) (by omega) (by omega) him]
    exact hcn _ _ _ _ (by omega) (by omega) (by omega) him
  · dsimp only [eNat]
    rw [hcn _ _ _ _ (by omega) (by omega) (by omega) him,
      hcn _ _ _ _ (by omega) (by omega) (by omega) him]
    exact hcn _ _ _ _ (by omega) (by omega) (by omega) him

abbrev HState (m : ℕ) := {x : State // inH m x.1}

def step0H (m : ℕ) : Equiv.Perm (HState m) where
  toFun x := ⟨step0 x.1, x.2⟩
  invFun x := ⟨step0.symm x.1, x.2⟩
  left_inv x := Subtype.ext (step0.left_inv x.1)
  right_inv x := Subtype.ext (step0.right_inv x.1)

lemma step0H_val (m : ℕ) (x : HState m) : (step0H m x).1 = (x.1.1, x.1.2 + 1) := rfl

lemma ofNat240_succ (k : ℕ) : Fin.ofNat 240 k + 1 = Fin.ofNat 240 (k + 1) := by
  apply Fin.ext; rw [fin_val_add_one]; change (k % 240 + 1) % 240 = (k + 1) % 240; omega

lemma step0H_iterate (m : ℕ) (x : HState m) :
    ∀ k : ℕ, ((step0H m)^[k]) x = ⟨(x.1.1, x.1.2 + Fin.ofNat 240 k), x.2⟩
  | 0 => Subtype.ext (Prod.ext rfl (by apply Fin.ext; simp))
  | k + 1 => by
    rw [Function.iterate_succ_apply', step0H_iterate m x k]
    exact Subtype.ext (Prod.ext rfl (by
      change x.1.2 + Fin.ofNat 240 k + 1 = x.1.2 + Fin.ofNat 240 (k + 1)
      rw [add_assoc, ofNat240_succ]))

def v2H (m r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14) (hrm : r ≤ m) (p : Alt14) (hp : inH m p) (j : Fin 6) :
    HState m :=
  ⟨v2 r hr p j, inH_mul hp (inH_eAlt r hr hrm j)⟩

def v3H (m r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14) (hrm : r ≤ m) (p : Alt14) (hp : inH m p) (j : Fin 6) :
    HState m :=
  ⟨v3 r hr p j, inH_mul hp (inH_eAlt r hr hrm j)⟩

/-! ### Pure-`Nat` permutation witness tables (`Tab`) -/

structure Tab where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ
  a8 : ℕ
  a9 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ

def Tab.get (t : Tab) : ℕ → ℕ
  | 0 => t.a0   | 1 => t.a1   | 2 => t.a2   | 3 => t.a3   | 4 => t.a4
  | 5 => t.a5   | 6 => t.a6   | 7 => t.a7   | 8 => t.a8   | 9 => t.a9
  | 10 => t.a10 | 11 => t.a11 | 12 => t.a12 | 13 => t.a13 | n => n

def Tab.ofFn (f : ℕ → ℕ) : Tab :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13⟩

lemma Tab.get_ofFn (f : ℕ → ℕ) {i : ℕ} (hi : i < 14) : (Tab.ofFn f).get i = f i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma Tab.ext_get {t₁ t₂ : Tab} (h : ∀ i < 14, t₁.get i = t₂.get i) : t₁ = t₂ := by
  cases t₁; cases t₂
  simp only [Tab.mk.injEq]
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega),
    h 10 (by omega), h 11 (by omega), h 12 (by omega), h 13 (by omega)⟩

def Tab.id : Tab := ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13⟩

lemma Tab.get_id {i : ℕ} (hi : i < 14) : Tab.id.get i = i := Tab.get_ofFn (fun x => x) hi

def Tab.comp (t₁ t₂ : Tab) : Tab := Tab.ofFn fun i => t₁.get (t₂.get i)

def Tab.eqB (t₁ t₂ : Tab) : Bool :=
  (t₁.a0 == t₂.a0) && (t₁.a1 == t₂.a1) && (t₁.a2 == t₂.a2) && (t₁.a3 == t₂.a3) &&
    (t₁.a4 == t₂.a4) && (t₁.a5 == t₂.a5) && (t₁.a6 == t₂.a6) && (t₁.a7 == t₂.a7) &&
    (t₁.a8 == t₂.a8) && (t₁.a9 == t₂.a9) && (t₁.a10 == t₂.a10) && (t₁.a11 == t₂.a11) &&
    (t₁.a12 == t₂.a12) && (t₁.a13 == t₂.a13)

lemma Tab.eqB_iff {t₁ t₂ : Tab} : t₁.eqB t₂ = true ↔ t₁ = t₂ := by
  cases t₁; cases t₂
  simp [Tab.eqB, Bool.and_eq_true, beq_iff_eq, and_assoc]

def Tab.inA5B (t : Tab) : Bool :=
  (t.a5 == 5) && (t.a6 == 6) && (t.a7 == 7) && (t.a8 == 8) && (t.a9 == 9) &&
    (t.a10 == 10) && (t.a11 == 11) && (t.a12 == 12) && (t.a13 == 13)

def invPairs (q : Equiv.Perm (Fin 14)) : Finset (Fin 14 × Fin 14) :=
  Finset.univ.filter fun ab => ab.1 < ab.2 ∧ q ab.2 < q ab.1

lemma sign_eq_pow_invPairs (q : Equiv.Perm (Fin 14)) :
    Equiv.Perm.sign q = (-1 : ℤˣ) ^ (invPairs q).card := by
  suffices H : ∀ n (r : Equiv.Perm (Fin 14)), (invPairs r).card = n →
      Equiv.Perm.sign r = (-1 : ℤˣ) ^ n from H _ q rfl
  intro n
  induction n with
  | zero =>
    intro r h0
    have hmono : StrictMono r := fun a b hab => by
      by_contra h
      have hlt : r b < r a := lt_of_le_of_ne (not_lt.mp h) (fun e => hab.ne (r.injective e).symm)
      have hmem : (a, b) ∈ invPairs r := by simp [invPairs, hab, hlt]
      exact (Finset.card_eq_zero.mp h0 ▸ hmem : (a, b) ∈ (∅ : Finset _)) |> Finset.notMem_empty _
    have hid : r = 1 := Equiv.ext fun i => (StrictMono.id_le hmono i).antisymm' (by
      have hge : ∀ d (j : Fin 14), 13 - j.val = d → (r j).val ≤ j.val := by
        intro d; induction d with
        | zero => intro j hj; have := j.isLt; have := (r j).isLt; omega
        | succ d ih =>
          intro j hj
          have hj13 : j.val < 13 := by have := j.isLt; omega
          have h1 : (r ⟨j.val + 1, by omega⟩).val ≤ j.val + 1 :=
            ih ⟨j.val + 1, by omega⟩ (by dsimp; omega)
          have h2 : (r j).val < (r ⟨j.val + 1, by omega⟩).val :=
            hmono (show j < ⟨j.val + 1, by omega⟩ from Nat.lt_succ_self j.val)
          omega
      exact hge _ i rfl)
    simp [hid]
  | succ n ih =>
    intro r hn
    have hex : ∃ k : ℕ, ∃ hk : k + 1 < 14, r ⟨k + 1, hk⟩ < r ⟨k, by omega⟩ := by
      by_contra hall
      have hstep : ∀ k (hk : k + 1 < 14), r ⟨k, by omega⟩ ≤ r ⟨k + 1, hk⟩ := fun k hk =>
        not_lt.mp fun h => hall ⟨k, hk, h⟩
      have hle : ∀ d (a : Fin 14) (h : a.val + d < 14), r a ≤ r ⟨a.val + d, h⟩ := by
        intro d; induction d with
        | zero => intro a h; exact le_of_eq (congrArg r (Fin.ext rfl))
        | succ d ihd =>
          intro a h
          exact (ihd a (by omega)).trans (hstep (a.val + d) h)
      rcases Finset.card_pos.mp (show 0 < (invPairs r).card by omega) with ⟨⟨a, b⟩, hab⟩
      simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt (show a.val < b.val from hab.1))
      have hb : (⟨a.val + d, by omega⟩ : Fin 14) = b := Fin.ext hd.symm
      exact not_le_of_gt hab.2 (hb ▸ hle d a (by omega))
    rcases hex with ⟨k, hk, hdesc⟩
    let u : Fin 14 := ⟨k, by omega⟩
    let v : Fin 14 := ⟨k + 1, hk⟩
    have huv : u < v := Nat.lt_succ_self k
    have hdesc' : r v < r u := hdesc
    let s : Equiv.Perm (Fin 14) := Equiv.swap u v
    let r' : Equiv.Perm (Fin 14) := r * s
    have hnot : (u, v) ∉ invPairs r' := by
      intro hm
      simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hrv : r' v = r u := by simp [r', s]
      have hru : r' u = r v := by simp [r', s]
      rw [hrv, hru] at hm
      exact lt_asymm hdesc' hm.2
    have hcard : (invPairs r).card = (invPairs r').card + 1 := by
      have hmem_inv : ∀ (q : Equiv.Perm (Fin 14)) (x y : Fin 14),
          (x, y) ∈ invPairs q ↔ x < y ∧ q y < q x := fun q x y => by
        simp [invPairs]
      have hord : ∀ x y : Fin 14, (x, y) ≠ (u, v) → x < y → s x < s y := by
        intro x y hne hxy
        have hu_val : u.val = k := rfl
        have hv_val : v.val = k + 1 := rfl
        by_cases hxu : x = u
        · subst x
          by_cases hyv : y = v
          · subst y; exact absurd rfl hne
          · by_cases hyu : y = u
            · subst y; exact False.elim (lt_irrefl _ hxy)
            · rw [show s u = v by simp [s],
                show s y = y from Equiv.swap_apply_of_ne_of_ne hyu hyv, Fin.lt_def, hv_val]
              have h1 : k < y.val := hxy
              have h2 : y.val ≠ k + 1 := fun e => hyv (Fin.ext e)
              omega
        · by_cases hxv : x = v
          · subst x
            by_cases hyu : y = u
            · subst y; exact False.elim (lt_asymm huv hxy)
            · by_cases hyv : y = v
              · subst y; exact False.elim (lt_irrefl _ hxy)
              · rw [show s v = u by simp [s],
                  show s y = y from Equiv.swap_apply_of_ne_of_ne hyu hyv, Fin.lt_def, hu_val]
                have h1 : k + 1 < y.val := hxy; omega
          · rw [show s x = x from Equiv.swap_apply_of_ne_of_ne hxu hxv]
            have hx1 : x.val ≠ k := fun e => hxu (Fin.ext e)
            by_cases hyu : y = u
            · subst y; rw [show s u = v by simp [s], Fin.lt_def, hv_val]
              have h1 : x.val < k := hxy; omega
            · by_cases hyv : y = v
              · subst y; rw [show s v = u by simp [s], Fin.lt_def, hu_val]
                have h1 : x.val < k + 1 := hxy; omega
              · rwa [show s y = y from Equiv.swap_apply_of_ne_of_ne hyu hyv]
      have hbij : (invPairs r).erase (u, v) =
          (invPairs r').image (fun ab => (s ab.1, s ab.2)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_erase, Finset.mem_image, Prod.exists]
        refine ⟨fun ⟨hne, hm⟩ => ?_, ?_⟩
        · rcases (hmem_inv r a b).mp hm with ⟨h1, h2⟩
          refine ⟨s a, s b, (hmem_inv r' (s a) (s b)).mpr ⟨hord a b hne h1, ?_⟩,
            Prod.ext (Equiv.swap_apply_self u v a) (Equiv.swap_apply_self u v b)⟩
          simpa [r', s] using h2
        · rintro ⟨a', b', hm, heq⟩
          have ha := (Prod.ext_iff.mp heq).1; subst ha
          have hb := (Prod.ext_iff.mp heq).2; subst hb
          have hne' : (a', b') ≠ (u, v) := fun e => hnot (e ▸ hm)
          rcases (hmem_inv r' a' b').mp hm with ⟨h1, h2⟩
          have hne'' : (s a', s b') ≠ (u, v) := fun e => by
            have ea : a' = v := by simpa [s] using congrArg s (Prod.ext_iff.mp e).1
            have eb : b' = u := by simpa [s] using congrArg s (Prod.ext_iff.mp e).2
            subst ea; subst eb; exact not_lt_of_gt huv h1
          exact ⟨hne'', (hmem_inv r (s a') (s b')).mpr ⟨hord a' b' hne' h1, h2⟩⟩
      have hin : (u, v) ∈ invPairs r := (hmem_inv r u v).mpr ⟨huv, hdesc'⟩
      have hinj_pair : Function.Injective (fun ab : Fin 14 × Fin 14 => (s ab.1, s ab.2)) :=
        fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (s.injective (Prod.ext_iff.mp h).1)
          (s.injective (Prod.ext_iff.mp h).2)
      have hc := congrArg Finset.card hbij
      rw [Finset.card_erase_of_mem hin, Finset.card_image_of_injective _ hinj_pair] at hc
      have hpos : 1 ≤ (invPairs r).card := Finset.card_pos.mpr ⟨(u, v), hin⟩
      omega
    have hr_eq : r = r' * s := by simp [r', s, mul_assoc]
    rw [hr_eq, map_mul, ih r' (by omega), Equiv.Perm.sign_swap huv.ne, pow_succ]

def tabInvParity (t : Tab) : Bool :=
  (List.range 14).foldl (fun p j =>
    (List.range j).foldl (fun q i => if Nat.blt (t.get j) (t.get i) then !q else q) p) true

lemma foldl_flip_eq {α : Type*} (p : α → Bool) :
    ∀ (L : List α) (b : Bool),
      L.foldl (fun acc x => if p x then !acc else acc) b =
        if (L.countP p) % 2 = 0 then b else !b
  | [], b => by simp
  | x :: xs, b => by
    simp only [List.foldl_cons, List.countP_cons, foldl_flip_eq p xs]
    by_cases hx : p x = true
    · simp only [hx, ↓reduceIte]
      by_cases he : xs.countP p % 2 = 0
      · have h1 : (xs.countP p + 1) % 2 ≠ 0 := by omega
        simp [he, h1]
      · have h1 : (xs.countP p + 1) % 2 = 0 := by omega
        simp [he, h1]
    · simp [hx]

lemma tabInvParity_of_tabOf {q : Equiv.Perm (Fin 14)} {t : Tab}
    (ht : ∀ i : Fin 14, (q i).val = t.get i.val) :
    (tabInvParity t = true ↔ Equiv.Perm.sign q = 1) := by
  have hrow : ∀ (k : ℕ) (hk : k ≤ 14) (b : Bool),
      (List.range k).foldl (fun p j =>
        (List.range j).foldl (fun acc i => if Nat.blt (t.get j) (t.get i) then !acc else acc) p) b =
      if ((invPairs q).filter fun ab => ab.2.val < k).card % 2 = 0 then b else !b := by
    intro k; induction k with
    | zero => intro _ b; simp
    | succ k ih =>
      intro hk b
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega) b, foldl_flip_eq]
      have hsplit : (invPairs q).filter (fun ab => ab.2.val < k + 1) =
          ((invPairs q).filter fun ab => ab.2.val < k) ∪
          ((invPairs q).filter fun ab => ab.2.val = k) := by
        ext ab; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => if h : ab.2.val < k then Or.inl ⟨h1, h⟩ else Or.inr ⟨h1, by omega⟩,
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
      have hdisj : Disjoint ((invPairs q).filter fun ab => ab.2.val < k)
          ((invPairs q).filter fun ab => ab.2.val = k) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; omega
      have hcnt : ((invPairs q).filter fun ab => ab.2.val = k).card =
          (List.range k).countP (fun i => Nat.blt (t.get k) (t.get i)) := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
          (List.nodup_range.filter _)]
        let fk : Fin 14 := ⟨k, hk⟩
        refine Finset.card_bij (fun ab _ => ab.1.val) (fun ⟨a, c⟩ h => ?_)
          (fun ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ he => ?_) (fun i hi => ?_)
        · simp only [Finset.mem_filter, invPairs, true_and, Finset.mem_univ] at h
          have hc : c = fk := Fin.ext h.2
          subst hc
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Nat.blt_eq]
          rw [← ht fk, ← ht a]; exact ⟨h.1.1, h.1.2⟩
        · simp only [Finset.mem_filter] at h₁ h₂
          exact Prod.ext (Fin.ext he) (Fin.ext (h₁.2.trans h₂.2.symm))
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Nat.blt_eq] at hi
          refine ⟨(⟨i, by omega⟩, fk), ?_, rfl⟩
          simp only [Finset.mem_filter, invPairs, Finset.mem_univ, true_and, Fin.lt_def]
          rw [ht fk, ht ⟨i, by omega⟩]; exact ⟨⟨hi.1, hi.2⟩, rfl⟩
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcnt]
      set A := ((invPairs q).filter fun ab => ab.2.val < k).card
      set B := (List.range k).countP fun i => Nat.blt (t.get k) (t.get i)
      by_cases hA : A % 2 = 0 <;> by_cases hB : B % 2 = 0
      · have hAB : (A + B) % 2 = 0 := by omega
        simp [hA, hB, hAB]
      · have hAB : (A + B) % 2 ≠ 0 := by omega
        simp [hA, hB, hAB]
      · have hAB : (A + B) % 2 ≠ 0 := by omega
        simp [hA, hB, hAB]
      · have hAB : (A + B) % 2 = 0 := by omega
        simp [hA, hB, hAB]
  have h14 := hrow 14 le_rfl true
  have hall : (invPairs q).filter (fun ab => ab.2.val < 14) = invPairs q :=
    Finset.filter_true_of_mem fun ab _ => ab.2.isLt
  change _ = _ at h14
  rw [tabInvParity, h14, hall, sign_eq_pow_invPairs]
  set N := (invPairs q).card
  by_cases hN : N % 2 = 0
  · simp only [hN, ↓reduceIte, true_iff]
    rw [← Nat.div_add_mod N 2, hN, add_zero, pow_mul]; simp
  · rw [if_neg hN]
    have h1 : N % 2 = 1 := by omega
    rw [← Nat.div_add_mod N 2, h1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

def evenPermB (m : ℕ) (t : Tab) : Bool :=
  Nat.ble m 14 &&
    ((List.range 14).all fun i => Nat.blt (t.get i) 14 &&
      (List.range i).all fun j => t.get j != t.get i) &&
    ((List.range 14).all fun i => Nat.blt i m || (t.get i == i)) &&
    tabInvParity t

noncomputable def tabToPerm (t : Tab)
    (hbij : ∀ i < 14, t.get i < 14 ∧ ∀ j < i, t.get j ≠ t.get i) : Equiv.Perm (Fin 14) :=
  have hinj : Function.Injective
      (fun i : Fin 14 => (⟨t.get i.val, (hbij i.val i.isLt).1⟩ : Fin 14)) :=
    fun a b he => by
      have hv : t.get a.val = t.get b.val := congrArg Fin.val he
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact absurd hv ((hbij b.val b.isLt).2 a.val h)
      · exact Fin.ext h
      · exact absurd hv.symm ((hbij a.val a.isLt).2 b.val h)
  Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

lemma evenPermB_unpack {m : ℕ} {t : Tab} (h : evenPermB m t = true) :
    m ≤ 14 ∧ (∀ i < 14, t.get i < 14 ∧ ∀ j < i, t.get j ≠ t.get i) ∧
    (∀ i : Fin 14, m ≤ i.val → t.get i.val = i.val) ∧ tabInvParity t = true := by
  simp only [evenPermB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Nat.blt_eq, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, fun i hi => ?_, h.2⟩
  rcases h.1.2 i.val i.isLt with hlt | heq
  · omega
  · exact heq

noncomputable def toAlt (m : ℕ) (t : Tab) : Alt14 :=
  if h : evenPermB m t = true then
    let u := evenPermB_unpack h
    ⟨tabToPerm t u.2.1, (tabInvParity_of_tabOf (t := t) (fun _ => rfl)).mp u.2.2.2⟩
  else 1

lemma toAlt_inH {m : ℕ} {t : Tab} (h : evenPermB m t = true) : inH m (toAlt m t) := fun i hi => by
  simp only [toAlt, dif_pos h]
  exact Fin.ext ((evenPermB_unpack h).2.2.1 i hi)

def TabOf (p : Alt14) (t : Tab) : Prop :=
  ∀ i : Fin 14, (p.1 i).val = t.get i.val

lemma toAlt_tabOf {m : ℕ} {t : Tab} (h : evenPermB m t = true) : TabOf (toAlt m t) t := fun _ => by
  simp only [toAlt, dif_pos h]; rfl

def tabOfAlt (p : Alt14) : Tab := Tab.ofFn fun i => if h : i < 14 then (p.1 ⟨i, h⟩).val else i

lemma tabOf_tabOfAlt (p : Alt14) : TabOf p (tabOfAlt p) := fun i => by
  rw [tabOfAlt, Tab.get_ofFn _ i.isLt, dif_pos i.isLt]

lemma tabOf_unique {p : Alt14} {t₁ t₂ : Tab} (h₁ : TabOf p t₁) (h₂ : TabOf p t₂) : t₁ = t₂ :=
  Tab.ext_get fun i hi => (h₁ ⟨i, hi⟩).symm.trans (h₂ ⟨i, hi⟩)

lemma eq_of_tabOf {p q : Alt14} {t : Tab} (hp : TabOf p t) (hq : TabOf q t) : p = q :=
  Subtype.ext (Equiv.ext fun i => Fin.ext ((hp i).trans (hq i).symm))

lemma tabOf_one : TabOf 1 Tab.id := fun i => (Tab.get_id i.isLt).symm

lemma tabOf_mul {p q : Alt14} {t₁ t₂ : Tab} (hp : TabOf p t₁) (hq : TabOf q t₂) :
    TabOf (p * q) (t₁.comp t₂) := fun i => by
  change (p.1 (q.1 i)).val = _
  rw [hp (q.1 i), hq i, Tab.comp, Tab.get_ofFn _ i.isLt]

lemma tabOf_inv {p : Alt14} {t ti : Tab} (hp : TabOf p t) (hinv : (ti.comp t).eqB Tab.id = true) :
    TabOf p⁻¹ ti := by
  have hc : ti.comp t = Tab.id := Tab.eqB_iff.mp hinv
  intro j
  let i : Fin 14 := p.1.symm j
  have hij : p.1 i = j := p.1.apply_symm_apply j
  have h1 : (ti.comp t).get i.val = i.val := by rw [hc, Tab.get_id i.isLt]
  rw [Tab.comp, Tab.get_ofFn _ i.isLt, ← hp i, hij] at h1
  exact h1.symm

lemma inH5_iff_inA5B {p : Alt14} {t : Tab} (hp : TabOf p t) :
    inH 5 p ↔ t.inA5B = true := by
  simp only [Tab.inA5B, Bool.and_eq_true, beq_iff_eq, and_assoc]
  refine ⟨fun h => ?_, fun h i hi => Fin.ext ?_⟩
  · have hg : ∀ k (hk : k < 14), 5 ≤ k → t.get k = k := fun k hk h5 => by
      have := hp ⟨k, hk⟩; rw [h ⟨k, hk⟩ h5] at this; exact this.symm
    exact ⟨hg 5 (by omega) (by omega), hg 6 (by omega) (by omega), hg 7 (by omega) (by omega),
      hg 8 (by omega) (by omega), hg 9 (by omega) (by omega), hg 10 (by omega) (by omega),
      hg 11 (by omega) (by omega), hg 12 (by omega) (by omega), hg 13 (by omega) (by omega)⟩
  · rw [hp i]
    have := i.isLt
    rcases (show i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 by omega) with
      h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      (rw [h1]; dsimp [Tab.get]; simp [h])

def eTab (m : ℕ) (j : Fin 6) : Tab := Tab.ofFn (eNat m j)

lemma tabOf_eAlt (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6) : TabOf (eAlt m hm j) (eTab m j) :=
  fun i => by rw [eAlt_val, eTab, Tab.get_ofFn _ i.isLt]

def eTabsDistinctB : Bool :=
  (List.range 10).all fun d =>
    let m := d + 5
    let es : List (Fin 6) := [0, 1, 2, 3, 4, 5]
    es.all fun j₁ => es.all fun j₂ => (j₁.val == j₂.val) || !(eTab m j₁).eqB (eTab m j₂)

lemma eTabsDistinctB_true : eTabsDistinctB = true := rfl

lemma eAlt_injective (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) : Function.Injective (eAlt m hm) := by
  intro j₁ j₂ heq
  have ht : (eTab m j₁).eqB (eTab m j₂) = true :=
    Tab.eqB_iff.mpr (tabOf_unique (tabOf_eAlt m hm j₁) (heq ▸ tabOf_eAlt m hm j₂))
  have hall := eTabsDistinctB_true
  simp only [eTabsDistinctB, List.all_eq_true, List.mem_range] at hall
  have h1 := hall (m - 5) (by omega) j₁ (by fin_cases j₁ <;> simp) j₂ (by fin_cases j₂ <;> simp)
  rw [show m - 5 + 5 = m by omega, ht] at h1
  simp only [Bool.not_true, Bool.or_false, beq_iff_eq] at h1
  exact Fin.ext h1

lemma v2H_injective (m r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14) (hrm : r ≤ m) (p : Alt14) (hp : inH m p) :
    Function.Injective (v2H m r hr hrm p hp) := fun _ _ h =>
  eAlt_injective r hr (mul_left_cancel (congrArg (fun x : HState m => x.1.1) h))

lemma v3H_injective (m r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14) (hrm : r ≤ m) (p : Alt14) (hp : inH m p) :
    Function.Injective (v3H m r hr hrm p hp) := fun _ _ h =>
  eAlt_injective r hr (mul_left_cancel (congrArg (fun x : HState m => x.1.1) h))

def tabMem (t : Tab) (L : List Tab) : Bool := L.any (Tab.eqB t)

lemma tabMem_iff {t : Tab} {L : List Tab} : tabMem t L = true ↔ t ∈ L := by
  simp [tabMem, List.any_eq_true, Tab.eqB_iff]

def nodupTabsB : List Tab → Bool
  | [] => true
  | t :: rest => !tabMem t rest && nodupTabsB rest

lemma nodup_of_nodupTabsB : ∀ {L : List Tab}, nodupTabsB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | t :: rest, h => by
    simp only [nodupTabsB, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, tabMem_iff] at h
    exact List.Nodup.cons h.1 (nodup_of_nodupTabsB h.2)

def expandOne (m : ℕ) (u : Tab) : List Tab :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).map fun j => u.comp (eTab m j)

lemma mem_expandOne (m : ℕ) (u : Tab) (j : Fin 6) : u.comp (eTab m j) ∈ expandOne m u :=
  List.mem_map.mpr ⟨j, by fin_cases j <;> simp, rfl⟩

def expand6 (m : ℕ) (us : List Tab) : List Tab :=
  us.flatMap (expandOne m)

lemma expand6_cons (m : ℕ) (u : Tab) (us : List Tab) :
    expand6 m (u :: us) = expandOne m u ++ expand6 m us := rfl

lemma expand6_append (m : ℕ) (us₁ us₂ : List Tab) :
    expand6 m (us₁ ++ us₂) = expand6 m us₁ ++ expand6 m us₂ := List.flatMap_append

/-! ### Slot separation and 90-step bridge lemmas -/

lemma s2Slot_ne_s3Slot (r₁ r₂ : ℕ) (hr₁ : 5 ≤ r₁ ∧ r₁ ≤ 14) (hr₂ : 5 ≤ r₂ ∧ r₂ ≤ 14)
    (j₁ j₂ : Fin 6) : s2Slot r₁ hr₁ j₁ ≠ s3Slot r₂ hr₂ j₂ := by
  intro h; have hv := congrArg Fin.val h; dsimp [s2Slot, s3Slot] at hv; split_ifs at hv <;> omega

lemma s2Slot_ne_of_ne {r₁ r₂ : ℕ} (hr₁ : 5 ≤ r₁ ∧ r₁ ≤ 14) (hr₂ : 5 ≤ r₂ ∧ r₂ ≤ 14)
    (hne : r₁ ≠ r₂) (j₁ j₂ : Fin 6) : s2Slot r₁ hr₁ j₁ ≠ s2Slot r₂ hr₂ j₂ := by
  intro h; have hv := congrArg Fin.val h; dsimp [s2Slot] at hv; split_ifs at hv <;> omega

lemma s3Slot_ne_of_ne {r₁ r₂ : ℕ} (hr₁ : 5 ≤ r₁ ∧ r₁ ≤ 14) (hr₂ : 5 ≤ r₂ ∧ r₂ ≤ 14)
    (hne : r₁ ≠ r₂) (j₁ j₂ : Fin 6) : s3Slot r₁ hr₁ j₁ ≠ s3Slot r₂ hr₂ j₂ := by
  intro h; have hv := congrArg Fin.val h; dsimp [s3Slot] at hv; split_ifs at hv <;> omega

lemma s2Slot_add_90 (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) (j : Fin 6) :
    s2Slot m hm j + (90 : Fin 240) = s3Slot m hm j := by
  apply Fin.ext
  rw [Fin.val_add]; change ((s2Slot m hm j).val + 90) % 240 = (s3Slot m hm j).val
  dsimp [s2Slot, s3Slot]; split_ifs <;> omega

lemma v2H_disjoint_v3H (m r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14) (hrm : r ≤ m) (p : Alt14) (hp : inH m p) :
    Disjoint (Set.range (v2H m r hr hrm p hp)) (Set.range (v3H m r hr hrm p hp)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨j₁, rfl⟩ ⟨j₂, h⟩
  exact s2Slot_ne_s3Slot r r hr hr j₁ j₂ (congrArg (fun x : HState m => x.1.2) h).symm

def isUsedSlot (m : ℕ) (s : Fin 240) : Prop :=
  ∃ (r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14), r ≤ m ∧ ∃ j : Fin 6, s = s2Slot r hr j ∨ s = s3Slot r hr j

lemma s2Slot_not_used_prev {m : ℕ} (hm : 6 ≤ m ∧ m ≤ 14) (j : Fin 6) :
    ¬ isUsedSlot (m - 1) (s2Slot m ⟨by omega, hm.2⟩ j) := by
  rintro ⟨r, hr, hrm, j', h | h⟩
  · exact s2Slot_ne_of_ne ⟨by omega, hm.2⟩ hr (by omega) j j' h
  · exact s2Slot_ne_s3Slot m r ⟨by omega, hm.2⟩ hr j j' h

lemma s3Slot_not_used_prev {m : ℕ} (hm : 6 ≤ m ∧ m ≤ 14) (j : Fin 6) :
    ¬ isUsedSlot (m - 1) (s3Slot m ⟨by omega, hm.2⟩ j) := by
  rintro ⟨r, hr, hrm, j', h | h⟩
  · exact s2Slot_ne_s3Slot r m hr ⟨by omega, hm.2⟩ j' j h.symm
  · exact s3Slot_ne_of_ne ⟨by omega, hm.2⟩ hr (by omega) j j' h

lemma arc90_usedSlot {m : ℕ} (hm : 6 ≤ m ∧ m ≤ 14) (j : Fin 6) {k : ℕ}
    (hk1 : 0 < k) (hk2 : k < 90)
    (hu : isUsedSlot (m - 1) (s2Slot m ⟨by omega, hm.2⟩ j + Fin.ofNat 240 k)) :
    ∃ (r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14) (j' : Fin 6),
      r ≤ m - 1 ∧ m ≤ r + 5 ∧
        s2Slot m ⟨by omega, hm.2⟩ j + Fin.ofNat 240 k = s3Slot r hr j' := by
  have hkval : (Fin.ofNat 240 k).val = k := Nat.mod_eq_of_lt (by omega)
  rcases hu with ⟨r, hr, hrm, j', h | h⟩
  · exfalso
    have hv := congrArg Fin.val h
    rw [Fin.val_add, hkval] at hv
    dsimp [s2Slot] at hv; split_ifs at hv <;> omega
  · refine ⟨r, hr, j', hrm, ?_, h⟩
    have hv := congrArg Fin.val h
    rw [Fin.val_add, hkval] at hv
    dsimp [s2Slot, s3Slot] at hv; split_ifs at hv <;> omega

/-! ### Explicit 63-plaquette witness data (21 at level 5 + 42 across levels 6..14) -/

def p5Q2Data : List Tab :=
  [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩, ⟨0,1,3,4,2,5,6,7,8,9,10,11,12,13⟩,
   ⟨0,2,1,4,3,5,6,7,8,9,10,11,12,13⟩, ⟨0,2,3,1,4,5,6,7,8,9,10,11,12,13⟩,
   ⟨0,3,2,4,1,5,6,7,8,9,10,11,12,13⟩, ⟨0,4,2,1,3,5,6,7,8,9,10,11,12,13⟩,
   ⟨0,4,3,2,1,5,6,7,8,9,10,11,12,13⟩, ⟨1,2,4,0,3,5,6,7,8,9,10,11,12,13⟩,
   ⟨1,3,0,4,2,5,6,7,8,9,10,11,12,13⟩, ⟨1,3,2,0,4,5,6,7,8,9,10,11,12,13⟩,
   ⟨1,4,3,0,2,5,6,7,8,9,10,11,12,13⟩, ⟨2,4,1,0,3,5,6,7,8,9,10,11,12,13⟩]

def p5Q3Data : List Tab :=
  [⟨0,2,1,4,3,5,6,7,8,9,10,11,12,13⟩, ⟨0,2,3,1,4,5,6,7,8,9,10,11,12,13⟩,
   ⟨0,3,2,4,1,5,6,7,8,9,10,11,12,13⟩, ⟨0,3,4,1,2,5,6,7,8,9,10,11,12,13⟩,
   ⟨1,3,2,0,4,5,6,7,8,9,10,11,12,13⟩, ⟨1,4,0,2,3,5,6,7,8,9,10,11,12,13⟩,
   ⟨1,4,3,0,2,5,6,7,8,9,10,11,12,13⟩, ⟨2,3,0,1,4,5,6,7,8,9,10,11,12,13⟩,
   ⟨2,4,1,0,3,5,6,7,8,9,10,11,12,13⟩]

def sRepsData : ℕ → List Tab
  | 6 =>
    [⟨2,1,4,5,3,0,6,7,8,9,10,11,12,13⟩, ⟨2,4,0,5,3,1,6,7,8,9,10,11,12,13⟩,
     ⟨0,3,4,5,1,2,6,7,8,9,10,11,12,13⟩, ⟨0,4,2,5,1,3,6,7,8,9,10,11,12,13⟩,
     ⟨2,0,1,5,3,4,6,7,8,9,10,11,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 7 =>
    [⟨5,2,6,3,4,1,0,7,8,9,10,11,12,13⟩, ⟨4,5,2,6,0,3,1,7,8,9,10,11,12,13⟩,
     ⟨4,5,6,1,0,3,2,7,8,9,10,11,12,13⟩, ⟨5,2,0,6,4,1,3,7,8,9,10,11,12,13⟩,
     ⟨1,2,6,5,3,0,4,7,8,9,10,11,12,13⟩, ⟨1,2,4,6,3,0,5,7,8,9,10,11,12,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 8 =>
    [⟨2,6,3,4,7,1,5,0,8,9,10,11,12,13⟩, ⟨4,6,3,2,7,0,5,1,8,9,10,11,12,13⟩,
     ⟨4,6,3,7,1,0,5,2,8,9,10,11,12,13⟩, ⟨0,1,2,5,4,7,6,3,8,9,10,11,12,13⟩,
     ⟨2,6,3,7,0,1,5,4,8,9,10,11,12,13⟩, ⟨0,1,2,6,3,4,7,5,8,9,10,11,12,13⟩,
     ⟨0,1,2,3,5,4,7,6,8,9,10,11,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 9 =>
    [⟨2,5,6,3,8,1,7,4,0,9,10,11,12,13⟩, ⟨2,5,6,3,0,8,7,4,1,9,10,11,12,13⟩,
     ⟨6,3,4,0,5,8,1,7,2,9,10,11,12,13⟩, ⟨7,2,5,0,4,8,6,1,3,9,10,11,12,13⟩,
     ⟨7,2,5,0,8,3,6,1,4,9,10,11,12,13⟩, ⟨6,3,4,0,8,2,1,7,5,9,10,11,12,13⟩,
     ⟨4,2,3,0,8,7,5,1,6,9,10,11,12,13⟩, ⟨4,2,3,0,6,8,5,1,7,9,10,11,12,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 10 =>
    [⟨8,6,3,4,2,5,9,7,1,0,10,11,12,13⟩, ⟨2,0,3,7,6,4,9,5,8,1,10,11,12,13⟩,
     ⟨1,5,0,3,4,9,7,8,6,2,10,11,12,13⟩, ⟨2,7,0,8,4,9,6,5,1,3,10,11,12,13⟩,
     ⟨2,0,3,7,6,8,1,9,5,4,10,11,12,13⟩, ⟨8,6,3,4,2,9,0,7,1,5,10,11,12,13⟩,
     ⟨2,7,0,8,4,3,9,5,1,6,10,11,12,13⟩, ⟨1,5,0,3,4,2,9,8,6,7,10,11,12,13⟩,
     ⟨2,0,3,7,6,1,4,9,5,8,10,11,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 11 =>
    [⟨1,5,4,7,6,3,10,2,8,9,0,11,12,13⟩, ⟨9,8,2,5,4,3,7,10,6,0,1,11,12,13⟩,
     ⟨1,5,4,7,6,3,0,10,8,9,2,11,12,13⟩, ⟨7,4,5,0,2,6,8,10,1,9,3,11,12,13⟩,
     ⟨6,9,0,3,2,8,5,10,7,1,4,11,12,13⟩, ⟨6,9,0,3,2,8,10,4,7,1,5,11,12,13⟩,
     ⟨2,7,0,5,4,1,10,9,8,3,6,11,12,13⟩, ⟨9,8,2,5,4,3,10,1,6,0,7,11,12,13⟩,
     ⟨7,4,5,0,2,6,10,3,1,9,8,11,12,13⟩, ⟨2,7,0,5,4,1,6,10,8,3,9,11,12,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 12 =>
    [⟨9,6,8,2,5,3,10,1,11,4,7,0,12,13⟩, ⟨9,6,8,2,5,3,10,11,0,4,7,1,12,13⟩,
     ⟨1,10,3,5,0,7,4,11,9,6,8,2,12,13⟩, ⟨6,0,7,1,11,10,9,8,5,4,2,3,12,13⟩,
     ⟨6,1,5,7,8,2,0,10,11,9,3,4,12,13⟩, ⟨6,0,7,1,11,10,9,3,8,4,2,5,12,13⟩,
     ⟨1,10,0,2,9,5,8,7,11,3,4,6,12,13⟩, ⟨1,10,0,2,9,5,8,11,6,3,4,7,12,13⟩,
     ⟨6,0,7,1,11,10,9,5,4,2,3,8,12,13⟩, ⟨1,10,3,5,0,7,4,2,11,6,8,9,12,13⟩,
     ⟨6,1,5,7,8,2,0,11,4,9,3,10,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 13 =>
    [⟨2,8,11,10,3,4,7,5,12,6,1,9,0,13⟩, ⟨4,3,5,6,2,8,10,7,9,12,0,11,1,13⟩,
     ⟨8,11,9,1,7,6,5,0,3,12,4,10,2,13⟩, ⟨8,11,9,1,7,6,5,0,12,2,4,10,3,13⟩,
     ⟨5,8,6,3,1,10,9,0,11,12,7,2,4,13⟩, ⟨9,2,7,8,6,11,1,0,12,10,3,4,5,13⟩,
     ⟨2,8,11,10,3,4,7,5,0,12,1,9,6,13⟩, ⟨6,2,1,10,9,4,0,3,8,12,5,11,7,13⟩,
     ⟨6,2,1,10,9,4,0,3,12,7,5,11,8,13⟩, ⟨4,3,5,6,2,8,10,7,12,1,0,11,9,13⟩,
     ⟨9,2,7,8,6,11,1,0,5,12,3,4,10,13⟩, ⟨5,8,6,3,1,10,9,0,12,4,7,2,11,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 14 =>
    [⟨5,8,11,9,1,7,4,3,13,12,10,6,2,0⟩, ⟨4,0,8,5,12,10,6,11,7,13,3,2,9,1⟩,
     ⟨4,11,8,9,0,5,10,3,12,13,7,1,6,2⟩, ⟨4,0,8,5,12,10,6,11,7,1,13,2,9,3⟩,
     ⟨11,6,2,5,8,1,0,7,12,13,9,3,10,4⟩, ⟨9,2,6,7,10,0,8,4,1,11,13,12,3,5⟩,
     ⟨7,11,0,9,12,3,4,1,5,8,13,10,2,6⟩, ⟨4,11,8,9,0,5,10,3,12,2,13,1,6,7⟩,
     ⟨7,11,0,9,12,3,4,1,5,13,6,10,2,8⟩, ⟨11,6,2,5,8,1,0,7,12,4,13,3,10,9⟩,
     ⟨5,8,11,9,1,7,4,3,13,0,6,2,12,10⟩, ⟨9,2,6,7,10,0,8,4,1,13,5,12,3,11⟩,
     ⟨5,8,11,9,1,7,4,3,13,10,0,6,2,12⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | _ => []

def sRepInvsData : ℕ → List Tab
  | 6 =>
    [⟨5,1,0,4,2,3,6,7,8,9,10,11,12,13⟩, ⟨2,5,0,4,1,3,6,7,8,9,10,11,12,13⟩,
     ⟨0,4,5,1,2,3,6,7,8,9,10,11,12,13⟩, ⟨0,4,2,5,1,3,6,7,8,9,10,11,12,13⟩,
     ⟨1,2,0,4,5,3,6,7,8,9,10,11,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 7 =>
    [⟨6,5,1,3,4,0,2,7,8,9,10,11,12,13⟩, ⟨4,6,2,5,0,1,3,7,8,9,10,11,12,13⟩,
     ⟨4,3,6,5,0,1,2,7,8,9,10,11,12,13⟩, ⟨2,5,1,6,4,0,3,7,8,9,10,11,12,13⟩,
     ⟨5,0,1,4,6,3,2,7,8,9,10,11,12,13⟩, ⟨5,0,1,4,2,6,3,7,8,9,10,11,12,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 8 =>
    [⟨7,5,0,2,3,6,1,4,8,9,10,11,12,13⟩, ⟨5,7,3,2,0,6,1,4,8,9,10,11,12,13⟩,
     ⟨5,4,7,2,0,6,1,3,8,9,10,11,12,13⟩, ⟨0,1,2,7,4,3,6,5,8,9,10,11,12,13⟩,
     ⟨4,5,0,2,7,6,1,3,8,9,10,11,12,13⟩, ⟨0,1,2,4,5,7,3,6,8,9,10,11,12,13⟩,
     ⟨0,1,2,3,5,4,7,6,8,9,10,11,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 9 =>
    [⟨8,5,0,3,7,1,2,6,4,9,10,11,12,13⟩, ⟨4,8,0,3,7,1,2,6,5,9,10,11,12,13⟩,
     ⟨3,6,8,1,2,4,0,7,5,9,10,11,12,13⟩, ⟨3,7,1,8,4,2,6,0,5,9,10,11,12,13⟩,
     ⟨3,7,1,5,8,2,6,0,4,9,10,11,12,13⟩, ⟨3,6,5,1,2,8,0,7,4,9,10,11,12,13⟩,
     ⟨3,7,1,2,0,6,8,5,4,9,10,11,12,13⟩, ⟨3,7,1,2,0,6,4,8,5,9,10,11,12,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 10 =>
    [⟨9,8,4,2,3,5,1,7,0,6,10,11,12,13⟩, ⟨1,9,0,2,5,7,4,3,8,6,10,11,12,13⟩,
     ⟨2,0,9,3,4,1,8,6,7,5,10,11,12,13⟩, ⟨2,8,0,9,4,7,6,1,3,5,10,11,12,13⟩,
     ⟨1,6,0,2,9,8,4,3,5,7,10,11,12,13⟩, ⟨6,8,4,2,3,9,1,7,0,5,10,11,12,13⟩,
     ⟨2,8,0,5,4,7,9,1,3,6,10,11,12,13⟩, ⟨2,0,5,3,4,1,8,9,7,6,10,11,12,13⟩,
     ⟨1,5,0,2,6,8,4,3,9,7,10,11,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 11 =>
    [⟨10,0,7,5,2,1,4,3,8,9,6,11,12,13⟩, ⟨9,10,2,5,4,3,8,6,1,0,7,11,12,13⟩,
     ⟨6,0,10,5,2,1,4,3,8,9,7,11,12,13⟩, ⟨3,8,4,10,1,2,5,0,6,9,7,11,12,13⟩,
     ⟨2,9,4,3,10,6,0,8,5,1,7,11,12,13⟩, ⟨2,9,4,3,7,10,0,8,5,1,6,11,12,13⟩,
     ⟨2,5,0,9,4,3,10,1,8,7,6,11,12,13⟩, ⟨9,7,2,5,4,3,8,10,1,0,6,11,12,13⟩,
     ⟨3,8,4,7,1,2,5,0,10,9,6,11,12,13⟩, ⟨2,5,0,9,4,3,6,1,8,10,7,11,12,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 12 =>
    [⟨11,7,3,5,9,4,1,10,2,0,6,8,12,13⟩, ⟨8,11,3,5,9,4,1,10,2,0,6,7,12,13⟩,
     ⟨4,0,11,2,6,3,9,5,10,8,1,7,12,13⟩, ⟨1,3,10,11,9,8,0,2,7,6,5,4,12,13⟩,
     ⟨6,1,5,10,11,2,0,3,4,9,7,8,12,13⟩, ⟨1,3,10,7,9,11,0,2,8,6,5,4,12,13⟩,
     ⟨2,0,3,9,10,5,11,7,6,4,1,8,12,13⟩, ⟨2,0,3,9,10,5,8,11,6,4,1,7,12,13⟩,
     ⟨1,3,9,10,8,7,0,2,11,6,5,4,12,13⟩, ⟨4,0,7,2,6,3,9,5,10,11,1,8,12,13⟩,
     ⟨6,1,5,10,8,2,0,3,4,9,11,7,12,13⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 13 =>
    [⟨12,10,0,4,5,7,9,6,1,11,3,2,8,13⟩, ⟨10,12,4,1,0,2,3,7,5,8,6,11,9,13⟩,
     ⟨7,3,12,8,10,6,5,4,0,2,11,1,9,13⟩, ⟨7,3,9,12,10,6,5,4,0,2,11,1,8,13⟩,
     ⟨7,4,11,3,12,0,2,10,1,6,5,8,9,13⟩, ⟨7,6,1,10,11,12,4,2,3,0,9,5,8,13⟩,
     ⟨8,10,0,4,5,7,12,6,1,11,3,2,9,13⟩, ⟨6,2,1,7,5,10,0,12,8,4,3,11,9,13⟩,
     ⟨6,2,1,7,5,10,0,9,12,4,3,11,8,13⟩, ⟨10,9,4,1,0,2,3,7,5,12,6,11,8,13⟩,
     ⟨7,6,1,10,11,8,4,2,3,0,12,5,9,13⟩, ⟨7,4,11,3,9,0,2,10,1,6,5,12,8,13⟩,
     ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | 14 =>
    [⟨13,4,12,7,6,0,11,5,1,3,10,2,9,8⟩, ⟨1,13,11,10,0,3,6,8,2,12,5,7,4,9⟩,
     ⟨4,11,13,7,0,5,12,10,2,3,6,1,8,9⟩, ⟨1,9,11,13,0,3,6,8,2,12,5,7,4,10⟩,
     ⟨6,5,2,11,13,3,1,7,4,10,12,0,8,9⟩, ⟨5,8,1,12,7,13,2,3,6,0,4,9,11,10⟩,
     ⟨2,7,12,5,6,8,13,0,9,3,11,1,4,10⟩, ⟨4,11,9,7,0,5,12,13,2,3,6,1,8,10⟩,
     ⟨2,7,12,5,6,8,10,0,13,3,11,1,4,9⟩, ⟨6,5,2,11,9,3,1,7,4,13,12,0,8,10⟩,
     ⟨9,4,11,7,6,0,10,5,1,3,13,2,12,8⟩, ⟨5,8,1,12,7,10,2,3,6,0,4,13,11,9⟩,
     ⟨10,4,12,7,6,0,11,5,1,3,9,2,13,8⟩, ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩]
  | _ => []

def anchorsData : ℕ → List (ℕ × Tab)
  | 6 =>
    [(0, ⟨2,0,1,5,3,4,6,7,8,9,10,11,12,13⟩), (0, ⟨0,2,3,5,1,4,6,7,8,9,10,11,12,13⟩)]
  | 7 =>
    [(1, ⟨5,2,6,3,4,1,0,7,8,9,10,11,12,13⟩), (1, ⟨1,2,6,5,3,0,4,7,8,9,10,11,12,13⟩),
     (1, ⟨4,5,6,1,0,3,2,7,8,9,10,11,12,13⟩)]
  | 8 =>
    [(0, ⟨1,2,0,3,5,6,4,7,8,9,10,11,12,13⟩), (2, ⟨0,1,2,6,3,4,7,5,8,9,10,11,12,13⟩),
     (1, ⟨4,6,3,7,1,0,5,2,8,9,10,11,12,13⟩), (1, ⟨2,6,3,7,0,1,5,4,8,9,10,11,12,13⟩)]
  | 9 =>
    [(1, ⟨6,3,4,0,8,2,1,7,5,9,10,11,12,13⟩), (1, ⟨7,2,5,0,8,3,6,1,4,9,10,11,12,13⟩),
     (1, ⟨4,2,3,0,8,7,5,1,6,9,10,11,12,13⟩), (1, ⟨2,5,6,3,8,1,7,4,0,9,10,11,12,13⟩)]
  | 10 =>
    [(0, ⟨3,8,2,7,5,1,4,0,6,9,10,11,12,13⟩), (2, ⟨2,0,3,7,6,8,1,9,5,4,10,11,12,13⟩),
     (1, ⟨2,7,0,8,4,9,6,5,1,3,10,11,12,13⟩), (1, ⟨1,5,0,3,4,9,7,8,6,2,10,11,12,13⟩),
     (1, ⟨8,6,3,4,2,9,0,7,1,5,10,11,12,13⟩)]
  | 11 =>
    [(1, ⟨9,8,2,5,4,3,10,1,6,0,7,11,12,13⟩), (1, ⟨6,9,0,3,2,8,10,4,7,1,5,11,12,13⟩),
     (1, ⟨1,5,4,7,6,3,10,2,8,9,0,11,12,13⟩), (1, ⟨7,4,5,0,2,6,10,3,1,9,8,11,12,13⟩),
     (1, ⟨2,7,0,5,4,1,10,9,8,3,6,11,12,13⟩)]
  | 12 =>
    [(0, ⟨2,6,10,3,7,1,9,8,5,4,0,11,12,13⟩), (2, ⟨6,0,7,1,11,10,9,3,8,4,2,5,12,13⟩),
     (1, ⟨6,1,5,7,8,2,0,11,4,9,3,10,12,13⟩), (1, ⟨1,10,3,5,0,7,4,11,9,6,8,2,12,13⟩),
     (1, ⟨1,10,0,2,9,5,8,11,6,3,4,7,12,13⟩), (1, ⟨9,6,8,2,5,3,10,11,0,4,7,1,12,13⟩)]
  | 13 =>
    [(1, ⟨5,8,6,3,1,10,9,0,12,4,7,2,11,13⟩), (1, ⟨2,8,11,10,3,4,7,5,12,6,1,9,0,13⟩),
     (1, ⟨8,11,9,1,7,6,5,0,12,2,4,10,3,13⟩), (1, ⟨4,3,5,6,2,8,10,7,12,1,0,11,9,13⟩),
     (1, ⟨9,2,7,8,6,11,1,0,12,10,3,4,5,13⟩), (1, ⟨6,2,1,10,9,4,0,3,12,7,5,11,8,13⟩)]
  | 14 =>
    [(0, ⟨8,5,6,3,9,4,2,1,11,10,0,12,7,13⟩), (2, ⟨5,8,11,9,1,7,4,3,13,12,10,6,2,0⟩),
     (1, ⟨7,11,0,9,12,3,4,1,5,13,6,10,2,8⟩), (1, ⟨9,2,6,7,10,0,8,4,1,13,5,12,3,11⟩),
     (1, ⟨4,0,8,5,12,10,6,11,7,13,3,2,9,1⟩), (1, ⟨4,11,8,9,0,5,10,3,12,13,7,1,6,2⟩),
     (1, ⟨11,6,2,5,8,1,0,7,12,13,9,3,10,4⟩)]
  | _ => []

/-! ### Dirty-set pullback and inductive level package -/

def dirtySelf (r : ℕ) : List Tab :=
  if r == 5 then expand6 5 p5Q3Data
  else expand6 r ((anchorsData r).map Prod.snd)

def pullbackSteps : ℕ → ℕ → Tab → Tab
  | _, 0, t => t
  | m, s + 1, t =>
    let k := t.get (m - 1)
    let sinv := (sRepInvsData m).getD k Tab.id
    pullbackSteps (m - 1) s (sinv.comp t)

def isDirtyB (m r : ℕ) (t : Tab) : Bool :=
  tabMem (pullbackSteps m (m - r) t) (dirtySelf r)

lemma isDirtyB_self (r : ℕ) (t : Tab) : isDirtyB r r t = tabMem t (dirtySelf r) := by
  simp [isDirtyB, pullbackSteps]

lemma isDirtyB_step {m r : ℕ} (hrm : r < m) (t : Tab) :
    isDirtyB m r t =
      isDirtyB (m - 1) r (((sRepInvsData m).getD (t.get (m - 1)) Tab.id).comp t) := by
  unfold isDirtyB
  rw [show m - r = (m - 1 - r) + 1 by omega, pullbackSteps]

def minusSet (m : ℕ) : Set (HState m) := {x | inH 5 x.1.1}
def plusSet (m : ℕ) : Set (HState m) := {x | ¬ inH 5 x.1.1}

structure LevelPkg (m : ℕ) (hm : 5 ≤ m ∧ m ≤ 14) where
  F : Equiv.Perm (HState m)
  hadj : ∀ x : HState m, puzzleGraph.Adj (param x.1) (param (F x).1)
  hslot : ∀ x : HState m, ¬ isUsedSlot m x.1.2 → F x = step0H m x
  hq3 : ∀ (r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14), r ≤ m →
    ∀ (x : HState m) (t : Tab), TabOf x.1.1 t → isDirtyB m r t = false →
    ∀ j : Fin 6, x.1.2 = s3Slot r hr j → F x = step0H m x
  hcyc : if m = 5 then SingleCycleOn F Set.univ
         else SingleCycleOn F (minusSet m) ∧ SingleCycleOn F (plusSet m)

/-! ### Base case `m = 5`: merging `A_5 × Fin 240` (`14,400` states) into one cycle -/

lemma hm5 : 5 ≤ 5 ∧ 5 ≤ 14 := ⟨by omega, by omega⟩

noncomputable def v5Of (useQ3 : Bool) (u : Tab) (hu : evenPermB 5 u = true) : Fin 6 → HState 5 :=
  if useQ3 then v3H 5 5 hm5 le_rfl (toAlt 5 u) (toAlt_inH hu)
  else v2H 5 5 hm5 le_rfl (toAlt 5 u) (toAlt_inH hu)

lemma v5Of_inj (useQ3 : Bool) (u : Tab) (hu : evenPermB 5 u = true) :
    Function.Injective (v5Of useQ3 u hu) := by
  cases useQ3
  · exact v2H_injective 5 5 hm5 le_rfl (toAlt 5 u) (toAlt_inH hu)
  · exact v3H_injective 5 5 hm5 le_rfl (toAlt 5 u) (toAlt_inH hu)

lemma v5Of_tab (useQ3 : Bool) (u : Tab) (hu : evenPermB 5 u = true) (j : Fin 6) :
    TabOf (v5Of useQ3 u hu j).1.1 (u.comp (eTab 5 j)) := by
  cases useQ3 <;> exact tabOf_mul (toAlt_tabOf hu) (tabOf_eAlt 5 hm5 j)

def expandPar5 (us : List Tab) : List (Tab × ℕ) :=
  us.flatMap fun u =>
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).map fun j => (u.comp (eTab 5 j), j.val % 2)

def nodupTabParB : List (Tab × ℕ) → Bool
  | [] => true
  | x :: rest => !(rest.any fun y => x.1.eqB y.1 && (x.2 == y.2)) && nodupTabParB rest

lemma nodup_of_nodupTabParB : ∀ {L : List (Tab × ℕ)}, nodupTabParB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | ⟨t, p⟩ :: rest, h => by
    simp only [nodupTabParB, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.any_eq_true, Tab.eqB_iff, beq_iff_eq] at h
    refine List.Nodup.cons (fun hm => h.1 ⟨(t, p), hm, ⟨rfl, rfl⟩⟩) (nodup_of_nodupTabParB h.2)

lemma v5Of_par_eq {useQ3 : Bool} {u w : Tab} {hu : evenPermB 5 u = true}
    {hw : evenPermB 5 w = true} {j₁ j₂ : Fin 6}
    (h : (v5Of useQ3 u hu j₁).1.2 = (v5Of useQ3 w hw j₂).1.2) :
    j₁.val % 2 = j₂.val % 2 := by
  cases useQ3
  · change s2Slot 5 hm5 j₁ = s2Slot 5 hm5 j₂ at h
    have hv := congrArg Fin.val h; dsimp [s2Slot] at hv
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  · change s3Slot 5 hm5 j₁ = s3Slot 5 hm5 j₂ at h
    have hv := congrArg Fin.val h; dsimp [s3Slot] at hv
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

noncomputable def foldSplice5 (useQ3 : Bool) (us : List Tab) (F₀ : Equiv.Perm (HState 5)) :
    Equiv.Perm (HState 5) :=
  us.foldl (fun F u =>
    if hu : evenPermB 5 u = true then splice6 F (v5Of useQ3 u hu) else F) F₀

lemma foldSplice5_spec (useQ3 : Bool) :
    ∀ (us : List Tab) (F₀ : Equiv.Perm (HState 5))
      (hev : ∀ u ∈ us, evenPermB 5 u = true)
      (_hnd : (expandPar5 us).Nodup),
      (∀ (u : Tab) (hmem : u ∈ us) (j : Fin 6),
        foldSplice5 useQ3 us F₀ (v5Of useQ3 u (hev u hmem) j) =
          F₀ (v5Of useQ3 u (hev u hmem) (j + 1))) ∧
      (∀ x : HState 5,
        (¬ ∃ (u : Tab) (hmem : u ∈ us) (j : Fin 6), x = v5Of useQ3 u (hev u hmem) j) →
        foldSplice5 useQ3 us F₀ x = F₀ x)
  | [], F₀, _, _ => ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | u :: rest, F₀, hev, hnd => by
    classical
    have hu : evenPermB 5 u = true := hev u List.mem_cons_self
    have hrest : ∀ w ∈ rest, evenPermB 5 w = true := fun w hw => hev w (List.mem_cons_of_mem u hw)
    change (_ ++ expandPar5 rest).Nodup at hnd
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨_, ⟨hnd_rest, hdisj⟩⟩
    set F₁ := splice6 F₀ (v5Of useQ3 u hu)
    have hfold : foldSplice5 useQ3 (u :: rest) F₀ = foldSplice5 useQ3 rest F₁ := by
      simp [foldSplice5, dif_pos hu, F₁]
    rcases foldSplice5_spec useQ3 rest F₁ hrest hnd_rest with ⟨hat, hnot⟩
    have hne_ur : ∀ (w : Tab) (hw : w ∈ rest) (j₁ j₂ : Fin 6),
        v5Of useQ3 u hu j₁ ≠ v5Of useQ3 w (hrest w hw) j₂ := by
      intro w hw j₁ j₂ heq
      have hp : (v5Of useQ3 u hu j₁).1.1 = (v5Of useQ3 w (hrest w hw) j₂).1.1 :=
        congrArg (fun z : HState 5 => z.1.1) heq
      have ht : u.comp (eTab 5 j₁) = w.comp (eTab 5 j₂) :=
        tabOf_unique (v5Of_tab useQ3 u hu j₁) (hp.symm ▸ v5Of_tab useQ3 w (hrest w hw) j₂)
      have hpar : j₁.val % 2 = j₂.val % 2 :=
        v5Of_par_eq (congrArg (fun z : HState 5 => z.1.2) heq)
      exact hdisj (u.comp (eTab 5 j₁), j₁.val % 2)
        (List.mem_map.mpr ⟨j₁, by fin_cases j₁ <;> simp, rfl⟩)
        (w.comp (eTab 5 j₂), j₂.val % 2)
        (List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨j₂, by fin_cases j₂ <;> simp, rfl⟩⟩)
        (Prod.ext ht hpar)
    refine ⟨?_, ?_⟩
    · intro w hw j
      rw [hfold]
      rcases List.mem_cons.mp hw with rfl | hwr
      · rw [hnot _ (by rintro ⟨w', hw', j', h⟩; exact hne_ur w' hw' j j' h)]
        exact splice6_apply_at F₀ (v5Of_inj useQ3 w hu) j
      · rw [hat w hwr j]
        refine splice6_apply_of_notMem F₀ ?_
        rintro ⟨j', h⟩
        exact hne_ur w hwr j' (j + 1) h
    · intro x hx
      rw [hfold, hnot x (fun ⟨w, hw, j, h⟩ => hx ⟨w, List.mem_cons_of_mem u hw, j, h⟩)]
      refine splice6_apply_of_notMem F₀ ?_
      rintro ⟨j, h⟩
      exact hx ⟨u, List.mem_cons_self, j, h.symm⟩

noncomputable def F5 : Equiv.Perm (HState 5) :=
  foldSplice5 true p5Q3Data (foldSplice5 false p5Q2Data (step0H 5))

def p5OkB : Bool :=
  p5Q2Data.all (evenPermB 5) && p5Q3Data.all (evenPermB 5) &&
    nodupTabParB (expandPar5 p5Q2Data) && nodupTabParB (expandPar5 p5Q3Data)

lemma p5OkB_true : p5OkB = true := rfl

lemma p5_specs :
    (∀ u ∈ p5Q2Data, evenPermB 5 u = true) ∧
    (∀ u ∈ p5Q3Data, evenPermB 5 u = true) ∧
    (expandPar5 p5Q2Data).Nodup ∧ (expandPar5 p5Q3Data).Nodup := by
  have h := p5OkB_true
  simp only [p5OkB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, nodup_of_nodupTabParB h.1.2, nodup_of_nodupTabParB h.2⟩

lemma F5_apply_q2 {u : Tab} (hu : u ∈ p5Q2Data) (j : Fin 6) :
    F5 (v5Of false u (p5_specs.1 u hu) j) = step0H 5 (v5Of false u (p5_specs.1 u hu) (j + 1)) := by
  rcases p5_specs with ⟨hq2, hq3, hnd2, hnd3⟩
  have hnot3 : ¬ ∃ (w : Tab) (hw : w ∈ p5Q3Data) (j' : Fin 6),
      v5Of false u (hq2 u hu) j = v5Of true w (hq3 w hw) j' := by
    rintro ⟨w, _, j', h⟩
    exact s2Slot_ne_s3Slot 5 5 hm5 hm5 j j' (congrArg (fun z : HState 5 => z.1.2) h)
  rw [F5, (foldSplice5_spec true p5Q3Data _ hq3 hnd3).2 _ hnot3,
    (foldSplice5_spec false p5Q2Data _ hq2 hnd2).1 u hu j]

lemma F5_apply_q3 {u : Tab} (hu : u ∈ p5Q3Data) (j : Fin 6) :
    F5 (v5Of true u (p5_specs.2.1 u hu) j) =
      step0H 5 (v5Of true u (p5_specs.2.1 u hu) (j + 1)) := by
  rcases p5_specs with ⟨hq2, hq3, hnd2, hnd3⟩
  rw [F5, (foldSplice5_spec true p5Q3Data _ hq3 hnd3).1 u hu j]
  refine (foldSplice5_spec false p5Q2Data _ hq2 hnd2).2 _ ?_
  rintro ⟨w, _, j', h⟩
  exact s2Slot_ne_s3Slot 5 5 hm5 hm5 j' (j + 1) (congrArg (fun z : HState 5 => z.1.2) h).symm

lemma F5_apply_other (x : HState 5)
    (h2 : ¬ ∃ (u : Tab) (hu : u ∈ p5Q2Data) (j : Fin 6), x = v5Of false u (p5_specs.1 u hu) j)
    (h3 : ¬ ∃ (u : Tab) (hu : u ∈ p5Q3Data) (j : Fin 6), x = v5Of true u (p5_specs.2.1 u hu) j) :
    F5 x = step0H 5 x := by
  rcases p5_specs with ⟨hq2, hq3, hnd2, hnd3⟩
  rw [F5, (foldSplice5_spec true p5Q3Data _ hq3 hnd3).2 x h3,
    (foldSplice5_spec false p5Q2Data _ hq2 hnd2).2 x h2]

lemma F5_step_of_not_slot (x : HState 5)
    (hs : x.1.2 ≠ 55 ∧ x.1.2 ≠ 59 ∧ x.1.2 ≠ 145 ∧ x.1.2 ≠ 149) :
    F5 x = step0H 5 x := by
  refine F5_apply_other x ?_ ?_
  · rintro ⟨u, hu, j, rfl⟩
    have : (v5Of false u (p5_specs.1 u hu) j).1.2 = 55 ∨
        (v5Of false u (p5_specs.1 u hu) j).1.2 = 59 := by
      change s2Slot 5 hm5 j = 55 ∨ s2Slot 5 hm5 j = 59
      fin_cases j <;> simp [s2Slot]
    rcases this with h | h <;> simp_all
  · rintro ⟨u, hu, j, rfl⟩
    have : (v5Of true u (p5_specs.2.1 u hu) j).1.2 = 145 ∨
        (v5Of true u (p5_specs.2.1 u hu) j).1.2 = 149 := by
      change s3Slot 5 hm5 j = 145 ∨ s3Slot 5 hm5 j = 149
      fin_cases j <;> simp [s3Slot]
    rcases this with h | h <;> simp_all

def lookupSplice5 (us : List Tab) (par : ℕ) (t : Tab) : Option Tab :=
  let js : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  us.findSome? fun u =>
    js.findSome? fun j =>
      if (j.val % 2 == par) && t.eqB (u.comp (eTab 5 j)) then some (u.comp (eTab 5 (j + 1)))
      else none

lemma lookupSplice5_spec {us : List Tab} {par : ℕ} {t : Tab} :
    (∀ t', lookupSplice5 us par t = some t' →
      ∃ u ∈ us, ∃ j : Fin 6, j.val % 2 = par ∧ t = u.comp (eTab 5 j) ∧
        t' = u.comp (eTab 5 (j + 1))) ∧
    (lookupSplice5 us par t = none →
      ∀ u ∈ us, ∀ j : Fin 6, j.val % 2 = par → t ≠ u.comp (eTab 5 j)) := by
  have hfs : ∀ {α β : Type} (L : List α) (f : α → Option β) (y : β),
      L.findSome? f = some y → ∃ a ∈ L, f a = some y := by
    intro α β L f y
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.findSome?_cons]
      cases hfa : f a with
      | some b =>
        intro h; simp only [Option.some.injEq] at h
        exact ⟨a, List.mem_cons_self, by rw [hfa, h]⟩
      | none =>
        intro h; rcases ih h with ⟨a', ha', hf'⟩; exact ⟨a', List.mem_cons_of_mem a ha', hf'⟩
  refine ⟨?_, ?_⟩
  · intro t' h
    dsimp only [lookupSplice5] at h
    rcases hfs us _ t' h with ⟨u, hu, hu'⟩
    rcases hfs ([0, 1, 2, 3, 4, 5] : List (Fin 6)) _ t' hu' with ⟨j, _, hj⟩
    by_cases hc : ((j.val % 2 == par) && t.eqB (u.comp (eTab 5 j))) = true
    · rw [if_pos hc] at hj
      simp only [Option.some.injEq] at hj
      simp only [Bool.and_eq_true, beq_iff_eq, Tab.eqB_iff] at hc
      exact ⟨u, hu, j, hc.1, hc.2, hj.symm⟩
    · rw [if_neg hc] at hj; cases hj
  · intro h u hu j hpar heq
    rw [lookupSplice5, List.findSome?_eq_none_iff] at h
    have h1 := h u hu
    rw [List.findSome?_eq_none_iff] at h1
    have h2 := h1 j (by fin_cases j <;> simp)
    simp [hpar, Tab.eqB_iff.mpr heq] at h2

def k5Slot : ℕ → Fin 240
  | 0 => 59
  | 1 => 55
  | 2 => 149
  | _ => 145

def nextK5Tab (t : Tab) : ℕ → Tab × ℕ
  | 0 => match lookupSplice5 p5Q2Data 0 t with | some t' => (t', 0) | none => (t, 3)
  | 1 => match lookupSplice5 p5Q2Data 1 t with | some t' => (t', 3) | none => (t, 0)
  | 2 => match lookupSplice5 p5Q3Data 0 t with | some t' => (t', 2) | none => (t, 1)
  | _ => match lookupSplice5 p5Q3Data 1 t with | some t' => (t', 1) | none => (t, 2)

lemma F5_plain_run (p : Alt14) (hp : inH 5 p) (s : Fin 240) (n : ℕ)
    (hav : ∀ k < n, s + Fin.ofNat 240 k ≠ 55 ∧ s + Fin.ofNat 240 k ≠ 59 ∧
      s + Fin.ofNat 240 k ≠ 145 ∧ s + Fin.ofNat 240 k ≠ 149) :
    F5.SameCycle ⟨(p, s), hp⟩ ⟨(p, s + Fin.ofNat 240 n), hp⟩ := by
  refine sameCycle_of_iterate (n := n) ?_
  have hgen : ∀ m ≤ n, (F5^[m]) ⟨(p, s), hp⟩ = ⟨(p, s + Fin.ofNat 240 m), hp⟩ := by
    intro m hm
    induction m with
    | zero => exact Subtype.ext (Prod.ext rfl (by apply Fin.ext; simp))
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        F5_step_of_not_slot _ (hav m (by omega))]
      exact Subtype.ext (Prod.ext rfl (by
        change s + Fin.ofNat 240 m + 1 = s + Fin.ofNat 240 (m + 1)
        rw [add_assoc, ofNat240_succ]))
  exact hgen n le_rfl

lemma s2Slot5_info (j : Fin 6) :
    (j.val % 2 = 0 → s2Slot 5 hm5 j = 59 ∧ s2Slot 5 hm5 (j + 1) + 1 = 56) ∧
    (j.val % 2 = 1 → s2Slot 5 hm5 j = 55 ∧ s2Slot 5 hm5 (j + 1) + 1 = 60) ∧
    (s2Slot 5 hm5 j = 59 → j.val % 2 = 0) ∧
    (s2Slot 5 hm5 j = 55 → j.val % 2 = 1) ∧
    s2Slot 5 hm5 j ≠ 149 ∧ s2Slot 5 hm5 j ≠ 145 := by
  fin_cases j <;>
    exact ⟨fun h => (by first | exact ⟨rfl, rfl⟩ | cases h),
      fun h => (by first | exact ⟨rfl, rfl⟩ | cases h),
      fun h => (by have hv := congrArg Fin.val h; first | rfl | cases hv),
      fun h => (by have hv := congrArg Fin.val h; first | rfl | cases hv),
      fun h => (by have hv := congrArg Fin.val h; cases hv),
      fun h => (by have hv := congrArg Fin.val h; cases hv)⟩

lemma s3Slot5_info (j : Fin 6) :
    (j.val % 2 = 0 → s3Slot 5 hm5 j = 149 ∧ s3Slot 5 hm5 (j + 1) + 1 = 146) ∧
    (j.val % 2 = 1 → s3Slot 5 hm5 j = 145 ∧ s3Slot 5 hm5 (j + 1) + 1 = 150) ∧
    (s3Slot 5 hm5 j = 149 → j.val % 2 = 0) ∧
    (s3Slot 5 hm5 j = 145 → j.val % 2 = 1) ∧
    s3Slot 5 hm5 j ≠ 59 ∧ s3Slot 5 hm5 j ≠ 55 := by
  fin_cases j <;>
    exact ⟨fun h => (by first | exact ⟨rfl, rfl⟩ | cases h),
      fun h => (by first | exact ⟨rfl, rfl⟩ | cases h),
      fun h => (by have hv := congrArg Fin.val h; first | rfl | cases hv),
      fun h => (by have hv := congrArg Fin.val h; first | rfl | cases hv),
      fun h => (by have hv := congrArg Fin.val h; cases hv),
      fun h => (by have hv := congrArg Fin.val h; cases hv)⟩

lemma nextK5Tab_sound {p : Alt14} (hp : inH 5 p) {t : Tab} (ht : TabOf p t)
    {tag : ℕ} (htag : tag < 4) :
    ∃ (p' : Alt14) (hp' : inH 5 p'),
      TabOf p' (nextK5Tab t tag).1 ∧ (nextK5Tab t tag).2 < 4 ∧
      F5.SameCycle ⟨(p, k5Slot tag), hp⟩ ⟨(p', k5Slot (nextK5Tab t tag).2), hp'⟩ := by
  have hrun : ∀ (q : Alt14) (hq : inH 5 q) (s e : Fin 240) (n : ℕ),
      (s.val + n) % 240 = e.val → n < 240 →
      (∀ k < n, (s.val + k) % 240 ≠ 55 ∧ (s.val + k) % 240 ≠ 59 ∧
        (s.val + k) % 240 ≠ 145 ∧ (s.val + k) % 240 ≠ 149) →
      F5.SameCycle ⟨(q, s), hq⟩ ⟨(q, e), hq⟩ := fun q hq s e n hse hn hav => by
    have hsn : s + Fin.ofNat 240 n = e := Fin.ext (by
      rw [Fin.val_add, show (Fin.ofNat 240 n).val = n from Nat.mod_eq_of_lt hn, hse])
    rw [← hsn]
    refine F5_plain_run q hq s n fun k hk => ?_
    have hkv : (s + Fin.ofNat 240 k).val = (s.val + k) % 240 := by
      rw [Fin.val_add, show (Fin.ofNat 240 k).val = k from Nat.mod_eq_of_lt (by omega)]
    rcases hav k hk with ⟨h1, h2, h3, h4⟩
    exact ⟨fun h => h1 (hkv ▸ congrArg Fin.val h), fun h => h2 (hkv ▸ congrArg Fin.val h),
      fun h => h3 (hkv ▸ congrArg Fin.val h), fun h => h4 (hkv ▸ congrArg Fin.val h)⟩
  have hrun3_56 : ∀ q hq, F5.SameCycle ⟨(q, (56 : Fin 240)), hq⟩ ⟨(q, 59), hq⟩ :=
    fun q hq => hrun q hq 56 59 3 rfl (by omega) fun k hk => by omega
  have hrun85_60 : ∀ q hq, F5.SameCycle ⟨(q, (60 : Fin 240)), hq⟩ ⟨(q, 145), hq⟩ :=
    fun q hq => hrun q hq 60 145 85 rfl (by omega) fun k hk => by omega
  have hrun3_146 : ∀ q hq, F5.SameCycle ⟨(q, (146 : Fin 240)), hq⟩ ⟨(q, 149), hq⟩ :=
    fun q hq => hrun q hq 146 149 3 rfl (by omega) fun k hk => by omega
  have hrun145_150 : ∀ q hq, F5.SameCycle ⟨(q, (150 : Fin 240)), hq⟩ ⟨(q, 55), hq⟩ :=
    fun q hq => hrun q hq 150 55 145 rfl (by omega) fun k hk => by omega
  have hstep1 : ∀ x : HState 5, F5.SameCycle x (F5 x) :=
    fun x => sameCycle_of_iterate (n := 1) rfl
  rcases (show tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 by omega) with rfl | rfl | rfl | rfl
  · dsimp only [nextK5Tab, k5Slot]
    cases hlk : lookupSplice5 p5Q2Data 0 t with
    | some t' =>
      rcases lookupSplice5_spec.1 t' hlk with ⟨u, hu, j, hpar, hteq, rfl⟩
      have hev := p5_specs.1 u hu
      have hx : (⟨(p, 59), hp⟩ : HState 5) = v5Of false u hev j := Subtype.ext (Prod.ext
        (eq_of_tabOf ht (hteq ▸ v5Of_tab false u hev j)) ((s2Slot5_info j).1 hpar).1.symm)
      have hs1 : (step0H 5 (v5Of false u hev (j + 1))).1.2 = 56 := ((s2Slot5_info j).1 hpar).2
      set y := v5Of false u hev (j + 1)
      refine ⟨y.1.1, y.2, v5Of_tab false u hev (j + 1), by norm_num, ?_⟩
      have h1 : F5 ⟨(p, 59), hp⟩ = ⟨(y.1.1, 56), y.2⟩ := by
        rw [hx, F5_apply_q2 hu j]; exact Subtype.ext (Prod.ext rfl hs1)
      exact (h1 ▸ hstep1 ⟨(p, 59), hp⟩).trans (hrun3_56 y.1.1 y.2)
    | none =>
      have hno := lookupSplice5_spec.2 hlk
      have hf : F5 ⟨(p, 59), hp⟩ = ⟨(p, 60), hp⟩ := F5_apply_other _
        (by rintro ⟨u, hu, j, h⟩
            have hpar := (s2Slot5_info j).2.2.1 (congrArg (fun z : HState 5 => z.1.2) h).symm
            have hp1 : p = (v5Of false u (p5_specs.1 u hu) j).1.1 :=
              congrArg (fun z : HState 5 => z.1.1) h
            exact hno u hu j hpar (tabOf_unique ht (hp1 ▸ v5Of_tab false u (p5_specs.1 u hu) j)))
        (by rintro ⟨u, _, j, h⟩
            exact (s3Slot5_info j).2.2.2.2.1 (congrArg (fun z : HState 5 => z.1.2) h).symm)
      exact ⟨p, hp, ht, by norm_num, (hf ▸ hstep1 _).trans (hrun85_60 p hp)⟩
  · dsimp only [nextK5Tab, k5Slot]
    cases hlk : lookupSplice5 p5Q2Data 1 t with
    | some t' =>
      rcases lookupSplice5_spec.1 t' hlk with ⟨u, hu, j, hpar, hteq, rfl⟩
      have hev := p5_specs.1 u hu
      have hx : (⟨(p, 55), hp⟩ : HState 5) = v5Of false u hev j := Subtype.ext (Prod.ext
        (eq_of_tabOf ht (hteq ▸ v5Of_tab false u hev j)) ((s2Slot5_info j).2.1 hpar).1.symm)
      have hs1 : (step0H 5 (v5Of false u hev (j + 1))).1.2 = 60 := ((s2Slot5_info j).2.1 hpar).2
      set y := v5Of false u hev (j + 1)
      refine ⟨y.1.1, y.2, v5Of_tab false u hev (j + 1), by norm_num, ?_⟩
      have h1 : F5 ⟨(p, 55), hp⟩ = ⟨(y.1.1, 60), y.2⟩ := by
        rw [hx, F5_apply_q2 hu j]; exact Subtype.ext (Prod.ext rfl hs1)
      exact (h1 ▸ hstep1 _).trans (hrun85_60 y.1.1 y.2)
    | none =>
      have hno := lookupSplice5_spec.2 hlk
      have hf : F5 ⟨(p, 55), hp⟩ = ⟨(p, 56), hp⟩ := F5_apply_other _
        (by rintro ⟨u, hu, j, h⟩
            have hpar := (s2Slot5_info j).2.2.2.1 (congrArg (fun z : HState 5 => z.1.2) h).symm
            have hp1 : p = (v5Of false u (p5_specs.1 u hu) j).1.1 :=
              congrArg (fun z : HState 5 => z.1.1) h
            exact hno u hu j hpar (tabOf_unique ht (hp1 ▸ v5Of_tab false u (p5_specs.1 u hu) j)))
        (by rintro ⟨u, _, j, h⟩
            exact (s3Slot5_info j).2.2.2.2.2 (congrArg (fun z : HState 5 => z.1.2) h).symm)
      exact ⟨p, hp, ht, by norm_num, (hf ▸ hstep1 _).trans (hrun3_56 p hp)⟩
  · dsimp only [nextK5Tab, k5Slot]
    cases hlk : lookupSplice5 p5Q3Data 0 t with
    | some t' =>
      rcases lookupSplice5_spec.1 t' hlk with ⟨u, hu, j, hpar, hteq, rfl⟩
      have hev := p5_specs.2.1 u hu
      have hx : (⟨(p, 149), hp⟩ : HState 5) = v5Of true u hev j := Subtype.ext (Prod.ext
        (eq_of_tabOf ht (hteq ▸ v5Of_tab true u hev j)) ((s3Slot5_info j).1 hpar).1.symm)
      have hs1 : (step0H 5 (v5Of true u hev (j + 1))).1.2 = 146 := ((s3Slot5_info j).1 hpar).2
      set y := v5Of true u hev (j + 1)
      refine ⟨y.1.1, y.2, v5Of_tab true u hev (j + 1), by norm_num, ?_⟩
      have h1 : F5 ⟨(p, 149), hp⟩ = ⟨(y.1.1, 146), y.2⟩ := by
        rw [hx, F5_apply_q3 hu j]; exact Subtype.ext (Prod.ext rfl hs1)
      exact (h1 ▸ hstep1 _).trans (hrun3_146 y.1.1 y.2)
    | none =>
      have hno := lookupSplice5_spec.2 hlk
      have hf : F5 ⟨(p, 149), hp⟩ = ⟨(p, 150), hp⟩ := F5_apply_other _
        (by rintro ⟨u, _, j, h⟩
            exact (s2Slot5_info j).2.2.2.2.1 (congrArg (fun z : HState 5 => z.1.2) h).symm)
        (by rintro ⟨u, hu, j, h⟩
            have hpar := (s3Slot5_info j).2.2.1 (congrArg (fun z : HState 5 => z.1.2) h).symm
            have hp1 : p = (v5Of true u (p5_specs.2.1 u hu) j).1.1 :=
              congrArg (fun z : HState 5 => z.1.1) h
            exact hno u hu j hpar (tabOf_unique ht (hp1 ▸ v5Of_tab true u (p5_specs.2.1 u hu) j)))
      exact ⟨p, hp, ht, by norm_num, (hf ▸ hstep1 _).trans (hrun145_150 p hp)⟩
  · dsimp only [nextK5Tab, k5Slot]
    cases hlk : lookupSplice5 p5Q3Data 1 t with
    | some t' =>
      rcases lookupSplice5_spec.1 t' hlk with ⟨u, hu, j, hpar, hteq, rfl⟩
      have hev := p5_specs.2.1 u hu
      have hx : (⟨(p, 145), hp⟩ : HState 5) = v5Of true u hev j := Subtype.ext (Prod.ext
        (eq_of_tabOf ht (hteq ▸ v5Of_tab true u hev j)) ((s3Slot5_info j).2.1 hpar).1.symm)
      have hs1 : (step0H 5 (v5Of true u hev (j + 1))).1.2 = 150 := ((s3Slot5_info j).2.1 hpar).2
      set y := v5Of true u hev (j + 1)
      refine ⟨y.1.1, y.2, v5Of_tab true u hev (j + 1), by norm_num, ?_⟩
      have h1 : F5 ⟨(p, 145), hp⟩ = ⟨(y.1.1, 150), y.2⟩ := by
        rw [hx, F5_apply_q3 hu j]; exact Subtype.ext (Prod.ext rfl hs1)
      exact (h1 ▸ hstep1 _).trans (hrun145_150 y.1.1 y.2)
    | none =>
      have hno := lookupSplice5_spec.2 hlk
      have hf : F5 ⟨(p, 145), hp⟩ = ⟨(p, 146), hp⟩ := F5_apply_other _
        (by rintro ⟨u, _, j, h⟩
            exact (s2Slot5_info j).2.2.2.2.2 (congrArg (fun z : HState 5 => z.1.2) h).symm)
        (by rintro ⟨u, hu, j, h⟩
            have hpar := (s3Slot5_info j).2.2.2.1 (congrArg (fun z : HState 5 => z.1.2) h).symm
            have hp1 : p = (v5Of true u (p5_specs.2.1 u hu) j).1.1 :=
              congrArg (fun z : HState 5 => z.1.1) h
            exact hno u hu j hpar (tabOf_unique ht (hp1 ▸ v5Of_tab true u (p5_specs.2.1 u hu) j)))
      exact ⟨p, hp, ht, by norm_num, (hf ▸ hstep1 _).trans (hrun3_146 p hp)⟩

def rank5 (t : Tab) : ℕ := 125 * t.a0 + 25 * t.a1 + 5 * t.a2 + t.a3

def k5Pt : ℕ → Tab × ℕ
  | 0 => (⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩, 0)
  | 1 => (⟨2,4,1,0,3,5,6,7,8,9,10,11,12,13⟩, 0)
  | 2 => (⟨3,1,0,2,4,5,6,7,8,9,10,11,12,13⟩, 2)
  | 3 => (⟨2,3,1,4,0,5,6,7,8,9,10,11,12,13⟩, 2)
  | 4 => (⟨4,2,3,0,1,5,6,7,8,9,10,11,12,13⟩, 2)
  | 5 => (⟨1,3,0,4,2,5,6,7,8,9,10,11,12,13⟩, 0)
  | 6 => (⟨0,4,3,2,1,5,6,7,8,9,10,11,12,13⟩, 3)
  | 7 => (⟨1,4,0,2,3,5,6,7,8,9,10,11,12,13⟩, 0)
  | 8 => (⟨3,4,1,2,0,5,6,7,8,9,10,11,12,13⟩, 1)
  | 9 => (⟨2,4,0,3,1,5,6,7,8,9,10,11,12,13⟩, 3)
  | 10 => (⟨1,0,3,2,4,5,6,7,8,9,10,11,12,13⟩, 2)
  | 11 => (⟨3,4,2,0,1,5,6,7,8,9,10,11,12,13⟩, 1)
  | 12 => (⟨2,3,0,1,4,5,6,7,8,9,10,11,12,13⟩, 0)
  | 13 => (⟨1,3,4,2,0,5,6,7,8,9,10,11,12,13⟩, 2)
  | 14 => (⟨0,4,1,3,2,5,6,7,8,9,10,11,12,13⟩, 1)
  | 15 => (⟨4,3,2,1,0,5,6,7,8,9,10,11,12,13⟩, 0)
  | 16 => (⟨0,1,4,2,3,5,6,7,8,9,10,11,12,13⟩, 0)
  | 17 => (⟨3,1,4,0,2,5,6,7,8,9,10,11,12,13⟩, 1)
  | 18 => (⟨0,3,1,2,4,5,6,7,8,9,10,11,12,13⟩, 1)
  | 19 => (⟨0,2,4,3,1,5,6,7,8,9,10,11,12,13⟩, 2)
  | 20 => (⟨0,2,1,4,3,5,6,7,8,9,10,11,12,13⟩, 1)
  | 21 => (⟨2,0,1,3,4,5,6,7,8,9,10,11,12,13⟩, 2)
  | 22 => (⟨1,3,2,0,4,5,6,7,8,9,10,11,12,13⟩, 2)
  | 23 => (⟨3,4,0,1,2,5,6,7,8,9,10,11,12,13⟩, 1)
  | _ => (⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13⟩, 0)

def k5Iter : ℕ → Tab × ℕ → Tab × ℕ
  | 0, st => st
  | n + 1, st => k5Iter n (nextK5Tab st.1 st.2)

def k5ChunkHas : ℕ → Tab × ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, st, key => (4 * rank5 st.1 + st.2 == key) || k5ChunkHas n (nextK5Tab st.1 st.2) key

def k5LinkAt (i : ℕ) : Bool :=
  let a := k5Iter 10 (k5Pt i)
  let b := k5Pt (i + 1)
  a.1.eqB b.1 && (a.2 == b.2)

lemma k5LinkAt_true (i : ℕ) (hi : i < 24) : k5LinkAt i = true := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def k5ChunkList : ℕ → List ℕ
  | 0 => [152, 264, 328, 331, 2065, 2064, 2320, 2112, 2115, 1421]
  | 1 => [1420, 1116, 1084, 1087, 1086, 1422, 1118, 1117, 1723, 1722]
  | 2 => [1610, 1546, 1545, 1544, 1720, 1608, 1611, 2321, 1467, 1466]
  | 3 => [1338, 1194, 1193, 239, 238, 190, 189, 1539, 1305, 2263]
  | 4 => [2262, 2310, 2054, 2053, 2052, 2260, 2308, 2311, 961, 960]
  | 5 => [816, 592, 595, 594, 593, 1119, 1721, 2347, 2346, 2345]
  | 6 => [471, 470, 469, 468, 356, 292, 295, 557, 556, 780]
  | 7 => [908, 911, 910, 558, 782, 781, 1659, 1658, 1786, 1930]
  | 8 => [1929, 1928, 1931, 385, 1079, 1078, 1077, 1076, 1380, 1412]
  | 9 => [1415, 1414, 1413, 783, 1657, 1656, 1784, 1787, 357, 571]
  | 10 => [570, 569, 568, 840, 712, 715, 2141, 2140, 2204, 2207]
  | 11 => [1941, 1940, 1716, 1588, 1591, 1590, 1589, 819, 1161, 1160]
  | 12 => [1304, 1307, 2261, 955, 954, 953, 952, 776, 888, 891]
  | 13 => [890, 889, 179, 178, 177, 176, 384, 387, 386, 434]
  | 14 => [433, 432, 435, 1085, 1719, 841, 2171, 2170, 2169, 2168]
  | 15 => [2344, 2232, 2235, 2234, 2233, 447, 446, 445, 444, 236]
  | 16 => [188, 191, 1537, 1536, 1680, 1904, 1907, 1906, 1538, 1682]
  | 17 => [1681, 1339, 265, 2055, 909, 1683, 1337, 267, 266, 330]
  | 18 => [329, 2067, 2066, 2322, 2114, 2113, 1423, 1785, 359, 358]
  | 19 => [294, 293, 559, 1609, 2323, 1465, 1464, 1336, 1192, 1195]
  | 20 => [237, 1547, 2309, 963, 962, 818, 817, 1163, 1162, 1306]
  | 21 => [1034, 1033, 1032, 1035, 2205, 1943, 1942, 1718, 1717, 843]
  | 22 => [842, 714, 713, 2143, 2142, 2206, 2030, 2029, 2028, 2031]
  | 23 => [1905, 1383, 1382, 1381, 779, 778, 777, 155, 154, 153]
  | _ => []

def k5ChunkKeys : ℕ → Tab × ℕ → List ℕ
  | 0, _ => []
  | n + 1, st => (4 * rank5 st.1 + st.2) :: k5ChunkKeys n (nextK5Tab st.1 st.2)

lemma k5ChunkList_eq (i : ℕ) (hi : i < 24) : k5ChunkList i = k5ChunkKeys 10 (k5Pt i) := by
  interval_cases i <;> rfl

lemma mem_k5ChunkKeys : ∀ (n : ℕ) (st : Tab × ℕ) (key : ℕ),
    key ∈ k5ChunkKeys n st → k5ChunkHas n st key = true
  | 0, _, _, h => nomatch h
  | n + 1, st, key, h => by
    simp only [k5ChunkKeys, List.mem_cons, k5ChunkHas, Bool.or_eq_true, beq_iff_eq] at h ⊢
    exact h.elim (fun e => Or.inl e.symm) (fun hm => Or.inr (mem_k5ChunkKeys n _ key hm))

def k5AllCoveredAt (a0 : ℕ) : Bool :=
  (List.range 5).all fun a1 =>
    (a1 == a0) || (List.range 5).all fun a2 =>
      (a2 == a0) || (a2 == a1) || (List.range 5).all fun a3 =>
        (a3 == a0) || (a3 == a1) || (a3 == a2) ||
          let a4 := 10 - a0 - a1 - a2 - a3
          let t : Tab := ⟨a0, a1, a2, a3, a4, 5, 6, 7, 8, 9, 10, 11, 12, 13⟩
          !evenPermB 5 t || (List.range 4).all fun tag =>
            let key := 4 * rank5 t + tag
            (List.range 24).any fun i => (k5ChunkList i).any (· == key)

lemma k5AllCoveredAt_true (a0 : ℕ) (h : a0 < 5) : k5AllCoveredAt a0 = true := by
  interval_cases a0 <;> rfl

lemma k5AllCoveredB_true :
    ∀ a0 < 5, (List.range 5).all (fun a1 =>
      (a1 == a0) || (List.range 5).all fun a2 =>
        (a2 == a0) || (a2 == a1) || (List.range 5).all fun a3 =>
          (a3 == a0) || (a3 == a1) || (a3 == a2) ||
            let a4 := 10 - a0 - a1 - a2 - a3
            let t : Tab := ⟨a0, a1, a2, a3, a4, 5, 6, 7, 8, 9, 10, 11, 12, 13⟩
            !evenPermB 5 t || (List.range 4).all fun tag =>
              let key := 4 * rank5 t + tag
              (List.range 24).any fun i => k5ChunkHas 10 (k5Pt i) key) = true := by
  intro a0 ha0
  have hc := k5AllCoveredAt_true a0 ha0
  simp only [k5AllCoveredAt, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq] at hc ⊢
  intro a1 ha1; rcases hc a1 ha1 with h | h; · exact Or.inl h
  refine Or.inr fun a2 ha2 => ?_; rcases h a2 ha2 with h | h; · exact Or.inl h
  refine Or.inr fun a3 ha3 => ?_; rcases h a3 ha3 with h | h; · exact Or.inl h
  refine Or.inr ?_; rcases h with h | h; · exact Or.inl h
  refine Or.inr fun tag htag => ?_
  rcases h tag htag with ⟨i, hi, k, hk, rfl⟩
  rw [k5ChunkList_eq i hi] at hk
  exact ⟨i, hi, mem_k5ChunkKeys 10 (k5Pt i) _ hk⟩

lemma sum5_of_inH5 {p : Alt14} (hp : inH 5 p) :
    (p.1 0).val + (p.1 1).val + (p.1 2).val + (p.1 3).val + (p.1 4).val = 10 := by
  let f : Fin 5 → Fin 5 := fun i => ⟨(p.1 ⟨i.val, by omega⟩).val,
    inH_lt hp (by change i.val < 5; exact i.isLt)⟩
  have hfinj : Function.Injective f := fun i j h => by
    have hv : (f i).val = (f j).val := congrArg Fin.val h
    have h1 : (⟨i.val, by omega⟩ : Fin 14) = ⟨j.val, by omega⟩ := p.1.injective (Fin.ext hv)
    apply Fin.ext; simpa using congrArg Fin.val h1
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hsum : ∑ i : Fin 5, (e i).val = ∑ i : Fin 5, i.val :=
    Equiv.sum_comp e (fun x : Fin 5 => x.val)
  simp only [Fin.sum_univ_five] at hsum
  exact hsum

lemma evenPermB_of_inH5 {p : Alt14} (hp : inH 5 p) : evenPermB 5 (tabOfAlt p) = true := by
  have ht := tabOf_tabOfAlt p
  simp only [evenPermB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Nat.blt_eq, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨⟨by omega, fun i hi => ⟨by rw [← ht ⟨i, hi⟩]; exact (p.1 ⟨i, hi⟩).isLt,
    fun j hj he => ?_⟩⟩, fun i hi => ?_⟩, (tabInvParity_of_tabOf ht).mpr p.2⟩
  · have h1 : p.1 ⟨j, by omega⟩ = p.1 ⟨i, hi⟩ :=
      Fin.ext ((ht ⟨j, by omega⟩).trans (he.trans (ht ⟨i, hi⟩).symm))
    have := congrArg Fin.val (p.1.injective h1); change j = i at this; omega
  · by_cases hi5 : i < 5
    · exact Or.inl hi5
    · exact Or.inr (by rw [← ht ⟨i, hi⟩, hp ⟨i, hi⟩ (by change 5 ≤ i; omega)])

lemma F5_singleCycle : SingleCycleOn F5 Set.univ := by
  refine ⟨fun _ => by simp, ?_⟩
  let base : HState 5 := ⟨(1, k5Slot 0), inH_one 5⟩
  let okPt : Tab × ℕ → Prop := fun st =>
    ∃ (p : Alt14) (hp : inH 5 p), TabOf p st.1 ∧ st.2 < 4 ∧
      F5.SameCycle base ⟨(p, k5Slot st.2), hp⟩
  have hiter_ok : ∀ (n : ℕ) (st : Tab × ℕ), okPt st → okPt (k5Iter n st) := by
    intro n; induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rintro st ⟨p, hp, ht, htag, hsc⟩
      rcases nextK5Tab_sound hp ht htag with ⟨p', hp', ht', htag', hsc'⟩
      exact ih _ ⟨p', hp', ht', htag', hsc.trans hsc'⟩
  have hpts : ∀ i ≤ 24, okPt (k5Pt i) := by
    intro i hi; induction i with
    | zero => exact ⟨1, inH_one 5, tabOf_one, Nat.zero_lt_succ 3, Equiv.Perm.SameCycle.refl _ _⟩
    | succ i ih =>
      have hlk := k5LinkAt_true i (by omega)
      simp only [k5LinkAt, Bool.and_eq_true, Tab.eqB_iff, beq_iff_eq] at hlk
      have heq : k5Iter 10 (k5Pt i) = k5Pt (i + 1) := Prod.ext hlk.1 hlk.2
      exact heq ▸ hiter_ok 10 (k5Pt i) (ih (by omega))
  have hchunk : ∀ (n : ℕ) (st : Tab × ℕ) (key : ℕ),
      okPt st → k5ChunkHas n st key = true →
      ∃ (q : Alt14) (hq : inH 5 q) (tg : ℕ),
        tg < 4 ∧ 4 * rank5 (tabOfAlt q) + tg = key ∧ F5.SameCycle base ⟨(q, k5Slot tg), hq⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ h; cases h
    | succ n ih =>
      rintro st key ⟨p, hp, ht, htag, hsc⟩ hch
      simp only [k5ChunkHas, Bool.or_eq_true, beq_iff_eq] at hch
      rcases hch with hnow | hlater
      · have hteq : tabOfAlt p = st.1 := tabOf_unique (tabOf_tabOfAlt p) ht
        exact ⟨p, hp, st.2, htag, hteq ▸ hnow, hsc⟩
      · rcases nextK5Tab_sound hp ht htag with ⟨p', hp', ht', htag', hsc'⟩
        exact ih _ key ⟨p', hp', ht', htag', hsc.trans hsc'⟩ hlater
  have hK5 : ∀ (p : Alt14) (hp : inH 5 p) (tag : ℕ), tag < 4 →
      F5.SameCycle base ⟨(p, k5Slot tag), hp⟩ := by
    intro p hp tag htag
    set t := tabOfAlt p
    have ht : TabOf p t := tabOf_tabOfAlt p
    have hev : evenPermB 5 t = true := evenPermB_of_inH5 hp
    have hlt : ∀ i < 5, t.get i < 5 := fun i hi => by
      rw [← ht ⟨i, by omega⟩]; exact inH_lt hp (by change i < 5; exact hi)
    have hne : ∀ i j, i < 5 → j < 5 → i ≠ j → t.get i ≠ t.get j := fun i j hi hj hij he => by
      have h1 : p.1 ⟨i, by omega⟩ = p.1 ⟨j, by omega⟩ :=
        Fin.ext ((ht ⟨i, by omega⟩).trans (he.trans (ht ⟨j, by omega⟩).symm))
      exact hij (congrArg Fin.val (p.1.injective h1))
    have hsum : t.a0 + t.a1 + t.a2 + t.a3 + t.a4 = 10 := by
      have := sum5_of_inH5 hp
      rw [ht 0, ht 1, ht 2, ht 3, ht 4] at this; exact this
    have htshape : (⟨t.a0, t.a1, t.a2, t.a3, 10 - t.a0 - t.a1 - t.a2 - t.a3,
        5, 6, 7, 8, 9, 10, 11, 12, 13⟩ : Tab) = t := by
      refine Tab.ext_get fun i hi => ?_
      have hfix : ∀ k (hk : k < 14), 5 ≤ k → t.get k = k := fun k hk h5 => by
        rw [← ht ⟨k, hk⟩, hp ⟨k, hk⟩ (by change 5 ≤ k; exact h5)]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rfl, rfl, rfl, rfl, show 10 - t.a0 - t.a1 - t.a2 - t.a3 = t.a4 by omega,
        (hfix 5 hi (by omega)).symm, (hfix 6 hi (by omega)).symm,
        (hfix 7 hi (by omega)).symm, (hfix 8 hi (by omega)).symm,
        (hfix 9 hi (by omega)).symm, (hfix 10 hi (by omega)).symm,
        (hfix 11 hi (by omega)).symm, (hfix 12 hi (by omega)).symm,
        (hfix 13 hi (by omega)).symm]
    have hcov := k5AllCoveredB_true
    simp only [List.all_eq_true, List.mem_range] at hcov
    have hne01 : t.a1 ≠ t.a0 := hne 1 0 (by omega) (by omega) (by omega)
    have hne02 : t.a2 ≠ t.a0 := hne 2 0 (by omega) (by omega) (by omega)
    have hne12 : t.a2 ≠ t.a1 := hne 2 1 (by omega) (by omega) (by omega)
    have hne03 : t.a3 ≠ t.a0 := hne 3 0 (by omega) (by omega) (by omega)
    have hne13 : t.a3 ≠ t.a1 := hne 3 1 (by omega) (by omega) (by omega)
    have hne23 : t.a3 ≠ t.a2 := hne 3 2 (by omega) (by omega) (by omega)
    have h1 := hcov t.a0 (hlt 0 (by omega)) t.a1 (hlt 1 (by omega))
    simp only [beq_false_of_ne hne01, Bool.false_or, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 t.a2 (hlt 2 (by omega))
    simp only [beq_false_of_ne hne02, beq_false_of_ne hne12, Bool.false_or,
      List.all_eq_true, List.mem_range] at h2
    have h3 := h2 t.a3 (hlt 3 (by omega))
    simp only [beq_false_of_ne hne03, beq_false_of_ne hne13, beq_false_of_ne hne23, Bool.false_or,
      htshape, hev, Bool.not_true, List.all_eq_true, List.mem_range, List.any_eq_true] at h3
    rcases h3 tag htag with ⟨ci, hci, hch⟩
    rcases hchunk 10 (k5Pt ci) (4 * rank5 t + tag) (hpts ci (by omega)) hch with
      ⟨q, hq, tg, htg, hkey, hsc⟩
    have htg_eq : tg = tag := by omega
    subst htg_eq
    have hrk : rank5 (tabOfAlt q) = rank5 t := by omega
    have hql : ∀ i < 5, (tabOfAlt q).get i < 5 := fun i hi => by
      rw [← tabOf_tabOfAlt q ⟨i, by omega⟩]; exact inH_lt hq (by change i < 5; exact hi)
    have hqsum : (tabOfAlt q).a0 + (tabOfAlt q).a1 + (tabOfAlt q).a2 +
        (tabOfAlt q).a3 + (tabOfAlt q).a4 = 10 := by
      have := sum5_of_inH5 hq
      have hqt := tabOf_tabOfAlt q
      rw [hqt 0, hqt 1, hqt 2, hqt 3, hqt 4] at this; exact this
    have hqeq : q = p := eq_of_tabOf (tabOf_tabOfAlt q) (by
      have h0 : t.a0 < 5 := hlt 0 (by omega)
      have h1' : t.a1 < 5 := hlt 1 (by omega)
      have h2' : t.a2 < 5 := hlt 2 (by omega)
      have h3' : t.a3 < 5 := hlt 3 (by omega)
      have g0 : (tabOfAlt q).a0 < 5 := hql 0 (by omega)
      have g1 : (tabOfAlt q).a1 < 5 := hql 1 (by omega)
      have g2 : (tabOfAlt q).a2 < 5 := hql 2 (by omega)
      have g3 : (tabOfAlt q).a3 < 5 := hql 3 (by omega)
      have hrk' : 125 * (tabOfAlt q).a0 + 25 * (tabOfAlt q).a1 +
          5 * (tabOfAlt q).a2 + (tabOfAlt q).a3 =
          125 * t.a0 + 25 * t.a1 + 5 * t.a2 + t.a3 := hrk
      have hsum' : t.a0 + t.a1 + t.a2 + t.a3 + t.a4 = 10 := hsum
      have hqsum' : (tabOfAlt q).a0 + (tabOfAlt q).a1 + (tabOfAlt q).a2 +
          (tabOfAlt q).a3 + (tabOfAlt q).a4 = 10 := hqsum
      have e0 : (tabOfAlt q).a0 = t.a0 := by omega
      have e1 : (tabOfAlt q).a1 = t.a1 := by omega
      have e2 : (tabOfAlt q).a2 = t.a2 := by omega
      have e3 : (tabOfAlt q).a3 = t.a3 := by omega
      have e4 : (tabOfAlt q).a4 = t.a4 := by omega
      have hteq : tabOfAlt q = t := by
        refine Tab.ext_get fun i hi => ?_
        by_cases hi5 : i < 5
        · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl
          exacts [e0, e1, e2, e3, e4]
        · rw [← tabOf_tabOfAlt q ⟨i, hi⟩, hq ⟨i, hi⟩ (show 5 ≤ i by omega),
            ← ht ⟨i, hi⟩, hp ⟨i, hi⟩ (show 5 ≤ i by omega)]
      exact hteq ▸ ht)
    subst hqeq; exact hsc
  have hall : ∀ x : HState 5, F5.SameCycle base x := by
    rintro ⟨⟨p, s⟩, hp⟩
    have hs := s.isLt
    have hmk : ∀ (tag n : ℕ), tag < 4 → n < 240 → (s.val + n) % 240 = (k5Slot tag).val →
        (∀ k < n, (s.val + k) % 240 ≠ 55 ∧ (s.val + k) % 240 ≠ 59 ∧
          (s.val + k) % 240 ≠ 145 ∧ (s.val + k) % 240 ≠ 149) →
        F5.SameCycle base ⟨(p, s), hp⟩ := fun tag n htag hn hsn hav => by
      have he : s + Fin.ofNat 240 n = k5Slot tag := Fin.ext (by
        rw [Fin.val_add, show (Fin.ofNat 240 n).val = n from Nat.mod_eq_of_lt hn, hsn])
      have hrun := F5_plain_run p hp s n fun k hk => by
        have hkv : (s + Fin.ofNat 240 k).val = (s.val + k) % 240 := by
          rw [Fin.val_add, show (Fin.ofNat 240 k).val = k from Nat.mod_eq_of_lt (by omega)]
        rcases hav k hk with ⟨a, b, c, d⟩
        exact ⟨fun h => a (hkv ▸ congrArg Fin.val h), fun h => b (hkv ▸ congrArg Fin.val h),
          fun h => c (hkv ▸ congrArg Fin.val h), fun h => d (hkv ▸ congrArg Fin.val h)⟩
      rw [he] at hrun
      exact (hK5 p hp tag htag).trans hrun.symm
    by_cases h1 : s.val ≤ 55
    · exact hmk 1 (55 - s.val) (by omega) (by omega)
        (by change (s.val + (55 - s.val)) % 240 = 55; omega) fun k hk => by omega
    · by_cases h2 : s.val ≤ 59
      · exact hmk 0 (59 - s.val) (by omega) (by omega)
          (by change (s.val + (59 - s.val)) % 240 = 59; omega) fun k hk => by omega
      · by_cases h3 : s.val ≤ 145
        · exact hmk 3 (145 - s.val) (by omega) (by omega)
            (by change (s.val + (145 - s.val)) % 240 = 145; omega) fun k hk => by omega
        · by_cases h4 : s.val ≤ 149
          · exact hmk 2 (149 - s.val) (by omega) (by omega)
              (by change (s.val + (149 - s.val)) % 240 = 149; omega) fun k hk => by omega
          · exact hmk 1 (295 - s.val) (by omega) (by omega)
              (by change (s.val + (295 - s.val)) % 240 = 55; omega) fun k hk => by omega
  exact fun x _ y _ => (hall x).symm.trans (hall y)

noncomputable def pkg5 : LevelPkg 5 hm5 where
  F := F5
  hadj x := by
    classical
    by_cases h2 : ∃ (u : Tab) (hu : u ∈ p5Q2Data) (j : Fin 6), x = v5Of false u (p5_specs.1 u hu) j
    · rcases h2 with ⟨u, hu, j, rfl⟩
      rw [F5_apply_q2 hu j]; exact param_adj_v2 5 hm5 _ j
    · by_cases h3 : ∃ (u : Tab) (hu : u ∈ p5Q3Data) (j : Fin 6),
          x = v5Of true u (p5_specs.2.1 u hu) j
      · rcases h3 with ⟨u, hu, j, rfl⟩
        rw [F5_apply_q3 hu j]; exact param_adj_v3 5 hm5 _ j
      · rw [F5_apply_other x h2 h3]; exact param_adj_step0 x.1
  hslot x hx := by
    have hne : ∀ (j : Fin 6), x.1.2 ≠ s2Slot 5 hm5 j ∧ x.1.2 ≠ s3Slot 5 hm5 j := fun j =>
      ⟨fun h => hx ⟨5, hm5, le_rfl, j, Or.inl h⟩, fun h => hx ⟨5, hm5, le_rfl, j, Or.inr h⟩⟩
    exact F5_step_of_not_slot x ⟨(hne 1).1, (hne 0).1, (hne 1).2, (hne 0).2⟩
  hq3 r hr hrm x t ht hclean j hslot := by
    have hr5 : r = 5 := by omega
    subst hr5
    rw [isDirtyB_self, dirtySelf] at hclean
    simp only [beq_self_eq_true, ↓reduceIte, Bool.eq_false_iff, ne_eq, tabMem_iff] at hclean
    refine F5_apply_other x ?_ ?_
    · rintro ⟨u, _, j', h⟩
      exact s2Slot_ne_s3Slot 5 5 hm5 hr j' j
        ((congrArg (fun z : HState 5 => z.1.2) h).symm.trans hslot)
    · rintro ⟨u, hu, j', h⟩
      have hteq : t = u.comp (eTab 5 j') := tabOf_unique ht
        (congrArg (fun z : HState 5 => z.1.1) h ▸ v5Of_tab true u (p5_specs.2.1 u hu) j')
      exact hclean (hteq ▸ List.mem_flatMap.mpr ⟨u, hu, mem_expandOne 5 u j'⟩)
  hcyc := by simp [F5_singleCycle]

/-! ### Uniform inductive step `m - 1 → m` for `6 ≤ m ≤ 14` -/

def numInit (m : ℕ) : ℕ := if m == 6 then 6 else 2 * m
def minusId (m : ℕ) : ℕ := if m == 6 then 5 else 2 * (m - 1)

def initIdB (m : ℕ) (t : Tab) : ℕ :=
  let k := t.get (m - 1)
  if m == 6 then k
  else
    let q := ((sRepInvsData m).getD k Tab.id).comp t
    2 * k + if q.inA5B then 0 else 1

def findBlk : List (List ℕ) → ℕ → ℕ
  | [], _ => 999
  | b :: rest, cid => if b.any (· == cid) then 0 else 1 + findBlk rest cid

def removeIdxs (ts : List ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | idx, b :: rest =>
    if ts.any (· == idx) then removeIdxs ts (idx + 1) rest
    else b :: removeIdxs ts (idx + 1) rest

def distinctLtB (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => Nat.blt x n && !rest.any (· == x) && distinctLtB n rest

def mergeStep (m : ℕ) (parts : List (List ℕ)) (ku : ℕ × Tab) : Option (List (List ℕ)) :=
  let kind := ku.1
  let u := ku.2
  let c0 := findBlk parts (initIdB m (u.comp (eTab m 0)))
  let c1 := findBlk parts (initIdB m (u.comp (eTab m 1)))
  let c2 := findBlk parts (initIdB m (u.comp (eTab m 2)))
  let c3 := findBlk parts (initIdB m (u.comp (eTab m 3)))
  let c4 := findBlk parts (initIdB m (u.comp (eTab m 4)))
  let c5 := findBlk parts (initIdB m (u.comp (eTab m 5)))
  if kind == 0 then
    let ts := [c0, c2, c4]
    if (c1 == c0) && (c3 == c2) && (c5 == c4) && distinctLtB parts.length ts then
      some (removeIdxs ts 0 parts ++ [ts.flatMap fun i => parts.getD i []])
    else none
  else if kind == 1 then
    let ts := [c0, c1, c2, c3, c4]
    if (c5 == c4) && distinctLtB parts.length ts then
      some (removeIdxs ts 0 parts ++ [ts.flatMap fun i => parts.getD i []])
    else none
  else if kind == 2 then
    let ts := [c0, c3, c4, c5, c1]
    if (c2 == c1) && distinctLtB parts.length ts then
      some (removeIdxs ts 0 parts ++ [ts.flatMap fun i => parts.getD i []])
    else none
  else none

def foldMerge (m : ℕ) : List (ℕ × Tab) → List (List ℕ) → Option (List (List ℕ))
  | [], parts => some parts
  | ku :: rest, parts =>
    match mergeStep m parts ku with
    | none => none
    | some parts' => foldMerge m rest parts'

def mergeOkB (m : ℕ) : Bool :=
  let init := (List.range (numInit m)).map fun c => [c]
  match foldMerge m (anchorsData m) init with
  | some [b0, _] => b0 == [minusId m]
  | _ => false

def sRepsOkB (m : ℕ) : Bool :=
  let srs := sRepsData m
  let sris := sRepInvsData m
  (srs.length == m) && (sris.length == m) &&
    ((srs.getD (m - 1) Tab.id).eqB Tab.id) &&
    (List.range m).all fun k =>
      let sr := srs.getD k Tab.id
      let sri := sris.getD k Tab.id
      evenPermB m sr && (sr.get (m - 1) == k) && ((sri.comp sr).eqB Tab.id)

def cleanAnchorsB (m : ℕ) : Bool :=
  (dirtySelf m).all fun t =>
    (List.range m).all fun r =>
      Nat.blt r 5 || Nat.blt (r + 5) m || !isDirtyB m r t

def allNotMem (ds : List Tab) : List Tab → Bool
  | [] => true
  | t :: rest => !tabMem t ds && allNotMem ds rest

lemma allNotMem_eq (ds : List Tab) : ∀ ts : List Tab,
    allNotMem ds ts = ts.all (fun t => !tabMem t ds)
  | [] => rfl
  | t :: rest => by simp [allNotMem, allNotMem_eq ds rest]

def cleanAtB (m r : ℕ) : Bool :=
  Nat.blt r 5 || Nat.blt (r + 5) m ||
    allNotMem (dirtySelf r) ((dirtySelf m).map (pullbackSteps m (m - r)))

def levelOkB (m : ℕ) : Bool :=
  sRepsOkB m &&
    ((anchorsData m).all fun ku => evenPermB m ku.2) &&
    nodupTabsB (dirtySelf m) &&
    cleanAnchorsB m &&
    mergeOkB m

lemma levelOkB_mk (m : ℕ)
    (h1 : sRepsOkB m = true)
    (h2 : ((anchorsData m).all fun ku => evenPermB m ku.2) = true)
    (h3 : nodupTabsB (dirtySelf m) = true)
    (h4 : ∀ r < m, cleanAtB m r = true)
    (h5 : mergeOkB m = true) : levelOkB m = true := by
  simp only [levelOkB, cleanAnchorsB, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨h1, by simpa [List.all_eq_true] using h2⟩, h3⟩, fun t ht r hr => ?_⟩, h5⟩
  have hc := h4 r hr
  simp only [cleanAtB, allNotMem_eq, Bool.or_eq_true, List.all_eq_true, List.mem_map] at hc
  rcases hc with (h | h) | h
  · simp [h]
  · simp [h]
  · simp [isDirtyB, h _ ⟨t, ht, rfl⟩]

lemma sRepsOkB_spec {m : ℕ} (_hm : 6 ≤ m ∧ m ≤ 14) (h : sRepsOkB m = true) :
    (∀ k < m,
      let sr := (sRepsData m).getD k Tab.id
      let sri := (sRepInvsData m).getD k Tab.id
      evenPermB m sr = true ∧ sr.get (m - 1) = k ∧ (sri.comp sr).eqB Tab.id = true) ∧
    (sRepsData m).getD (m - 1) Tab.id = Tab.id := by
  simp only [sRepsOkB, Bool.and_eq_true, beq_iff_eq, Tab.eqB_iff, List.all_eq_true,
    List.mem_range] at h
  exact ⟨fun k hk => ⟨(h.2 k hk).1.1, (h.2 k hk).1.2, Tab.eqB_iff.mpr (h.2 k hk).2⟩, h.1.2⟩

lemma inH_last_lt {m : ℕ} (hm : 6 ≤ m ∧ m ≤ 14) {p : Alt14} (hp : inH m p) :
    (p.1 ⟨m - 1, by omega⟩).val < m :=
  inH_lt hp (show m - 1 < m by omega)

noncomputable def liftLevelF (m : ℕ) (hm : 6 ≤ m ∧ m ≤ 14) (Fprev : Equiv.Perm (HState (m - 1)))
    (hsr : sRepsOkB m = true) : Equiv.Perm (HState m) :=
  let spec := (sRepsOkB_spec hm hsr).1
  let last : Fin 14 := ⟨m - 1, by omega⟩
  let sAlt : ℕ → Alt14 := fun k => toAlt m ((sRepsData m).getD k Tab.id)
  have hsInH : ∀ k, k < m → inH m (sAlt k) := fun k hk => toAlt_inH (spec k hk).1
  have hsAt : ∀ k, k < m → ((sAlt k).1 last).val = k := fun k hk => by
    rw [toAlt_tabOf (spec k hk).1]; exact (spec k hk).2.1
  have hpull : ∀ (x : HState m), inH (m - 1) ((sAlt (x.1.1.1 last).val)⁻¹ * x.1.1) := by
    intro x i hi
    have hk : (x.1.1.1 last).val < m := inH_last_lt hm x.2
    by_cases him : m ≤ i.val
    · exact inH_mul (inH_inv (hsInH _ hk)) x.2 i him
    · have hieq : i = last := Fin.ext (show i.val = m - 1 by omega)
      rw [hieq]
      apply (sAlt (x.1.1.1 last).val).1.injective
      change (sAlt _).1 ((sAlt _).1.symm (x.1.1.1 last)) = _
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (hsAt _ hk).symm
  have hcoset : ∀ (k : ℕ), k < m → ∀ (q : Alt14), inH (m - 1) q →
      (((sAlt k * q).1 last).val) = k := fun k hk q hq => by
    change ((sAlt k).1 (q.1 last)).val = k
    rw [hq last (show m - 1 ≤ m - 1 from le_rfl), hsAt k hk]
  let fwd : HState m → HState m := fun x =>
    let k := (x.1.1.1 last).val
    let y := Fprev ⟨((sAlt k)⁻¹ * x.1.1, x.1.2), hpull x⟩
    ⟨(sAlt k * y.1.1, y.1.2),
      inH_mul (hsInH k (inH_last_lt hm x.2)) (inH_mono (by omega) y.2)⟩
  let bwd : HState m → HState m := fun x =>
    let k := (x.1.1.1 last).val
    let y := Fprev.symm ⟨((sAlt k)⁻¹ * x.1.1, x.1.2), hpull x⟩
    ⟨(sAlt k * y.1.1, y.1.2),
      inH_mul (hsInH k (inH_last_lt hm x.2)) (inH_mono (by omega) y.2)⟩
  have hround : ∀ (G₁ G₂ : HState (m - 1) → HState (m - 1)),
      (∀ y, G₂ (G₁ y) = y) → ∀ x : HState m,
      let k := (x.1.1.1 last).val
      let y := G₁ ⟨((sAlt k)⁻¹ * x.1.1, x.1.2), hpull x⟩
      let x' : HState m := ⟨(sAlt k * y.1.1, y.1.2),
        inH_mul (hsInH k (inH_last_lt hm x.2)) (inH_mono (by omega) y.2)⟩
      let k' := (x'.1.1.1 last).val
      let y' := G₂ ⟨((sAlt k')⁻¹ * x'.1.1, x'.1.2), hpull x'⟩
      (⟨(sAlt k' * y'.1.1, y'.1.2),
        inH_mul (hsInH k' (inH_last_lt hm x'.2)) (inH_mono (by omega) y'.2)⟩ : HState m) = x := by
    intro G₁ G₂ hG x k y x' k' y'
    have hkk : k' = k := hcoset k (inH_last_lt hm x.2) y.1.1 y.2
    have hsk : sAlt k' = sAlt k := congrArg sAlt hkk
    have harg : (⟨((sAlt k')⁻¹ * x'.1.1, x'.1.2), hpull x'⟩ : HState (m - 1)) = y :=
      Subtype.ext (Prod.ext
        (by change (sAlt k')⁻¹ * (sAlt k * y.1.1) = y.1.1; rw [hsk, inv_mul_cancel_left]) rfl)
    have hy' : y' = ⟨((sAlt k)⁻¹ * x.1.1, x.1.2), hpull x⟩ := by dsimp only [y']; rw [harg, hG]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change sAlt k' * y'.1.1 = x.1.1; rw [hsk, hy']; exact mul_inv_cancel_left (sAlt k) x.1.1
    · change y'.1.2 = x.1.2; rw [hy']
  { toFun := fwd
    invFun := bwd
    left_inv := hround Fprev Fprev.symm Fprev.left_inv
    right_inv := hround Fprev.symm Fprev Fprev.right_inv }

lemma liftLevelF_iterate (m : ℕ) (hm : 6 ≤ m ∧ m ≤ 14) (Fprev : Equiv.Perm (HState (m - 1)))
    (hsr : sRepsOkB m = true) {k : ℕ} (hk : k < m) (y : HState (m - 1)) :
    ∀ n : ℕ,
      let g := toAlt m ((sRepsData m).getD k Tab.id)
      have hg : inH m g := toAlt_inH ((sRepsOkB_spec hm hsr).1 k hk).1
      ((liftLevelF m hm Fprev hsr)^[n])
          ⟨(g * y.1.1, y.1.2), inH_mul hg (inH_mono (by omega) y.2)⟩ =
        let z := (Fprev^[n]) y
        ⟨(g * z.1.1, z.1.2), inH_mul hg (inH_mono (by omega) z.2)⟩
  | 0 => rfl
  | n + 1 => by
    intro g hg
    rw [Function.iterate_succ_apply', liftLevelF_iterate m hm Fprev hsr hk y n]
    set z := (Fprev^[n]) y
    have hkc : ((g * z.1.1).1 ⟨m - 1, by omega⟩).val = k := by
      change (g.1 (z.1.1.1 ⟨m - 1, by omega⟩)).val = k
      rw [z.2 ⟨m - 1, by omega⟩ (show m - 1 ≤ m - 1 from le_rfl),
        toAlt_tabOf ((sRepsOkB_spec hm hsr).1 k hk).1]
      exact ((sRepsOkB_spec hm hsr).1 k hk).2.1
    have hsame :
        toAlt m ((sRepsData m).getD ((g * z.1.1).1 ⟨m - 1, by omega⟩).val Tab.id) = g :=
      congrArg (fun c => toAlt m ((sRepsData m).getD c Tab.id)) hkc
    have happ : ∀ x : HState m,
        let kx := (x.1.1.1 ⟨m - 1, by omega⟩).val
        let gx := toAlt m ((sRepsData m).getD kx Tab.id)
        ∃ (u : HState (m - 1)), u.1 = (gx⁻¹ * x.1.1, x.1.2) ∧
          (liftLevelF m hm Fprev hsr x).1 = (gx * (Fprev u).1.1, (Fprev u).1.2) :=
      fun x => ⟨_, rfl, rfl⟩
    rcases happ ⟨(g * z.1.1, z.1.2), inH_mul hg (inH_mono (by omega) z.2)⟩ with ⟨u, hu, hfu⟩
    have huz : u = z := Subtype.ext (by
      rw [hu]; exact Prod.ext (by dsimp only; rw [hsame, inv_mul_cancel_left]) rfl)
    apply Subtype.ext; rw [hfu, huz]
    exact Prod.ext
      (by dsimp only; rw [hsame, Function.iterate_succ_apply' Fprev])
      (by dsimp only; rw [Function.iterate_succ_apply' Fprev])

def blockSet (m : ℕ) (B : List ℕ) : Set (HState m) :=
  {x | initIdB m (tabOfAlt x.1.1) ∈ B}

def IsPartition (n : ℕ) (parts : List (List ℕ)) : Prop :=
  (∀ c < n, ∃ B ∈ parts, c ∈ B) ∧
  (∀ B ∈ parts, ∀ c ∈ B, c < n) ∧
  parts.Pairwise (fun B₁ B₂ => ∀ c, c ∈ B₁ → c ∈ B₂ → False)

lemma findBlk_spec {parts : List (List ℕ)} {cid : ℕ}
    (hex : ∃ B ∈ parts, cid ∈ B)
    (hpw : parts.Pairwise (fun B₁ B₂ => ∀ c, c ∈ B₁ → c ∈ B₂ → False)) :
    findBlk parts cid < parts.length ∧ cid ∈ parts.getD (findBlk parts cid) [] := by
  induction parts with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons b rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨_, hpw'⟩
    simp only [findBlk]
    by_cases hb : b.any (· == cid) = true
    · simp only [hb, ↓reduceIte, List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero, true_and]
      rcases List.any_eq_true.mp hb with ⟨x, hx, hxc⟩
      rwa [beq_iff_eq.mp hxc] at hx
    · have hnb : cid ∉ b := fun hc => hb (List.any_eq_true.mpr ⟨cid, hc, beq_self_eq_true cid⟩)
      rcases hex with ⟨B, hB, hcB⟩
      rcases List.mem_cons.mp hB with rfl | hBr
      · exact False.elim (hnb hcB)
      · rcases ih ⟨B, hBr, hcB⟩ hpw' with ⟨hlt, hmem⟩
        simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact ⟨by omega, by simpa [Nat.add_comm 1] using hmem⟩

lemma mem_removeIdxs {ts : List ℕ} :
    ∀ (off : ℕ) (ps : List (List ℕ)) (B : List ℕ),
      B ∈ removeIdxs ts off ps ↔
        ∃ i < ps.length, off + i ∉ ts ∧ ps.getD i [] = B
  | _, [], _ => by simp [removeIdxs]
  | off, b :: rest, B => by
    have hany : ∀ x : ℕ, ts.any (· == x) = true ↔ x ∈ ts := fun x => by
      simp [List.any_eq_true, beq_iff_eq]
    simp only [removeIdxs]
    by_cases h0 : ts.any (· == off) = true
    · rw [if_pos h0, mem_removeIdxs (off + 1) rest B]
      have hin : off ∈ ts := (hany off).mp h0
      refine ⟨fun ⟨i, hi, hni, hget⟩ => ⟨i + 1, by simp [hi], by
        rwa [show off + (i + 1) = off + 1 + i by omega], by simpa using hget⟩, ?_⟩
      rintro ⟨_ | i, hi, hni, hget⟩
      · exact False.elim (hni (by simpa using hin))
      · exact ⟨i, by simp at hi; omega, by
          rwa [show off + 1 + i = off + (i + 1) by omega], by simpa using hget⟩
    · rw [if_neg h0, List.mem_cons, mem_removeIdxs (off + 1) rest B]
      have hnin : off ∉ ts := fun h => h0 ((hany off).mpr h)
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, hi, hni, hget⟩)
        · exact ⟨0, by simp, by simpa using hnin, by simp⟩
        · exact ⟨i + 1, by simp [hi], by
            rwa [show off + (i + 1) = off + 1 + i by omega], by simpa using hget⟩
      · rintro ⟨_ | i, hi, hni, hget⟩
        · exact Or.inl (by simpa using hget.symm)
        · exact Or.inr ⟨i, by simp at hi; omega, by
            rwa [show off + 1 + i = off + (i + 1) by omega], by simpa using hget⟩

lemma getD_mem_of_lt {ps : List (List ℕ)} {i : ℕ} (hi : i < ps.length) :
    ps.getD i [] ∈ ps := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ i => exact List.mem_cons_of_mem b (ih (by simp at hi; omega))

lemma pairwise_getD_disj {ps : List (List ℕ)}
    (hpw : ps.Pairwise (fun B₁ B₂ => ∀ c, c ∈ B₁ → c ∈ B₂ → False))
    {i j : ℕ} (hi : i < ps.length) (hj : j < ps.length) (hij : i ≠ j) :
    ∀ c, c ∈ ps.getD i [] → c ∈ ps.getD j [] → False := by
  induction ps generalizing i j with
  | nil => simp at hi
  | cons b rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hrest⟩
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hhead _ (getD_mem_of_lt (by simp at hj; omega))
    · exact fun c h1 h2 => hhead _ (getD_mem_of_lt (by simp at hi; omega)) c h2 h1
    · exact ih hrest (by simp at hi; omega) (by simp at hj; omega) (by omega)

lemma distinctLtB_spec {n : ℕ} :
    ∀ {ts : List ℕ}, distinctLtB n ts = true → (∀ i ∈ ts, i < n) ∧ ts.Nodup
  | [], _ => ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩
  | x :: rest, h => by
    simp only [distinctLtB, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq] at h
    rcases distinctLtB_spec h.2 with ⟨hlt, hnd⟩
    refine ⟨fun i hi => ?_, List.Nodup.cons (fun hx => h.1.2 ⟨x, hx, rfl⟩) hnd⟩
    rcases List.mem_cons.mp hi with rfl | hir
    · exact h.1.1
    · exact hlt i hir

lemma removeIdxs_pairwise {ts : List ℕ} :
    ∀ (off : ℕ) (ps : List (List ℕ)),
      ps.Pairwise (fun B₁ B₂ => ∀ c, c ∈ B₁ → c ∈ B₂ → False) →
      (removeIdxs ts off ps).Pairwise (fun B₁ B₂ => ∀ c, c ∈ B₁ → c ∈ B₂ → False)
  | _, [], _ => List.Pairwise.nil
  | off, b :: rest, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hrest⟩
    simp only [removeIdxs]
    split_ifs
    · exact removeIdxs_pairwise (off + 1) rest hrest
    · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, removeIdxs_pairwise (off + 1) rest hrest⟩
      rcases (mem_removeIdxs (off + 1) rest B).mp hB with ⟨i, hi, _, rfl⟩
      exact hhead _ (getD_mem_of_lt hi)

lemma partition_merge {n : ℕ} {parts : List (List ℕ)} {ts : List ℕ}
    (hpart : IsPartition n parts) (hd : distinctLtB parts.length ts = true) :
    IsPartition n (removeIdxs ts 0 parts ++ [ts.flatMap fun i => parts.getD i []]) := by
  rcases distinctLtB_spec hd with ⟨hlt, _⟩
  rcases hpart with ⟨hcov, hbound, hpw⟩
  set merged := ts.flatMap fun i => parts.getD i []
  have hcov' : ∀ c < n, ∃ B ∈ removeIdxs ts 0 parts ++ [merged], c ∈ B := by
    intro c hc
    have ⟨i, hi, hci⟩ : ∃ i < parts.length, c ∈ parts.getD i [] := by
      rcases hcov c hc with ⟨B, hB, hcB⟩
      rcases List.mem_iff_getElem.mp hB with ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simpa [List.getD, hi] using hcB⟩
    by_cases hits : i ∈ ts
    · exact ⟨merged, by simp, List.mem_flatMap.mpr ⟨i, hits, hci⟩⟩
    · exact ⟨parts.getD i [], List.mem_append_left _
        ((mem_removeIdxs 0 parts _).mpr ⟨i, hi, by simpa using hits, rfl⟩), hci⟩
  have hbound' : ∀ B ∈ removeIdxs ts 0 parts ++ [merged], ∀ c ∈ B, c < n := by
    intro B hB c hc
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · rcases (mem_removeIdxs 0 parts B).mp hB with ⟨i, hi, _, rfl⟩
      exact hbound _ (getD_mem_of_lt hi) c hc
    · rcases List.mem_flatMap.mp hc with ⟨i, hi, hci⟩
      exact hbound _ (getD_mem_of_lt (hlt i hi)) c hci
  have hpw' : (removeIdxs ts 0 parts ++ [merged]).Pairwise
      (fun B₁ B₂ => ∀ c, c ∈ B₁ → c ∈ B₂ → False) := by
    rw [List.pairwise_append]
    refine ⟨removeIdxs_pairwise 0 parts hpw, List.pairwise_singleton _ _, ?_⟩
    intro B₁ hB₁ B₂ hB₂ c hc₁ hc₂
    rw [List.mem_singleton] at hB₂; subst hB₂
    rcases (mem_removeIdxs 0 parts B₁).mp hB₁ with ⟨i, hi, hni, rfl⟩
    rcases List.mem_flatMap.mp hc₂ with ⟨j, hj, hcj⟩
    have hij : i ≠ j := fun h => hni (by simpa [h] using hj)
    exact pairwise_getD_disj hpw hi (hlt j hj) hij c hc₁ hcj
  exact ⟨hcov', hbound', hpw'⟩

noncomputable def foldDouble (m : ℕ) (hm : 6 ≤ m ∧ m ≤ 14) (ans : List (ℕ × Tab))
    (F₀ : Equiv.Perm (HState m)) : Equiv.Perm (HState m) :=
  have hm' : 5 ≤ m ∧ m ≤ 14 := ⟨by omega, hm.2⟩
  ans.foldl (fun F ku =>
    if hu : evenPermB m ku.2 = true then
      doubleSplice F (v2H m m hm' le_rfl (toAlt m ku.2) (toAlt_inH hu))
        (v3H m m hm' le_rfl (toAlt m ku.2) (toAlt_inH hu))
    else F) F₀

lemma vec3_spec {x0 x1 x2 : ℕ} (hnd : [x0, x1, x2].Nodup) :
    (∀ c : Fin 3, (![x0, x1, x2] : Fin 3 → ℕ) c ∈ [x0, x1, x2]) ∧
    (∀ i, i ∈ [x0, x1, x2] ↔ ∃ c : Fin 3, (![x0, x1, x2] : Fin 3 → ℕ) c = i) ∧
    (∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
      (![x0, x1, x2] : Fin 3 → ℕ) c₁ ≠ (![x0, x1, x2] : Fin 3 → ℕ) c₂) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02⟩, h12, _⟩
  refine ⟨fun c => by fin_cases c <;> simp, fun i => ?_, fun c₁ c₂ hne => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
      fun ⟨c, hc⟩ => by fin_cases c <;> simp [← hc]⟩
  · fin_cases c₁ <;> fin_cases c₂
    exacts [absurd rfl hne, h01, h02, Ne.symm h01, absurd rfl hne, h12,
      Ne.symm h02, Ne.symm h12, absurd rfl hne]

lemma vec5_spec {x0 x1 x2 x3 x4 : ℕ} (hnd : [x0, x1, x2, x3, x4].Nodup) :
    (∀ c : Fin 5, (![x0, x1, x2, x3, x4] : Fin 5 → ℕ) c ∈ [x0, x1, x2, x3, x4]) ∧
    (∀ i, i ∈ [x0, x1, x2, x3, x4] ↔ ∃ c : Fin 5, (![x0, x1, x2, x3, x4] : Fin 5 → ℕ) c = i) ∧
    (∀ c₁ c₂ : Fin 5, c₁ ≠ c₂ →
      (![x0, x1, x2, x3, x4] : Fin 5 → ℕ) c₁ ≠ (![x0, x1, x2, x3, x4] : Fin 5 → ℕ) c₂) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  refine ⟨fun c => by fin_cases c <;> simp, fun i => ?_, fun c₁ c₂ hne => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl)
              exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩],
      fun ⟨c, hc⟩ => by fin_cases c <;> simp [← hc]⟩
  · fin_cases c₁ <;> fin_cases c₂
    exacts [absurd rfl hne, h01, h02, h03, h04,
      Ne.symm h01, absurd rfl hne, h12, h13, h14,
      Ne.symm h02, Ne.symm h12, absurd rfl hne, h23, h24,
      Ne.symm h03, Ne.symm h13, Ne.symm h23, absurd rfl hne, h34,
      Ne.symm h04, Ne.symm h14, Ne.symm h24, Ne.symm h34, absurd rfl hne]

lemma mergeStep_sound {m : ℕ} {F : Equiv.Perm (HState m)} {a b : Fin 6 → HState m}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hbr : ∀ j : Fin 6, HasBridge F a b j)
    {parts parts' : List (List ℕ)} (hpart : IsPartition (numInit m) parts)
    (hcyc : ∀ B ∈ parts, SingleCycleOn F (blockSet m B))
    {kind : ℕ} {u : Tab}
    (hcf : ∀ j : Fin 6,
      a j ∈ blockSet m (parts.getD (findBlk parts (initIdB m (u.comp (eTab m j)))) []))
    (hcfb : ∀ j : Fin 6, ∀ B : List ℕ, a j ∈ blockSet m B ↔ b j ∈ blockSet m B)
    (hms : mergeStep m parts (kind, u) = some parts') :
    IsPartition (numInit m) parts' ∧
      ∀ B ∈ parts', SingleCycleOn (doubleSplice F a b) (blockSet m B) := by
  classical
  let cf : Fin 6 → ℕ := fun j => findBlk parts (initIdB m (u.comp (eTab m j)))
  have hcf' : ∀ j : Fin 6, a j ∈ blockSet m (parts.getD (cf j) []) := hcf
  have hpres : ∀ (ts : List ℕ), distinctLtB parts.length ts = true →
      (∀ j : Fin 6, cf j ∈ ts) →
      ∀ B ∈ removeIdxs ts 0 parts, SingleCycleOn (doubleSplice F a b) (blockSet m B) := by
    intro ts hd hts B hB
    rcases distinctLtB_spec hd with ⟨hlt_ts, _⟩
    rcases (mem_removeIdxs 0 parts B).mp hB with ⟨i, hi, hni, rfl⟩
    have hnotS : ∀ j : Fin 6, a j ∉ blockSet m (parts.getD i []) := fun j hj =>
      pairwise_getD_disj hpart.2.2 hi (hlt_ts _ (hts j))
        (fun h => hni (by simpa [h] using hts j)) _ hj (hcf' j)
    have hnotSb : ∀ j : Fin 6, b j ∉ blockSet m (parts.getD i []) := fun j hj =>
      hnotS j ((hcfb j _).mpr hj)
    exact singleCycleOn_preserved ha_inj hb_inj hab
      (hcyc _ (getD_mem_of_lt hi)) hnotS hnotSb
  have hunion_eq : ∀ {n : ℕ} (f : Fin n → ℕ) (ts : List ℕ),
      (∀ i, i ∈ ts ↔ ∃ c : Fin n, f c = i) →
      (⋃ c : Fin n, blockSet m (parts.getD (f c) [])) =
        blockSet m (ts.flatMap fun i => parts.getD i []) := by
    intro n f ts hiff
    ext x
    simp only [Set.mem_iUnion, blockSet, List.mem_flatMap]
    exact ⟨fun ⟨c, hc⟩ => ⟨f c, (hiff (f c)).mpr ⟨c, rfl⟩, hc⟩,
      fun ⟨i, hi, hc⟩ => let ⟨c, hc'⟩ := (hiff i).mp hi; ⟨c, hc'.symm ▸ hc⟩⟩
  change (if kind == 0 then _ else if kind == 1 then _ else if kind == 2 then _ else none) =
    some parts' at hms
  by_cases hk0 : kind = 0
  · subst hk0; simp only [beq_self_eq_true, ↓reduceIte] at hms
    split_ifs at hms with hcond
    simp only [Option.some.injEq] at hms; subst hms
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨hc1, hc3⟩, hc5⟩, hd⟩
    change cf 1 = cf 0 at hc1; change cf 3 = cf 2 at hc3; change cf 5 = cf 4 at hc5
    change distinctLtB parts.length [cf 0, cf 2, cf 4] = true at hd
    rcases distinctLtB_spec hd with ⟨hlt_ts, hnd_ts⟩
    rcases vec3_spec hnd_ts with ⟨hv_mem, hv_iff, hv_inj⟩
    refine ⟨partition_merge hpart hd, fun B hB => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · refine hpres [cf 0, cf 2, cf 4] hd (fun j => ?_) B hB
      fin_cases j <;> simp [hc1, hc3, hc5]
    · rw [← hunion_eq ![cf 0, cf 2, cf 4] [cf 0, cf 2, cf 4] hv_iff]
      refine doubleSplice_three
        (fun c => blockSet m (parts.getD ((![cf 0, cf 2, cf 4] : Fin 3 → ℕ) c) []))
        ha_inj hb_inj hab
        (fun c => hcyc _ (getD_mem_of_lt (hlt_ts _ (hv_mem c))))
        (fun c₁ c₂ hne => Set.disjoint_left.mpr fun _ hx₁ hx₂ =>
          pairwise_getD_disj hpart.2.2 (hlt_ts _ (hv_mem c₁)) (hlt_ts _ (hv_mem c₂))
            (hv_inj c₁ c₂ hne) _ hx₁ hx₂)
        (fun j => ?_) hbr
      fin_cases j
      exacts [hcf' 0, hc1 ▸ hcf' 1, hcf' 2, hc3 ▸ hcf' 3, hcf' 4, hc5 ▸ hcf' 5]
  · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hms
    by_cases hk1 : kind = 1
    · subst hk1; simp only [beq_self_eq_true, ↓reduceIte] at hms
      split_ifs at hms with hcond
      simp only [Option.some.injEq] at hms; subst hms
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hc5, hd⟩
      change cf 5 = cf 4 at hc5
      change distinctLtB parts.length [cf 0, cf 1, cf 2, cf 3, cf 4] = true at hd
      rcases distinctLtB_spec hd with ⟨hlt_ts, hnd_ts⟩
      rcases vec5_spec hnd_ts with ⟨hv_mem, hv_iff, hv_inj⟩
      refine ⟨partition_merge hpart hd, fun B hB => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · refine hpres [cf 0, cf 1, cf 2, cf 3, cf 4] hd (fun j => ?_) B hB
        fin_cases j <;> simp [hc5]
      · rw [← hunion_eq ![cf 0, cf 1, cf 2, cf 3, cf 4] [cf 0, cf 1, cf 2, cf 3, cf 4] hv_iff]
        refine doubleSplice_five
          (fun c => blockSet m (parts.getD ((![cf 0, cf 1, cf 2, cf 3, cf 4] : Fin 5 → ℕ) c) []))
          ![0, 1, 2, 3, 4, 4] (Or.inl rfl) ha_inj hb_inj hab
          (fun c => hcyc _ (getD_mem_of_lt (hlt_ts _ (hv_mem c))))
          (fun c₁ c₂ hne => Set.disjoint_left.mpr fun _ hx₁ hx₂ =>
            pairwise_getD_disj hpart.2.2 (hlt_ts _ (hv_mem c₁)) (hlt_ts _ (hv_mem c₂))
              (hv_inj c₁ c₂ hne) _ hx₁ hx₂)
          (fun j => ?_) hbr
        fin_cases j
        exacts [hcf' 0, hcf' 1, hcf' 2, hcf' 3, hcf' 4, hc5 ▸ hcf' 5]
    · simp only [beq_false_of_ne hk1, Bool.false_eq_true, ↓reduceIte] at hms
      by_cases hk2 : kind = 2
      · subst hk2; simp only [beq_self_eq_true, ↓reduceIte] at hms
        split_ifs at hms with hcond
        simp only [Option.some.injEq] at hms; subst hms
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hc2, hd⟩
        change cf 2 = cf 1 at hc2
        change distinctLtB parts.length [cf 0, cf 3, cf 4, cf 5, cf 1] = true at hd
        rcases distinctLtB_spec hd with ⟨hlt_ts, hnd_ts⟩
        rcases vec5_spec hnd_ts with ⟨hv_mem, hv_iff, hv_inj⟩
        refine ⟨partition_merge hpart hd, fun B hB => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · refine hpres [cf 0, cf 3, cf 4, cf 5, cf 1] hd (fun j => ?_) B hB
          fin_cases j <;> simp [hc2]
        · rw [← hunion_eq ![cf 0, cf 3, cf 4, cf 5, cf 1] [cf 0, cf 3, cf 4, cf 5, cf 1] hv_iff]
          refine doubleSplice_five
            (fun c => blockSet m (parts.getD ((![cf 0, cf 3, cf 4, cf 5, cf 1] : Fin 5 → ℕ) c) []))
            ![0, 4, 4, 1, 2, 3] (Or.inr rfl) ha_inj hb_inj hab
            (fun c => hcyc _ (getD_mem_of_lt (hlt_ts _ (hv_mem c))))
            (fun c₁ c₂ hne => Set.disjoint_left.mpr fun _ hx₁ hx₂ =>
              pairwise_getD_disj hpart.2.2 (hlt_ts _ (hv_mem c₁)) (hlt_ts _ (hv_mem c₂))
                (hv_inj c₁ c₂ hne) _ hx₁ hx₂)
            (fun j => ?_) hbr
          fin_cases j
          exacts [hcf' 0, hcf' 1, hc2 ▸ hcf' 2, hcf' 3, hcf' 4, hcf' 5]
      · simp [beq_false_of_ne hk2] at hms

lemma buildNextLevel_spec (m : ℕ) (hm : 6 ≤ m ∧ m ≤ 14)
    (prev : LevelPkg (m - 1) ⟨by omega, by omega⟩)
    (hsr : sRepsOkB m = true) (hok : levelOkB m = true) :
    let Fm := foldDouble m hm (anchorsData m) (liftLevelF m hm prev.F hsr)
    (∀ x : HState m, puzzleGraph.Adj (param x.1) (param (Fm x).1)) ∧
    (∀ x : HState m, ¬ isUsedSlot m x.1.2 → Fm x = step0H m x) ∧
    (∀ (r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14), r ≤ m →
      ∀ (x : HState m) (t : Tab), TabOf x.1.1 t → isDirtyB m r t = false →
        ∀ j : Fin 6, x.1.2 = s3Slot r hr j → Fm x = step0H m x) ∧
    (if m = 5 then SingleCycleOn Fm Set.univ
     else SingleCycleOn Fm (minusSet m) ∧ SingleCycleOn Fm (plusSet m)) := by
  classical
  have hm' : 5 ≤ m ∧ m ≤ 14 := ⟨by omega, hm.2⟩
  have hm1 : 5 ≤ m - 1 ∧ m - 1 ≤ 14 := ⟨by omega, by omega⟩
  have hok' := hok
  simp only [levelOkB, Bool.and_eq_true, List.all_eq_true] at hok'
  rcases hok' with ⟨⟨⟨⟨_, hans_ev⟩, hnd_b⟩, hclean_b⟩, hmerge_b⟩
  have hnd_all : (dirtySelf m).Nodup := nodup_of_nodupTabsB hnd_b
  have hds : dirtySelf m = expand6 m ((anchorsData m).map Prod.snd) := by
    rw [dirtySelf, if_neg (by simp; omega)]
  rcases sRepsOkB_spec hm hsr with ⟨hspec, hlast⟩
  set F₀ := liftLevelF m hm prev.F hsr
  have hF₀_def : ∀ x : HState m,
      let k := (x.1.1.1 ⟨m - 1, by omega⟩).val
      let g := toAlt m ((sRepsData m).getD k Tab.id)
      ∃ (y : HState (m - 1)), y.1.1 = g⁻¹ * x.1.1 ∧ y.1.2 = x.1.2 ∧
        (F₀ x).1 = (g * (prev.F y).1.1, (prev.F y).1.2) := by
    intro x k g
    have hk : k < m := inH_last_lt hm x.2
    exact ⟨⟨(g⁻¹ * x.1.1, x.1.2), by
      intro i hi
      by_cases him : m ≤ i.val
      · exact inH_mul (inH_inv (toAlt_inH (hspec k hk).1)) x.2 i him
      · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (show i.val = m - 1 by omega)
        rw [hieq]
        apply g.1.injective
        change g.1 (g.1.symm (x.1.1.1 ⟨m - 1, by omega⟩)) = _
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (by rw [toAlt_tabOf (hspec k hk).1]; exact (hspec k hk).2.1.symm)⟩,
      rfl, rfl, rfl⟩
  have hadj₀ : ∀ x : HState m, puzzleGraph.Adj (param x.1) (param (F₀ x).1) := by
    intro x
    rcases hF₀_def x with ⟨y, hy1, hy2, hfx⟩
    set k := (x.1.1.1 ⟨m - 1, by omega⟩).val
    set g := toAlt m ((sRepsData m).getD k Tab.id)
    have hpx : param x.1 = liftConfig g * param y.1 := by
      have hx1 : x.1.1 = g * y.1.1 := by rw [hy1, mul_inv_cancel_left]
      simp [param, hx1, hy2, liftConfig_mul, mul_assoc]
    have hpf : param (F₀ x).1 = liftConfig g * param (prev.F y).1 := by
      simp [hfx, param, liftConfig_mul, mul_assoc]
    rw [hpx, hpf]
    exact adj_left_mul (liftConfig_blank g) (prev.hadj y)
  have hslot₀ : ∀ x : HState m, ¬ isUsedSlot (m - 1) x.1.2 → F₀ x = step0H m x := by
    intro x hx
    rcases hF₀_def x with ⟨y, hy1, hy2, hfx⟩
    have hpy : prev.F y = step0H (m - 1) y := prev.hslot y (hy2.symm ▸ hx)
    apply Subtype.ext
    rw [hfx, hpy, step0H_val, step0H_val]
    exact Prod.ext (by dsimp; rw [hy1, mul_inv_cancel_left]) (by dsimp; rw [hy2])
  have hq3₀ : ∀ (r : ℕ) (hr : 5 ≤ r ∧ r ≤ 14), r ≤ m - 1 →
      ∀ (x : HState m) (t : Tab), TabOf x.1.1 t → isDirtyB m r t = false →
      ∀ j : Fin 6, x.1.2 = s3Slot r hr j → F₀ x = step0H m x := by
    intro r hr hrm x t ht hclean j hxs
    rcases hF₀_def x with ⟨y, hy1, hy2, hfx⟩
    set k := (x.1.1.1 ⟨m - 1, by omega⟩).val
    have hk : k < m := inH_last_lt hm x.2
    have hkt : t.get (m - 1) = k := (ht ⟨m - 1, by omega⟩).symm
    have hyt : TabOf y.1.1 (((sRepInvsData m).getD k Tab.id).comp t) := by
      rw [hy1]
      exact tabOf_mul (tabOf_inv (toAlt_tabOf (hspec k hk).1) (hspec k hk).2.2) ht
    rw [isDirtyB_step (by omega), hkt] at hclean
    have hpy : prev.F y = step0H (m - 1) y :=
      prev.hq3 r hr hrm y _ hyt hclean j (hy2.trans hxs)
    apply Subtype.ext
    rw [hfx, hpy, step0H_val, step0H_val]
    exact Prod.ext (by dsimp; rw [hy1, mul_inv_cancel_left]) (by dsimp; rw [hy2])
  have hinit_lt : ∀ x : HState m, initIdB m (tabOfAlt x.1.1) < numInit m := by
    intro x
    have hk : (tabOfAlt x.1.1).get (m - 1) < m := by
      rw [← tabOf_tabOfAlt x.1.1 ⟨m - 1, by omega⟩]; exact inH_last_lt hm x.2
    simp only [initIdB, numInit]
    by_cases hm6 : m = 6
    · subst hm6; simpa using hk
    · have hmb : (m == 6) = false := beq_false_of_ne hm6
      simp only [hmb, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  have hinit_minus : blockSet m [minusId m] = minusSet m := by
    ext x
    simp only [blockSet, List.mem_singleton, minusSet, initIdB, minusId]
    have ht := tabOf_tabOfAlt x.1.1
    have hkt : (tabOfAlt x.1.1).get (m - 1) = (x.1.1.1 ⟨m - 1, by omega⟩).val :=
      (ht ⟨m - 1, by omega⟩).symm
    by_cases hm6 : m = 6
    · subst hm6
      change (tabOfAlt x.1.1).get 5 = 5 ↔ ∀ i : Fin 14, 5 ≤ i.val → x.1.1.1 i = i
      rw [hkt]
      refine ⟨fun h i hi => ?_, fun h => congrArg Fin.val (h 5 (by omega))⟩
      by_cases hi6 : 6 ≤ i.val
      · exact x.2 i hi6
      · have : i = 5 := Fin.ext (by omega)
        subst this; exact Fin.ext h
    · have hmb : (m == 6) = false := beq_false_of_ne hm6
      simp only [hmb, Bool.false_eq_true, ↓reduceIte]
      change (2 * (tabOfAlt x.1.1).get (m - 1) +
        if (((sRepInvsData m).getD ((tabOfAlt x.1.1).get (m - 1)) Tab.id).comp
          (tabOfAlt x.1.1)).inA5B = true then 0 else 1) = 2 * (m - 1) ↔ inH 5 x.1.1
      rw [hkt]
      set k := (x.1.1.1 ⟨m - 1, by omega⟩).val
      have hk : k < m := inH_last_lt hm x.2
      have hq : TabOf ((toAlt m ((sRepsData m).getD k Tab.id))⁻¹ * x.1.1)
          (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)) :=
        tabOf_mul (tabOf_inv (toAlt_tabOf (hspec k hk).1) (hspec k hk).2.2) ht
      have hlast_one : toAlt m ((sRepsData m).getD (m - 1) Tab.id) = 1 :=
        eq_of_tabOf (fun i => (toAlt_tabOf (hspec (m - 1) (by omega)).1 i).trans
          (congrArg (fun w : Tab => w.get i.val) hlast)) tabOf_one
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hkm : k = m - 1 := by split_ifs at h <;> omega
        have hin5 : (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B = true := by
          by_cases hb : (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B = true
          · exact hb
          · rw [if_neg hb] at h; omega
        have h1 : inH 5 ((toAlt m ((sRepsData m).getD k Tab.id))⁻¹ * x.1.1) :=
          (inH5_iff_inA5B hq).mpr hin5
        rwa [hkm, hlast_one, inv_one, one_mul] at h1
      · have hkm : k = m - 1 :=
          congrArg Fin.val (h ⟨m - 1, by omega⟩ (show 5 ≤ m - 1 by omega))
        have h1 : inH 5 ((toAlt m ((sRepsData m).getD k Tab.id))⁻¹ * x.1.1) := by
          rwa [hkm, hlast_one, inv_one, one_mul]
        rw [if_pos ((inH5_iff_inA5B hq).mp h1), hkm, add_zero]
  have hcyc₀ : ∀ c < numInit m, SingleCycleOn F₀ (blockSet m [c]) := by
    intro c hc
    have hcos_mem : ∀ (k : ℕ) (hk : k < m) (S : Set (HState (m - 1)))
        (hS : SingleCycleOn prev.F S),
        let g := toAlt m ((sRepsData m).getD k Tab.id)
        SingleCycleOn F₀ {x : HState m | (x.1.1.1 ⟨m - 1, by omega⟩).val = k ∧
          ∃ y ∈ S, x.1 = (g * y.1.1, y.1.2)} := by
      intro k hk S hS g
      have hg : inH m g := toAlt_inH (hspec k hk).1
      set T : Set (HState m) := {x | (x.1.1.1 ⟨m - 1, by omega⟩).val = k ∧
        ∃ y ∈ S, x.1 = (g * y.1.1, y.1.2)}
      have hmk : ∀ y : HState (m - 1),
          ((g * y.1.1).1 ⟨m - 1, by omega⟩).val = k := fun y => by
        change (g.1 (y.1.1.1 ⟨m - 1, by omega⟩)).val = k
        rw [y.2 ⟨m - 1, by omega⟩ (show m - 1 ≤ m - 1 from le_rfl),
          toAlt_tabOf (hspec k hk).1]
        exact (hspec k hk).2.1
      refine ⟨fun x => ?_, ?_⟩
      · rcases hF₀_def x with ⟨y, hy1, hy2, hfx⟩
        have hfxk : ((F₀ x).1.1.1 ⟨m - 1, by omega⟩).val = (x.1.1.1 ⟨m - 1, by omega⟩).val := by
          have hk' : (x.1.1.1 ⟨m - 1, by omega⟩).val < m := inH_last_lt hm x.2
          have h1 : (F₀ x).1.1 =
              toAlt m ((sRepsData m).getD (x.1.1.1 ⟨m - 1, by omega⟩).val Tab.id) *
              (prev.F y).1.1 := congrArg Prod.fst hfx
          rw [h1]; change ((toAlt m _).1 ((prev.F y).1.1.1 ⟨m - 1, by omega⟩)).val = _
          rw [(prev.F y).2 ⟨m - 1, by omega⟩ (show m - 1 ≤ m - 1 from le_rfl),
            toAlt_tabOf (hspec _ hk').1]
          exact (hspec _ hk').2.1
        refine ⟨?_, ?_⟩
        · rintro ⟨hxk, y', hy'S, hxy'⟩
          have hxy2 : x.1.2 = y'.1.2 := (Prod.ext_iff.mp hxy').2
          have hyy' : y = y' := Subtype.ext (Prod.ext
            (by rw [hy1, hxk, (Prod.ext_iff.mp hxy').1, inv_mul_cancel_left])
            (hy2.trans hxy2))
          subst hyy'
          exact ⟨hfxk.trans hxk, prev.F y, (hS.1 y).mp hy'S, by rwa [hxk] at hfx⟩
        · rintro ⟨hfk, z, hzS, hfz⟩
          have hxk : (x.1.1.1 ⟨m - 1, by omega⟩).val = k := hfxk.symm.trans hfk
          have hfx2 : (F₀ x).1.2 = (prev.F y).1.2 := (Prod.ext_iff.mp hfx).2
          have hfz2 : (F₀ x).1.2 = z.1.2 := (Prod.ext_iff.mp hfz).2
          have hzy : prev.F y = z := Subtype.ext (Prod.ext
            (mul_left_cancel (a := g) (by
              have he := (Prod.ext_iff.mp hfx).1.symm.trans (Prod.ext_iff.mp hfz).1
              rwa [hxk] at he))
            (hfx2.symm.trans hfz2))
          exact ⟨hxk, y, (hS.1 y).mpr (hzy ▸ hzS),
            Prod.ext (by rw [hy1, hxk, mul_inv_cancel_left]) hy2.symm⟩
      · rintro x₁ ⟨_, y₁, hy₁, hx₁⟩ x₂ ⟨_, y₂, hy₂, hx₂⟩
        rcases exists_pos_iterate_of_sameCycle (hS.2 y₁ hy₁ y₂ hy₂) with ⟨n, _, hny⟩
        refine sameCycle_of_iterate (n := n) ?_
        have he1 : x₁ = ⟨(g * y₁.1.1, y₁.1.2), inH_mul hg (inH_mono (by omega) y₁.2)⟩ :=
          Subtype.ext hx₁
        rw [he1, liftLevelF_iterate m hm prev.F hsr hk y₁ n]
        exact Subtype.ext (by dsimp; rw [hny, hx₂])
    have hpcyc := prev.hcyc
    by_cases hm6 : m = 6
    · subst hm6
      simp only [Nat.add_one_sub_one, ↓reduceIte] at hpcyc
      have hcm : c < 6 := by simpa [numInit] using hc
      convert hcos_mem c hcm Set.univ hpcyc using 1
      ext x
      simp only [blockSet, List.mem_singleton, initIdB, beq_self_eq_true, ↓reduceIte,
        Set.mem_univ, true_and]
      have hkt : (tabOfAlt x.1.1).get 5 = (x.1.1.1 5).val := (tabOf_tabOfAlt x.1.1 5).symm
      change (tabOfAlt x.1.1).get 5 = c ↔
        (x.1.1.1 5).val = c ∧
          ∃ y : HState 5, x.1 = (toAlt 6 ((sRepsData 6).getD c Tab.id) * y.1.1, y.1.2)
      rw [hkt]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      rcases hF₀_def x with ⟨y, hy1, hy2, _⟩
      have h5 : (x.1.1.1 ⟨6 - 1, by omega⟩).val = c := h
      exact ⟨y, Prod.ext (by rw [hy1, h5, mul_inv_cancel_left]) hy2.symm⟩
    · have hmb : (m == 6) = false := beq_false_of_ne hm6
      have hm1ne : m - 1 ≠ 5 := by omega
      rw [if_neg hm1ne] at hpcyc
      have hcm : c < 2 * m := by simpa [numInit, hmb] using hc
      let k := c / 2
      have hk : k < m := by omega
      let S : Set (HState (m - 1)) := if c % 2 = 0 then minusSet (m - 1) else plusSet (m - 1)
      have hS : SingleCycleOn prev.F S := by dsimp [S]; split_ifs; exacts [hpcyc.1, hpcyc.2]
      convert hcos_mem k hk S hS using 1
      ext x
      simp only [blockSet, List.mem_singleton, initIdB, hmb, Bool.false_eq_true, ↓reduceIte]
      have ht := tabOf_tabOfAlt x.1.1
      have hkt : (tabOfAlt x.1.1).get (m - 1) = (x.1.1.1 ⟨m - 1, by omega⟩).val :=
        (ht ⟨m - 1, by omega⟩).symm
      change (2 * (tabOfAlt x.1.1).get (m - 1) +
        if (((sRepInvsData m).getD ((tabOfAlt x.1.1).get (m - 1)) Tab.id).comp
          (tabOfAlt x.1.1)).inA5B = true then 0 else 1) = c ↔
        (x.1.1.1 ⟨m - 1, by omega⟩).val = k ∧
          ∃ y ∈ S, x.1 = (toAlt m ((sRepsData m).getD k Tab.id) * y.1.1, y.1.2)
      rw [hkt]
      set g := toAlt m ((sRepsData m).getD k Tab.id)
      refine ⟨fun h => ?_, ?_⟩
      · have hxk : (x.1.1.1 ⟨m - 1, by omega⟩).val = k := by split_ifs at h <;> omega
        rcases hF₀_def x with ⟨y, hy1, hy2, _⟩
        have hyt : TabOf y.1.1 (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)) := by
          rw [hy1, hxk]
          exact tabOf_mul (tabOf_inv (toAlt_tabOf (hspec k hk).1) (hspec k hk).2.2) ht
        refine ⟨hxk, y, ?_, Prod.ext (by rw [hy1, hxk, mul_inv_cancel_left]) hy2.symm⟩
        rw [hxk] at h
        dsimp [S]
        by_cases hpar : c % 2 = 0
        · rw [if_pos hpar]
          have hb : (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B = true := by
            cases hbb : (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B
            · rw [hbb] at h; simp at h; omega
            · rfl
          exact (inH5_iff_inA5B hyt).mpr hb
        · rw [if_neg hpar]
          have hb : (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B = false := by
            cases hbb : (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B
            · rfl
            · rw [hbb] at h; simp at h; omega
          change ¬ inH 5 y.1.1
          rw [inH5_iff_inA5B hyt, hb]; simp
      · rintro ⟨hxk, y, hyS, hxy⟩
        rw [hxk]
        have hy1 : y.1.1 = g⁻¹ * x.1.1 := by rw [congrArg Prod.fst hxy, inv_mul_cancel_left]
        have hyt : TabOf y.1.1 (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)) := by
          rw [hy1]
          exact tabOf_mul (tabOf_inv (toAlt_tabOf (hspec k hk).1) (hspec k hk).2.2) ht
        dsimp [S] at hyS
        by_cases hpar : c % 2 = 0
        · rw [if_pos hpar] at hyS
          rw [if_pos ((inH5_iff_inA5B hyt).mp hyS)]; omega
        · rw [if_neg hpar] at hyS
          have hnb : ¬ (((sRepInvsData m).getD k Tab.id).comp (tabOfAlt x.1.1)).inA5B = true :=
            fun hb => hyS ((inH5_iff_inA5B hyt).mpr hb)
          rw [if_neg hnb]; omega
  -- Clean-anchor fact from `cleanAnchorsB m = true`:
  have hclean : ∀ t ∈ expand6 m ((anchorsData m).map Prod.snd),
      ∀ r : ℕ, 5 ≤ r → r ≤ m - 1 → m ≤ r + 5 → isDirtyB m r t = false := by
    intro t ht r hr5 hrm hmr
    simp only [cleanAnchorsB, List.all_eq_true, List.mem_range] at hclean_b
    have h1 := hclean_b t (hds ▸ ht) r (by omega)
    have hb1 : Nat.blt r 5 = false := Bool.eq_false_iff.mpr fun h => by
      have := Nat.blt_eq.mp h; omega
    have hb2 : Nat.blt (r + 5) m = false := Bool.eq_false_iff.mpr fun h => by
      have := Nat.blt_eq.mp h; omega
    simpa [hb1, hb2] using h1
  -- Induction along `anchorsData m = pref ++ rem`:
  have hloop : ∀ (rem pref : List (ℕ × Tab)) (F : Equiv.Perm (HState m))
      (parts : List (List ℕ)) (finalParts : List (List ℕ)),
      pref ++ rem = anchorsData m →
      (∀ x : HState m, puzzleGraph.Adj (param x.1) (param (F x).1)) →
      (∀ x : HState m,
        (tabOfAlt x.1.1 ∉ expand6 m (pref.map Prod.snd) ∨
          (∀ j : Fin 6, x.1.2 ≠ s2Slot m hm' j ∧ x.1.2 ≠ s3Slot m hm' j)) →
        F x = F₀ x) →
      IsPartition (numInit m) parts →
      (∀ B ∈ parts, SingleCycleOn F (blockSet m B)) →
      foldMerge m rem parts = some finalParts →
      let Fend := foldDouble m hm rem F
      (∀ x : HState m, puzzleGraph.Adj (param x.1) (param (Fend x).1)) ∧
      (∀ x : HState m,
        (tabOfAlt x.1.1 ∉ expand6 m ((anchorsData m).map Prod.snd) ∨
          (∀ j : Fin 6, x.1.2 ≠ s2Slot m hm' j ∧ x.1.2 ≠ s3Slot m hm' j)) →
        Fend x = F₀ x) ∧
      IsPartition (numInit m) finalParts ∧
      (∀ B ∈ finalParts, SingleCycleOn Fend (blockSet m B)) := by
    intro rem
    induction rem with
    | nil =>
      intro pref F parts finalParts hpr hadj hfix hpart hcyc hfm
      simp only [List.append_nil] at hpr
      simp only [foldMerge, Option.some.injEq] at hfm
      subst hpr; subst hfm
      exact ⟨hadj, hfix, hpart, hcyc⟩
    | cons ku rest ih =>
      intro pref F parts finalParts hpr hadj hfix hpart hcyc hfm
      rcases ku with ⟨kind, u⟩
      have hu_mem : (kind, u) ∈ anchorsData m :=
        hpr ▸ List.mem_append_right pref List.mem_cons_self
      have hu : evenPermB m u = true := hans_ev (kind, u) hu_mem
      set a := v2H m m hm' le_rfl (toAlt m u) (toAlt_inH hu)
      set b := v3H m m hm' le_rfl (toAlt m u) (toAlt_inH hu)
      have ha_inj : Function.Injective a := v2H_injective m m hm' le_rfl _ _
      have hb_inj : Function.Injective b := v3H_injective m m hm' le_rfl _ _
      have hab : Disjoint (Set.range a) (Set.range b) := v2H_disjoint_v3H m m hm' le_rfl _ _
      set F' := doubleSplice F a b
      have htab_u : ∀ j : Fin 6, tabOfAlt (toAlt m u * eAlt m hm' j) = u.comp (eTab m j) :=
        fun j => tabOf_unique (tabOf_tabOfAlt _) (tabOf_mul (toAlt_tabOf hu) (tabOf_eAlt m hm' j))
      have hu_not_pref : ∀ j : Fin 6, u.comp (eTab m j) ∉ expand6 m (pref.map Prod.snd) := by
        intro j hmem
        have hnd' := hds ▸ hnd_all
        rw [← hpr, List.map_append, expand6_append, List.nodup_append] at hnd'
        exact hnd'.2.2 _ hmem _ (List.mem_flatMap.mpr
          ⟨u, by simp, mem_expandOne m u j⟩) rfl
      have hu_in_all : ∀ j : Fin 6, u.comp (eTab m j) ∈ expand6 m ((anchorsData m).map Prod.snd) :=
        fun j => List.mem_flatMap.mpr ⟨u, List.mem_map.mpr ⟨(kind, u), hu_mem, rfl⟩,
          mem_expandOne m u j⟩
      have ha1 : ∀ j : Fin 6, (a j).1.1 = toAlt m u * eAlt m hm' j := fun _ => rfl
      have hb1 : ∀ j : Fin 6, (b j).1.1 = toAlt m u * eAlt m hm' j := fun _ => rfl
      have hFa : ∀ j : Fin 6, F (a j) = step0H m (a j) := fun j =>
        (hfix (a j) (Or.inl (by rw [ha1 j, htab_u j]; exact hu_not_pref j))).trans
          (hslot₀ (a j) (s2Slot_not_used_prev hm j))
      have hFb : ∀ j : Fin 6, F (b j) = step0H m (b j) := fun j =>
        (hfix (b j) (Or.inl (by rw [hb1 j, htab_u j]; exact hu_not_pref j))).trans
          (hslot₀ (b j) (s3Slot_not_used_prev hm j))
      have hadj' : ∀ x : HState m, puzzleGraph.Adj (param x.1) (param (F' x).1) := by
        intro x
        by_cases hxM : x ∈ Set.range a ∪ Set.range b
        · rcases hxM with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [doubleSplice_apply_left F ha_inj hab, hFa (j + 1)]
            exact param_adj_v2 m hm' (toAlt m u) j
          · rw [doubleSplice_apply_right F hb_inj hab, hFb (j + 1)]
            exact param_adj_v3 m hm' (toAlt m u) j
        · rw [doubleSplice_apply_of_notMem F hxM]; exact hadj x
      have hfix' : ∀ x : HState m,
          (tabOfAlt x.1.1 ∉ expand6 m ((pref ++ [(kind, u)]).map Prod.snd) ∨
            (∀ j : Fin 6, x.1.2 ≠ s2Slot m hm' j ∧ x.1.2 ≠ s3Slot m hm' j)) →
          F' x = F₀ x := by
        intro x hx
        have hnotM : x ∉ Set.range a ∪ Set.range b := by
          rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · rcases hx with h1 | h2
            · apply h1; rw [List.map_append, expand6_append]
              refine List.mem_append_right _ ?_
              change tabOfAlt (toAlt m u * eAlt m hm' j) ∈ _
              rw [htab_u j]; exact List.mem_flatMap.mpr ⟨u, by simp, mem_expandOne m u j⟩
            · exact (h2 j).1 rfl
          · rcases hx with h1 | h2
            · apply h1; rw [List.map_append, expand6_append]
              refine List.mem_append_right _ ?_
              change tabOfAlt (toAlt m u * eAlt m hm' j) ∈ _
              rw [htab_u j]; exact List.mem_flatMap.mpr ⟨u, by simp, mem_expandOne m u j⟩
            · exact (h2 j).2 rfl
        rw [doubleSplice_apply_of_notMem F hnotM]
        refine hfix x ?_
        rcases hx with h1 | h2
        · exact Or.inl fun h => h1 (by
            rw [List.map_append, expand6_append]; exact List.mem_append_left _ h)
        · exact Or.inr h2
      have hbr : ∀ j : Fin 6, HasBridge F a b j := by
        intro j
        set pj := toAlt m u * eAlt m hm' j
        have hpj : inH m pj := (a j).2
        have hiter : ∀ k ≤ 90,
            (F^[k]) (a j) = ⟨(pj, s2Slot m hm' j + Fin.ofNat 240 k), hpj⟩ := by
          intro k hk
          induction k with
          | zero => exact Subtype.ext (Prod.ext rfl (by apply Fin.ext; simp [a, v2H, v2]))
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk (by omega)]
            set zk : HState m := ⟨(pj, s2Slot m hm' j + Fin.ofNat 240 k), hpj⟩
            have hFz : F zk = step0H m zk := by
              rw [hfix zk (Or.inl (by dsimp [zk, pj]; rw [htab_u j]; exact hu_not_pref j))]
              by_cases hk0 : k = 0
              · subst hk0
                have hs0 : zk.1.2 = s2Slot m hm' j := Fin.ext (by simp [zk])
                exact hslot₀ zk (hs0 ▸ s2Slot_not_used_prev hm j)
              · by_cases hus : isUsedSlot (m - 1) zk.1.2
                · rcases arc90_usedSlot hm j (by omega) (by omega) hus with
                    ⟨r, hr, j', hrm, hmr, hsr_eq⟩
                  exact hq3₀ r hr hrm zk (u.comp (eTab m j))
                    (tabOf_mul (toAlt_tabOf hu) (tabOf_eAlt m hm' j))
                    (hclean _ (hu_in_all j) r hr.1 hrm hmr) j' hsr_eq
                · exact hslot₀ zk hus
            rw [hFz]
            exact Subtype.ext (Prod.ext rfl (by
              change s2Slot m hm' j + Fin.ofNat 240 k + 1 =
                s2Slot m hm' j + Fin.ofNat 240 (k + 1)
              rw [add_assoc, ofNat240_succ]))
        refine ⟨90, by omega, ?_, ?_⟩
        · rw [hiter 90 le_rfl]
          exact Subtype.ext (Prod.ext rfl (s2Slot_add_90 m hm' j))
        · intro k hk1 hk2
          rw [hiter k (by omega)]
          have hkval : (Fin.ofNat 240 k).val = k := Nat.mod_eq_of_lt (by omega)
          rintro (⟨j', h⟩ | ⟨j', h⟩)
          · have hjj : j' = j :=
              eAlt_injective m hm' (mul_left_cancel (congrArg (fun z : HState m => z.1.1) h))
            subst j'
            have hv : (s2Slot m hm' j).val = (s2Slot m hm' j + Fin.ofNat 240 k).val :=
              congrArg (fun z : HState m => z.1.2.val) h
            rw [Fin.val_add, hkval] at hv
            have := (s2Slot m hm' j).isLt; omega
          · have hjj : j' = j :=
              eAlt_injective m hm' (mul_left_cancel (congrArg (fun z : HState m => z.1.1) h))
            subst j'
            have hv : (b j).1.2 = s2Slot m hm' j + Fin.ofNat 240 k :=
              congrArg (fun z : HState m => z.1.2) h
            have h90 : (b j).1.2 = s2Slot m hm' j + (90 : Fin 240) :=
              (s2Slot_add_90 m hm' j).symm
            have hkeq : Fin.ofNat 240 k = (90 : Fin 240) := add_left_cancel (hv.symm.trans h90)
            have hkv := congrArg Fin.val hkeq
            rw [hkval] at hkv; change k = 90 at hkv; omega
      -- Unpack `mergeStep m parts (kind, u)`:
      have hfm' : (match mergeStep m parts (kind, u) with
          | none => none | some ps => foldMerge m rest ps) = some finalParts := hfm
      cases hms : mergeStep m parts (kind, u) with
      | none => rw [hms] at hfm'; cases hfm'
      | some parts' =>
        rw [hms] at hfm'
        have hcf : ∀ j : Fin 6,
            a j ∈ blockSet m (parts.getD (findBlk parts (initIdB m (u.comp (eTab m j)))) []) :=
          fun j => by
            have hlt : initIdB m (u.comp (eTab m j)) < numInit m := by
              rw [← htab_u j, ← ha1 j]; exact hinit_lt (a j)
            have hm1' := (findBlk_spec (hpart.1 _ hlt) hpart.2.2).2
            show initIdB m (tabOfAlt (a j).1.1) ∈
              parts.getD (findBlk parts (initIdB m (u.comp (eTab m j)))) []
            rwa [ha1 j, htab_u j]
        have hcfb : ∀ j : Fin 6, ∀ B : List ℕ, a j ∈ blockSet m B ↔ b j ∈ blockSet m B :=
          fun j B => show initIdB m (tabOfAlt (a j).1.1) ∈ B ↔
            initIdB m (tabOfAlt (b j).1.1) ∈ B by rw [ha1 j, hb1 j]
        have hstep_cyc := mergeStep_sound ha_inj hb_inj hab hbr hpart hcyc hcf hcfb hms
        have hfold_eq : foldDouble m hm ((kind, u) :: rest) F = foldDouble m hm rest F' := by
          dsimp only [foldDouble, List.foldl]; rw [dif_pos hu]
        rw [hfold_eq]
        exact ih (pref ++ [(kind, u)]) F' parts' finalParts (by simpa using hpr)
          hadj' hfix' hstep_cyc.1 hstep_cyc.2 hfm'
  -- Unpack `mergeOkB m = true`:
  let initParts := (List.range (numInit m)).map fun c => [c]
  have hinit_part : IsPartition (numInit m) initParts := by
    refine ⟨fun c hc => ⟨[c], List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, by simp⟩,
      fun B hB c hc => ?_, ?_⟩
    · rcases List.mem_map.mp hB with ⟨c', hc', rfl⟩
      simp at hc; subst hc; exact List.mem_range.mp hc'
    · rw [List.pairwise_map]
      exact List.nodup_range.imp fun hne c h1 h2 => hne (by simp_all)
  have hinit_cyc : ∀ B ∈ initParts, SingleCycleOn F₀ (blockSet m B) := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨c, hc, rfl⟩
    exact hcyc₀ c (List.mem_range.mp hc)
  set Fm := foldDouble m hm (anchorsData m) F₀
  have hmain :
      (∀ x : HState m, puzzleGraph.Adj (param x.1) (param (Fm x).1)) ∧
      (∀ x : HState m,
        (tabOfAlt x.1.1 ∉ expand6 m ((anchorsData m).map Prod.snd) ∨
          (∀ j : Fin 6, x.1.2 ≠ s2Slot m hm' j ∧ x.1.2 ≠ s3Slot m hm' j)) →
        Fm x = F₀ x) ∧
      SingleCycleOn Fm (minusSet m) ∧ SingleCycleOn Fm (plusSet m) := by
    have ⟨bPlus, hfm⟩ :
        ∃ bPlus, foldMerge m (anchorsData m) initParts = some [[minusId m], bPlus] := by
      dsimp only [mergeOkB] at hmerge_b
      cases hf : foldMerge m (anchorsData m) initParts with
      | none => rw [hf] at hmerge_b; cases hmerge_b
      | some ps =>
        rw [hf] at hmerge_b
        rcases ps with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> try cases hmerge_b
        simp only [beq_iff_eq] at hmerge_b
        exact ⟨b1, hmerge_b ▸ rfl⟩
    rcases hloop (anchorsData m) [] F₀ initParts [[minusId m], bPlus] rfl hadj₀
      (fun _ _ => rfl) hinit_part hinit_cyc hfm with ⟨hadj_end, hfix_end, hpart_end, hcyc_end⟩
    have hbPlus : blockSet m bPlus = plusSet m := by
      ext x
      have hdisj := (List.pairwise_cons.mp hpart_end.2.2).1 bPlus (by simp)
      have hcov := hpart_end.1 _ (hinit_lt x)
      refine ⟨fun hx hm5x => ?_, fun hnot => ?_⟩
      · have hm_in : x ∈ blockSet m [minusId m] := by rw [hinit_minus]; exact hm5x
        exact hdisj _ hm_in hx
      · rcases hcov with ⟨B, hB, hcB⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact False.elim (hnot ((Set.ext_iff.mp hinit_minus x).mp hcB))
        · exact hcB
    exact ⟨hadj_end, hfix_end,
      by rw [← hinit_minus]; exact hcyc_end [minusId m] (by simp),
      by rw [← hbPlus]; exact hcyc_end bPlus (by simp)⟩
  refine ⟨hmain.1, fun x hx => ?_, fun r hr hrm x t ht hcl j hxs => ?_, ?_⟩
  · rw [hmain.2.1 x (Or.inr fun j =>
      ⟨fun h => hx ⟨m, hm', le_rfl, j, Or.inl h⟩,
       fun h => hx ⟨m, hm', le_rfl, j, Or.inr h⟩⟩)]
    exact hslot₀ x fun ⟨r, hr, hrm, j, h⟩ => hx ⟨r, hr, by omega, j, h⟩
  · by_cases hreq : r = m
    · subst r
      rw [isDirtyB_self, hds] at hcl
      have hnin : tabOfAlt x.1.1 ∉ expand6 m ((anchorsData m).map Prod.snd) := by
        rw [tabOf_unique (tabOf_tabOfAlt x.1.1) ht]
        exact fun hm_in => by rw [tabMem_iff.mpr hm_in] at hcl; cases hcl
      rw [hmain.2.1 x (Or.inl hnin)]
      exact hslot₀ x (hxs ▸ s3Slot_not_used_prev hm j)
    · rw [hmain.2.1 x (Or.inr fun j' =>
        ⟨fun h => s2Slot_ne_s3Slot m r hm' hr j' j (h.symm.trans hxs),
         fun h => s3Slot_ne_of_ne hm' hr (by omega) j' j (h.symm.trans hxs)⟩)]
      exact hq3₀ r hr (by omega) x t ht hcl j hxs
  · rw [if_neg (show m ≠ 5 by omega)]
    exact hmain.2.2

noncomputable def buildNextLevel (m : ℕ) (hm : 6 ≤ m ∧ m ≤ 14)
    (prev : LevelPkg (m - 1) ⟨by omega, by omega⟩)
    (hok : levelOkB m = true) : LevelPkg m ⟨by omega, hm.2⟩ :=
  have hsr : sRepsOkB m = true := by
    simp only [levelOkB, Bool.and_eq_true] at hok; exact hok.1.1.1.1
  let sp := buildNextLevel_spec m hm prev hsr hok
  { F := foldDouble m hm (anchorsData m) (liftLevelF m hm prev.F hsr)
    hadj := sp.1
    hslot := sp.2.1
    hq3 := sp.2.2.1
    hcyc := sp.2.2.2 }

/-! ### Ascending the subgroup tower `A_5 < A_6 < ... < A_14` -/

noncomputable def pkg6 : LevelPkg 6 ⟨by omega, by omega⟩ :=
  buildNextLevel 6 ⟨by omega, by omega⟩ pkg5 rfl

noncomputable def pkg7 : LevelPkg 7 ⟨by omega, by omega⟩ :=
  buildNextLevel 7 ⟨by omega, by omega⟩ pkg6 rfl

noncomputable def pkg8 : LevelPkg 8 ⟨by omega, by omega⟩ :=
  buildNextLevel 8 ⟨by omega, by omega⟩ pkg7 rfl

noncomputable def pkg9 : LevelPkg 9 ⟨by omega, by omega⟩ :=
  buildNextLevel 9 ⟨by omega, by omega⟩ pkg8 rfl

lemma levelOk_by_parts (m : ℕ)
    (h1 : sRepsOkB m = true)
    (h2 : ∀ ku ∈ anchorsData m, evenPermB m ku.2 = true)
    (h3 : nodupTabsB (dirtySelf m) = true)
    (h4 : ∀ r < m, cleanAtB m r = true)
    (h5 : mergeOkB m = true) : levelOkB m = true :=
  levelOkB_mk m h1 (List.all_eq_true.mpr h2) h3 h4 h5

lemma tabMem_append (t : Tab) : ∀ (a b : List Tab),
    tabMem t (a ++ b) = (tabMem t a || tabMem t b)
  | [], _ => rfl
  | x :: xs, b => by simp [tabMem, Bool.or_assoc]

lemma nodupTabsB_split : ∀ (a b : List Tab),
    nodupTabsB a = true → nodupTabsB b = true → allNotMem b a = true →
    nodupTabsB (a ++ b) = true
  | [], _, _, hb, _ => hb
  | t :: rest, b, ha, hb, hab => by
    simp only [nodupTabsB, allNotMem, Bool.and_eq_true, Bool.not_eq_true',
      tabMem_append, Bool.or_eq_false_iff, List.cons_append] at ha hab ⊢
    exact ⟨⟨ha.1, hab.1⟩, nodupTabsB_split rest b ha.2 hb hab.2⟩

lemma dirty_nodup_split (m k : ℕ)
    (h1 : nodupTabsB (expand6 m (((anchorsData m).map Prod.snd).take k)) = true)
    (h2 : nodupTabsB (expand6 m (((anchorsData m).map Prod.snd).drop k)) = true)
    (h3 : allNotMem (expand6 m (((anchorsData m).map Prod.snd).drop k))
            (expand6 m (((anchorsData m).map Prod.snd).take k)) = true)
    (hm : (m == 5) = false) : nodupTabsB (dirtySelf m) = true := by
  rw [dirtySelf, if_neg (by simp [hm]),
    ← List.take_append_drop k ((anchorsData m).map Prod.snd), expand6_append]
  exact nodupTabsB_split _ _ h1 h2 h3

lemma clean_by_r (m : ℕ) (h : ∀ r, 5 ≤ r → r < m → m ≤ r + 5 → cleanAtB m r = true) :
    ∀ r < m, cleanAtB m r = true := fun r hr => by
  by_cases h5 : r < 5
  · simp [cleanAtB, Nat.blt_eq.mpr h5]
  · by_cases hm5 : r + 5 < m
    · simp [cleanAtB, Nat.blt_eq.mpr hm5]
    · exact h r (by omega) hr (by omega)

lemma even_all_of_list : ∀ {m : ℕ} {l : List (ℕ × Tab)},
    (l = [] ∨ ∃ x xs, l = x :: xs ∧ evenPermB m x.2 = true ∧ ∀ y ∈ xs, evenPermB m y.2 = true) →
    ∀ y ∈ l, evenPermB m y.2 = true
  | _, _, Or.inl rfl, _, hy => nomatch hy
  | _, _, Or.inr ⟨_, _, rfl, hx, hxs⟩, _, hy =>
    (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (hxs _)

lemma mk_ok (m : ℕ) (hm : (m == 5) = false)
    (h1a : ((sRepsData m).length == m && ((sRepInvsData m).length == m) &&
      ((sRepsData m).getD (m - 1) Tab.id).eqB Tab.id) = true)
    (h1b : ∀ k < m,
      let sr := (sRepsData m).getD k Tab.id
      let sri := (sRepInvsData m).getD k Tab.id
      (evenPermB m sr && (sr.get (m - 1) == k) && ((sri.comp sr).eqB Tab.id)) = true)
    (h2 : ∀ ku ∈ anchorsData m, evenPermB m ku.2 = true)
    (h3a : nodupTabsB (expand6 m (((anchorsData m).map Prod.snd).take 3)) = true)
    (h3b : nodupTabsB (expand6 m (((anchorsData m).map Prod.snd).drop 3)) = true)
    (h3c : allNotMem (expand6 m (((anchorsData m).map Prod.snd).drop 3))
             (expand6 m (((anchorsData m).map Prod.snd).take 3)) = true)
    (h4 : ∀ r, 5 ≤ r → r < m → m ≤ r + 5 → cleanAtB m r = true)
    (h5 : mergeOkB m = true) : levelOkB m = true :=
  levelOk_by_parts m
    (by simp only [sRepsOkB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1a h1b ⊢
        exact ⟨h1a, h1b⟩)
    h2 (dirty_nodup_split m 3 h3a h3b h3c hm) (clean_by_r m h4) h5

noncomputable def pkg10 : LevelPkg 10 ⟨by omega, by omega⟩ :=
  buildNextLevel 10 ⟨by omega, by omega⟩ pkg9
    (mk_ok 10 rfl rfl (fun k hk => by interval_cases k <;> rfl)
      (by simp only [anchorsData, List.mem_cons, List.not_mem_nil, or_false];
          rintro _ (rfl | rfl | rfl | rfl | rfl) <;> rfl)
      rfl rfl rfl (fun r h1 h2 _ => by interval_cases r <;> rfl) rfl)

noncomputable def pkg11 : LevelPkg 11 ⟨by omega, by omega⟩ :=
  buildNextLevel 11 ⟨by omega, by omega⟩ pkg10
    (mk_ok 11 rfl rfl (fun k hk => by interval_cases k <;> rfl)
      (by simp only [anchorsData, List.mem_cons, List.not_mem_nil, or_false];
          rintro _ (rfl | rfl | rfl | rfl | rfl) <;> rfl)
      rfl rfl rfl (fun r _ h2 h3 => by interval_cases r <;> rfl) rfl)

noncomputable def pkg12 : LevelPkg 12 ⟨by omega, by omega⟩ :=
  buildNextLevel 12 ⟨by omega, by omega⟩ pkg11
    (mk_ok 12 rfl rfl (fun k hk => by interval_cases k <;> rfl)
      (by simp only [anchorsData, List.mem_cons, List.not_mem_nil, or_false];
          rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl)
      rfl rfl rfl (fun r _ h2 h3 => by interval_cases r <;> rfl) rfl)

lemma anc_even_13 : ∀ ku ∈ anchorsData 13, evenPermB 13 ku.2 = true := by
  simp only [anchorsData, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [rfl, rfl, rfl, rfl, rfl, rfl]

lemma anc_even_14 : ∀ ku ∈ anchorsData 14, evenPermB 14 ku.2 = true := by
  simp only [anchorsData, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [rfl, rfl, rfl, rfl, rfl, rfl, rfl]

noncomputable def pkg13 : LevelPkg 13 ⟨by omega, by omega⟩ :=
  buildNextLevel 13 ⟨by omega, by omega⟩ pkg12
    (mk_ok 13 rfl rfl (fun k hk => by interval_cases k <;> rfl) anc_even_13
      rfl rfl rfl (fun r _ h2 h3 => by interval_cases r <;> rfl) rfl)

noncomputable def pkg14 : LevelPkg 14 ⟨by omega, by omega⟩ :=
  buildNextLevel 14 ⟨by omega, by omega⟩ pkg13
    (mk_ok 14 rfl rfl (fun k hk => by interval_cases k <;> rfl) anc_even_14
      rfl rfl rfl (fun r _ h2 h3 => by interval_cases r <;> rfl) rfl)

/-! ### Bridging `S⁻` and `S⁺` to obtain a Hamiltonian path of `solvableComponent` -/

lemma singleCycleOn_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {F : Equiv.Perm α} {S : Set α} (hS : SingleCycleOn F S) :
    SingleCycleOn (e.permCongr F) (e '' S) := by
  have hiter : ∀ (n : ℕ) (x : α), ((e.permCongr F)^[n]) (e x) = e ((F^[n]) x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [Equiv.permCongr_apply]
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, e x = y := ⟨e.symm y, e.apply_symm_apply y⟩
    have hfx : e.permCongr F (e x) = e (F x) := by simp [Equiv.permCongr_apply]
    rw [hfx, Set.mem_image_equiv, Set.mem_image_equiv]
    simpa using hS.1 x
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rcases exists_pos_iterate_of_sameCycle (hS.2 x₁ hx₁ x₂ hx₂) with ⟨n, _, rfl⟩
    exact sameCycle_of_iterate (n := n) (hiter n x₁)

open Classical in
theorem solvableComponent_hamiltonian :
    ∃ start finish : solvableComponent,
      ∃ path : solvableComponent.toSimpleGraph.Walk start finish, path.IsHamiltonian := by
  classical
  let e14 : HState 14 ≃ State :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, fun i hi => absurd hi (Nat.not_le_of_lt i.isLt)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  let e : HState 14 ≃ solvableComponent := e14.trans stateEquiv
  let F : Equiv.Perm solvableComponent := e.permCongr pkg14.F
  have hadj : ∀ w : solvableComponent, solvableComponent.toSimpleGraph.Adj w (F w) := by
    intro w
    let x : HState 14 := e.symm w
    have hw : w = e x := (e.apply_symm_apply w).symm
    have hfw : F w = e (pkg14.F x) := by simp [F, hw, Equiv.permCongr_apply]
    rw [hfw, hw]
    exact stateEquiv_adj (pkg14.hadj x)
  have hcyc : SingleCycleOn pkg14.F (minusSet 14) ∧ SingleCycleOn pkg14.F (plusSet 14) := by
    have h := pkg14.hcyc; simpa using h
  let S₁ : Set solvableComponent := e '' minusSet 14
  let S₂ : Set solvableComponent := e '' plusSet 14
  have hcov : ∀ w : solvableComponent, w ∈ S₁ ∨ w ∈ S₂ := fun w => by
    by_cases h : inH 5 (e.symm w).1.1
    · exact Or.inl ⟨e.symm w, h, e.apply_symm_apply w⟩
    · exact Or.inr ⟨e.symm w, h, e.apply_symm_apply w⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨x₁, hx₁, he₁⟩ ⟨x₂, hx₂, he₂⟩ => by
    have : x₁ = x₂ := e.injective (he₁.trans he₂.symm)
    exact hx₂ (this ▸ hx₁)
  have hm6 : 5 ≤ 6 ∧ 6 ≤ 14 := ⟨by omega, by omega⟩
  let u₀ : HState 14 := ⟨v2 6 hm6 1 1, fun i hi => absurd hi (Nat.not_le_of_lt i.isLt)⟩
  let v₀ : HState 14 := ⟨step0 (v2 6 hm6 1 2), fun i hi => absurd hi (Nat.not_le_of_lt i.isLt)⟩
  have hu₀ : e u₀ ∈ S₁ := ⟨u₀, by
    change inH 5 (1 * eAlt 6 hm6 1)
    rw [one_mul]; intro i hi; apply Fin.ext
    rw [eAlt_val]; dsimp [eNat, cyc3Nat]
    simp [beq_false_of_ne (show i.val ≠ 2 by omega),
      beq_false_of_ne (show i.val ≠ 3 by omega),
      beq_false_of_ne (show i.val ≠ 4 by omega)], rfl⟩
  have hv₀ : e v₀ ∈ S₂ := ⟨v₀, fun h => by
    have h5 : ((1 * eAlt 6 hm6 2).1 5).val = 5 := congrArg Fin.val (h 5 (by omega))
    rw [one_mul, eAlt_val] at h5
    simp [eNat, cyc3Nat] at h5, rfl⟩
  have huv : solvableComponent.toSimpleGraph.Adj (e u₀) (e v₀) :=
    stateEquiv_adj (param_adj_v2 6 hm6 1 1)
  exact two_cycles_to_hamiltonian F hadj hcov hdisj
    (singleCycleOn_equiv e hcyc.1) (singleCycleOn_equiv e hcyc.2) hu₀ hv₀ huv

end MO472171

theorem OMA.solution : type_of% @OMA.S_mo_472171.main :=
  MO472171.solvableComponent_hamiltonian
