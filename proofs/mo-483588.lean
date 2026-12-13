import OMAStatements.S_mo_483588

namespace OMA.MO483588

abbrev G := FreeGroup Bool
abbrev V := G × Fin 4

def ga : G := FreeGroup.of false
def gb : G := FreeGroup.of true

def patA (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 0 ∧ j = 3)
def patB (i j : Fin 4) : Prop :=
  (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

instance (i j : Fin 4) : Decidable (patA i j) := by unfold patA; infer_instance
instance (i j : Fin 4) : Decidable (patB i j) := by unfold patB; infer_instance

def R (u v : V) : Prop :=
  (v.1 = u.1 ∧ u.2 < v.2 ∧ v.2 < 3) ∨
  (v.1 = ga * u.1 ∧ patA u.2 v.2) ∨
  (v.1 = gb * u.1 ∧ patB u.2 v.2)

lemma ga_ne : ga ≠ 1 := FreeGroup.of_ne_one _
lemma gb_ne : gb ≠ 1 := FreeGroup.of_ne_one _

lemma R_irrefl (u : V) : ¬ R u u := by
  rintro (⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · exact lt_irrefl _ h
  · exact ga_ne (by simpa using h.symm)
  · exact gb_ne (by simpa using h.symm)

def Γ : SimpleGraph V where
  Adj u v := R u v ∨ R v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> exact R_irrefl u h⟩

/-! ### words -/

lemma toWord_mk_mul (x : Bool × Bool) (g : G) :
    (FreeGroup.mk [x] * g).toWord =
      if g.toWord.head? = some (x.1, !x.2) then g.toWord.tail else x :: g.toWord := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk]
  have h1 : FreeGroup.reduce [x] = [x] := rfl
  rw [h1, List.singleton_append, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  have hr : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  rcases hw : g.toWord with _ | ⟨hd, tl⟩
  · simp
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨h1, h2⟩ := hd
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq, List.tail_cons]
    by_cases h : x1 = h1 ∧ x2 = !h2
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h, if_neg]
      rintro ⟨rfl, rfl⟩
      exact h ⟨rfl, by simp⟩


lemma head_tail_ne (g : G) (a : Bool × Bool) (w : List (Bool × Bool)) (h : g.toWord = a :: w) :
    w.head? ≠ some (a.1, !a.2) := by
  have hr : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  rw [h] at hr
  rcases w with _ | ⟨b, w⟩
  · simp
  · rw [FreeGroup.isReduced_cons_cons] at hr
    simp only [List.head?_cons, Option.some.injEq, ne_eq]
    rintro rfl
    have := hr.1 rfl
    cases a with | mk a1 a2 => cases a2 <;> simp_all

/-! ### colouring -/

def sig : Option (Bool × Bool) → Fin 3
  | none => 2
  | some (false, true) => 1
  | some (false, false) => 0
  | some (true, _) => 2

def dl : Bool × Bool → Fin 3 → Fin 3
  | (false, true) => ![0, 1, 0]
  | (false, false) => ![2, 0, 0]
  | (true, true) => ![2, 1, 1]
  | (true, false) => ![2, 1, 2]

def off : List (Bool × Bool) → Fin 3
  | [] => 0
  | y :: w => off w + dl y (sig w.head?)

def pv : Fin 4 → Fin 3 := ![0, 1, 2, 0]

def colorAt (o : Fin 3) (hd : Option (Bool × Bool)) (i : Fin 4) : Fin 3 :=
  if i = 3 then sig hd + o else pv i + o

def col (v : V) : Fin 3 := colorAt (off v.1.toWord) v.1.toWord.head? v.2

lemma kT : ∀ (o : Fin 3) (hd : Option (Bool × Bool)) (i j : Fin 4), i < j → j < 3 →
    colorAt o hd i ≠ colorAt o hd j := by decide

lemma kA1 : ∀ (o : Fin 3) (hd : Option (Bool × Bool)), hd ≠ some (false, false) →
    ∀ i j, patA i j →
    colorAt o hd i ≠ colorAt (o + dl (false, true) (sig hd)) (some (false, true)) j := by decide

lemma kA2 : ∀ (o : Fin 3) (hd : Option (Bool × Bool)), hd ≠ some (false, true) →
    ∀ i j, patA i j →
    colorAt (o + dl (false, false) (sig hd)) (some (false, false)) i ≠ colorAt o hd j := by decide

lemma kB1 : ∀ (o : Fin 3) (hd : Option (Bool × Bool)), hd ≠ some (true, false) →
    ∀ i j, patB i j →
    colorAt o hd i ≠ colorAt (o + dl (true, true) (sig hd)) (some (true, true)) j := by decide

lemma kB2 : ∀ (o : Fin 3) (hd : Option (Bool × Bool)), hd ≠ some (true, true) →
    ∀ i j, patB i j →
    colorAt (o + dl (true, false) (sig hd)) (some (true, false)) i ≠ colorAt o hd j := by decide

lemma edge_case (x : Bool × Bool) (u v : V) (hv : v.1 = FreeGroup.mk [x] * u.1)
    (P : Fin 4 → Fin 4 → Prop) (hP : P u.2 v.2)
    (k1 : ∀ (o : Fin 3) (hd : Option (Bool × Bool)), hd ≠ some (x.1, !x.2) →
      ∀ i j, P i j → colorAt o hd i ≠ colorAt (o + dl x (sig hd)) (some x) j)
    (k2 : ∀ (o : Fin 3) (hd : Option (Bool × Bool)), hd ≠ some x →
      ∀ i j, P i j → colorAt (o + dl (x.1, !x.2) (sig hd)) (some (x.1, !x.2)) i ≠ colorAt o hd j) :
    col u ≠ col v := by
  unfold col
  have hw := toWord_mk_mul x u.1
  rw [← hv] at hw
  rcases hu : u.1.toWord with _ | ⟨a, w⟩
  · rw [hu] at hw
    simp only [List.head?_nil, reduceCtorEq, if_false] at hw
    rw [hw]
    exact k1 _ _ (by simp) _ _ hP
  · rw [hu] at hw
    by_cases ha : a = (x.1, !x.2)
    · subst ha
      simp only [List.head?_cons, if_true, List.tail_cons] at hw
      rw [hw]
      have hne := head_tail_ne u.1 _ w hu
      simp only [Bool.not_not] at hne
      exact k2 _ _ hne _ _ hP
    · simp only [List.head?_cons, Option.some.injEq, ha, if_false] at hw
      rw [hw]
      exact k1 _ _ (by simpa using ha) _ _ hP

lemma ga_eq : ga = FreeGroup.mk [(false, true)] := rfl
lemma gb_eq : gb = FreeGroup.mk [(true, true)] := rfl

lemma col_ne_of_R (u v : V) (h : R u v) : col u ≠ col v := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold col; rw [h1]; exact kT _ _ _ _ h2 h3
  · exact edge_case (false, true) u v h1 patA h2 kA1 kA2
  · exact edge_case (true, true) u v h1 patB h2 kB1 kB2

def coloring : Γ.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk col (fun {u v} h => by
    rcases h with h | h
    · exact col_ne_of_R u v h
    · exact (col_ne_of_R v u h).symm)

lemma chi : Γ.chromaticNumber = ((3 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.2 ⟨coloring⟩
  · have hc : Γ.IsClique (({((1 : G), (0 : Fin 4)), (1, 1), (1, 2)} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy
        | (left; left; refine ⟨rfl, by decide, by decide⟩)
        | (right; left; refine ⟨rfl, by decide, by decide⟩)
    have := hc.card_le_chromaticNumber
    simpa using this

def aut (k : G) : Γ ≃g Γ where
  toEquiv := Equiv.prodCongr (Equiv.mulRight k) (Equiv.refl _)
  map_rel_iff' := by
    intro u v
    simp only [Γ, R, Equiv.prodCongr_apply, Equiv.coe_mulRight, Equiv.coe_refl, Prod.map_fst,
      Prod.map_snd, id_eq, ← mul_assoc, mul_left_inj]

lemma aut_apply (k : G) (v : V) : aut k v = (v.1 * k, v.2) := rfl

lemma adjR {u v : V} (h : R u v) : Γ.Adj u v := Or.inl h

lemma adjT (g : G) (i j : Fin 4) (h1 : i < j) (h2 : j < 3) : Γ.Adj (g, i) (g, j) :=
  adjR (Or.inl ⟨rfl, h1, h2⟩)
lemma adjA (g : G) (i j : Fin 4) (h : patA i j) : Γ.Adj (g, i) (ga * g, j) :=
  adjR (Or.inr (Or.inl ⟨rfl, h⟩))
lemma adjB (g : G) (i j : Fin 4) (h : patB i j) : Γ.Adj (g, i) (gb * g, j) :=
  adjR (Or.inr (Or.inr ⟨rfl, h⟩))

lemma reach_of (k : G) : ∀ h : G, Γ.Reachable (h, 0) (k * h, 0) := by
  induction k using FreeGroup.induction_on with
  | C1 => intro h; simp
  | of x =>
    intro h
    cases x
    · exact (adjA h 0 1 (by decide)).reachable.trans
        (adjT (ga * h) 0 1 (by decide) (by decide)).symm.reachable
    · exact ((adjT h 0 2 (by decide) (by decide)).reachable.trans
        (adjB h 2 2 (by decide)).reachable).trans
        (adjT (gb * h) 0 2 (by decide) (by decide)).symm.reachable
  | inv_of x ih =>
    intro h
    have := ih ((FreeGroup.of x)⁻¹ * h)
    rw [mul_inv_cancel_left] at this
    exact this.symm
  | mul x y ihx ihy =>
    intro h
    have := (ihy h).trans (ihx (y * h))
    rwa [mul_assoc]

lemma reach0 (v : V) : Γ.Reachable (1, 0) v := by
  obtain ⟨g, i⟩ := v
  have h0 : Γ.Reachable (1, 0) (g, 0) := by simpa using reach_of g 1
  refine h0.trans ?_
  have hga : Γ.Reachable (g, 0) (ga * g, 0) := reach_of ga g
  fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact (adjT g 0 1 (by decide) (by decide)).reachable
  · exact (adjT g 0 2 (by decide) (by decide)).reachable
  · exact (hga.trans (adjT (ga * g) 0 1 (by decide) (by decide)).reachable).trans
      (adjA g 3 1 (by decide)).symm.reachable

lemma conn : Γ.Connected := by
  refine ⟨fun u v => (reach0 u).symm.trans (reach0 v)⟩

def nbhd (g : G) : Finset V :=
  ({g, ga * g, ga⁻¹ * g, gb * g, gb⁻¹ * g} : Finset G) ×ˢ Finset.univ

lemma nb_sub (u : V) : Γ.neighborSet u ⊆ (nbhd u.1 : Set V) := by
  intro v hv
  simp only [SimpleGraph.mem_neighborSet] at hv
  simp only [nbhd, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_univ, and_true]
  rcases hv with (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h.symm
  · right; right; left; rw [h]; group
  · right; right; right; right; rw [h]; group

lemma bdd : ∃ D : ℕ, ∀ v, (Γ.neighborSet v).encard ≤ D := by
  refine ⟨20, fun v => ?_⟩
  refine (Set.encard_le_encard (nb_sub v)).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have : (nbhd v.1).card ≤ 20 := by
    unfold nbhd
    rw [Finset.card_product]
    have h5 : ({v.1, ga * v.1, ga⁻¹ * v.1, gb * v.1, gb⁻¹ * v.1} : Finset G).card ≤ 5 :=
      Finset.card_le_five
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  exact_mod_cast this

lemma coc : ∃ S : Finset V, ∀ v, ∃ φ : Γ ≃g Γ, ∃ s ∈ S, φ s = v := by
  refine ⟨Finset.univ.image (fun i : Fin 4 => ((1 : G), i)), fun v => ⟨aut v.1, (1, v.2),
    by simp, by simp [aut_apply]⟩⟩

lemma fin3 : ∀ x y z w : Fin 3, x ≠ y → z ≠ y → w ≠ x → z ≠ w → z = x ∨ w = y := by decide

open MeasureTheory in
lemma no_measure (μ : @Measure (V → Fin 3) (borel (V → Fin 3)))
    (h1 : μ Set.univ = 1) (h0 : μ {c | ∃ u v, Γ.Adj u v ∧ c u = c v} = 0)
    (hinv : ∀ φ : Γ ≃g Γ,
      @Measure.map _ _ (borel _) (borel _) (fun c => c ∘ φ) μ = μ) : False := by
  letI : MeasurableSpace (V → Fin 3) := borel _
  haveI : BorelSpace (V → Fin 3) := ⟨rfl⟩
  set bad := {c : V → Fin 3 | ∃ u v, Γ.Adj u v ∧ c u = c v} with hbad
  have meas : ∀ u w : V, MeasurableSet {c : V → Fin 3 | c u = c w} := by
    intro u w
    apply IsOpen.measurableSet
    have : {c : V → Fin 3 | c u = c w} =
        (fun c : V → Fin 3 => (c u, c w)) ⁻¹' {p | p.1 = p.2} := rfl
    rw [this]
    exact (isOpen_discrete _).preimage
      ((continuous_apply u).prodMk (continuous_apply w))
  have inv : ∀ (k : G) (u w : V), μ {c : V → Fin 3 | c u = c w} =
      μ {c : V → Fin 3 | c (aut k u) = c (aut k w)} := by
    intro k u w
    have hm : Measurable (fun c : V → Fin 3 => c ∘ (aut k)) :=
      (continuous_pi fun v => continuous_apply _).measurable
    conv_lhs => rw [← hinv (aut k)]
    rw [Measure.map_apply hm (meas u w)]
    rfl
  have good : ∀ c, c ∉ bad → ∀ u v, Γ.Adj u v → c u ≠ c v := by
    intro c hc u v huv he
    exact hc ⟨u, v, huv, he⟩
  set E0 := {c : V → Fin 3 | c (1, 0) = c (1, 3)}
  set E1 := {c : V → Fin 3 | c (1, 1) = c (1, 3)}
  set E2 := {c : V → Fin 3 | c (1, 2) = c (1, 3)}
  set Fa := {c : V → Fin 3 | c (ga, 1) = c (ga, 3)}
  set Fb := {c : V → Fin 3 | c (gb, 2) = c (gb, 3)}
  have hFa : μ Fa = μ E1 := by
    rw [inv ga (1, 1) (1, 3)]; simp [aut_apply, Fa]
  have hFb : μ Fb = μ E2 := by
    rw [inv gb (1, 2) (1, 3)]; simp [aut_apply, Fb]
  have cA : Set.univ ⊆ bad ∪ (E0 ∪ Fa) := by
    intro c _
    by_cases hc : c ∈ bad
    · exact Or.inl hc
    · right
      have g := good c hc
      have := fin3 (c (1, 0)) (c (ga, 1)) (c (1, 3)) (c (ga, 3))
        (by simpa using g _ _ (adjA 1 0 1 (by decide)))
        (by simpa using g _ _ (adjA 1 3 1 (by decide)))
        (by simpa using (g _ _ (adjA 1 0 3 (by decide))).symm)
        (by simpa using g _ _ (adjA 1 3 3 (by decide)))
      rcases this with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have cB : Set.univ ⊆ bad ∪ (E2 ∪ Fb) := by
    intro c _
    by_cases hc : c ∈ bad
    · exact Or.inl hc
    · right
      have g := good c hc
      have := fin3 (c (1, 2)) (c (gb, 2)) (c (1, 3)) (c (gb, 3))
        (by simpa using g _ _ (adjB 1 2 2 (by decide)))
        (by simpa using g _ _ (adjB 1 3 2 (by decide)))
        (by simpa using (g _ _ (adjB 1 2 3 (by decide))).symm)
        (by simpa using g _ _ (adjB 1 3 3 (by decide)))
      rcases this with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have sub1 : E1 ⊆ (E1 \ E0) ∪ bad := by
    intro c hc
    by_cases h : c ∈ E0
    · right
      exact ⟨(1, 0), (1, 1), adjT 1 0 1 (by decide) (by decide),
        (show c (1, 0) = c (1, 3) from h).trans (show c (1, 1) = c (1, 3) from hc).symm⟩
    · exact Or.inl ⟨hc, h⟩
  have sub2 : E2 ⊆ (E2 \ (E0 ∪ E1)) ∪ bad := by
    intro c hc
    by_cases h : c ∈ E0 ∪ E1
    · right
      rcases h with h | h
      · exact ⟨(1, 0), (1, 2), adjT 1 0 2 (by decide) (by decide),
          (show c (1, 0) = c (1, 3) from h).trans (show c (1, 2) = c (1, 3) from hc).symm⟩
      · exact ⟨(1, 1), (1, 2), adjT 1 1 2 (by decide) (by decide),
          (show c (1, 1) = c (1, 3) from h).trans (show c (1, 2) = c (1, 3) from hc).symm⟩
    · exact Or.inl ⟨hc, h⟩
  have m0 : MeasurableSet E0 := meas _ _
  have m1 : MeasurableSet E1 := meas _ _
  have m2 : MeasurableSet E2 := meas _ _
  have u1 : μ (E0 ∪ (E1 \ E0)) = μ E0 + μ (E1 \ E0) :=
    measure_union Set.disjoint_sdiff_right (m1.diff m0)
  have u2 : μ ((E0 ∪ (E1 \ E0)) ∪ (E2 \ (E0 ∪ E1))) =
      μ (E0 ∪ (E1 \ E0)) + μ (E2 \ (E0 ∪ E1)) := by
    apply measure_union _ (m2.diff (m0.union m1))
    rw [Set.union_diff_self]
    exact Set.disjoint_sdiff_right
  have le1 : μ ((E0 ∪ (E1 \ E0)) ∪ (E2 \ (E0 ∪ E1))) ≤ 1 :=
    h1 ▸ measure_mono (Set.subset_univ _)
  have y1 : μ E1 ≤ μ (E1 \ E0) := by
    calc μ E1 ≤ μ ((E1 \ E0) ∪ bad) := measure_mono sub1
      _ ≤ μ (E1 \ E0) + μ bad := measure_union_le _ _
      _ = μ (E1 \ E0) := by rw [h0, add_zero]
  have y2 : μ E2 ≤ μ (E2 \ (E0 ∪ E1)) := by
    calc μ E2 ≤ μ ((E2 \ (E0 ∪ E1)) ∪ bad) := measure_mono sub2
      _ ≤ μ (E2 \ (E0 ∪ E1)) + μ bad := measure_union_le _ _
      _ = μ (E2 \ (E0 ∪ E1)) := by rw [h0, add_zero]
  have lA : 1 ≤ μ E0 + μ E1 := by
    calc (1 : ENNReal) = μ Set.univ := h1.symm
      _ ≤ μ (bad ∪ (E0 ∪ Fa)) := measure_mono cA
      _ ≤ μ bad + μ (E0 ∪ Fa) := measure_union_le _ _
      _ ≤ μ bad + (μ E0 + μ Fa) := by gcongr; exact measure_union_le _ _
      _ = μ E0 + μ E1 := by rw [h0, zero_add, hFa]
  have lB : 1 ≤ μ E2 + μ E2 := by
    calc (1 : ENNReal) = μ Set.univ := h1.symm
      _ ≤ μ (bad ∪ (E2 ∪ Fb)) := measure_mono cB
      _ ≤ μ bad + μ (E2 ∪ Fb) := measure_union_le _ _
      _ ≤ μ bad + (μ E2 + μ Fb) := by gcongr; exact measure_union_le _ _
      _ = μ E2 + μ E2 := by rw [h0, zero_add, hFb]
  rw [u2, u1] at le1
  set z := μ (E2 \ (E0 ∪ E1))
  have hz : 1 + z ≤ 1 + 0 := by
    calc 1 + z ≤ μ E0 + μ (E1 \ E0) + z := by gcongr; exact lA.trans (by gcongr)
      _ ≤ 1 := le1
      _ = 1 + 0 := (add_zero 1).symm
  have hz0 : z ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 hz
  have : (1 : ENNReal) ≤ 0 := by
    calc (1 : ENNReal) ≤ μ E2 + μ E2 := lB
      _ ≤ z + z := by gcongr
      _ ≤ 0 + 0 := by gcongr
      _ = 0 := add_zero 0
  exact absurd this (by norm_num)

end OMA.MO483588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro H
  obtain ⟨μ, h1, h0, hinv⟩ := H OMA.MO483588.V OMA.MO483588.Γ 3 OMA.MO483588.conn
    OMA.MO483588.chi OMA.MO483588.bdd OMA.MO483588.coc
  exact OMA.MO483588.no_measure μ h1 h0 hinv
