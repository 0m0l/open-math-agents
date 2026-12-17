import OMAStatements.S_mo_339464

namespace OMA.P_mo_339464

open Finset Polynomial OMA.S_mo_339464

/-! ### Part 1: Inclusion-exclusion formula for chromaticPolynomial -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ F ∈ s.powerset, (-1 : ℤ) ^ F.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hmap :
          ∑ F ∈ t.powerset.image (insert a), (-1 : ℤ) ^ F.card =
            - ∑ F ∈ t.powerset, (-1 : ℤ) ^ F.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun F hF => ?_
          have haF : a ∉ F := fun h => ha (Finset.mem_powerset.mp hF h)
          rw [Finset.card_insert_of_notMem haF, pow_succ]
          ring
        · intro F1 hF1 F2 hF2 heq
          have ha1 : a ∉ F1 := fun h => ha (Finset.mem_powerset.mp hF1 h)
          have ha2 : a ∉ F2 := fun h => ha (Finset.mem_powerset.mp hF2 h)
          have h1 := congrArg (fun u => u.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
      rw [hmap, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro F hF1 hF2
      rcases Finset.mem_image.mp hF2 with ⟨G, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self a G))

lemma graph_adj_iff_of_sub {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : E ⊆ possibleEdges n)
    {i j : Fin n} :
    (graph E).Adj i j ↔ (i, j) ∈ E ∨ (j, i) ∈ E := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h1 | h2
    · have := (Finset.mem_filter.mp (hE h1)).2
      exact ne_of_lt this
    · have := (Finset.mem_filter.mp (hE h2)).2
      exact ne_of_gt this

def coloringEquiv {n k : ℕ} (E : Finset (Fin n × Fin n)) :
    (graph E).Coloring (Fin k) ≃
      {c : Fin n → Fin k // ∀ i j, (graph E).Adj i j → c i ≠ c j} where
  toFun c := ⟨c, fun _ _ h => c.map_rel h⟩
  invFun c := SimpleGraph.Coloring.mk c.1 (fun h => c.2 _ _ h)
  left_inv c := by ext x; rfl
  right_inv c := by ext x; rfl

def constantOnEdgesEquiv {n k : ℕ} (F : Finset (Fin n × Fin n)) :
    {c : Fin n → Fin k // ∀ e ∈ F, c e.1 = c e.2} ≃
      ((graph F).ConnectedComponent → Fin k) where
  toFun c := fun q =>
    Quot.lift c.1 (fun u v hreach => by
      obtain ⟨w⟩ := hreach
      induction w with
      | nil => rfl
      | @cons a b d had _ ih =>
        have hab : c.1 a = c.1 b := by
          rcases had.2 with h1 | h2
          · exact c.2 (a, b) h1
          · exact (c.2 (b, a) h2).symm
        exact hab.trans ih) q
  invFun g := ⟨fun i => g ((graph F).connectedComponentMk i), fun e he => by
    by_cases h : e.1 = e.2
    · rw [h]
    · have hadj : (graph F).Adj e.1 e.2 := ⟨h, Or.inl he⟩
      exact congrArg g (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)⟩
  left_inv c := by
    ext i
    rfl
  right_inv g := by
    funext q
    induction q using Quot.ind with
    | _ i => rfl

lemma card_constantOnEdges {n k : ℕ} (F : Finset (Fin n × Fin n)) :
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ e ∈ F, c e.1 = c e.2).card =
      k ^ Nat.card (graph F).ConnectedComponent := by
  classical
  have h1 :
      (Finset.univ.filter fun c : Fin n → Fin k => ∀ e ∈ F, c e.1 = c e.2).card =
        Nat.card {c : Fin n → Fin k // ∀ e ∈ F, c e.1 = c e.2} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1, Nat.card_congr (constantOnEdgesEquiv F), Nat.card_fun, Nat.card_fin]

theorem part1 (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : E ⊆ possibleEdges n) (k : ℕ) :
    (chromaticPolynomial E).eval (k : ℤ) = (Nat.card ((graph E).Coloring (Fin k)) : ℤ) := by
  classical
  have heval :
      (chromaticPolynomial E).eval (k : ℤ) =
        ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (k : ℤ) ^ Nat.card (graph F).ConnectedComponent := by
    unfold chromaticPolynomial
    simp [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heval]
  have hcard :
      Nat.card ((graph E).Coloring (Fin k)) =
        (Finset.univ.filter fun c : Fin n → Fin k => E.filter (fun e => c e.1 = c e.2) = ∅).card := by
    rw [Nat.card_congr (coloringEquiv E), Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_eq_empty_iff]
    constructor
    · intro hc e he
      exact hc e.1 e.2 ((graph_adj_iff_of_sub hE).mpr (Or.inl he))
    · intro hc i j hij
      rcases (graph_adj_iff_of_sub hE).mp hij with h1 | h2
      · exact hc h1
      · exact Ne.symm (hc h2)
  rw [hcard]
  have hlhs :
      ((Finset.univ.filter fun c : Fin n → Fin k => E.filter (fun e => c e.1 = c e.2) = ∅).card : ℤ) =
        ∑ c : Fin n → Fin k,
          ∑ F ∈ (E.filter fun e => c e.1 = c e.2).powerset, (-1 : ℤ) ^ F.card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_powerset_neg_one_pow]
    split_ifs <;> simp
  rw [hlhs]
  have hswap :
      (∑ c : Fin n → Fin k, ∑ F ∈ (E.filter fun e => c e.1 = c e.2).powerset, (-1 : ℤ) ^ F.card) =
        ∑ F ∈ E.powerset,
          (-1 : ℤ) ^ F.card *
            ((Finset.univ.filter fun c : Fin n → Fin k => ∀ e ∈ F, c e.1 = c e.2).card : ℤ) := by
    have hinner :
        ∀ c : Fin n → Fin k,
          (∑ F ∈ (E.filter fun e => c e.1 = c e.2).powerset, (-1 : ℤ) ^ F.card) =
            ∑ F ∈ E.powerset, if ∀ e ∈ F, c e.1 = c e.2 then (-1 : ℤ) ^ F.card else 0 := by
      intro c
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext F
      constructor
      · intro hF
        have hsub := Finset.mem_powerset.mp hF
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he =>
          (Finset.mem_filter.mp (hsub he)).1, fun e he => (Finset.mem_filter.mp (hsub he)).2⟩
      · intro hF
        rcases Finset.mem_filter.mp hF with ⟨h1, h2⟩
        exact Finset.mem_powerset.mpr fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp h1 he, h2 e he⟩
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [card_constantOnEdges F, Nat.cast_pow]

/-! ### Graph-theoretic lemmas for the linear chromatic coefficient -/

noncomputable def linCoeff {n : ℕ} (E : Finset (Fin n × Fin n)) : ℤ :=
  (chromaticPolynomial E).coeff 1

lemma poly_eq_of_nat_eval {P Q : ℤ[X]} (h : ∀ k : ℕ, P.eval (k : ℤ) = Q.eval (k : ℤ)) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let r := (P - Q).roots
  have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → ℤ)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨z, ⟨k, rfl⟩, hnotmem⟩ := hinf.exists_notMem_finset r.toFinset
  apply hnotmem
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
    Polynomial.eval_sub, h k, sub_self]

lemma linCoeff_iso {n : ℕ} {E1 E2 : Finset (Fin n × Fin n)}
    (h1 : E1 ⊆ possibleEdges n) (h2 : E2 ⊆ possibleEdges n)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, (graph E1).Adj i j ↔ (graph E2).Adj (σ i) (σ j)) :
    linCoeff E1 = linCoeff E2 := by
  unfold linCoeff
  congr 1
  apply poly_eq_of_nat_eval
  intro k
  rw [part1 n E1 h1 k, part1 n E2 h2 k]
  congr 1
  refine Nat.card_congr ((coloringEquiv E1).trans ?_)
  refine Equiv.trans ?_ (coloringEquiv E2).symm
  exact
    { toFun := fun c => ⟨fun j => c.1 (σ.symm j), fun i j hij => by
        apply c.2
        rw [hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hij⟩
      invFun := fun c => ⟨fun i => c.1 (σ i), fun i j hij => c.2 (σ i) (σ j) ((hσ i j).mp hij)⟩
      left_inv := fun c => by ext i; simp
      right_inv := fun c => by ext j; simp }

lemma linCoeff_empty_zero : linCoeff (∅ : Finset (Fin 0 × Fin 0)) = 0 := by
  unfold linCoeff chromaticPolynomial
  have : IsEmpty (graph (∅ : Finset (Fin 0 × Fin 0))).ConnectedComponent :=
    ⟨fun q => Quot.inductionOn q Fin.elim0⟩
  have hc : Nat.card (graph (∅ : Finset (Fin 0 × Fin 0))).ConnectedComponent = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, map_one,
    one_mul, hc, Polynomial.coeff_one]
  rfl

lemma linCoeff_empty_one : linCoeff (∅ : Finset (Fin 1 × Fin 1)) = 1 := by
  unfold linCoeff chromaticPolynomial
  have hc : Nat.card (graph (∅ : Finset (Fin 1 × Fin 1))).ConnectedComponent = 1 := by
    have e : (graph (∅ : Finset (Fin 1 × Fin 1))).ConnectedComponent ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => (graph ∅).connectedComponentMk 0
        left_inv := fun q => by
          induction q using Quot.ind with
          | _ i => fin_cases i; rfl
        right_inv := fun i => by fin_cases i; rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, map_one,
    one_mul, hc, pow_one, Polynomial.coeff_X_one]

lemma linCoeff_isolated {n : ℕ} (hn : 2 ≤ n) {E : Finset (Fin n × Fin n)}
    (v : Fin n) (hv : ∀ u, ¬ (graph E).Adj v u) :
    linCoeff E = 0 := by
  unfold linCoeff chromaticPolynomial
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun F hF => ?_
  have hsub : F ⊆ E := Finset.mem_powerset.mp hF
  have hvF : ∀ u, ¬ (graph F).Adj v u := by
    intro u hadj
    apply hv u
    exact ⟨hadj.1, hadj.2.imp (fun h => hsub h) (fun h => hsub h)⟩
  obtain ⟨w, hwne⟩ : ∃ w : Fin n, w ≠ v := by
    by_cases hv0 : v.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have h1 : (1 : ℕ) = v.val := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have h1 : (0 : ℕ) = v.val := congrArg Fin.val h
      omega
  have hneq : (graph F).connectedComponentMk v ≠ (graph F).connectedComponentMk w := by
    intro heq
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases walk with
    | nil => exact hwne rfl
    | @cons _ u _ hadj _ => exact hvF u hadj
  have hge2 : 2 ≤ Nat.card (graph F).ConnectedComponent := by
    classical
    rw [Nat.card_eq_fintype_card]
    have h2 : ({(graph F).connectedComponentMk v, (graph F).connectedComponentMk w} :
        Finset (graph F).ConnectedComponent).card ≤ Fintype.card (graph F).ConnectedComponent :=
      Finset.card_le_univ _
    rw [Finset.card_pair hneq] at h2
    exact h2
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1
  · omega
  · rfl

/-! ### Deletion-contraction and pendant leaf lemmas -/

def contractVert {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (x : Fin (n + 1)) : Fin n :=
  if hlt : x.val < v.val then ⟨x.val, by omega⟩
  else if x = v then ⟨u.val, by omega⟩
  else ⟨x.val - 1, by omega⟩

noncomputable def contractEdges {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (u v : Fin (n + 1))
    (huv : u < v) : Finset (Fin n × Fin n) :=
  open Classical in
  (possibleEdges n).filter fun e =>
    ∃ a b : Fin (n + 1),
      contractVert u v huv a = e.1 ∧ contractVert u v huv b = e.2 ∧ (graph E).Adj a b

lemma contractEdges_sub {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (u v : Fin (n + 1))
    (huv : u < v) : contractEdges E u v huv ⊆ possibleEdges n := by
  classical
  exact Finset.filter_subset _ _

lemma contractVert_val {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (x : Fin (n + 1)) :
    (contractVert u v huv x).val =
      if x.val < v.val then x.val else if x.val = v.val then u.val else x.val - 1 := by
  unfold contractVert
  by_cases h1 : x.val < v.val
  · simp [h1]
  · by_cases h2 : x = v
    · subst h2; simp
    · have h3 : x.val ≠ v.val := fun h => h2 (Fin.ext h)
      simp [h1, h2, h3]

lemma contractVert_eq_iff {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (x y : Fin (n + 1)) :
    contractVert u v huv x = contractVert u v huv y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have huv_lt : u.val < v.val := huv
  rw [Fin.ext_iff, contractVert_val, contractVert_val]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

lemma contractVert_surj {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (z : Fin n) :
    ∃ x : Fin (n + 1), contractVert u v huv x = z := by
  by_cases hz : z.val < v.val
  · refine ⟨⟨z.val, by omega⟩, Fin.ext ?_⟩
    rw [contractVert_val]
    simp [hz]
  · refine ⟨⟨z.val + 1, by omega⟩, Fin.ext ?_⟩
    rw [contractVert_val]
    have h1 : ¬ z.val + 1 < v.val := by omega
    have h2 : z.val + 1 ≠ v.val := by omega
    simp [h1, h2]

lemma graph_contractEdges_adj {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (u v : Fin (n + 1))
    (huv : u < v) {p q : Fin n} :
    (graph (contractEdges E u v huv)).Adj p q ↔
      p ≠ q ∧ ∃ a b : Fin (n + 1),
        contractVert u v huv a = p ∧ contractVert u v huv b = q ∧ (graph E).Adj a b := by
  classical
  rw [graph_adj_iff_of_sub (contractEdges_sub E u v huv)]
  unfold contractEdges possibleEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, a, b, ha, hb, hab⟩ | ⟨h1, a, b, ha, hb, hab⟩)
    · exact ⟨ne_of_lt h1, a, b, ha, hb, hab⟩
    · exact ⟨ne_of_gt h1, b, a, hb, ha, hab.symm⟩
  · rintro ⟨hne, a, b, ha, hb, hab⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, a, b, ha, hb, hab⟩
    · exact Or.inr ⟨hgt, b, a, hb, ha, hab.symm⟩

lemma linCoeff_dc {n : ℕ} {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (hE : E ⊆ possibleEdges (n + 1)) {u v : Fin (n + 1)} (huv : (u, v) ∈ E) :
    linCoeff E =
      linCoeff (E.erase (u, v)) -
        linCoeff (contractEdges E u v (Finset.mem_filter.mp (hE huv)).2) := by
  have hlt : u < v := (Finset.mem_filter.mp (hE huv)).2
  have hEdel : E.erase (u, v) ⊆ possibleEdges (n + 1) :=
    (Finset.erase_subset _ _).trans hE
  have hEcon : contractEdges E u v hlt ⊆ possibleEdges n := contractEdges_sub E u v hlt
  suffices hpoly : chromaticPolynomial (E.erase (u, v)) =
      chromaticPolynomial E + chromaticPolynomial (contractEdges E u v hlt) by
    unfold linCoeff
    have hcoeff := congrArg (fun P : ℤ[X] => P.coeff 1) hpoly
    rw [Polynomial.coeff_add] at hcoeff
    linarith
  apply poly_eq_of_nat_eval
  intro k
  rw [Polynomial.eval_add, part1 _ _ hEdel k, part1 _ _ hE k, part1 _ _ hEcon k]
  norm_cast
  classical
  have hsum_card :
      Nat.card ((graph (E.erase (u, v))).Coloring (Fin k)) =
        Nat.card ((graph E).Coloring (Fin k)) +
          Nat.card ((graph (contractEdges E u v hlt)).Coloring (Fin k)) := by
    rw [Nat.card_congr (coloringEquiv (E.erase (u, v))),
      Nat.card_congr (coloringEquiv E),
      Nat.card_congr (coloringEquiv (contractEdges E u v hlt))]
    let A := {c : Fin (n + 1) → Fin k // ∀ i j, (graph (E.erase (u, v))).Adj i j → c i ≠ c j}
    let B := {c : Fin (n + 1) → Fin k // ∀ i j, (graph E).Adj i j → c i ≠ c j}
    let C := {c : Fin n → Fin k // ∀ i j, (graph (contractEdges E u v hlt)).Adj i j → c i ≠ c j}
    have hE_adj : ∀ i j, (graph E).Adj i j ↔
        (graph (E.erase (u, v))).Adj i j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
      intro i j
      rw [graph_adj_iff_of_sub hE, graph_adj_iff_of_sub hEdel]
      simp only [Finset.mem_erase]
      constructor
      · rintro (h1 | h2)
        · by_cases heq : (i, j) = (u, v)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨heq, h1⟩)
        · by_cases heq : (j, i) = (u, v)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨heq, h2⟩)
      · rintro ((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr h2
        · exact Or.inl huv
        · exact Or.inr huv
    let e : A ≃ B ⊕ C :=
      { toFun := fun c =>
          if hne : c.1 u ≠ c.1 v then
            Sum.inl ⟨c.1, fun i j hij => by
              rcases (hE_adj i j).mp hij with h1 | ⟨hi, hj⟩ | ⟨hi, hj⟩
              · exact c.2 i j h1
              · rw [hi, hj]; exact hne
              · rw [hi, hj]; exact Ne.symm hne⟩
          else
            let heq : c.1 u = c.1 v := not_ne_iff.mp hne
            Sum.inr ⟨fun z => c.1 (Classical.choose (contractVert_surj u v hlt z)), fun p q hpq => by
              dsimp only
              rcases (graph_contractEdges_adj E u v hlt).mp hpq with ⟨hpq_ne, a, b, ha, hb, hab⟩
              have hca : c.1 (Classical.choose (contractVert_surj u v hlt p)) = c.1 a := by
                have hspec : contractVert u v hlt (Classical.choose (contractVert_surj u v hlt p)) =
                    contractVert u v hlt a := by
                  rw [Classical.choose_spec (contractVert_surj u v hlt p), ha]
                rcases (contractVert_eq_iff u v hlt _ _).mp hspec with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1]
                · rw [h1, h2, heq]
                · rw [h1, h2, heq]
              have hcb : c.1 (Classical.choose (contractVert_surj u v hlt q)) = c.1 b := by
                have hspec : contractVert u v hlt (Classical.choose (contractVert_surj u v hlt q)) =
                    contractVert u v hlt b := by
                  rw [Classical.choose_spec (contractVert_surj u v hlt q), hb]
                rcases (contractVert_eq_iff u v hlt _ _).mp hspec with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1]
                · rw [h1, h2, heq]
                · rw [h1, h2, heq]
              rw [hca, hcb]
              rcases (hE_adj a b).mp hab with hdel | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
              · exact c.2 a b hdel
              · exfalso; apply hpq_ne; rw [← ha, ← hb, ha', hb']
                exact (contractVert_eq_iff u v hlt u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exfalso; apply hpq_ne; rw [← ha, ← hb, ha', hb']
                exact (contractVert_eq_iff u v hlt v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        invFun := fun s =>
          match s with
          | Sum.inl b => ⟨b.1, fun i j hij => b.2 i j ((hE_adj i j).mpr (Or.inl hij))⟩
          | Sum.inr d => ⟨fun x => d.1 (contractVert u v hlt x), fun i j hij => by
              have hab : (graph E).Adj i j := (hE_adj i j).mpr (Or.inl hij)
              have hne : contractVert u v hlt i ≠ contractVert u v hlt j := by
                intro hcon
                rcases (contractVert_eq_iff u v hlt i j).mp hcon with rfl | ⟨hi, hj⟩ | ⟨hi, hj⟩
                · exact hij.1 rfl
                · subst hi; subst hj
                  rcases (graph_adj_iff_of_sub hEdel).mp hij with h1 | h2
                  · exact (Finset.mem_erase.mp h1).1 rfl
                  · exact lt_asymm hlt (Finset.mem_filter.mp (hEdel h2)).2
                · subst hi; subst hj
                  rcases (graph_adj_iff_of_sub hEdel).mp hij with h1 | h2
                  · exact lt_asymm hlt (Finset.mem_filter.mp (hEdel h1)).2
                  · exact (Finset.mem_erase.mp h2).1 rfl
              exact d.2 _ _ ((graph_contractEdges_adj E u v hlt).mpr
                ⟨hne, i, j, rfl, rfl, hab⟩)⟩
        left_inv := fun c => by
          by_cases hne : c.1 u ≠ c.1 v
          · simp [hne]
          · simp only [hne, ↓reduceDIte]
            ext x
            have heq : c.1 u = c.1 v := not_ne_iff.mp hne
            have hspec :
                contractVert u v hlt
                  (Classical.choose (contractVert_surj u v hlt (contractVert u v hlt x))) =
                contractVert u v hlt x :=
              Classical.choose_spec (contractVert_surj u v hlt (contractVert u v hlt x))
            rcases (contractVert_eq_iff u v hlt _ _).mp hspec with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · dsimp only; rw [h1]
            · dsimp only; rw [h1, h2, heq]
            · dsimp only; rw [h1, h2, heq]
        right_inv := fun s => by
          cases s with
          | inl b =>
            have hne : b.1 u ≠ b.1 v := b.2 u v ((graph_adj_iff_of_sub hE).mpr (Or.inl huv))
            simp [hne]
          | inr d =>
            have heq : d.1 (contractVert u v hlt u) = d.1 (contractVert u v hlt v) :=
              congrArg d.1 ((contractVert_eq_iff u v hlt u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            have hne : ¬ (d.1 (contractVert u v hlt u) ≠ d.1 (contractVert u v hlt v)) :=
              not_not.mpr heq
            simp only [hne, ↓reduceDIte, Sum.inr.injEq]
            ext z
            dsimp
            rw [Classical.choose_spec (contractVert_surj u v hlt z)] }
    rw [Nat.card_congr e, Nat.card_sum]
  exact hsum_card

noncomputable def removeVertEdges {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (w : Fin (n + 1)) :
    Finset (Fin n × Fin n) :=
  open Classical in
  (possibleEdges n).filter fun e => (graph E).Adj (w.succAbove e.1) (w.succAbove e.2)

lemma removeVertEdges_sub {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (w : Fin (n + 1)) :
    removeVertEdges E w ⊆ possibleEdges n := by
  classical
  exact Finset.filter_subset _ _

lemma linCoeff_leaf {n : ℕ} (hn : 1 ≤ n) {E : Finset (Fin (n + 1) × Fin (n + 1))}
    (hE : E ⊆ possibleEdges (n + 1)) (w : Fin (n + 1))
    (hdeg : (open Classical in (Finset.univ.filter fun x : Fin (n + 1) => (graph E).Adj x w).card) = 1) :
    linCoeff E = -linCoeff (removeVertEdges E w) := by
  classical
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdeg
  have hu_adj : (graph E).Adj u w := by
    have : u ∈ Finset.univ.filter fun x : Fin (n + 1) => (graph E).Adj x w := by
      rw [hu_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hu_uniq : ∀ x : Fin (n + 1), (graph E).Adj x w → x = u := by
    intro x hx
    have : x ∈ Finset.univ.filter fun y : Fin (n + 1) => (graph E).Adj y w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [hu_eq, Finset.mem_singleton] at this
    exact this
  have hne : u ≠ w := hu_adj.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have huw : (u, w) ∈ E := by
      rcases (graph_adj_iff_of_sub hE).mp hu_adj with h1 | h2
      · exact h1
      · exact absurd hlt (lt_asymm (Finset.mem_filter.mp (hE h2)).2)
    rw [linCoeff_dc hE huw]
    have hiso : linCoeff (E.erase (u, w)) = 0 := by
      apply linCoeff_isolated (by omega) w
      intro x hx
      have hsub : E.erase (u, w) ⊆ possibleEdges (n + 1) := (Finset.erase_subset _ _).trans hE
      have hxE : (graph E).Adj x w :=
        ⟨hx.1.symm, hx.2.symm.imp (fun h => Finset.mem_of_mem_erase h)
          (fun h => Finset.mem_of_mem_erase h)⟩
      have hxu : x = u := hu_uniq x hxE
      subst hxu
      rcases (graph_adj_iff_of_sub hsub).mp hx with h1 | h2
      · have := (Finset.mem_filter.mp (hsub h1)).2; exact lt_asymm hlt this
      · exact (Finset.mem_erase.mp h2).1 rfl
    rw [hiso, zero_sub]
    congr 1
    have hcon_eq : contractEdges E u w hlt = removeVertEdges E w := by
      ext ⟨p, q⟩
      unfold contractEdges removeVertEdges
      simp only [Finset.mem_filter]
      refine and_congr_right fun hpq => ?_
      have hsucc : ∀ z : Fin n, contractVert u w hlt (w.succAbove z) = z := by
        intro z
        apply Fin.ext
        rw [contractVert_val]
        unfold Fin.succAbove
        by_cases hz : z.castSucc < w
        · have hz' : z.val < w.val := hz
          simp [hz, hz']
        · have hle : w.val ≤ z.val := Nat.not_lt.mp hz
          have h1 : ¬ z.val + 1 < w.val := by omega
          have h2 : z.val + 1 ≠ w.val := by omega
          simp [hz, h1, h2]
      constructor
      · rintro ⟨a, b, ha, hb, hab⟩
        have ha' : a = w.succAbove p ∨ a = w := by
          have h1 : contractVert u w hlt a = contractVert u w hlt (w.succAbove p) := by
            rw [ha, hsucc p]
          rcases (contractVert_eq_iff u w hlt _ _).mp h1 with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h
          · exact absurd h2 (Fin.succAbove_ne w p)
          · exact Or.inr h1
        have hb' : b = w.succAbove q ∨ b = w := by
          have h1 : contractVert u w hlt b = contractVert u w hlt (w.succAbove q) := by
            rw [hb, hsucc q]
          rcases (contractVert_eq_iff u w hlt _ _).mp h1 with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h
          · exact absurd h2 (Fin.succAbove_ne w q)
          · exact Or.inr h1
        have hpq_ne : p ≠ q := ne_of_lt (Finset.mem_filter.mp hpq).2
        rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
        · rw [← ha1, ← hb1]; exact hab
        · rw [hb2] at hab
          have hpu := hu_uniq _ hab
          exfalso; apply hpq_ne
          rw [← ha, ← hb, hpu, hb2]
          exact (contractVert_eq_iff u w hlt u w).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [ha2] at hab
          have hqu := hu_uniq _ hab.symm
          exfalso; apply hpq_ne
          rw [← ha, ← hb, hqu, ha2]
          exact (contractVert_eq_iff u w hlt w u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · rw [ha2, hb2] at hab
          exact absurd rfl hab.1
      · intro hadj
        exact ⟨w.succAbove p, w.succAbove q, hsucc p, hsucc q, hadj⟩
    rw [hcon_eq]
  · have hwu : (w, u) ∈ E := by
      rcases (graph_adj_iff_of_sub hE).mp hu_adj with h1 | h2
      · exact absurd hgt (lt_asymm (Finset.mem_filter.mp (hE h1)).2)
      · exact h2
    rw [linCoeff_dc hE hwu]
    have hiso : linCoeff (E.erase (w, u)) = 0 := by
      apply linCoeff_isolated (by omega) w
      intro x hx
      have hsub : E.erase (w, u) ⊆ possibleEdges (n + 1) := (Finset.erase_subset _ _).trans hE
      have hxE : (graph E).Adj x w :=
        ⟨hx.1.symm, hx.2.symm.imp (fun h => Finset.mem_of_mem_erase h)
          (fun h => Finset.mem_of_mem_erase h)⟩
      have hxu : x = u := hu_uniq x hxE
      subst hxu
      rcases (graph_adj_iff_of_sub hsub).mp hx with h1 | h2
      · exact (Finset.mem_erase.mp h1).1 rfl
      · have := (Finset.mem_filter.mp (hsub h2)).2; exact lt_asymm hgt this
    rw [hiso, zero_sub]
    congr 1
    have hbij : Function.Bijective (fun z : Fin n => contractVert w u hgt (w.succAbove z)) := by
      rw [← Finite.injective_iff_bijective]
      intro z1 z2 hEq
      rcases (contractVert_eq_iff w u hgt _ _).mp hEq with h | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Fin.succAbove_right_injective h
      · exact absurd h1 (Fin.succAbove_ne w z1)
      · exact absurd h2 (Fin.succAbove_ne w z2)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ hbij
    refine (linCoeff_iso (removeVertEdges_sub E w) (contractEdges_sub E w u hgt) σ ?_).symm
    intro p q
    rw [graph_contractEdges_adj, graph_adj_iff_of_sub (removeVertEdges_sub E w)]
    unfold removeVertEdges
    simp only [Finset.mem_filter]
    constructor
    · rintro (⟨h1, hadj⟩ | ⟨h1, hadj⟩)
      · refine ⟨σ.injective.ne (ne_of_lt (Finset.mem_filter.mp h1).2),
          w.succAbove p, w.succAbove q, rfl, rfl, hadj⟩
      · refine ⟨σ.injective.ne (ne_of_gt (Finset.mem_filter.mp h1).2),
          w.succAbove p, w.succAbove q, rfl, rfl, hadj.symm⟩
    · rintro ⟨hne, a, b, ha, hb, hab⟩
      have hpq_ne : p ≠ q := fun h => hne (by rw [h])
      have hmap : ∀ (x : Fin (n + 1)) (z : Fin n),
          contractVert w u hgt x = σ z → x = w.succAbove z ∨ x = w := by
        intro x z hx
        rcases (contractVert_eq_iff w u hgt x (w.succAbove z)).mp hx with h | ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr h1
        · exact absurd h2 (Fin.succAbove_ne w z)
      have hadj : (graph E).Adj (w.succAbove p) (w.succAbove q) := by
        rcases hmap a p ha with ha1 | ha2 <;> rcases hmap b q hb with hb1 | hb2
        · rw [← ha1, ← hb1]; exact hab
        · rw [hb2] at hab
          have hpu := hu_uniq _ hab
          exfalso; apply hne
          rw [← ha, ← hb, hpu, hb2]
          exact (contractVert_eq_iff w u hgt u w).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · rw [ha2] at hab
          have hqu := hu_uniq _ hab.symm
          exfalso; apply hne
          rw [← ha, ← hb, hqu, ha2]
          exact (contractVert_eq_iff w u hgt w u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [ha2, hb2] at hab
          exact absurd rfl hab.1
      rcases lt_or_gt_of_ne hpq_ne with h1 | h2
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hadj⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hadj.symm⟩

/-! ### Bitmask representation, BTree, and certificate checkers -/

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

def p2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144
  | 19 => 524288 | 20 => 1048576 | 21 => 2097152 | _ => 0

def p8 : ℕ → ℕ
  | 0 => 1 | 1 => 8 | 2 => 64 | 3 => 512 | 4 => 4096 | 5 => 32768 | 6 => 262144 | _ => 1

def edgeBit (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

def hasEdge (m i j : ℕ) : Bool :=
  if i == j then false
  else if i < j then (m / p2 (edgeBit i j)) % 2 == 1
  else (m / p2 (edgeBit j i)) % 2 == 1

def permAt (p i : ℕ) : ℕ := (p / p8 i) % 8

def degAtAux (m v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => degAtAux m v i (if hasEdge m i v then acc + 1 else acc)

def degAt (n m v : ℕ) : ℕ := degAtAux m v n 0

def isPermJ (p pi : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (pi != permAt p j) && isPermJ p pi j

def isPermI (n p : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let pi := permAt p i
    (pi < n) && isPermJ p pi i && isPermI n p i

def isPerm (n p : ℕ) : Bool := isPermI n p n

def isoCheckI (m1 m2 p j pj : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => (hasEdge m1 i j == hasEdge m2 (permAt p i) pj) && isoCheckI m1 m2 p j pj i

def isoCheckJ (m1 m2 p : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => isoCheckI m1 m2 p j (permAt p j) j && isoCheckJ m1 m2 p j

def isoCheck (n m1 m2 p : ℕ) : Bool :=
  isPerm n p && isoCheckJ m1 m2 p n

def preDegsAux (nPrev mPrev : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc => preDegsAux nPrev mPrev i (degAt nPrev mPrev i :: acc)

def preDegs (nPrev mPrev : ℕ) : List ℕ := preDegsAux nPrev mPrev nPrev []

def popcntAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, s, acc => popcntAux k (s / 2) (acc + s % 2)

def checkDegsLoop (needMd2 : Bool) (dlast : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: rest, s =>
    let dv := d + s % 2
    (dv <= dlast) && (!needMd2 || 2 <= dv) && checkDegsLoop needMd2 dlast rest (s / 2)

def checkDegsFromSub (needMd2 : Bool) (ds : List ℕ) (sub : ℕ) : Bool :=
  let dlast := popcntAux ds.length sub 0
  if needMd2 && dlast < 2 then false
  else checkDegsLoop needMd2 dlast ds sub

def checkExtForPrevAux (n shift curLen : ℕ) (needMd2 : Bool) (tCur : BTree (ℕ × ℤ))
    (mPrev : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, cs => cs.isEmpty
  | rem + 1, s, cs =>
    if checkDegsFromSub needMd2 ds s then
      match cs with
      | [] => false
      | c :: rest =>
        let idx := c % 1024
        let p := c / 1024
        (idx < curLen) && isoCheck n (mPrev + s * p2 shift) (tCur.get idx).1 p &&
          checkExtForPrevAux n shift curLen needMd2 tCur mPrev ds rem (s + 1) rest
    else
      checkExtForPrevAux n shift curLen needMd2 tCur mPrev ds rem (s + 1) cs

def checkExtPairs (n curLen : ℕ) (needMd2 : Bool) (tCur : BTree (ℕ × ℤ))
    (rows : List (ℕ × List ℕ)) : Bool :=
  let shift := (n - 1) * (n - 2) / 2
  let numSubs := p2 (n - 1)
  rows.all fun (mPrev, cs) =>
    checkExtForPrevAux n shift curLen needMd2 tCur mPrev (preDegs (n - 1) mPrev) numSubs 0 cs

def phiContract (u v x : ℕ) : ℕ :=
  if x < v then x else if x == v then u else x - 1

def setBit (acc b : ℕ) : ℕ :=
  let bit := p2 b
  if (acc / bit) % 2 == 1 then acc else acc + bit

def contractMaskI (m u v j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let acc' :=
      if hasEdge m i j then
        let a := phiContract u v i
        let b := phiContract u v j
        if a == b then acc
        else setBit acc (if a < b then edgeBit a b else edgeBit b a)
      else acc
    contractMaskI m u v j i acc'

def contractMaskJ (m u v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => contractMaskJ m u v j (contractMaskI m u v j j acc)

def contractMask (n m u v : ℕ) : ℕ := contractMaskJ m u v n 0

def phiRemove (w x : ℕ) : ℕ := if x < w then x else x - 1

def removeVertMaskI (m w j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let acc' :=
      if i == w then acc
      else if hasEdge m i j then
        let a := phiRemove w i
        let b := phiRemove w j
        setBit acc (if a < b then edgeBit a b else edgeBit b a)
      else acc
    removeVertMaskI m w j i acc'

def removeVertMaskJ (m w : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
    if j == w then removeVertMaskJ m w j acc
    else removeVertMaskJ m w j (removeVertMaskI m w j j acc)

def removeVertMask (n m w : ℕ) : ℕ := removeVertMaskJ m w n 0

def intEq (a b : ℤ) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => x == y
  | .negSucc x, .negSucc y => x == y
  | _, _ => false

def intNegFast (a : ℤ) : ℤ :=
  match a with
  | .ofNat 0 => .ofNat 0
  | .ofNat (x + 1) => .negSucc x
  | .negSucc x => .ofNat (x + 1)

def intAddFast (a b : ℤ) : ℤ :=
  match a, b with
  | .ofNat x, .ofNat y => .ofNat (x + y)
  | .negSucc x, .negSucc y => .negSucc (x + y + 1)
  | .ofNat x, .negSucc y => if y < x then .ofNat (x - (y + 1)) else .negSucc (y - x)
  | .negSucc x, .ofNat y => if x < y then .ofNat (y - (x + 1)) else .negSucc (x - y)

def intSubFast (a b : ℤ) : ℤ := intAddFast a (intNegFast b)

lemma intEq_iff (a b : ℤ) : intEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEq]

lemma intNegFast_eq (a : ℤ) : intNegFast a = -a := by
  cases a with
  | ofNat n =>
    cases n
    · rfl
    · simp only [intNegFast, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
  | negSucc n => simp [intNegFast]

lemma intAddFast_eq (a b : ℤ) : intAddFast a b = a + b := by
  cases a <;> cases b <;> dsimp only [intAddFast]
  · simp
  · split_ifs <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  · split_ifs <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  · simp only [Int.negSucc_eq]; omega

lemma intSubFast_eq (a b : ℤ) : intSubFast a b = a - b := by
  unfold intSubFast
  rw [intAddFast_eq, intNegFast_eq, sub_eq_add_neg]

def checkDCRow (n prevLen : ℕ) (tPrev tCur : BTree (ℕ × ℤ))
    (idx : ℕ) (dc : ℕ × ℕ × ℕ) : Bool :=
  let entry := tCur.get idx
  let m := entry.1
  let val := entry.2
  let head := dc.1
  let perm1 := dc.2.1
  let perm2 := dc.2.2
  let tag := head % 4
  if tag == 0 then
    (m == 0) && intEq val (if n == 1 then 1 else 0)
  else
    let u := (head / 4) % 8
    let v := (head / 32) % 8
    let w := (head / 256) % 8
    let j1 := (head / 2048) % 1024
    let j2 := head / 2097152
    let ebit := p2 (edgeBit u v)
    if !(u < v && v < n && hasEdge m u v && j2 < prevLen) then false
    else
      let mDel := m - ebit
      let mCon := contractMask n m u v
      let conEntry := tPrev.get j2
      if !isoCheck (n - 1) mCon conEntry.1 perm2 then false
      else if tag == 1 then
        let delEntry := tCur.get j1
        (j1 < idx) && isoCheck n mDel delEntry.1 perm1 && intEq val (intSubFast delEntry.2 conEntry.2)
      else if tag == 2 then
        let redEntry := tPrev.get j1
        (j1 < prevLen) && (w < n) && (degAt n mDel w == 1) &&
          isoCheck (n - 1) (removeVertMask n mDel w) redEntry.1 perm1 &&
          intEq val (intSubFast (intNegFast redEntry.2) conEntry.2)
      else false

def checkDCList (n prevLen : ℕ) (tPrev tCur : BTree (ℕ × ℤ)) :
    ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | idx, dc :: rest =>
    checkDCRow n prevLen tPrev tCur idx dc && checkDCList n prevLen tPrev tCur (idx + 1) rest

/-! ### Bit-level & soundness lemmas -/

lemma p2_eq (k : ℕ) (hk : k ≤ 21) : p2 k = 2 ^ k := by
  interval_cases k <;> rfl

lemma edgeBit_lt_of_le7 :
    ∀ n ≤ 7, ∀ i < n, ∀ j < n, i < j → edgeBit i j < n * (n - 1) / 2 := by
  decide

lemma edgeBit_lt21 :
    ∀ i < 7, ∀ j < 7, i < j → edgeBit i j < 21 := by
  decide

lemma edgeBit_inj_of_lt7_fin :
    ∀ i1 j1 i2 j2 : Fin 7,
      i1.val < j1.val → i2.val < j2.val →
        edgeBit i1.val j1.val = edgeBit i2.val j2.val → i1.val = i2.val ∧ j1.val = j2.val := by
  decide

lemma edgeBit_inj_of_lt7 (i1 : ℕ) (hi1 : i1 < 7) (j1 : ℕ) (hj1 : j1 < 7)
    (i2 : ℕ) (hi2 : i2 < 7) (j2 : ℕ) (hj2 : j2 < 7)
    (h1 : i1 < j1) (h2 : i2 < j2) (hEq : edgeBit i1 j1 = edgeBit i2 j2) :
    i1 = i2 ∧ j1 = j2 :=
  edgeBit_inj_of_lt7_fin ⟨i1, hi1⟩ ⟨j1, hj1⟩ ⟨i2, hi2⟩ ⟨j2, hj2⟩ h1 h2 hEq

lemma hasEdge_irrefl (m i : ℕ) : hasEdge m i i = false := by
  unfold hasEdge; simp

lemma hasEdge_symm (m i j : ℕ) : hasEdge m i j = hasEdge m j i := by
  unfold hasEdge
  by_cases h : i = j
  · subst h; simp
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hne1 : (i == j) = false := beq_false_of_ne h
      have hne2 : (j == i) = false := beq_false_of_ne (Ne.symm h)
      have hnot : ¬ j < i := Nat.not_lt.mpr hlt.le
      simp [hne1, hne2, hlt, hnot]
    · have hne1 : (i == j) = false := beq_false_of_ne h
      have hne2 : (j == i) = false := beq_false_of_ne (Ne.symm h)
      have hnot : ¬ i < j := Nat.not_lt.mpr hgt.le
      simp [hne1, hne2, hgt, hnot]

lemma div_two_pow_mod_add_two_pow (m b k : ℕ) (hb : (m / 2 ^ b) % 2 = 0) :
    ((m + 2 ^ b) / 2 ^ k) % 2 = if k = b then 1 else (m / 2 ^ k) % 2 := by
  by_cases hkb : k = b
  · subst hkb
    rw [Nat.add_div_right _ (by positivity), if_pos rfl]
    omega
  · rw [if_neg hkb]
    rcases lt_or_gt_of_ne hkb with hlt | hgt
    · have hle : k + 1 ≤ b := hlt
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hle
      rcases hdvd with ⟨q, hq⟩
      have h2 : 2 ^ b = 2 * q * 2 ^ k := by rw [hq, pow_succ]; ring
      rw [h2, Nat.add_mul_div_right _ _ (by positivity)]
      omega
    · have hle : b + 1 ≤ k := hgt
      have hsplit : m = m % 2 ^ (b + 1) + 2 ^ (b + 1) * (m / 2 ^ (b + 1)) :=
        (Nat.mod_add_div m (2 ^ (b + 1))).symm
      have hmod_lt : m % 2 ^ (b + 1) < 2 ^ b := by
        have h1 : m % 2 ^ (b + 1) = m % 2 ^ b + 2 ^ b * ((m / 2 ^ b) % 2) := by
          have hd1 := Nat.div_add_mod m (2 ^ b)
          have hd2 := Nat.div_add_mod (m / 2 ^ b) 2
          have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
          have hlt1 : m % 2 ^ b < 2 ^ b := Nat.mod_lt m (by positivity)
          have hlt2 : (m / 2 ^ b) % 2 ≤ 1 := by omega
          have hm : m = 2 ^ (b + 1) * ((m / 2 ^ b) / 2) + (m % 2 ^ b + 2 ^ b * ((m / 2 ^ b) % 2)) := by
            calc
              m = 2 ^ b * (m / 2 ^ b) + m % 2 ^ b := hd1.symm
              _ = 2 ^ b * (2 * ((m / 2 ^ b) / 2) + (m / 2 ^ b) % 2) + m % 2 ^ b := by rw [hd2]
              _ = (2 ^ b * 2) * ((m / 2 ^ b) / 2) + (m % 2 ^ b + 2 ^ b * ((m / 2 ^ b) % 2)) := by ring
              _ = _ := by rw [← hpow]
          have hrem_lt : m % 2 ^ b + 2 ^ b * ((m / 2 ^ b) % 2) < 2 ^ (b + 1) := by
            have hmul : 2 ^ b * ((m / 2 ^ b) % 2) ≤ 2 ^ b * 1 := Nat.mul_le_mul_left _ hlt2
            rw [hpow]; omega
          have hmod := congrArg (· % 2 ^ (b + 1)) hm
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt] at hmod
          exact hmod
        rw [h1, hb]
        simpa using Nat.mod_lt m (by positivity)
      rcases Nat.pow_dvd_pow 2 hle with ⟨q, hq⟩
      have hpow2 : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
      have hsum_lt : m % 2 ^ (b + 1) + 2 ^ b < 2 ^ (b + 1) := by omega
      have hsum_lt_k : m % 2 ^ (b + 1) + 2 ^ b < 2 ^ k := by
        have : 2 ^ (b + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
        omega
      have hm_lt_k : m % 2 ^ (b + 1) < 2 ^ k := by omega
      have heq1 : m / 2 ^ k = (2 ^ (b + 1) * (m / 2 ^ (b + 1))) / 2 ^ k := by
        conv_lhs => rw [hsplit]
        have hq' : 2 ^ (b + 1) * (m / 2 ^ (b + 1)) =
            2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) + 2 ^ k * ((m / 2 ^ (b + 1)) / q) := by
          have := Nat.div_add_mod (m / 2 ^ (b + 1)) q
          calc
            2 ^ (b + 1) * (m / 2 ^ (b + 1))
                = 2 ^ (b + 1) * (q * ((m / 2 ^ (b + 1)) / q) + (m / 2 ^ (b + 1)) % q) := by rw [this]
            _ = 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) + (2 ^ (b + 1) * q) * ((m / 2 ^ (b + 1)) / q) := by ring
            _ = _ := by rw [← hq]
        have hqpos : 0 < q := by
          by_contra hq0
          have : q = 0 := by omega
          rw [this, mul_zero] at hq
          exact absurd hq (by positivity)
        have hrem1 : m % 2 ^ (b + 1) + 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) < 2 ^ k := by
          have hmodq : (m / 2 ^ (b + 1)) % q + 1 ≤ q := Nat.mod_lt _ hqpos
          have hmul : 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q + 1) ≤ 2 ^ (b + 1) * q :=
            Nat.mul_le_mul_left _ hmodq
          rw [mul_add, mul_one, ← hq] at hmul
          omega
        have hrem2 : 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) < 2 ^ k := by omega
        rw [hq', ← add_assoc, add_comm (m % 2 ^ (b + 1) + _), Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt hrem1, add_comm (2 ^ (b + 1) * _), Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt hrem2]
      have heq2 : (m + 2 ^ b) / 2 ^ k = (2 ^ (b + 1) * (m / 2 ^ (b + 1))) / 2 ^ k := by
        have hsplit2 : m + 2 ^ b =
            (m % 2 ^ (b + 1) + 2 ^ b) + 2 ^ (b + 1) * (m / 2 ^ (b + 1)) := by omega
        rw [hsplit2]
        have hqpos : 0 < q := by
          by_contra hq0
          have : q = 0 := by omega
          rw [this, mul_zero] at hq
          exact absurd hq (by positivity)
        have hq' : 2 ^ (b + 1) * (m / 2 ^ (b + 1)) =
            2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) + 2 ^ k * ((m / 2 ^ (b + 1)) / q) := by
          have := Nat.div_add_mod (m / 2 ^ (b + 1)) q
          calc
            2 ^ (b + 1) * (m / 2 ^ (b + 1))
                = 2 ^ (b + 1) * (q * ((m / 2 ^ (b + 1)) / q) + (m / 2 ^ (b + 1)) % q) := by rw [this]
            _ = 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) + (2 ^ (b + 1) * q) * ((m / 2 ^ (b + 1)) / q) := by ring
            _ = _ := by rw [← hq]
        have hrem1 : (m % 2 ^ (b + 1) + 2 ^ b) + 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) < 2 ^ k := by
          have hmodq : (m / 2 ^ (b + 1)) % q + 1 ≤ q := Nat.mod_lt _ hqpos
          have hmul : 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q + 1) ≤ 2 ^ (b + 1) * q :=
            Nat.mul_le_mul_left _ hmodq
          rw [mul_add, mul_one, ← hq] at hmul
          omega
        have hrem2 : 2 ^ (b + 1) * ((m / 2 ^ (b + 1)) % q) < 2 ^ k := by omega
        rw [hq', ← add_assoc, add_comm ((m % 2 ^ (b + 1) + 2 ^ b) + _),
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem1,
          add_comm (2 ^ (b + 1) * _), Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt hrem2]
      rw [heq1, heq2]

lemma div_two_pow_mod_sub_two_pow (m b k : ℕ) (hb : (m / 2 ^ b) % 2 = 1) :
    ((m - 2 ^ b) / 2 ^ k) % 2 = if k = b then 0 else (m / 2 ^ k) % 2 := by
  have hge : 2 ^ b ≤ m := by
    by_contra hlt
    have : m / 2 ^ b = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
    omega
  have hm' : ((m - 2 ^ b) / 2 ^ b) % 2 = 0 := by
    have : m = (m - 2 ^ b) + 2 ^ b := (Nat.sub_add_cancel hge).symm
    have hdiv : m / 2 ^ b = (m - 2 ^ b) / 2 ^ b + 1 := by
      conv_lhs => rw [this]
      exact Nat.add_div_right _ (by positivity)
    omega
  have hadd := div_two_pow_mod_add_two_pow (m - 2 ^ b) b k hm'
  rw [Nat.sub_add_cancel hge] at hadd
  by_cases hkb : k = b
  · subst hkb; simpa using hm'
  · rw [if_neg hkb] at hadd ⊢
    exact hadd.symm

lemma div_two_pow_mod_setBit (acc b k : ℕ) (hb : b ≤ 21) :
    ((setBit acc b) / 2 ^ k) % 2 = if k = b then 1 else (acc / 2 ^ k) % 2 := by
  unfold setBit
  rw [p2_eq b hb]
  by_cases h : (acc / 2 ^ b) % 2 = 1
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    split_ifs with hkb
    · subst hkb; exact h
    · rfl
  · have h0 : (acc / 2 ^ b) % 2 = 0 := by omega
    have hbeq : ((acc / 2 ^ b) % 2 == 1) = false := by simp [h0]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact div_two_pow_mod_add_two_pow acc b k h0

lemma sum_two_pow_div_mod (S : Finset ℕ) (b : ℕ) :
    ((∑ k ∈ S, 2 ^ k) / 2 ^ b) % 2 = if b ∈ S then 1 else 0 := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, add_comm]
    have ha0 : ((∑ k ∈ t, 2 ^ k) / 2 ^ a) % 2 = 0 := by
      rw [ih a]; simp [ha]
    rw [div_two_pow_mod_add_two_pow _ a b ha0, ih b]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]

def maskToEdges (n m : ℕ) : Finset (Fin n × Fin n) :=
  (possibleEdges n).filter fun e => hasEdge m e.1.val e.2.val

lemma maskToEdges_sub (n m : ℕ) : maskToEdges n m ⊆ possibleEdges n :=
  Finset.filter_subset _ _

lemma graph_maskToEdges_adj {n : ℕ} (m : ℕ) (i j : Fin n) :
    (graph (maskToEdges n m)).Adj i j ↔ hasEdge m i.val j.val = true := by
  rw [graph_adj_iff_of_sub (maskToEdges_sub n m)]
  unfold maskToEdges possibleEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · rw [hasEdge_symm]; exact h
  · intro h
    have hne : i ≠ j := by
      intro heq; subst heq; rw [hasEdge_irrefl] at h; exact Bool.false_ne_true h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · refine Or.inr ⟨hgt, ?_⟩
      rw [hasEdge_symm]; exact h

def edgesToMask {n : ℕ} (E : Finset (Fin n × Fin n)) : ℕ :=
  ∑ e ∈ E, p2 (edgeBit e.1.val e.2.val)

lemma edgesToMask_lt {n : ℕ} (hn : n ≤ 7) {E : Finset (Fin n × Fin n)} (hE : E ⊆ possibleEdges n) :
    edgesToMask E < 2 ^ (n * (n - 1) / 2) := by
  unfold edgesToMask
  let S := E.image fun e => edgeBit e.1.val e.2.val
  have hinj : Set.InjOn (fun e : Fin n × Fin n => edgeBit e.1.val e.2.val) (E : Set (Fin n × Fin n)) := by
    intro e1 he1 e2 he2 hEq
    have h1 : e1.1.val < e1.2.val := (Finset.mem_filter.mp (hE he1)).2
    have h2 : e2.1.val < e2.2.val := (Finset.mem_filter.mp (hE he2)).2
    rcases edgeBit_inj_of_lt7 e1.1.val (by omega) e1.2.val (by omega)
        e2.1.val (by omega) e2.2.val (by omega) h1 h2 hEq with ⟨ha, hb⟩
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hsum : (∑ e ∈ E, p2 (edgeBit e.1.val e.2.val)) = ∑ k ∈ S, 2 ^ k := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 : e.1.val < e.2.val := (Finset.mem_filter.mp (hE he)).2
    exact p2_eq _ (Nat.le_of_lt (edgeBit_lt21 e.1.val (by omega) e.2.val (by omega) h1))
  rw [hsum]
  have hS_sub : S ⊆ Finset.range (n * (n - 1) / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    have h1 : e.1.val < e.2.val := (Finset.mem_filter.mp (hE he)).2
    exact Finset.mem_range.mpr (edgeBit_lt_of_le7 n hn e.1.val e.1.isLt e.2.val e.2.isLt h1)
  have hle : ∑ k ∈ S, 2 ^ k ≤ ∑ k ∈ Finset.range (n * (n - 1) / 2), 2 ^ k :=
    Finset.sum_le_sum_of_subset hS_sub
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact lt_of_le_of_lt hle (hgeom _)

lemma maskToEdges_edgesToMask {n : ℕ} (hn : n ≤ 7) {E : Finset (Fin n × Fin n)}
    (hE : E ⊆ possibleEdges n) :
    maskToEdges n (edgesToMask E) = E := by
  let S := E.image fun e => edgeBit e.1.val e.2.val
  have hinj : Set.InjOn (fun e : Fin n × Fin n => edgeBit e.1.val e.2.val) (E : Set (Fin n × Fin n)) := by
    intro e1 he1 e2 he2 hEq
    have h1 : e1.1.val < e1.2.val := (Finset.mem_filter.mp (hE he1)).2
    have h2 : e2.1.val < e2.2.val := (Finset.mem_filter.mp (hE he2)).2
    rcases edgeBit_inj_of_lt7 e1.1.val (by omega) e1.2.val (by omega)
        e2.1.val (by omega) e2.2.val (by omega) h1 h2 hEq with ⟨ha, hb⟩
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hsum : edgesToMask E = ∑ k ∈ S, 2 ^ k := by
    unfold edgesToMask
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 : e.1.val < e.2.val := (Finset.mem_filter.mp (hE he)).2
    exact p2_eq _ (Nat.le_of_lt (edgeBit_lt21 e.1.val (by omega) e.2.val (by omega) h1))
  ext e
  unfold maskToEdges
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he_poss, hhas⟩
    have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he_poss).2
    have hne : (e.1.val == e.2.val) = false := beq_false_of_ne (ne_of_lt hlt)
    unfold hasEdge at hhas
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt, beq_iff_eq] at hhas
    rw [hsum, p2_eq _ (Nat.le_of_lt (edgeBit_lt21 e.1.val (by omega) e.2.val (by omega) hlt)),
      sum_two_pow_div_mod] at hhas
    have hmemS : edgeBit e.1.val e.2.val ∈ S := by
      by_contra hnot; simp [hnot] at hhas
    rcases Finset.mem_image.mp hmemS with ⟨e', he', hEq⟩
    have hlt' : e'.1.val < e'.2.val := (Finset.mem_filter.mp (hE he')).2
    rcases edgeBit_inj_of_lt7 e'.1.val (by omega) e'.2.val (by omega)
        e.1.val (by omega) e.2.val (by omega) hlt' hlt hEq with ⟨ha, hb⟩
    have : e' = e := Prod.ext (Fin.ext ha) (Fin.ext hb)
    rwa [← this]
  · intro he
    refine ⟨hE he, ?_⟩
    have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp (hE he)).2
    have hne : (e.1.val == e.2.val) = false := beq_false_of_ne (ne_of_lt hlt)
    unfold hasEdge
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt, beq_iff_eq]
    rw [hsum, p2_eq _ (Nat.le_of_lt (edgeBit_lt21 e.1.val (by omega) e.2.val (by omega) hlt)),
      sum_two_pow_div_mod]
    have hmemS : edgeBit e.1.val e.2.val ∈ S := Finset.mem_image.mpr ⟨e, he, rfl⟩
    simp [hmemS]

lemma degAtAux_eq {n : ℕ} (m v : ℕ) :
    ∀ k ≤ n, ∀ acc,
      degAtAux m v k acc =
        acc + (Finset.univ.filter fun u : Fin n => u.val < k ∧ hasEdge m u.val v = true).card := by
  intro k
  induction k with
  | zero =>
    intro _ acc
    simp [degAtAux]
  | succ k ih =>
    intro hk acc
    unfold degAtAux
    rw [ih (by omega)]
    have hsplit :
        (Finset.univ.filter fun u : Fin n => u.val < k + 1 ∧ hasEdge m u.val v = true).card =
          (Finset.univ.filter fun u : Fin n => u.val < k ∧ hasEdge m u.val v = true).card +
            (if hasEdge m k v = true then 1 else 0) := by
      let S1 := Finset.univ.filter fun u : Fin n => u.val < k ∧ hasEdge m u.val v = true
      let vk : Fin n := ⟨k, hk⟩
      by_cases h : hasEdge m k v = true
      · have heq :
            (Finset.univ.filter fun u : Fin n => u.val < k + 1 ∧ hasEdge m u.val v = true) =
              insert vk S1 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S1, vk,
            Fin.ext_iff]
          constructor
          · rintro ⟨hlt, hedge⟩
            by_cases huk : u.val = k
            · exact Or.inl huk
            · exact Or.inr ⟨by omega, hedge⟩
          · rintro (huk | ⟨hlt, hedge⟩)
            · exact ⟨by omega, by rwa [huk]⟩
            · exact ⟨by omega, hedge⟩
        have hnotmem : vk ∉ S1 := by simp [S1, vk]
        rw [heq, Finset.card_insert_of_notMem hnotmem, if_pos h]
      · have heq :
            (Finset.univ.filter fun u : Fin n => u.val < k + 1 ∧ hasEdge m u.val v = true) = S1 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]
          constructor
          · rintro ⟨hlt, hedge⟩
            refine ⟨?_, hedge⟩
            by_contra hge
            have huk : u.val = k := by omega
            rw [huk] at hedge
            exact h hedge
          · rintro ⟨hlt, hedge⟩
            exact ⟨by omega, hedge⟩
        rw [heq, if_neg h, add_zero]
    rw [hsplit]
    split_ifs <;> omega

lemma degAt_eq {n : ℕ} (m : ℕ) (v : Fin n) :
    degAt n m v.val =
      (open Classical in (Finset.univ.filter fun u : Fin n => (graph (maskToEdges n m)).Adj u v).card) := by
  classical
  unfold degAt
  rw [degAtAux_eq m v.val n le_rfl 0, zero_add]
  congr 1
  ext u
  simp [graph_maskToEdges_adj]

lemma isPermJ_sound (p pi : ℕ) :
    ∀ k, isPermJ p pi k = true → ∀ j < k, pi ≠ permAt p j := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h j hj
    unfold isPermJ at h
    rw [Bool.and_eq_true] at h
    by_cases hjk : j = k
    · subst hjk; exact bne_iff_ne.mp h.1
    · exact ih h.2 j (by omega)

lemma isPermI_sound (n p : ℕ) :
    ∀ k, isPermI n p k = true →
      (∀ i < k, permAt p i < n) ∧ (∀ i < k, ∀ j < i, permAt p i ≠ permAt p j) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ h => by omega, fun _ h => by omega⟩
  | succ k ih =>
    intro h
    unfold isPermI at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have ⟨h1, h2⟩ := ih h.2
    have hlt : permAt p k < n := decide_eq_true_eq.mp h.1.1
    have hne : ∀ j < k, permAt p k ≠ permAt p j := isPermJ_sound p (permAt p k) k h.1.2
    refine ⟨fun i hi => ?_, fun i hi j hji => ?_⟩
    · by_cases hik : i = k
      · subst hik; exact hlt
      · exact h1 i (by omega)
    · by_cases hik : i = k
      · subst hik; exact hne j hji
      · exact h2 i (by omega) j hji

lemma isoCheckI_sound (m1 m2 p j pj : ℕ) :
    ∀ k, isoCheckI m1 m2 p j pj k = true →
      ∀ i < k, hasEdge m1 i j = hasEdge m2 (permAt p i) pj := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h i hi
    unfold isoCheckI at h
    rw [Bool.and_eq_true] at h
    by_cases hik : i = k
    · subst hik; exact beq_iff_eq.mp h.1
    · exact ih h.2 i (by omega)

lemma isoCheckJ_sound (m1 m2 p : ℕ) :
    ∀ k, isoCheckJ m1 m2 p k = true →
      ∀ i j, i < j → j < k → hasEdge m1 i j = hasEdge m2 (permAt p i) (permAt p j) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hj; omega
  | succ k ih =>
    intro h i j hij hjk
    unfold isoCheckJ at h
    rw [Bool.and_eq_true] at h
    by_cases hjk' : j = k
    · subst hjk'; exact isoCheckI_sound m1 m2 p j (permAt p j) j h.1 i hij
    · exact ih h.2 i j hij (by omega)

lemma isoCheck_sound {n : ℕ} (m1 m2 p : ℕ) (h : isoCheck n m1 m2 p = true) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i j : Fin n,
        (graph (maskToEdges n m1)).Adj i j ↔ (graph (maskToEdges n m2)).Adj (σ i) (σ j) := by
  unfold isoCheck isPerm at h
  rw [Bool.and_eq_true] at h
  have ⟨hlt, hne⟩ := isPermI_sound n p n h.1
  have hadj := isoCheckJ_sound m1 m2 p n h.2
  let f : Fin n → Fin n := fun i => ⟨permAt p i.val, hlt i.val i.isLt⟩
  have hbij : Function.Bijective f := by
    rw [← Finite.injective_iff_bijective]
    intro i j hf
    by_contra hne_ij
    have hEq : permAt p i.val = permAt p j.val := congrArg Fin.val hf
    rcases lt_or_gt_of_ne hne_ij with h1 | h2
    · exact hne j.val j.isLt i.val h1 hEq.symm
    · exact hne i.val i.isLt j.val h2 hEq
  refine ⟨Equiv.ofBijective f hbij, fun i j => ?_⟩
  rw [graph_maskToEdges_adj, graph_maskToEdges_adj]
  change hasEdge m1 i.val j.val = true ↔ hasEdge m2 (permAt p i.val) (permAt p j.val) = true
  by_cases hij : i = j
  · subst hij; simp [hasEdge_irrefl]
  · rcases lt_or_gt_of_ne hij with h1 | h2
    · rw [hadj i.val j.val h1 j.isLt]
    · rw [hasEdge_symm m1 i.val j.val, hasEdge_symm m2 (permAt p i.val) (permAt p j.val),
        hadj j.val i.val h2 i.isLt]

lemma linCoeff_of_isoCheck {n : ℕ} (m1 m2 p : ℕ) (h : isoCheck n m1 m2 p = true) :
    linCoeff (maskToEdges n m1) = linCoeff (maskToEdges n m2) := by
  obtain ⟨σ, hσ⟩ := isoCheck_sound m1 m2 p h
  exact linCoeff_iso (maskToEdges_sub n m1) (maskToEdges_sub n m2) σ hσ

lemma maskToEdges_sub_edge {n : ℕ} (hn : n ≤ 7) (m u v : ℕ)
    (huv : u < v) (hvn : v < n) (hedge : hasEdge m u v = true) :
    maskToEdges n (m - p2 (edgeBit u v)) =
      (maskToEdges n m).erase (⟨u, by omega⟩, ⟨v, hvn⟩) := by
  have hb_lt : edgeBit u v < 21 := edgeBit_lt21 u (by omega) v (by omega) huv
  have hbit1 : (m / 2 ^ edgeBit u v) % 2 = 1 := by
    unfold hasEdge at hedge
    have hne : (u == v) = false := beq_false_of_ne (ne_of_lt huv)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, huv, beq_iff_eq] at hedge
    rwa [p2_eq _ hb_lt.le] at hedge
  ext ⟨a, b⟩
  unfold maskToEdges
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hab_poss, hhas⟩
    have hab_lt : a.val < b.val := (Finset.mem_filter.mp hab_poss).2
    have hkb : edgeBit a.val b.val < 21 := edgeBit_lt21 a.val (by omega) b.val (by omega) hab_lt
    unfold hasEdge at hhas
    have hne : (a.val == b.val) = false := beq_false_of_ne (ne_of_lt hab_lt)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hab_lt, beq_iff_eq] at hhas
    rw [p2_eq _ hb_lt.le, p2_eq _ hkb.le, div_two_pow_mod_sub_two_pow m _ _ hbit1] at hhas
    by_cases heq : edgeBit a.val b.val = edgeBit u v
    · simp [heq] at hhas
    · rw [if_neg heq] at hhas
      refine ⟨fun hpair => ?_, hab_poss, ?_⟩
      · rcases Prod.mk.inj hpair with ⟨ha, hb⟩
        have ha' : a.val = u := congrArg Fin.val ha
        have hb' : b.val = v := congrArg Fin.val hb
        exact heq (by rw [ha', hb'])
      · unfold hasEdge
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hab_lt, beq_iff_eq, p2_eq _ hkb.le]
        exact hhas
  · rintro ⟨hne_uv, hab_poss, hhas⟩
    refine ⟨hab_poss, ?_⟩
    have hab_lt : a.val < b.val := (Finset.mem_filter.mp hab_poss).2
    have hkb : edgeBit a.val b.val < 21 := edgeBit_lt21 a.val (by omega) b.val (by omega) hab_lt
    have hne : (a.val == b.val) = false := beq_false_of_ne (ne_of_lt hab_lt)
    unfold hasEdge at hhas ⊢
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hab_lt, beq_iff_eq] at hhas ⊢
    rw [p2_eq _ hb_lt.le, p2_eq _ hkb.le, div_two_pow_mod_sub_two_pow m _ _ hbit1]
    have hbit_ne : edgeBit a.val b.val ≠ edgeBit u v := fun hEq => by
      rcases edgeBit_inj_of_lt7 a.val (by omega) b.val (by omega) u (by omega) v (by omega) hab_lt huv hEq with ⟨ha, hb⟩
      exact hne_uv (Prod.ext (Fin.ext ha) (Fin.ext hb))
    rw [if_neg hbit_ne]
    rwa [p2_eq _ hkb.le] at hhas

lemma contractMaskI_spec {n : ℕ} (hn : n ≤ 7) (m u v j : ℕ) (huv : u < v) (hvn : v < n)
    (hjn : j < n) :
    ∀ k ≤ j, ∀ acc, ∀ b < 21,
      ((contractMaskI m u v j k acc) / 2 ^ b) % 2 = 1 ↔
        (acc / 2 ^ b) % 2 = 1 ∨
          ∃ i < k, hasEdge m i j = true ∧ phiContract u v i ≠ phiContract u v j ∧
            (if phiContract u v i < phiContract u v j
              then edgeBit (phiContract u v i) (phiContract u v j)
              else edgeBit (phiContract u v j) (phiContract u v i)) = b := by
  intro k
  induction k with
  | zero =>
    intro _ acc b _
    simp [contractMaskI]
  | succ k ih =>
    intro hk acc b hb
    unfold contractMaskI
    rw [ih (by omega) _ b hb]
    have hphi_lt : ∀ x < n, phiContract u v x < n - 1 := by
      intro x hx; unfold phiContract; split_ifs <;> omega
    have hstep :
        ((if hasEdge m k j = true then
            if phiContract u v k == phiContract u v j then acc
            else setBit acc (if phiContract u v k < phiContract u v j
              then edgeBit (phiContract u v k) (phiContract u v j)
              else edgeBit (phiContract u v j) (phiContract u v k))
          else acc) / 2 ^ b) % 2 = 1 ↔
        (acc / 2 ^ b) % 2 = 1 ∨
          (hasEdge m k j = true ∧ phiContract u v k ≠ phiContract u v j ∧
            (if phiContract u v k < phiContract u v j
              then edgeBit (phiContract u v k) (phiContract u v j)
              else edgeBit (phiContract u v j) (phiContract u v k)) = b) := by
      by_cases hedge : hasEdge m k j = true
      · simp only [hedge, ↓reduceIte, true_and]
        by_cases hpeq : phiContract u v k = phiContract u v j
        · simp [hpeq]
        · have hbeq : (phiContract u v k == phiContract u v j) = false := beq_false_of_ne hpeq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have htarget_lt :
              (if phiContract u v k < phiContract u v j
                then edgeBit (phiContract u v k) (phiContract u v j)
                else edgeBit (phiContract u v j) (phiContract u v k)) < 21 := by
            have hk' := hphi_lt k (by omega)
            have hj' := hphi_lt j hjn
            split_ifs with hlt
            · exact edgeBit_lt21 _ (by omega) _ (by omega) hlt
            · exact edgeBit_lt21 _ (by omega) _ (by omega) (by omega)
          rw [div_two_pow_mod_setBit acc _ b htarget_lt.le]
          by_cases heqb : b = (if phiContract u v k < phiContract u v j
              then edgeBit (phiContract u v k) (phiContract u v j)
              else edgeBit (phiContract u v j) (phiContract u v k))
          · simp only [heqb, ↓reduceIte, true_iff]
            exact Or.inr ⟨hpeq, trivial⟩
          · have heqb' : ¬ (if phiContract u v k < phiContract u v j
                then edgeBit (phiContract u v k) (phiContract u v j)
                else edgeBit (phiContract u v j) (phiContract u v k)) = b := Ne.symm heqb
            simp [heqb, heqb']
      · simp [hedge]
    rw [hstep]
    constructor
    · rintro ((hacc | hcur) | ⟨i, hi, rest⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hcur⟩
      · exact Or.inr ⟨i, by omega, rest⟩
    · rintro (hacc | ⟨i, hi, rest⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases hik : i = k
        · subst hik; exact Or.inl (Or.inr rest)
        · exact Or.inr ⟨i, by omega, rest⟩

lemma contractMaskJ_spec {n : ℕ} (hn : n ≤ 7) (m u v : ℕ) (huv : u < v) (hvn : v < n) :
    ∀ k ≤ n, ∀ acc, ∀ b < 21,
      ((contractMaskJ m u v k acc) / 2 ^ b) % 2 = 1 ↔
        (acc / 2 ^ b) % 2 = 1 ∨
          ∃ i j, i < j ∧ j < k ∧ hasEdge m i j = true ∧ phiContract u v i ≠ phiContract u v j ∧
            (if phiContract u v i < phiContract u v j
              then edgeBit (phiContract u v i) (phiContract u v j)
              else edgeBit (phiContract u v j) (phiContract u v i)) = b := by
  intro k
  induction k with
  | zero => intro _ acc b _; simp [contractMaskJ]
  | succ k ih =>
    intro hk acc b hb
    unfold contractMaskJ
    rw [ih (by omega) _ b hb, contractMaskI_spec hn m u v k huv hvn hk k le_rfl acc b hb]
    constructor
    · rintro ((hacc | ⟨i, hi, rest⟩) | ⟨i, j, hij, hjk, rest⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨i, k, hi, Nat.lt_succ_self k, rest⟩
      · exact Or.inr ⟨i, j, hij, by omega, rest⟩
    · rintro (hacc | ⟨i, j, hij, hjk, rest⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases hjk' : j = k
        · subst hjk'; exact Or.inl (Or.inr ⟨i, hij, rest⟩)
        · exact Or.inr ⟨i, j, hij, by omega, rest⟩

lemma maskToEdges_contractMask {n : ℕ} (hn : n + 1 ≤ 7) (m u v : ℕ)
    (huv : u < v) (hvn : v < n + 1) :
    maskToEdges n (contractMask (n + 1) m u v) =
      contractEdges (maskToEdges (n + 1) m) ⟨u, by omega⟩ ⟨v, hvn⟩ huv := by
  classical
  ext ⟨p, q⟩
  change (p, q) ∈ (possibleEdges n).filter (fun e => hasEdge (contractMask (n + 1) m u v) e.1.val e.2.val = true) ↔
    (p, q) ∈ (possibleEdges n).filter (fun e => ∃ a b : Fin (n + 1),
      contractVert ⟨u, by omega⟩ ⟨v, hvn⟩ huv a = e.1 ∧
      contractVert ⟨u, by omega⟩ ⟨v, hvn⟩ huv b = e.2 ∧
      (graph (maskToEdges (n + 1) m)).Adj a b)
  simp only [Finset.mem_filter]
  refine and_congr_right fun hpq => ?_
  have hpq_lt : p.val < q.val := (Finset.mem_filter.mp hpq).2
  have hb_lt : edgeBit p.val q.val < 21 := edgeBit_lt21 p.val (by omega) q.val (by omega) hpq_lt
  have hne : (p.val == q.val) = false := beq_false_of_ne (ne_of_lt hpq_lt)
  unfold hasEdge
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hpq_lt, beq_iff_eq, p2_eq _ hb_lt.le]
  unfold contractMask
  rw [contractMaskJ_spec hn m u v huv hvn (n + 1) le_rfl 0 (edgeBit p.val q.val) hb_lt]
  simp only [Nat.zero_div, Nat.zero_mod, zero_ne_one, false_or]
  have hphi_eq : ∀ x : Fin (n + 1), (contractVert ⟨u, by omega⟩ ⟨v, hvn⟩ huv x).val = phiContract u v x.val := by
    intro x; rw [contractVert_val]; unfold phiContract
    by_cases h1 : x.val < v
    · simp [h1]
    · by_cases h2 : x.val = v
      · simp [h2]
      · have h2' : (x.val == v) = false := beq_false_of_ne h2
        simp [h1, h2, h2']
  constructor
  · rintro ⟨i, j, hij, hjn, hedge, hphi_ne, hbit_eq⟩
    have hi_lt : i < n + 1 := by omega
    let fi : Fin (n + 1) := ⟨i, hi_lt⟩
    let fj : Fin (n + 1) := ⟨j, hjn⟩
    have hphi_i_lt : phiContract u v i < n := by unfold phiContract; split_ifs <;> omega
    have hphi_j_lt : phiContract u v j < n := by unfold phiContract; split_ifs <;> omega
    by_cases hord : phiContract u v i < phiContract u v j
    · rw [if_pos hord] at hbit_eq
      rcases edgeBit_inj_of_lt7 _ (by omega) _ (by omega) p.val (by omega) q.val (by omega)
          hord hpq_lt hbit_eq with ⟨ha, hb⟩
      refine ⟨fi, fj, Fin.ext ((hphi_eq fi).trans ha), Fin.ext ((hphi_eq fj).trans hb), ?_⟩
      exact (graph_maskToEdges_adj m fi fj).mpr hedge
    · rw [if_neg hord] at hbit_eq
      have hord' : phiContract u v j < phiContract u v i := by omega
      rcases edgeBit_inj_of_lt7 _ (by omega) _ (by omega) p.val (by omega) q.val (by omega)
          hord' hpq_lt hbit_eq with ⟨ha, hb⟩
      refine ⟨fj, fi, Fin.ext ((hphi_eq fj).trans ha), Fin.ext ((hphi_eq fi).trans hb), ?_⟩
      exact ((graph_maskToEdges_adj m fi fj).mpr hedge).symm
  · rintro ⟨a, b, ha, hb, hab⟩
    have hhas : hasEdge m a.val b.val = true := (graph_maskToEdges_adj m a b).mp hab
    have hpa : phiContract u v a.val = p.val := (hphi_eq a).symm.trans (congrArg Fin.val ha)
    have hqb : phiContract u v b.val = q.val := (hphi_eq b).symm.trans (congrArg Fin.val hb)
    rcases lt_or_gt_of_ne hab.1 with h1 | h2
    · refine ⟨a.val, b.val, h1, b.isLt, hhas, ?_, ?_⟩
      · rw [hpa, hqb]; exact ne_of_lt hpq_lt
      · rw [hpa, hqb, if_pos hpq_lt]
    · refine ⟨b.val, a.val, h2, a.isLt, by rw [hasEdge_symm]; exact hhas, ?_, ?_⟩
      · rw [hpa, hqb]; exact ne_of_gt hpq_lt
      · rw [hpa, hqb, if_neg (Nat.not_lt.mpr hpq_lt.le)]

lemma removeVertMaskI_spec {n : ℕ} (hn : n ≤ 7) (m w j : ℕ) (hwn : w < n) (hjn : j < n)
    (hjw : j ≠ w) :
    ∀ k ≤ j, ∀ acc, ∀ b < 21,
      ((removeVertMaskI m w j k acc) / 2 ^ b) % 2 = 1 ↔
        (acc / 2 ^ b) % 2 = 1 ∨
          ∃ i < k, i ≠ w ∧ hasEdge m i j = true ∧
            (if phiRemove w i < phiRemove w j
              then edgeBit (phiRemove w i) (phiRemove w j)
              else edgeBit (phiRemove w j) (phiRemove w i)) = b := by
  intro k
  induction k with
  | zero => intro _ acc b _; simp [removeVertMaskI]
  | succ k ih =>
    intro hk acc b hb
    unfold removeVertMaskI
    rw [ih (by omega) _ b hb]
    have hphi_lt : ∀ x < n, x ≠ w → phiRemove w x < n - 1 := by
      intro x hx hxw; unfold phiRemove; split_ifs <;> omega
    have hstep :
        ((if k == w then acc
          else if hasEdge m k j = true then
            setBit acc (if phiRemove w k < phiRemove w j
              then edgeBit (phiRemove w k) (phiRemove w j)
              else edgeBit (phiRemove w j) (phiRemove w k))
          else acc) / 2 ^ b) % 2 = 1 ↔
        (acc / 2 ^ b) % 2 = 1 ∨
          (k ≠ w ∧ hasEdge m k j = true ∧
            (if phiRemove w k < phiRemove w j
              then edgeBit (phiRemove w k) (phiRemove w j)
              else edgeBit (phiRemove w j) (phiRemove w k)) = b) := by
      by_cases hkw : k = w
      · simp [hkw]
      · have hbeq : (k == w) = false := beq_false_of_ne hkw
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hedge : hasEdge m k j = true
        · simp only [hedge, ↓reduceIte, true_and]
          have hne_phi : phiRemove w k ≠ phiRemove w j := by
            unfold phiRemove; split_ifs <;> omega
          have htarget_lt :
              (if phiRemove w k < phiRemove w j
                then edgeBit (phiRemove w k) (phiRemove w j)
                else edgeBit (phiRemove w j) (phiRemove w k)) < 21 := by
            have hk' := hphi_lt k (by omega) hkw
            have hj' := hphi_lt j hjn hjw
            split_ifs with hlt
            · exact edgeBit_lt21 _ (by omega) _ (by omega) hlt
            · exact edgeBit_lt21 _ (by omega) _ (by omega) (by omega)
          rw [div_two_pow_mod_setBit acc _ b htarget_lt.le]
          by_cases heqb : b = (if phiRemove w k < phiRemove w j
              then edgeBit (phiRemove w k) (phiRemove w j)
              else edgeBit (phiRemove w j) (phiRemove w k))
          · simp only [heqb, ↓reduceIte, true_iff]
            exact Or.inr ⟨hkw, trivial⟩
          · have heqb' : ¬ (if phiRemove w k < phiRemove w j
                then edgeBit (phiRemove w k) (phiRemove w j)
                else edgeBit (phiRemove w j) (phiRemove w k)) = b := Ne.symm heqb
            simp [heqb, heqb']
        · simp [hedge]
    rw [hstep]
    constructor
    · rintro ((hacc | hcur) | ⟨i, hi, rest⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hcur⟩
      · exact Or.inr ⟨i, by omega, rest⟩
    · rintro (hacc | ⟨i, hi, rest⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases hik : i = k
        · subst hik; exact Or.inl (Or.inr rest)
        · exact Or.inr ⟨i, by omega, rest⟩

lemma removeVertMaskJ_spec {n : ℕ} (hn : n ≤ 7) (m w : ℕ) (hwn : w < n) :
    ∀ k ≤ n, ∀ acc, ∀ b < 21,
      ((removeVertMaskJ m w k acc) / 2 ^ b) % 2 = 1 ↔
        (acc / 2 ^ b) % 2 = 1 ∨
          ∃ i j, i < j ∧ j < k ∧ i ≠ w ∧ j ≠ w ∧ hasEdge m i j = true ∧
            (if phiRemove w i < phiRemove w j
              then edgeBit (phiRemove w i) (phiRemove w j)
              else edgeBit (phiRemove w j) (phiRemove w i)) = b := by
  intro k
  induction k with
  | zero => intro _ acc b _; simp [removeVertMaskJ]
  | succ k ih =>
    intro hk acc b hb
    unfold removeVertMaskJ
    by_cases hkw : k = w
    · have hbeq : (k == w) = true := beq_iff_eq.mpr hkw
      simp only [hbeq, ↓reduceIte]
      rw [ih (by omega) acc b hb]
      constructor
      · rintro (hacc | ⟨i, j, hij, hjk, rest⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨i, j, hij, by omega, rest⟩
      · rintro (hacc | ⟨i, j, hij, hjk, hiw, hjw, rest⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨i, j, hij, by omega, hiw, hjw, rest⟩
    · have hbeq : (k == w) = false := beq_false_of_ne hkw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega) _ b hb, removeVertMaskI_spec hn m w k hwn hk hkw k le_rfl acc b hb]
      constructor
      · rintro ((hacc | ⟨i, hi, hiw, rest⟩) | ⟨i, j, hij, hjk, rest⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨i, k, hi, Nat.lt_succ_self k, hiw, hkw, rest⟩
        · exact Or.inr ⟨i, j, hij, by omega, rest⟩
      · rintro (hacc | ⟨i, j, hij, hjk, hiw, hjw, rest⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases hjk' : j = k
          · subst hjk'; exact Or.inl (Or.inr ⟨i, hij, hiw, rest⟩)
          · exact Or.inr ⟨i, j, hij, by omega, hiw, hjw, rest⟩

lemma maskToEdges_removeVertMask {n : ℕ} (hn : n + 1 ≤ 7) (m : ℕ) (w : Fin (n + 1)) :
    maskToEdges n (removeVertMask (n + 1) m w.val) =
      removeVertEdges (maskToEdges (n + 1) m) w := by
  classical
  ext ⟨p, q⟩
  change (p, q) ∈ (possibleEdges n).filter (fun e => hasEdge (removeVertMask (n + 1) m w.val) e.1.val e.2.val = true) ↔
    (p, q) ∈ (possibleEdges n).filter (fun e => (graph (maskToEdges (n + 1) m)).Adj (w.succAbove e.1) (w.succAbove e.2))
  simp only [Finset.mem_filter]
  refine and_congr_right fun hpq => ?_
  have hpq_lt : p.val < q.val := (Finset.mem_filter.mp hpq).2
  have hb_lt : edgeBit p.val q.val < 21 := edgeBit_lt21 p.val (by omega) q.val (by omega) hpq_lt
  have hne : (p.val == q.val) = false := beq_false_of_ne (ne_of_lt hpq_lt)
  unfold hasEdge
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hpq_lt, beq_iff_eq, p2_eq _ hb_lt.le]
  unfold removeVertMask
  rw [removeVertMaskJ_spec hn m w.val w.isLt (n + 1) le_rfl 0 (edgeBit p.val q.val) hb_lt]
  simp only [Nat.zero_div, Nat.zero_mod, zero_ne_one, false_or]
  rw [graph_maskToEdges_adj]
  have hphi_succ : ∀ z : Fin n, phiRemove w.val (w.succAbove z).val = z.val := by
    intro z
    unfold phiRemove Fin.succAbove
    by_cases hz : z.castSucc < w
    · have hz' : z.val < w.val := hz
      simp [hz, hz']
    · have hle : w.val ≤ z.val := Nat.not_lt.mp hz
      have hnot : ¬ z.val + 1 < w.val := by omega
      simp [hz, hnot]
  constructor
  · rintro ⟨i, j, hij, hjn, hiw, hjw, hedge, hbit_eq⟩
    have hphi_lt : phiRemove w.val i < phiRemove w.val j := by
      unfold phiRemove; split_ifs <;> omega
    rw [if_pos hphi_lt] at hbit_eq
    have hi' : phiRemove w.val i < n := by unfold phiRemove; split_ifs <;> omega
    have hj' : phiRemove w.val j < n := by unfold phiRemove; split_ifs <;> omega
    rcases edgeBit_inj_of_lt7 _ (by omega) _ (by omega) p.val (by omega) q.val (by omega)
        hphi_lt hpq_lt hbit_eq with ⟨ha, hb⟩
    have hip : (w.succAbove p).val = i := by
      unfold Fin.succAbove; unfold phiRemove at ha
      by_cases h1 : p.castSucc < w
      · have h1' : p.val < w.val := h1
        simp only [h1, ↓reduceIte, Fin.val_castSucc]
        split_ifs at ha <;> omega
      · have h1' : w.val ≤ p.val := Nat.not_lt.mp h1
        simp only [h1, ↓reduceIte, Fin.val_succ]
        split_ifs at ha <;> omega
    have hjq : (w.succAbove q).val = j := by
      unfold Fin.succAbove; unfold phiRemove at hb
      by_cases h1 : q.castSucc < w
      · have h1' : q.val < w.val := h1
        simp only [h1, ↓reduceIte, Fin.val_castSucc]
        split_ifs at hb <;> omega
      · have h1' : w.val ≤ q.val := Nat.not_lt.mp h1
        simp only [h1, ↓reduceIte, Fin.val_succ]
        split_ifs at hb <;> omega
    rw [hip, hjq]
    exact hedge
  · intro hedge
    refine ⟨(w.succAbove p).val, (w.succAbove q).val, Fin.succAbove_lt_succAbove_iff.mpr hpq_lt,
      (w.succAbove q).isLt,
      fun h => Fin.succAbove_ne w p (Fin.ext h),
      fun h => Fin.succAbove_ne w q (Fin.ext h),
      hedge, ?_⟩
    rw [hphi_succ p, hphi_succ q, if_pos hpq_lt]

/-! ### Checker soundness theorems -/

lemma checkDCList_mem (n prevLen : ℕ) (tPrev tCur : BTree (ℕ × ℤ)) :
    ∀ (start : ℕ) (L : List (ℕ × ℕ × ℕ)),
      checkDCList n prevLen tPrev tCur start L = true →
        ∀ k < L.length, ∃ dc, checkDCRow n prevLen tPrev tCur (start + k) dc = true := by
  intro start L
  induction L generalizing start with
  | nil => intro _ k hk; simp at hk
  | cons dc rest ih =>
    intro h k hk
    unfold checkDCList at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨dc, by simpa using h.1⟩
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have hres := ih (start + 1) h.2 k' hk'
      have heq : start + 1 + k' = start + (k' + 1) := by omega
      rwa [heq] at hres

lemma checkDC_sound (n prevLen curLen : ℕ) (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (tPrev tCur : BTree (ℕ × ℤ))
    (hPrev : ∀ j < prevLen, linCoeff (maskToEdges (n - 1) (tPrev.get j).1) = (tPrev.get j).2)
    (hRows : ∀ idx < curLen, ∃ dc, checkDCRow n prevLen tPrev tCur idx dc = true) :
    ∀ idx < curLen, linCoeff (maskToEdges n (tCur.get idx).1) = (tCur.get idx).2 := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx
    obtain ⟨dc, hdc⟩ := hRows idx hidx
    unfold checkDCRow at hdc
    dsimp only at hdc
    set m := (tCur.get idx).1
    set val := (tCur.get idx).2
    set head := dc.1
    set perm1 := dc.2.1
    set perm2 := dc.2.2
    set tag := head % 4
    by_cases htag0 : tag = 0
    · have hbeq : (tag == 0) = true := beq_iff_eq.mpr htag0
      simp only [hbeq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, intEq_iff] at hdc
      rcases hdc with ⟨hm0, hval⟩
      have hempty : maskToEdges n m = ∅ := by
        have hzero : ∀ i j, hasEdge 0 i j = false := fun i j => by
          unfold hasEdge
          by_cases h1 : i = j
          · simp [h1]
          · have hb : (i == j) = false := beq_false_of_ne h1
            by_cases h2 : i < j <;> simp [hb, h2]
        have hm' : m = 0 := hm0
        rw [hm']
        ext e
        simp only [maskToEdges, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _
        simp [hzero]
      rw [hempty, hval]
      by_cases hn_eq1 : n = 1
      · subst hn_eq1; simpa using linCoeff_empty_one
      · rw [if_neg hn_eq1]
        apply linCoeff_isolated (by omega) ⟨0, by omega⟩
        intro u hu
        rcases hu.2 with h1 | h2
        · exact Finset.notMem_empty _ h1
        · exact Finset.notMem_empty _ h2
    · have hbeq0 : (tag == 0) = false := beq_false_of_ne htag0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hdc
      set u := (head / 4) % 8
      set v := (head / 32) % 8
      set w := (head / 256) % 8
      set j1 := (head / 2048) % 1024
      set j2 := head / 2097152
      set ebit := p2 (edgeBit u v)
      have hguard : (u < v && v < n && hasEdge m u v && j2 < prevLen) = true := by
        by_contra hnot
        have hf : (u < v && v < n && hasEdge m u v && j2 < prevLen) = false :=
          Bool.eq_false_iff.mpr hnot
        simp [hf] at hdc
      simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      rcases hguard with ⟨⟨⟨huv, hvn⟩, hedge⟩, hj2⟩
      set mDel := m - ebit
      set mCon := contractMask n m u v
      have hisoCon : isoCheck (n - 1) mCon (tPrev.get j2).1 perm2 = true := by
        by_contra hnot
        have hf : isoCheck (n - 1) mCon (tPrev.get j2).1 perm2 = false :=
          Bool.eq_false_iff.mpr hnot
        simp [hf] at hdc
      simp only [hisoCon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdc
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hsub_k : k + 1 - 1 = k := by omega
      rw [hsub_k] at hisoCon hPrev
      have hmemE : (⟨u, by omega⟩, ⟨v, hvn⟩) ∈ maskToEdges (k + 1) m := by
        unfold maskToEdges possibleEdges
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, hedge⟩
      have hdc_eq :
          linCoeff (maskToEdges (k + 1) m) =
            linCoeff (maskToEdges (k + 1) mDel) - linCoeff (maskToEdges k mCon) := by
        have h1 := linCoeff_dc (maskToEdges_sub (k + 1) m) hmemE
        rw [← maskToEdges_sub_edge hn7 m u v huv hvn hedge,
          ← maskToEdges_contractMask hn7 m u v huv hvn] at h1
        exact h1
      have hcon_val : linCoeff (maskToEdges k mCon) = (tPrev.get j2).2 :=
        (linCoeff_of_isoCheck mCon (tPrev.get j2).1 perm2 hisoCon).trans (hPrev j2 hj2)
      by_cases htag1 : tag = 1
      · have hbeq1 : (tag == 1) = true := beq_iff_eq.mpr htag1
        simp only [hbeq1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, intEq_iff,
          intSubFast_eq] at hdc
        rcases hdc with ⟨⟨hj1, hisoDel⟩, hval⟩
        have hdel_val : linCoeff (maskToEdges (k + 1) mDel) = (tCur.get j1).2 :=
          (linCoeff_of_isoCheck mDel (tCur.get j1).1 perm1 hisoDel).trans (ih j1 hj1 (by omega))
        rw [hdc_eq, hdel_val, hcon_val, hval]
      · have hbeq1 : (tag == 1) = false := beq_false_of_ne htag1
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hdc
        by_cases htag2 : tag = 2
        · have hbeq2 : (tag == 2) = true := beq_iff_eq.mpr htag2
          simp only [hbeq2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
            intEq_iff, intSubFast_eq, intNegFast_eq] at hdc
          rcases hdc with ⟨⟨⟨⟨hj1, hwn⟩, hdeg1⟩, hisoRed⟩, hval⟩
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            subst hk0'
            have hw0 : w = 0 := by omega
            rw [hw0] at hdeg1
            simp [degAt, degAtAux, hasEdge] at hdeg1
          have hdeg_card :
              (open Classical in
                (Finset.univ.filter fun x : Fin (k + 1) =>
                  (graph (maskToEdges (k + 1) mDel)).Adj x ⟨w, hwn⟩).card) = 1 := by
            rw [← degAt_eq mDel ⟨w, hwn⟩]
            exact hdeg1
          have hleaf := linCoeff_leaf hk1 (maskToEdges_sub (k + 1) mDel) ⟨w, hwn⟩ hdeg_card
          rw [← maskToEdges_removeVertMask hn7 mDel ⟨w, hwn⟩] at hleaf
          have hred_val :
              linCoeff (maskToEdges k (removeVertMask (k + 1) mDel w)) = (tPrev.get j1).2 :=
            (linCoeff_of_isoCheck _ _ perm1 hisoRed).trans (hPrev j1 hj1)
          rw [hdc_eq, hleaf, hred_val, hcon_val, hval]
        · have hbeq2 : (tag == 2) = false := beq_false_of_ne htag2
          simp [hbeq2] at hdc

lemma hasEdge_add_shift {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (mPrev sub : ℕ)
    (hm : mPrev < 2 ^ ((n - 1) * (n - 2) / 2)) :
    (∀ i j, i < n - 1 → j < n - 1 →
      hasEdge (mPrev + sub * p2 ((n - 1) * (n - 2) / 2)) i j = hasEdge mPrev i j) ∧
    (∀ i < n - 1,
      hasEdge (mPrev + sub * p2 ((n - 1) * (n - 2) / 2)) i (n - 1) = ((sub / 2 ^ i) % 2 == 1)) := by
  set shift := (n - 1) * (n - 2) / 2
  have hshift_le : shift ≤ 21 := by
    have h1 : n - 1 ≤ 6 := by omega
    have h2 : n - 2 ≤ 5 := by omega
    have h3 : (n - 1) * (n - 2) ≤ 30 := Nat.mul_le_mul h1 h2
    omega
  rw [p2_eq shift hshift_le]
  constructor
  · intro i j hi hj
    by_cases hij : i = j
    · subst hij; simp [hasEdge_irrefl]
    · suffices hlt : ∀ a b, a < b → b < n - 1 →
          hasEdge (mPrev + sub * 2 ^ shift) a b = hasEdge mPrev a b by
        rcases lt_or_gt_of_ne hij with h1 | h2
        · exact hlt i j h1 hj
        · rw [hasEdge_symm _ i j, hasEdge_symm _ i j]; exact hlt j i h2 hi
      intro a b hab hb
      have hb_lt : edgeBit a b < shift :=
        edgeBit_lt_of_le7 (n - 1) (by omega) a (by omega) b hb hab
      have hb21 : edgeBit a b < 21 := by omega
      unfold hasEdge
      have hne : (a == b) = false := beq_false_of_ne (ne_of_lt hab)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hab, p2_eq _ hb21.le]
      have hdvd : 2 ^ (edgeBit a b + 1) ∣ 2 ^ shift := Nat.pow_dvd_pow 2 hb_lt
      rcases hdvd with ⟨q, hq⟩
      have hmul : sub * 2 ^ shift = (sub * 2 * q) * 2 ^ edgeBit a b := by
        rw [hq, pow_succ]; ring
      rw [hmul, Nat.add_mul_div_right _ _ (by positivity)]
      have hmod : (mPrev / 2 ^ edgeBit a b + sub * 2 * q) % 2 = (mPrev / 2 ^ edgeBit a b) % 2 := by
        have : sub * 2 * q = 2 * (sub * q) := by ring
        rw [this]; omega
      rw [hmod]
  · intro i hi
    have hbit : edgeBit i (n - 1) = shift + i := by
      unfold edgeBit; rfl
    have hbit21 : edgeBit i (n - 1) < 21 := edgeBit_lt21 i (by omega) (n - 1) (by omega) hi
    unfold hasEdge
    have hne : (i == n - 1) = false := beq_false_of_ne (ne_of_lt hi)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hi]
    rw [p2_eq (edgeBit i (n - 1)) hbit21.le, hbit, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add]

lemma popcntAux_eq :
    ∀ k s acc,
      popcntAux k s acc =
        acc + (Finset.univ.filter fun i : Fin k => (s / 2 ^ i.val) % 2 = 1).card := by
  intro k
  induction k with
  | zero => intro s acc; simp [popcntAux]
  | succ k ih =>
    intro s acc
    unfold popcntAux
    rw [ih (s / 2) (acc + s % 2)]
    have hcard :
        (Finset.univ.filter fun i : Fin (k + 1) => (s / 2 ^ i.val) % 2 = 1).card =
          s % 2 + (Finset.univ.filter fun i : Fin k => ((s / 2) / 2 ^ i.val) % 2 = 1).card := by
      have hsplit :
          (Finset.univ.filter fun i : Fin (k + 1) => (s / 2 ^ i.val) % 2 = 1) =
            (if s % 2 = 1 then {(0 : Fin (k + 1))} else ∅) ∪
              (Finset.univ.filter fun i : Fin k => ((s / 2) / 2 ^ i.val) % 2 = 1).map
                ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases x using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.succ_ne_zero, and_false, exists_false,
            or_false]
          split_ifs with hs <;> simp [hs]
        | succ y =>
          have h0 : ¬ (y.succ = (0 : Fin (k + 1))) := Fin.succ_ne_zero y
          have hmem0 : y.succ ∉ (if s % 2 = 1 then ({(0 : Fin (k + 1))} : Finset (Fin (k + 1))) else ∅) := by
            split_ifs <;> simp [h0]
          simp only [hmem0, false_or, Fin.succ_inj, exists_eq_right, Fin.val_succ, pow_succ',
            Nat.div_div_eq_div_mul]
      have hdisj :
          Disjoint (if s % 2 = 1 then {(0 : Fin (k + 1))} else ∅)
            ((Finset.univ.filter fun i : Fin k => ((s / 2) / 2 ^ i.val) % 2 = 1).map
              ⟨Fin.succ, Fin.succ_injective k⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
        split_ifs at hx1
        · exact Fin.succ_ne_zero y (Finset.mem_singleton.mp hx1)
        · exact Finset.notMem_empty _ hx1
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      split_ifs with hs
      · rw [hs]; simp
      · have hs0 : s % 2 = 0 := by omega
        rw [hs0]; simp
    omega

lemma preDegsAux_eq (nPrev mPrev : ℕ) :
    ∀ k acc,
      preDegsAux nPrev mPrev k acc =
        (List.ofFn fun i : Fin k => degAt nPrev mPrev i.val) ++ acc := by
  intro k
  induction k with
  | zero => intro acc; simp [preDegsAux]
  | succ k ih =>
    intro acc
    unfold preDegsAux
    rw [ih, List.ofFn_succ']
    simp [List.append_assoc]

lemma checkDegsLoop_sound (needMd2 : Bool) (dlast : ℕ) :
    ∀ (k : ℕ) (f : Fin k → ℕ) (sub : ℕ),
      (∀ i : Fin k, f i + (sub / 2 ^ i.val) % 2 ≤ dlast) →
      (needMd2 = true → ∀ i : Fin k, 2 ≤ f i + (sub / 2 ^ i.val) % 2) →
      checkDegsLoop needMd2 dlast (List.ofFn f) sub = true := by
  intro k
  induction k with
  | zero => intro f sub _ _; simp [checkDegsLoop]
  | succ k ih =>
    intro f sub hle hmd
    rw [List.ofFn_succ]
    unfold checkDegsLoop
    have h0_le : f 0 + sub % 2 ≤ dlast := by simpa using hle 0
    have h0_md : (!needMd2 || decide (2 ≤ f 0 + sub % 2)) = true := by
      cases needMd2
      · simp
      · have h0 := hmd rfl 0
        simp only [Fin.val_zero, pow_zero, Nat.div_one] at h0
        simp [h0]
    have hrest := ih (fun i => f i.succ) (sub / 2)
      (fun i => by
        have := hle i.succ
        simpa [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using this)
      (fun hm i => by
        have := hmd hm i.succ
        simpa [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using this)
    simp [h0_le, h0_md, hrest]

lemma checkDegsFromSub_of_ext {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (needMd2 : Bool)
    (mPrev sub : ℕ) (hm : mPrev < 2 ^ ((n - 1) * (n - 2) / 2)) :
    let ext := mPrev + sub * p2 ((n - 1) * (n - 2) / 2)
    (∀ i < n, degAt n ext i ≤ degAt n ext (n - 1)) →
    (needMd2 = true → ∀ i < n, 2 ≤ degAt n ext i) →
    checkDegsFromSub needMd2 (preDegs (n - 1) mPrev) sub = true := by
  intro ext hmax hmd
  have ⟨hprev_edge, hlast_edge⟩ := hasEdge_add_shift hn1 hn7 mPrev sub hm
  have hdlast : degAt n ext (n - 1) = popcntAux (n - 1) sub 0 := by
    unfold degAt
    have h1 : degAtAux ext (n - 1) n 0 = degAtAux ext (n - 1) (n - 1) 0 := by
      have hk : n = (n - 1) + 1 := by omega
      rw [show degAtAux ext (n - 1) n 0 = degAtAux ext (n - 1) ((n - 1) + 1) 0 from
        congrArg (fun k => degAtAux ext (n - 1) k 0) hk]
      simp [degAtAux, hasEdge_irrefl]
    rw [h1, degAtAux_eq (n := n - 1) ext (n - 1) (n - 1) le_rfl 0, popcntAux_eq, zero_add, zero_add]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
    dsimp only [ext]
    rw [hlast_edge i.val i.isLt]
    simp
  have hdi : ∀ i : Fin (n - 1), degAt n ext i.val = degAt (n - 1) mPrev i.val + (sub / 2 ^ i.val) % 2 := by
    intro i
    unfold degAt
    have hk : n = (n - 1) + 1 := by omega
    have hstep : degAtAux ext i.val n 0 =
        degAtAux ext i.val (n - 1) (if hasEdge ext (n - 1) i.val then 1 else 0) := by
      rw [show degAtAux ext i.val n 0 = degAtAux ext i.val ((n - 1) + 1) 0 from
        congrArg (fun k => degAtAux ext i.val k 0) hk]
      rfl
    rw [hstep, degAtAux_eq (n := n - 1) ext i.val (n - 1) le_rfl,
      degAtAux_eq (n := n - 1) mPrev i.val (n - 1) le_rfl, zero_add]
    have hcard_eq :
        (Finset.univ.filter fun u : Fin (n - 1) => u.val < n - 1 ∧ hasEdge ext u.val i.val = true) =
          Finset.univ.filter fun u : Fin (n - 1) => u.val < n - 1 ∧ hasEdge mPrev u.val i.val = true := by
      ext u
      dsimp only [ext]
      simp [hprev_edge u.val i.val u.isLt i.isLt]
    rw [hcard_eq, hasEdge_symm ext (n - 1) i.val]
    dsimp only [ext]
    rw [hlast_edge i.val i.isLt]
    have hmod_lt : (sub / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (sub / 2 ^ i.val) % 2 = 1
    · simp [h1]; omega
    · have h0 : (sub / 2 ^ i.val) % 2 = 0 := by omega
      simp [h0]
  unfold checkDegsFromSub
  have hpre : preDegs (n - 1) mPrev = List.ofFn fun i : Fin (n - 1) => degAt (n - 1) mPrev i.val := by
    unfold preDegs
    rw [preDegsAux_eq, List.append_nil]
  rw [hpre, List.length_ofFn, ← hdlast]
  have hnot_lt : (needMd2 && decide (degAt n ext (n - 1) < 2)) = false := by
    cases needMd2
    · simp
    · have := hmd rfl (n - 1) (by omega)
      simp [Nat.not_lt.mpr this]
  dsimp only
  rw [hnot_lt, if_neg Bool.false_ne_true]
  exact checkDegsLoop_sound needMd2 (degAt n ext (n - 1)) (n - 1)
    (fun i => degAt (n - 1) mPrev i.val) sub
    (fun i => by rw [← hdi i]; exact hmax i.val (by omega))
    (fun hm2 i => by rw [← hdi i]; exact hmd hm2 i.val (by omega))

lemma checkExtForPrevAux_sound (n shift curLen : ℕ) (needMd2 : Bool) (tCur : BTree (ℕ × ℤ))
    (mPrev : ℕ) (ds : List ℕ) :
    ∀ rem s0 cs,
      checkExtForPrevAux n shift curLen needMd2 tCur mPrev ds rem s0 cs = true →
        ∀ s, s0 ≤ s → s < s0 + rem → checkDegsFromSub needMd2 ds s = true →
          ∃ j < curLen, ∃ p, isoCheck n (mPrev + s * p2 shift) (tCur.get j).1 p = true := by
  intro rem
  induction rem with
  | zero => intro s0 cs _ s hs1 hs2 _; omega
  | succ rem ih =>
    intro s0 cs h s hs1 hs2 hdeg
    unfold checkExtForPrevAux at h
    by_cases hcur : checkDegsFromSub needMd2 ds s0 = true
    · simp only [hcur, ↓reduceIte] at h
      cases cs with
      | nil => simp at h
      | cons c rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hss0 : s = s0
        · subst hss0
          exact ⟨c % 1024, h.1.1, c / 1024, h.1.2⟩
        · exact ih (s0 + 1) rest h.2 s (by omega) (by omega) hdeg
    · simp only [hcur, Bool.false_eq_true, ↓reduceIte] at h
      have hss0 : s ≠ s0 := fun heq => hcur (heq ▸ hdeg)
      exact ih (s0 + 1) cs h s (by omega) (by omega) hdeg

lemma checkExt_step (n prevLen curLen : ℕ) (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (needMd2 : Bool)
    (tPrev tCur : BTree (ℕ × ℤ)) (rows : List (ℕ × List ℕ))
    (hPrevCov : ∀ E ⊆ possibleEdges (n - 1),
      ∃ i < prevLen, ∃ σ : Equiv.Perm (Fin (n - 1)),
        ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges (n - 1) (tPrev.get i).1)).Adj (σ a) (σ b))
    (hPrevLt : ∀ i < prevLen, (tPrev.get i).1 < 2 ^ ((n - 1) * (n - 2) / 2))
    (hRowsMatch : ∀ i < prevLen, ∃ cs, ((tPrev.get i).1, cs) ∈ rows)
    (hExt : checkExtPairs n curLen needMd2 tCur rows = true) :
    ∀ E ⊆ possibleEdges n,
      (needMd2 = true → ∀ v : Fin n,
        2 ≤ (open Classical in (Finset.univ.filter fun u : Fin n => (graph E).Adj u v).card)) →
      ∃ j < curLen, ∃ σ : Equiv.Perm (Fin n),
        ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges n (tCur.get j).1)).Adj (σ a) (σ b) := by
  classical
  intro E hE hmd
  let degE : Fin n → ℕ := fun v => (Finset.univ.filter fun u : Fin n => (graph E).Adj u v).card
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ degE hne_univ
  let vlast : Fin n := ⟨n - 1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap vmax vlast
  let E1 : Finset (Fin n × Fin n) :=
    (possibleEdges n).filter fun e => (graph E).Adj (sw.symm e.1) (sw.symm e.2)
  have hE1_sub : E1 ⊆ possibleEdges n := Finset.filter_subset _ _
  have hE1_adj : ∀ a b : Fin n, (graph E).Adj a b ↔ (graph E1).Adj (sw a) (sw b) := by
    intro a b
    rw [graph_adj_iff_of_sub hE1_sub]
    unfold E1 possibleEdges
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    constructor
    · intro hab
      have hne : sw a ≠ sw b := sw.injective.ne hab.1
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨h1, hab⟩
      · exact Or.inr ⟨h2, hab.symm⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · exact h.symm
  let emb : Fin (n - 1) → Fin n := fun i => ⟨i.val, by omega⟩
  let Eprev : Finset (Fin (n - 1) × Fin (n - 1)) :=
    (possibleEdges (n - 1)).filter fun e => (graph E1).Adj (emb e.1) (emb e.2)
  have hEprev_sub : Eprev ⊆ possibleEdges (n - 1) := Finset.filter_subset _ _
  obtain ⟨iPrev, hiPrev, τ, hτ⟩ := hPrevCov Eprev hEprev_sub
  let τExt : Equiv.Perm (Fin n) :=
    { toFun := fun x =>
        if h : x.val < n - 1 then emb (τ ⟨x.val, h⟩) else vlast
      invFun := fun y =>
        if h : y.val < n - 1 then emb (τ.symm ⟨y.val, h⟩) else vlast
      left_inv := fun x => by
        by_cases hx : x.val < n - 1
        · have hlt : (emb (τ ⟨x.val, hx⟩)).val < n - 1 := (τ ⟨x.val, hx⟩).isLt
          simp only [hx, ↓reduceDIte, hlt]
          apply Fin.ext
          change (τ.symm (τ ⟨x.val, hx⟩)).val = x.val
          rw [Equiv.symm_apply_apply]
        · have hnot : ¬ vlast.val < n - 1 := by dsimp [vlast]; omega
          simp only [hx, ↓reduceDIte, hnot]
          apply Fin.ext; dsimp [vlast]; omega
      right_inv := fun y => by
        by_cases hy : y.val < n - 1
        · have hlt : (emb (τ.symm ⟨y.val, hy⟩)).val < n - 1 := (τ.symm ⟨y.val, hy⟩).isLt
          simp only [hy, ↓reduceDIte, hlt]
          apply Fin.ext
          change (τ (τ.symm ⟨y.val, hy⟩)).val = y.val
          rw [Equiv.apply_symm_apply]
        · have hnot : ¬ vlast.val < n - 1 := by dsimp [vlast]; omega
          simp only [hy, ↓reduceDIte, hnot]
          apply Fin.ext; dsimp [vlast]; omega }
  let mPrev := (tPrev.get iPrev).1
  let subSet : Finset ℕ :=
    (Finset.univ.filter fun k : Fin (n - 1) =>
      (graph E1).Adj (emb (τ.symm k)) vlast).image Fin.val
  let sub : ℕ := ∑ k ∈ subSet, 2 ^ k
  have hsub_lt : sub < p2 (n - 1) := by
    rw [p2_eq (n - 1) (by omega)]
    have hsub_range : subSet ⊆ Finset.range (n - 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr k.isLt
    have hle := Finset.sum_le_sum_of_subset (f := fun k => 2 ^ k) hsub_range
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact lt_of_le_of_lt hle (hgeom _)
  let shift := (n - 1) * (n - 2) / 2
  let ext := mPrev + sub * p2 shift
  have hτExt_adj : ∀ a b : Fin n, (graph E1).Adj a b ↔ (graph (maskToEdges n ext)).Adj (τExt a) (τExt b) := by
    intro a b
    rw [graph_maskToEdges_adj]
    have ⟨hprev_edge, hlast_edge⟩ := hasEdge_add_shift hn1 hn7 mPrev sub (hPrevLt iPrev hiPrev)
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · have hτa : (τExt a).val = (τ ⟨a.val, ha⟩).val := by simp [τExt, ha, emb]
      have hτb : (τExt b).val = (τ ⟨b.val, hb⟩).val := by simp [τExt, hb, emb]
      rw [hτa, hτb, hprev_edge _ _ (τ ⟨a.val, ha⟩).isLt (τ ⟨b.val, hb⟩).isLt,
        ← graph_maskToEdges_adj, ← hτ ⟨a.val, ha⟩ ⟨b.val, hb⟩]
      rw [graph_adj_iff_of_sub hEprev_sub]
      unfold Eprev possibleEdges
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hea : emb ⟨a.val, ha⟩ = a := Fin.ext rfl
      have heb : emb ⟨b.val, hb⟩ = b := Fin.ext rfl
      rw [hea, heb]
      constructor
      · intro hab
        rcases lt_or_gt_of_ne hab.1 with h1 | h2
        · exact Or.inl ⟨h1, hab⟩
        · exact Or.inr ⟨h2, hab.symm⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact h
        · exact h.symm
    · have hbv : b = vlast := Fin.ext (by dsimp [vlast]; omega)
      subst hbv
      have hτa : (τExt a).val = (τ ⟨a.val, ha⟩).val := by simp [τExt, ha, emb]
      have hτv : (τExt vlast).val = n - 1 := by
        simp [τExt, vlast]
      rw [hτa, hτv, hlast_edge _ (τ ⟨a.val, ha⟩).isLt]
      dsimp only [sub]
      rw [sum_two_pow_div_mod subSet]
      have hmem : (τ ⟨a.val, ha⟩).val ∈ subSet ↔ (graph E1).Adj a vlast := by
        simp only [subSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, hval⟩
          have hkeq : k = τ ⟨a.val, ha⟩ := Fin.ext hval
          rw [hkeq, Equiv.symm_apply_apply] at hk
          exact hk
        · intro hadj
          refine ⟨τ ⟨a.val, ha⟩, ?_, rfl⟩
          rw [Equiv.symm_apply_apply]
          exact hadj
      rw [beq_iff_eq]
      by_cases h1 : (τ ⟨a.val, ha⟩).val ∈ subSet
      · simp only [h1, ↓reduceIte, iff_true]
        exact hmem.mp h1
      · simp only [h1, ↓reduceIte, zero_ne_one, iff_false]
        exact fun h => h1 (hmem.mpr h)
    · have hav : a = vlast := Fin.ext (by dsimp [vlast]; omega)
      subst hav
      have hτb : (τExt b).val = (τ ⟨b.val, hb⟩).val := by simp [τExt, hb, emb]
      have hτv : (τExt vlast).val = n - 1 := by
        simp [τExt, vlast]
      rw [hτv, hτb, hasEdge_symm, hlast_edge _ (τ ⟨b.val, hb⟩).isLt]
      dsimp only [sub]
      rw [sum_two_pow_div_mod subSet]
      have hmem : (τ ⟨b.val, hb⟩).val ∈ subSet ↔ (graph E1).Adj vlast b := by
        simp only [subSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, hval⟩
          have hkeq : k = τ ⟨b.val, hb⟩ := Fin.ext hval
          rw [hkeq, Equiv.symm_apply_apply] at hk
          exact hk.symm
        · intro hadj
          refine ⟨τ ⟨b.val, hb⟩, ?_, rfl⟩
          rw [Equiv.symm_apply_apply]
          exact hadj.symm
      rw [beq_iff_eq]
      by_cases h1 : (τ ⟨b.val, hb⟩).val ∈ subSet
      · simp only [h1, ↓reduceIte, iff_true]
        exact hmem.mp h1
      · simp only [h1, ↓reduceIte, zero_ne_one, iff_false]
        exact fun h => h1 (hmem.mpr h)
    · have hav : a = vlast := Fin.ext (by dsimp [vlast]; omega)
      have hbv : b = vlast := Fin.ext (by dsimp [vlast]; omega)
      subst hav; subst hbv
      simp [hasEdge_irrefl]
  let ρ : Equiv.Perm (Fin n) := sw.trans τExt
  have hρ_adj : ∀ a b : Fin n, (graph E).Adj a b ↔ (graph (maskToEdges n ext)).Adj (ρ a) (ρ b) :=
    fun a b => (hE1_adj a b).trans (hτExt_adj (sw a) (sw b))
  have hdeg_ext : ∀ v : Fin n, degAt n ext (ρ v).val = degE v := by
    intro v
    rw [degAt_eq ext (ρ v)]
    dsimp [degE]
    refine Finset.card_bij (fun u _ => ρ.symm u) (fun u hu => ?_) (fun u1 _ u2 _ h => ρ.symm.injective h)
      (fun u hu => ⟨ρ u, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [hρ_adj, Equiv.apply_symm_apply]; exact hu
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hρ_adj u v).mp hu
  have hρ_vmax : ρ vmax = vlast := by
    dsimp [ρ, sw]
    rw [Equiv.swap_apply_left]
    have hnot : ¬ vlast.val < n - 1 := by dsimp [vlast]; omega
    simp [τExt, hnot]
  have hmax_ext : ∀ i < n, degAt n ext i ≤ degAt n ext (n - 1) := by
    intro i hi
    have h1 : degAt n ext i = degE (ρ.symm ⟨i, hi⟩) := by
      have := hdeg_ext (ρ.symm ⟨i, hi⟩)
      simpa using this
    have h2 : degAt n ext (n - 1) = degE vmax := by
      have := hdeg_ext vmax
      rwa [hρ_vmax] at this
    rw [h1, h2]
    exact hvmax (ρ.symm ⟨i, hi⟩) (Finset.mem_univ _)
  have hmd_ext : needMd2 = true → ∀ i < n, 2 ≤ degAt n ext i := by
    intro hm2 i hi
    have h1 : degAt n ext i = degE (ρ.symm ⟨i, hi⟩) := by
      have := hdeg_ext (ρ.symm ⟨i, hi⟩)
      simpa using this
    rw [h1]
    exact hmd hm2 (ρ.symm ⟨i, hi⟩)
  have hchk_deg : checkDegsFromSub needMd2 (preDegs (n - 1) mPrev) sub = true :=
    checkDegsFromSub_of_ext hn1 hn7 needMd2 mPrev sub (hPrevLt iPrev hiPrev) hmax_ext hmd_ext
  obtain ⟨cs, hmem_rows⟩ := hRowsMatch iPrev hiPrev
  unfold checkExtPairs at hExt
  have hrow_ok := List.all_eq_true.mp hExt (mPrev, cs) hmem_rows
  obtain ⟨j, hj, p, hiso⟩ :=
    checkExtForPrevAux_sound n shift curLen needMd2 tCur mPrev (preDegs (n - 1) mPrev)
      (p2 (n - 1)) 0 cs hrow_ok sub (Nat.zero_le _) (by simpa using hsub_lt) hchk_deg
  obtain ⟨σ, hσ⟩ := isoCheck_sound ext (tCur.get j).1 p hiso
  exact ⟨j, hj, ρ.trans σ, fun a b => (hρ_adj a b).trans (hσ (ρ a) (ρ b))⟩

lemma classCount_eq_of_list (n : ℕ) (S : List ℤ)
    (hsort : S.Pairwise (· < ·))
    (hupper : ∀ E ⊆ possibleEdges n, linCoeff E ∈ S)
    (hlower : ∀ x ∈ S, ∃ E ⊆ possibleEdges n, linCoeff E = x) :
    classCount n = S.length := by
  have hnodup : S.Nodup := hsort.imp ne_of_lt
  unfold classCount
  have heq :
      ((possibleEdges n).powerset.image fun E => (chromaticPolynomial E).coeff 1) = S.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_powerset, List.mem_toFinset]
    constructor
    · rintro ⟨E, hE, rfl⟩
      exact hupper E hE
    · intro hx
      exact hlower x hx
  rw [heq, List.toFinset_card_of_nodup hnodup]

/-! ### Small list/tree checkers and pendant-leaf witness helper -/

def isSortedInt : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedInt (b :: rest)

lemma isSortedInt_sound : ∀ L : List ℤ, isSortedInt L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold isSortedInt at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isSortedInt_sound (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx')

def checkRowsMatchAux (t : BTree (ℕ × ℤ)) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | idx, (m, _) :: rest => ((t.get idx).1 == m) && checkRowsMatchAux t (idx + 1) rest

lemma checkRowsMatchAux_sound (t : BTree (ℕ × ℤ)) :
    ∀ start L, checkRowsMatchAux t start L = true →
      ∀ k < L.length, ∃ cs, ((t.get (start + k)).1, cs) ∈ L := by
  intro start L
  induction L generalizing start with
  | nil => intro _ k hk; simp at hk
  | cons p rest ih =>
    intro h k hk
    rcases p with ⟨m, cs⟩
    unfold checkRowsMatchAux at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      refine ⟨cs, ?_⟩
      simp [h.1]
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      obtain ⟨cs', hmem⟩ := ih (start + 1) h.2 k' hk'
      have heq : start + 1 + k' = start + (k' + 1) := by omega
      rw [heq] at hmem
      exact ⟨cs', List.mem_cons_of_mem _ hmem⟩

def checkTreeLtAux (t : BTree (ℕ × ℤ)) (bound : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | idx, rem + 1 => decide ((t.get idx).1 < bound) && checkTreeLtAux t bound (idx + 1) rem

lemma checkTreeLtAux_sound (t : BTree (ℕ × ℤ)) (bound : ℕ) :
    ∀ rem start, checkTreeLtAux t bound start rem = true →
      ∀ k < rem, (t.get (start + k)).1 < bound := by
  intro rem
  induction rem with
  | zero => intro _ _ k hk; omega
  | succ rem ih =>
    intro start h k hk
    unfold checkTreeLtAux at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have := ih (start + 1) h.2 k' (by omega)
      have heq : start + 1 + k' = start + (k' + 1) := by omega
      rwa [heq] at this

def checkValsInAux (t : BTree (ℕ × ℤ)) (S : List ℤ) : ℕ → ℕ → Bool
  | _, 0 => true
  | idx, rem + 1 => (S.contains (t.get idx).2) && checkValsInAux t S (idx + 1) rem

lemma checkValsInAux_sound (t : BTree (ℕ × ℤ)) (S : List ℤ) :
    ∀ rem start, checkValsInAux t S start rem = true →
      ∀ k < rem, (t.get (start + k)).2 ∈ S := by
  intro rem
  induction rem with
  | zero => intro _ _ k hk; omega
  | succ rem ih =>
    intro start h k hk
    unfold checkValsInAux at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => simpa [List.contains_iff_mem] using h.1
    | succ k' =>
      have := ih (start + 1) h.2 k' (by omega)
      have heq : start + 1 + k' = start + (k' + 1) := by omega
      rwa [heq] at this

def checkNegValsInAux (t : BTree (ℕ × ℤ)) (S : List ℤ) : ℕ → ℕ → Bool
  | _, 0 => true
  | idx, rem + 1 => (S.contains (-(t.get idx).2)) && checkNegValsInAux t S (idx + 1) rem

lemma checkNegValsInAux_sound (t : BTree (ℕ × ℤ)) (S : List ℤ) :
    ∀ rem start, checkNegValsInAux t S start rem = true →
      ∀ k < rem, -(t.get (start + k)).2 ∈ S := by
  intro rem
  induction rem with
  | zero => intro _ _ k hk; omega
  | succ rem ih =>
    intro start h k hk
    unfold checkNegValsInAux at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => simpa [List.contains_iff_mem] using h.1
    | succ k' =>
      have := ih (start + 1) h.2 k' (by omega)
      have heq : start + 1 + k' = start + (k' + 1) := by omega
      rwa [heq] at this

def checkWitList (t : BTree (ℕ × ℤ)) (len : ℕ) : List ℤ → List ℕ → Bool
  | [], [] => true
  | x :: xs, idx :: idxs =>
    decide (idx < len) && ((t.get idx).2 == x) && checkWitList t len xs idxs
  | _, _ => false

lemma checkWitList_sound (t : BTree (ℕ × ℤ)) (len : ℕ) :
    ∀ S W, checkWitList t len S W = true →
      ∀ x ∈ S, ∃ idx < len, (t.get idx).2 = x := by
  intro S
  induction S with
  | nil => intro _ _ x hx; simp at hx
  | cons a xs ih =>
    intro W h x hx
    cases W with
    | nil => simp [checkWitList] at h
    | cons idx idxs =>
      unfold checkWitList at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨idx, h.1.1, h.1.2⟩
      · exact ih idxs h.2 x hx'

def checkWit7 (t6 t7 : BTree (ℕ × ℤ)) : List ℤ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | x :: xs, (tag, idx) :: ws =>
    let ok :=
      if tag == 0 then x == 0
      else if tag == 1 then decide (idx < 156) && (-(t6.get idx).2 == x)
      else decide (idx < 510) && ((t7.get idx).2 == x)
    ok && checkWit7 t6 t7 xs ws
  | _, _ => false

lemma linCoeff_pendant7 (m : ℕ) (hm : m < 2 ^ 15) :
    linCoeff (maskToEdges 7 (m + p2 15)) = -linCoeff (maskToEdges 6 m) := by
  have ⟨hprev, hlast⟩ := hasEdge_add_shift (n := 7) (by decide) (by decide) m 1 hm
  have hdeg6 :
      (open Classical in
        (Finset.univ.filter fun x : Fin 7 =>
          (graph (maskToEdges 7 (m + p2 15))).Adj x ⟨6, by decide⟩).card) = 1 := by
    classical
    have heq :
        (Finset.univ.filter fun x : Fin 7 =>
          (graph (maskToEdges 7 (m + p2 15))).Adj x ⟨6, by decide⟩) = {⟨0, by decide⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        graph_maskToEdges_adj]
      by_cases hx6 : x.val < 6
      · have h1 := hlast x.val hx6
        simp only [one_mul] at h1
        rw [h1]
        have hxfin : x = ⟨0, by decide⟩ ↔ x.val = 0 := Fin.ext_iff
        rw [hxfin]
        interval_cases x.val <;> decide
      · have hx : x.val = 6 := by omega
        simp [hx, hasEdge_irrefl, Fin.ext_iff]
    rw [heq, Finset.card_singleton]
  have hleaf := linCoeff_leaf (n := 6) (by decide) (maskToEdges_sub 7 (m + p2 15)) ⟨6, by decide⟩ hdeg6
  rw [hleaf]
  congr 1
  have hrem : removeVertEdges (maskToEdges 7 (m + p2 15)) ⟨6, by decide⟩ = maskToEdges 6 m := by
    classical
    ext ⟨p, q⟩
    change (p, q) ∈ (possibleEdges 6).filter (fun e =>
        (graph (maskToEdges 7 (m + p2 15))).Adj ((⟨6, by decide⟩ : Fin 7).succAbove e.1)
          ((⟨6, by decide⟩ : Fin 7).succAbove e.2)) ↔
      (p, q) ∈ (possibleEdges 6).filter (fun e => hasEdge m e.1.val e.2.val = true)
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [graph_maskToEdges_adj]
    have hp : ((⟨6, by decide⟩ : Fin 7).succAbove p).val = p.val := by
      unfold Fin.succAbove
      have hlt : p.castSucc < (6 : Fin 7) := p.isLt
      simp [hlt]
    have hq : ((⟨6, by decide⟩ : Fin 7).succAbove q).val = q.val := by
      unfold Fin.succAbove
      have hlt : q.castSucc < (6 : Fin 7) := q.isLt
      simp [hlt]
    rw [hp, hq]
    have h1 := hprev p.val q.val p.isLt q.isLt
    simp only [one_mul] at h1
    rw [h1]
  rw [hrem]

lemma checkWit7_sound (t6 t7 : BTree (ℕ × ℤ))
    (h6lt : ∀ i < 156, (t6.get i).1 < 2 ^ 15)
    (h6val : ∀ i < 156, linCoeff (maskToEdges 6 (t6.get i).1) = (t6.get i).2)
    (h7val : ∀ i < 510, linCoeff (maskToEdges 7 (t7.get i).1) = (t7.get i).2) :
    ∀ S W, checkWit7 t6 t7 S W = true →
      ∀ x ∈ S, ∃ E ⊆ possibleEdges 7, linCoeff E = x := by
  intro S
  induction S with
  | nil => intro _ _ x hx; simp at hx
  | cons a xs ih =>
    intro W h x hx
    cases W with
    | nil => simp [checkWit7] at h
    | cons w ws =>
      rcases w with ⟨tag, idx⟩
      unfold checkWit7 at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hok := h.1
        by_cases ht0 : tag = 0
        · simp only [ht0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hok
          refine ⟨∅, Finset.empty_subset _, ?_⟩
          rw [hok]
          apply linCoeff_isolated (by decide) ⟨0, by decide⟩
          intro u hu
          rcases hu.2 with h1 | h2
          · exact Finset.notMem_empty _ h1
          · exact Finset.notMem_empty _ h2
        · have hb0 : (tag == 0) = false := beq_false_of_ne ht0
          simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases ht1 : tag = 1
          · simp only [ht1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hok
            refine ⟨maskToEdges 7 ((t6.get idx).1 + p2 15), maskToEdges_sub 7 _, ?_⟩
            rw [linCoeff_pendant7 _ (h6lt idx hok.1), h6val idx hok.1, hok.2]
          · have hb1 : (tag == 1) = false := beq_false_of_ne ht1
            simp only [hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hok
            refine ⟨maskToEdges 7 (t7.get idx).1, maskToEdges_sub 7 _, ?_⟩
            rw [h7val idx hok.1, hok.2]
      · exact ih ws h.2 x hx'

/-! ### Generated finite certificates for orders 0..7 -/

def tree0 : BTree (ℕ × ℤ) := BTree.leaf (0, (0 : ℤ))
def tree1 : BTree (ℕ × ℤ) := BTree.leaf (0, (1 : ℤ))
def tree2 : BTree (ℕ × ℤ) := BTree.node (BTree.leaf (0, (0 : ℤ))) (BTree.leaf (1, (-1 : ℤ)))
def tree3 : BTree (ℕ × ℤ) := BTree.node (BTree.node (BTree.leaf (0, (0 : ℤ))) (BTree.leaf (6, (1 : ℤ)))) (BTree.node (BTree.leaf (4, (0 : ℤ))) (BTree.leaf (7, (2 : ℤ))))
def tree4 : BTree (ℕ × ℤ) := BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0, (0 : ℤ))) (BTree.leaf (60, (-2 : ℤ)))) (BTree.leaf (44, (-1 : ℤ)))) (BTree.node (BTree.node (BTree.leaf (12, (0 : ℤ))) (BTree.leaf (63, (-6 : ℤ)))) (BTree.leaf (56, (-1 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (32, (0 : ℤ))) (BTree.leaf (62, (-4 : ℤ)))) (BTree.leaf (52, (0 : ℤ)))) (BTree.node (BTree.leaf (48, (0 : ℤ))) (BTree.leaf (30, (-3 : ℤ)))))
def tree5 : BTree (ℕ × ℤ) := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0, (0 : ℤ))) (BTree.leaf (1022, (18 : ℤ)))) (BTree.leaf (880, (2 : ℤ)))) (BTree.node (BTree.leaf (368, (1 : ℤ))) (BTree.leaf (972, (4 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (224, (0 : ℤ))) (BTree.leaf (504, (7 : ℤ)))) (BTree.node (BTree.leaf (928, (0 : ℤ))) (BTree.leaf (1012, (6 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (160, (0 : ℤ))) (BTree.leaf (944, (0 : ℤ)))) (BTree.node (BTree.leaf (736, (1 : ℤ))) (BTree.leaf (508, (10 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (800, (0 : ℤ))) (BTree.leaf (884, (4 : ℤ)))) (BTree.node (BTree.leaf (236, (4 : ℤ))) (BTree.leaf (990, (14 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (512, (0 : ℤ))) (BTree.leaf (1023, (24 : ℤ)))) (BTree.leaf (908, (2 : ℤ)))) (BTree.node (BTree.leaf (432, (0 : ℤ))) (BTree.leaf (1008, (4 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (672, (0 : ℤ))) (BTree.leaf (748, (6 : ℤ)))) (BTree.node (BTree.leaf (960, (1 : ℤ))) (BTree.leaf (1016, (8 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (768, (0 : ℤ))) (BTree.leaf (992, (2 : ℤ)))) (BTree.node (BTree.leaf (801, (0 : ℤ))) (BTree.leaf (1004, (8 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (896, (0 : ℤ))) (BTree.leaf (948, (0 : ℤ)))) (BTree.node (BTree.leaf (496, (3 : ℤ))) (BTree.leaf (1020, (12 : ℤ)))))))
def tree6 : BTree (ℕ × ℤ) := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (0, (0 : ℤ))) (BTree.leaf (28594, (-30 : ℤ)))) (BTree.leaf (24224, (-6 : ℤ)))) (BTree.node (BTree.leaf (31744, (-1 : ℤ))) (BTree.leaf (31624, (-8 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (29184, (0 : ℤ))) (BTree.leaf (32692, (-24 : ℤ)))) (BTree.leaf (14164, (-17 : ℤ)))) (BTree.node (BTree.leaf (29441, (0 : ℤ))) (BTree.leaf (30625, (-18 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (28672, (0 : ℤ))) (BTree.leaf (32688, (-18 : ℤ)))) (BTree.leaf (31112, (-4 : ℤ)))) (BTree.node (BTree.leaf (16128, (-3 : ℤ))) (BTree.leaf (15856, (-24 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (20224, (-1 : ℤ))) (BTree.leaf (32734, (-78 : ℤ)))) (BTree.leaf (28260, (-12 : ℤ)))) (BTree.node (BTree.leaf (14240, (-4 : ℤ))) (BTree.leaf (32545, (-12 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1184, (0 : ℤ))) (BTree.leaf (31980, (-30 : ℤ)))) (BTree.leaf (29473, (0 : ℤ)))) (BTree.node (BTree.leaf (14208, (-3 : ℤ))) (BTree.leaf (32544, (-6 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (6816, (0 : ℤ))) (BTree.leaf (32252, (-60 : ℤ)))) (BTree.leaf (16288, (-10 : ℤ)))) (BTree.node (BTree.leaf (31488, (0 : ℤ))) (BTree.leaf (31664, (0 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (13056, (0 : ℤ))) (BTree.leaf (30581, (-48 : ℤ)))) (BTree.leaf (31904, (-4 : ℤ)))) (BTree.node (BTree.leaf (23200, (0 : ℤ))) (BTree.leaf (24496, (-14 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (27392, (0 : ℤ))) (BTree.leaf (30624, (-6 : ℤ)))) (BTree.node (BTree.leaf (16256, (-7 : ℤ))) (BTree.leaf (16368, (-32 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (4608, (0 : ℤ))) (BTree.leaf (30644, (-18 : ℤ)))) (BTree.leaf (27298, (-4 : ℤ)))) (BTree.node (BTree.leaf (3873, (0 : ℤ))) (BTree.leaf (31968, (-8 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (3872, (0 : ℤ))) (BTree.leaf (32752, (-36 : ℤ)))) (BTree.leaf (14241, (-14 : ℤ)))) (BTree.node (BTree.leaf (29856, (-2 : ℤ))) (BTree.leaf (30956, (-22 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (7680, (0 : ℤ))) (BTree.leaf (16364, (-46 : ℤ)))) (BTree.leaf (31520, (0 : ℤ)))) (BTree.node (BTree.leaf (22176, (-3 : ℤ))) (BTree.leaf (16352, (-22 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (25760, (-1 : ℤ))) (BTree.leaf (32766, (-96 : ℤ)))) (BTree.leaf (28576, (-8 : ℤ)))) (BTree.node (BTree.leaf (15264, (0 : ℤ))) (BTree.leaf (32704, (-16 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (20992, (0 : ℤ))) (BTree.leaf (32624, (-24 : ℤ)))) (BTree.leaf (30592, (-4 : ℤ)))) (BTree.node (BTree.leaf (14728, (-3 : ℤ))) (BTree.leaf (7672, (-31 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (13057, (0 : ℤ))) (BTree.leaf (32756, (-48 : ℤ)))) (BTree.leaf (24288, (-12 : ℤ)))) (BTree.node (BTree.leaf (7904, (-10 : ℤ))) (BTree.leaf (32176, (-14 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (23040, (0 : ℤ))) (BTree.leaf (32492, (-42 : ℤ)))) (BTree.leaf (8048, (-16 : ℤ)))) (BTree.node (BTree.leaf (27424, (0 : ℤ))) (BTree.leaf (30548, (-20 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (29440, (0 : ℤ))) (BTree.leaf (31152, (0 : ℤ)))) (BTree.node (BTree.leaf (20236, (-9 : ℤ))) (BTree.leaf (24300, (-34 : ℤ))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (16384, (0 : ℤ))) (BTree.leaf (30580, (-24 : ℤ)))) (BTree.leaf (26276, (-6 : ℤ)))) (BTree.node (BTree.leaf (3440, (-5 : ℤ))) (BTree.leaf (31648, (0 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (30720, (0 : ℤ))) (BTree.leaf (32716, (-36 : ℤ)))) (BTree.leaf (14220, (-12 : ℤ)))) (BTree.node (BTree.leaf (29472, (0 : ℤ))) (BTree.leaf (30640, (-12 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (3840, (0 : ℤ))) (BTree.leaf (32736, (-24 : ℤ)))) (BTree.leaf (31392, (0 : ℤ)))) (BTree.node (BTree.leaf (20256, (-2 : ℤ))) (BTree.leaf (16268, (-20 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (24064, (-1 : ℤ))) (BTree.leaf (32764, (-72 : ℤ)))) (BTree.leaf (28449, (-8 : ℤ)))) (BTree.node (BTree.leaf (15240, (-7 : ℤ))) (BTree.leaf (32672, (-12 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (6656, (0 : ℤ))) (BTree.leaf (32240, (-28 : ℤ)))) (BTree.leaf (30368, (-4 : ℤ)))) (BTree.node (BTree.leaf (14560, (-2 : ℤ))) (BTree.leaf (32640, (-8 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (12032, (-1 : ℤ))) (BTree.leaf (32748, (-54 : ℤ)))) (BTree.leaf (16320, (-15 : ℤ)))) (BTree.node (BTree.leaf (32256, (-2 : ℤ))) (BTree.leaf (32112, (-16 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (17568, (0 : ℤ))) (BTree.leaf (32248, (-46 : ℤ)))) (BTree.leaf (32512, (-4 : ℤ)))) (BTree.node (BTree.leaf (26272, (-2 : ℤ))) (BTree.leaf (28528, (-16 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (28832, (0 : ℤ))) (BTree.leaf (31088, (-8 : ℤ)))) (BTree.node (BTree.leaf (19824, (-8 : ℤ))) (BTree.leaf (24056, (-38 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (24576, (0 : ℤ))) (BTree.leaf (31668, (0 : ℤ)))) (BTree.leaf (28448, (-4 : ℤ)))) (BTree.node (BTree.leaf (7840, (-4 : ℤ))) (BTree.leaf (32416, (-8 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (5792, (-1 : ℤ))) (BTree.leaf (16350, (-64 : ℤ)))) (BTree.leaf (16096, (-14 : ℤ)))) (BTree.node (BTree.leaf (30880, (0 : ℤ))) (BTree.leaf (31628, (-12 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (11008, (0 : ℤ))) (BTree.leaf (16372, (-42 : ℤ)))) (BTree.leaf (31616, (0 : ℤ)))) (BTree.node (BTree.leaf (22288, (-2 : ℤ))) (BTree.leaf (24432, (-20 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (26116, (0 : ℤ))) (BTree.leaf (32767, (-120 : ℤ)))) (BTree.leaf (30128, (-10 : ℤ)))) (BTree.node (BTree.leaf (15584, (-6 : ℤ))) (BTree.leaf (16332, (-32 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (25088, (0 : ℤ))) (BTree.leaf (32652, (-24 : ℤ)))) (BTree.leaf (30944, (-4 : ℤ)))) (BTree.node (BTree.leaf (15232, (0 : ℤ))) (BTree.leaf (7916, (-26 : ℤ))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (15104, (0 : ℤ))) (BTree.leaf (32760, (-54 : ℤ)))) (BTree.leaf (28016, (-12 : ℤ)))) (BTree.node (BTree.leaf (12192, (-6 : ℤ))) (BTree.leaf (32480, (-16 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (25092, (0 : ℤ))) (BTree.leaf (32628, (-36 : ℤ)))) (BTree.leaf (8112, (-10 : ℤ)))) (BTree.node (BTree.leaf (28416, (-2 : ℤ))) (BTree.leaf (30604, (-16 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (31232, (0 : ℤ))) (BTree.leaf (31521, (-6 : ℤ)))) (BTree.node (BTree.leaf (20257, (-4 : ℤ))) (BTree.leaf (28532, (-28 : ℤ)))))))))
def tree7 : BTree (ℕ × ℤ) := BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (102176, (0 : ℤ))) (BTree.leaf (1962785, (36 : ℤ)))) (BTree.node (BTree.leaf (1031936, (52 : ℤ))) (BTree.leaf (1556448, (168 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (979105, (30 : ℤ))) (BTree.leaf (1830256, (102 : ℤ)))) (BTree.node (BTree.leaf (2090144, (32 : ℤ))) (BTree.leaf (2029489, (192 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1557664, (12 : ℤ))) (BTree.leaf (2092800, (48 : ℤ)))) (BTree.node (BTree.leaf (1764108, (50 : ℤ))) (BTree.leaf (2080480, (138 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1946369, (20 : ℤ))) (BTree.leaf (2062924, (72 : ℤ)))) (BTree.node (BTree.leaf (1048320, (68 : ℤ))) (BTree.leaf (2088684, (258 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (386820, (22 : ℤ))) (BTree.leaf (2051496, (66 : ℤ)))) (BTree.node (BTree.leaf (1530450, (54 : ℤ))) (BTree.leaf (2028977, (162 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1438465, (16 : ℤ))) (BTree.leaf (1964400, (84 : ℤ)))) (BTree.node (BTree.leaf (916068, (68 : ℤ))) (BTree.leaf (2096012, (144 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (511776, (34 : ℤ))) (BTree.leaf (1044068, (110 : ℤ)))) (BTree.node (BTree.leaf (2006688, (44 : ℤ))) (BTree.leaf (2097024, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (522112, (56 : ℤ))) (BTree.leaf (2094752, (72 : ℤ)))) (BTree.node (BTree.leaf (1817480, (78 : ℤ))) (BTree.leaf (2096876, (312 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1152672, (10 : ℤ))) (BTree.leaf (2026273, (54 : ℤ)))) (BTree.node (BTree.leaf (1304228, (52 : ℤ))) (BTree.leaf (1571724, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1429280, (24 : ℤ))) (BTree.leaf (1947532, (102 : ℤ)))) (BTree.node (BTree.leaf (777840, (100 : ℤ))) (BTree.leaf (2088816, (180 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1692193, (12 : ℤ))) (BTree.leaf (522124, (114 : ℤ)))) (BTree.node (BTree.leaf (1953568, (32 : ℤ))) (BTree.leaf (2094512, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (2072064, (16 : ℤ))) (BTree.leaf (2084208, (90 : ℤ)))) (BTree.node (BTree.leaf (1571040, (60 : ℤ))) (BTree.leaf (2097036, (216 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (844964, (24 : ℤ))) (BTree.leaf (2078592, (56 : ℤ)))) (BTree.node (BTree.leaf (1569537, (28 : ℤ))) (BTree.leaf (2039532, (162 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1828356, (16 : ℤ))) (BTree.leaf (2029456, (72 : ℤ)))) (BTree.node (BTree.leaf (1031392, (76 : ℤ))) (BTree.leaf (1048300, (270 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (914948, (32 : ℤ))) (BTree.leaf (1048448, (100 : ℤ)))) (BTree.node (BTree.leaf (2035056, (46 : ℤ))) (BTree.leaf (1564396, (216 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (980368, (54 : ℤ))) (BTree.leaf (1031664, (170 : ℤ)))) (BTree.node (BTree.leaf (1830688, (56 : ℤ))) (BTree.leaf (2097140, (360 : ℤ))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (255492, (4 : ℤ))) (BTree.leaf (2013072, (56 : ℤ)))) (BTree.node (BTree.leaf (1290144, (52 : ℤ))) (BTree.leaf (1570644, (152 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1041924, (20 : ℤ))) (BTree.leaf (1833864, (90 : ℤ)))) (BTree.node (BTree.leaf (515808, (94 : ℤ))) (BTree.leaf (2072300, (204 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1684225, (14 : ℤ))) (BTree.leaf (507872, (146 : ℤ)))) (BTree.node (BTree.leaf (1828512, (40 : ℤ))) (BTree.leaf (2092400, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1971796, (34 : ℤ))) (BTree.leaf (2078624, (72 : ℤ)))) (BTree.node (BTree.leaf (1560332, (82 : ℤ))) (BTree.leaf (2095028, (192 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (765696, (20 : ℤ))) (BTree.leaf (2062412, (60 : ℤ)))) (BTree.node (BTree.leaf (1562384, (40 : ℤ))) (BTree.leaf (2029937, (150 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1693344, (24 : ℤ))) (BTree.leaf (2006960, (96 : ℤ)))) (BTree.node (BTree.leaf (981360, (56 : ℤ))) (BTree.leaf (2096929, (144 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (520961, (20 : ℤ))) (BTree.leaf (1047329, (84 : ℤ)))) (BTree.node (BTree.leaf (2013576, (40 : ℤ))) (BTree.leaf (1048460, (192 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (784032, (48 : ℤ))) (BTree.leaf (2096288, (72 : ℤ)))) (BTree.node (BTree.leaf (1828516, (68 : ℤ))) (BTree.leaf (2097136, (288 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (374656, (25 : ℤ))) (BTree.leaf (2030337, (54 : ℤ)))) (BTree.node (BTree.leaf (1305377, (40 : ℤ))) (BTree.leaf (1961828, (144 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1435396, (28 : ℤ))) (BTree.leaf (1961764, (96 : ℤ)))) (BTree.node (BTree.leaf (913188, (86 : ℤ))) (BTree.leaf (2094988, (162 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (244616, (48 : ℤ))) (BTree.leaf (981361, (120 : ℤ)))) (BTree.node (BTree.leaf (1961248, (40 : ℤ))) (BTree.leaf (2096008, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (511344, (58 : ℤ))) (BTree.leaf (2090660, (84 : ℤ)))) (BTree.node (BTree.leaf (1693300, (78 : ℤ))) (BTree.leaf (2080748, (330 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1289984, (16 : ℤ))) (BTree.leaf (2084640, (48 : ℤ)))) (BTree.node (BTree.leaf (1758896, (40 : ℤ))) (BTree.leaf (2072496, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1894918, (24 : ℤ))) (BTree.leaf (2045780, (106 : ℤ)))) (BTree.node (BTree.leaf (1046176, (64 : ℤ))) (BTree.leaf (2029493, (264 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (964944, (24 : ℤ))) (BTree.leaf (1570720, (84 : ℤ)))) (BTree.node (BTree.leaf (2076416, (32 : ℤ))) (BTree.leaf (1833882, (204 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1013836, (54 : ℤ))) (BTree.leaf (1047984, (142 : ℤ)))) (BTree.node (BTree.leaf (1927971, (72 : ℤ))) (BTree.leaf (2097150, (600 : ℤ)))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (241408, (13 : ℤ))) (BTree.leaf (1963904, (48 : ℤ)))) (BTree.node (BTree.leaf (1045664, (44 : ℤ))) (BTree.leaf (1564592, (128 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1039872, (30 : ℤ))) (BTree.leaf (1830689, (84 : ℤ)))) (BTree.node (BTree.leaf (2096128, (32 : ℤ))) (BTree.leaf (2063243, (222 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1676960, (16 : ℤ))) (BTree.leaf (2094240, (48 : ℤ)))) (BTree.node (BTree.leaf (1764129, (42 : ℤ))) (BTree.leaf (2080704, (146 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1969520, (34 : ℤ))) (BTree.leaf (2072288, (102 : ℤ)))) (BTree.node (BTree.leaf (1556352, (76 : ℤ))) (BTree.leaf (2092978, (240 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (511744, (24 : ℤ))) (BTree.leaf (2051873, (48 : ℤ)))) (BTree.node (BTree.leaf (1560352, (40 : ℤ))) (BTree.leaf (2029488, (96 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1564160, (24 : ℤ))) (BTree.leaf (1964706, (90 : ℤ)))) (BTree.node (BTree.leaf (916257, (60 : ℤ))) (BTree.leaf (2096560, (156 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (513808, (32 : ℤ))) (BTree.leaf (1045936, (106 : ℤ)))) (BTree.node (BTree.leaf (2013408, (36 : ℤ))) (BTree.leaf (1048048, (206 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (522632, (48 : ℤ))) (BTree.leaf (2095328, (72 : ℤ)))) (BTree.node (BTree.leaf (1825392, (76 : ℤ))) (BTree.leaf (2097076, (240 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1159504, (12 : ℤ))) (BTree.leaf (2029792, (48 : ℤ)))) (BTree.node (BTree.leaf (1305188, (54 : ℤ))) (BTree.leaf (1832880, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1431312, (24 : ℤ))) (BTree.leaf (1959590, (120 : ℤ)))) (BTree.node (BTree.leaf (782092, (82 : ℤ))) (BTree.leaf (2092912, (162 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (2065568, (8 : ℤ))) (BTree.leaf (523148, (96 : ℤ)))) (BTree.node (BTree.leaf (1955600, (32 : ℤ))) (BTree.leaf (2095472, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (499424, (72 : ℤ))) (BTree.leaf (2084641, (72 : ℤ)))) (BTree.node (BTree.leaf (1691436, (88 : ℤ))) (BTree.leaf (2097120, (216 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (846342, (18 : ℤ))) (BTree.leaf (2079112, (56 : ℤ)))) (BTree.node (BTree.leaf (1700620, (50 : ℤ))) (BTree.leaf (2063242, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1894500, (24 : ℤ))) (BTree.leaf (2030369, (72 : ℤ)))) (BTree.node (BTree.leaf (1040032, (76 : ℤ))) (BTree.leaf (1048500, (216 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (963984, (38 : ℤ))) (BTree.leaf (1564384, (110 : ℤ)))) (BTree.node (BTree.leaf (2068256, (24 : ℤ))) (BTree.leaf (1830772, (192 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (981328, (40 : ℤ))) (BTree.leaf (1046764, (156 : ℤ)))) (BTree.node (BTree.leaf (1832720, (60 : ℤ))) (BTree.leaf (2097118, (504 : ℤ))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (509088, (8 : ℤ))) (BTree.leaf (2025124, (60 : ℤ)))) (BTree.node (BTree.leaf (1293192, (62 : ℤ))) (BTree.leaf (1570721, (144 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1304224, (32 : ℤ))) (BTree.leaf (1945444, (116 : ℤ)))) (BTree.node (BTree.leaf (522144, (72 : ℤ))) (BTree.leaf (2080652, (180 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1691928, (12 : ℤ))) (BTree.leaf (516016, (110 : ℤ)))) (BTree.node (BTree.leaf (1894052, (36 : ℤ))) (BTree.leaf (2092833, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1971873, (30 : ℤ))) (BTree.leaf (2079968, (84 : ℤ)))) (BTree.node (BTree.leaf (1564320, (68 : ℤ))) (BTree.leaf (2096624, (234 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (779424, (20 : ℤ))) (BTree.leaf (2068257, (36 : ℤ)))) (BTree.node (BTree.leaf (1568992, (42 : ℤ))) (BTree.leaf (2030497, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1822240, (24 : ℤ))) (BTree.leaf (2014113, (102 : ℤ)))) (BTree.node (BTree.leaf (1014348, (64 : ℤ))) (BTree.leaf (2097088, (162 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (912672, (37 : ℤ))) (BTree.leaf (1048224, (100 : ℤ)))) (BTree.node (BTree.leaf (2027604, (40 : ℤ))) (BTree.leaf (1556428, (216 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (913184, (44 : ℤ))) (BTree.leaf (507852, (184 : ℤ)))) (BTree.node (BTree.leaf (1829644, (70 : ℤ))) (BTree.leaf (2096636, (408 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (382624, (26 : ℤ))) (BTree.leaf (2039688, (74 : ℤ)))) (BTree.node (BTree.leaf (1530088, (50 : ℤ))) (BTree.leaf (1963952, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1438032, (24 : ℤ))) (BTree.leaf (1963684, (96 : ℤ)))) (BTree.node (BTree.leaf (915108, (82 : ℤ))) (BTree.leaf (2095024, (144 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (256674, (28 : ℤ))) (BTree.leaf (1032096, (108 : ℤ)))) (BTree.node (BTree.leaf (1963168, (32 : ℤ))) (BTree.leaf (2096800, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (511777, (48 : ℤ))) (BTree.leaf (2092832, (72 : ℤ)))) (BTree.node (BTree.leaf (1693362, (78 : ℤ))) (BTree.leaf (2094965, (336 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1304068, (8 : ℤ))) (BTree.leaf (2086672, (48 : ℤ)))) (BTree.node (BTree.leaf (1760024, (48 : ℤ))) (BTree.leaf (2078604, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1939104, (24 : ℤ))) (BTree.leaf (2045857, (96 : ℤ)))) (BTree.node (BTree.leaf (1046920, (64 : ℤ))) (BTree.leaf (2080752, (252 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (965377, (34 : ℤ))) (BTree.leaf (1571720, (92 : ℤ)))) (BTree.node (BTree.leaf (2084608, (32 : ℤ))) (BTree.leaf (1963956, (156 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1030368, (40 : ℤ))) (BTree.leaf (1048353, (132 : ℤ)))) (BTree.leaf (1959716, (60 : ℤ)))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (104096, (6 : ℤ))) (BTree.leaf (1963680, (48 : ℤ)))) (BTree.node (BTree.leaf (1044224, (44 : ℤ))) (BTree.leaf (1564528, (152 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1027840, (28 : ℤ))) (BTree.leaf (1830668, (98 : ℤ)))) (BTree.node (BTree.leaf (2090500, (24 : ℤ))) (BTree.leaf (2029492, (144 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1675040, (8 : ℤ))) (BTree.leaf (2093825, (36 : ℤ)))) (BTree.node (BTree.leaf (1764114, (32 : ℤ))) (BTree.leaf (2080672, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1958406, (18 : ℤ))) (BTree.leaf (2062930, (90 : ℤ)))) (BTree.node (BTree.leaf (1548000, (86 : ℤ))) (BTree.leaf (2092916, (234 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (389889, (8 : ℤ))) (BTree.leaf (2051852, (70 : ℤ)))) (BTree.node (BTree.leaf (1554304, (48 : ℤ))) (BTree.leaf (2029460, (120 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1560320, (28 : ℤ))) (BTree.leaf (1964644, (84 : ℤ)))) (BTree.node (BTree.leaf (916130, (74 : ℤ))) (BTree.leaf (2096496, (162 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (513696, (40 : ℤ))) (BTree.leaf (1044257, (96 : ℤ)))) (BTree.node (BTree.leaf (2012560, (44 : ℤ))) (BTree.leaf (1047788, (210 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (522464, (52 : ℤ))) (BTree.leaf (2094976, (72 : ℤ)))) (BTree.node (BTree.leaf (1822512, (68 : ℤ))) (BTree.leaf (2097012, (288 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1159392, (6 : ℤ))) (BTree.leaf (2028944, (60 : ℤ)))) (BTree.node (BTree.leaf (1304944, (58 : ℤ))) (BTree.leaf (1830768, (138 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1431200, (34 : ℤ))) (BTree.leaf (1947553, (102 : ℤ)))) (BTree.node (BTree.leaf (781680, (86 : ℤ))) (BTree.leaf (2088880, (156 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1860103, (0 : ℤ))) (BTree.leaf (522145, (120 : ℤ)))) (BTree.node (BTree.leaf (1955488, (40 : ℤ))) (BTree.leaf (2095008, (96 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (2081952, (16 : ℤ))) (BTree.leaf (2084620, (98 : ℤ)))) (BTree.node (BTree.leaf (1571208, (56 : ℤ))) (BTree.leaf (2097072, (192 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (845924, (18 : ℤ))) (BTree.leaf (2078944, (48 : ℤ)))) (BTree.node (BTree.leaf (1693488, (44 : ℤ))) (BTree.leaf (2062572, (132 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1893540, (28 : ℤ))) (BTree.leaf (2029936, (72 : ℤ)))) (BTree.node (BTree.leaf (1032064, (84 : ℤ))) (BTree.leaf (1048436, (252 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (958112, (36 : ℤ))) (BTree.leaf (1556416, (130 : ℤ)))) (BTree.node (BTree.leaf (2035489, (24 : ℤ))) (BTree.leaf (1826744, (216 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (981216, (40 : ℤ))) (BTree.leaf (1032076, (156 : ℤ)))) (BTree.node (BTree.leaf (1832608, (56 : ℤ))) (BTree.leaf (2097144, (384 : ℤ))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (495360, (9 : ℤ))) (BTree.leaf (2014088, (64 : ℤ)))) (BTree.node (BTree.leaf (1293024, (56 : ℤ))) (BTree.leaf (1570700, (138 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1047552, (31 : ℤ))) (BTree.leaf (1941360, (114 : ℤ)))) (BTree.node (BTree.leaf (520096, (80 : ℤ))) (BTree.leaf (2080240, (198 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1688880, (16 : ℤ))) (BTree.leaf (515952, (128 : ℤ)))) (BTree.node (BTree.leaf (1830656, (32 : ℤ))) (BTree.leaf (2092644, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1971858, (16 : ℤ))) (BTree.leaf (2079624, (92 : ℤ)))) (BTree.node (BTree.leaf (1560353, (60 : ℤ))) (BTree.leaf (2096364, (240 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (773664, (21 : ℤ))) (BTree.leaf (2067824, (62 : ℤ)))) (BTree.node (BTree.leaf (1568512, (40 : ℤ))) (BTree.leaf (2030476, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1814272, (24 : ℤ))) (BTree.leaf (2013076, (92 : ℤ)))) (BTree.node (BTree.leaf (981793, (60 : ℤ))) (BTree.leaf (2097056, (144 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (782080, (28 : ℤ))) (BTree.leaf (1047776, (100 : ℤ)))) (BTree.node (BTree.leaf (2013953, (42 : ℤ))) (BTree.leaf (1048496, (174 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (784144, (52 : ℤ))) (BTree.leaf (2096896, (72 : ℤ)))) (BTree.node (BTree.leaf (1829538, (60 : ℤ))) (BTree.leaf (2080734, (426 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (380704, (20 : ℤ))) (BTree.leaf (2039520, (72 : ℤ)))) (BTree.node (BTree.leaf (1522120, (58 : ℤ))) (BTree.leaf (1963916, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1437920, (28 : ℤ))) (BTree.leaf (1963440, (92 : ℤ)))) (BTree.node (BTree.leaf (914864, (78 : ℤ))) (BTree.leaf (2095009, (168 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (255652, (38 : ℤ))) (BTree.leaf (1031904, (122 : ℤ)))) (BTree.node (BTree.leaf (1962753, (24 : ℤ))) (BTree.leaf (2096352, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (511756, (66 : ℤ))) (BTree.leaf (2091682, (72 : ℤ)))) (BTree.node (BTree.leaf (1693356, (96 : ℤ))) (BTree.leaf (2080756, (312 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1303712, (18 : ℤ))) (BTree.leaf (2086560, (56 : ℤ)))) (BTree.node (BTree.leaf (1759856, (48 : ℤ))) (BTree.leaf (2078548, (152 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1937184, (16 : ℤ))) (BTree.leaf (2045836, (84 : ℤ)))) (BTree.node (BTree.leaf (1046752, (64 : ℤ))) (BTree.leaf (2080716, (252 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (965000, (32 : ℤ))) (BTree.leaf (1571552, (96 : ℤ)))) (BTree.node (BTree.leaf (2077441, (28 : ℤ))) (BTree.leaf (1963892, (180 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1023648, (52 : ℤ))) (BTree.leaf (1048288, (146 : ℤ)))) (BTree.node (BTree.leaf (1947552, (56 : ℤ))) (BTree.leaf (2097151, (720 : ℤ)))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (255136, (14 : ℤ))) (BTree.leaf (2011040, (60 : ℤ)))) (BTree.node (BTree.leaf (1048064, (46 : ℤ))) (BTree.leaf (1570288, (156 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1041568, (28 : ℤ))) (BTree.leaf (1830816, (84 : ℤ)))) (BTree.node (BTree.leaf (507840, (115 : ℤ))) (BTree.leaf (2072056, (230 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1677072, (18 : ℤ))) (BTree.leaf (2096640, (48 : ℤ)))) (BTree.node (BTree.leaf (1766161, (42 : ℤ))) (BTree.leaf (2088672, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1969953, (12 : ℤ))) (BTree.leaf (2076576, (84 : ℤ)))) (BTree.node (BTree.leaf (1559920, (74 : ℤ))) (BTree.leaf (2094964, (216 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (515584, (22 : ℤ))) (BTree.leaf (2054794, (66 : ℤ)))) (BTree.node (BTree.leaf (1562272, (48 : ℤ))) (BTree.leaf (2029804, (144 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1691424, (16 : ℤ))) (BTree.leaf (1964833, (72 : ℤ)))) (BTree.node (BTree.leaf (980400, (74 : ℤ))) (BTree.leaf (2096864, (162 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (519936, (36 : ℤ))) (BTree.leaf (1046896, (92 : ℤ)))) (BTree.node (BTree.leaf (2013520, (32 : ℤ))) (BTree.leaf (1048432, (192 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (782112, (50 : ℤ))) (BTree.leaf (2095496, (72 : ℤ)))) (BTree.node (BTree.leaf (1825448, (72 : ℤ))) (BTree.leaf (2097100, (288 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (255648, (24 : ℤ))) (BTree.leaf (2029904, (48 : ℤ)))) (BTree.node (BTree.leaf (1305250, (44 : ℤ))) (BTree.leaf (1833896, (126 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1435040, (32 : ℤ))) (BTree.leaf (1959717, (108 : ℤ)))) (BTree.node (BTree.leaf (782113, (72 : ℤ))) (BTree.leaf (2094932, (180 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (241568, (42 : ℤ))) (BTree.leaf (980401, (138 : ℤ)))) (BTree.node (BTree.leaf (1959684, (36 : ℤ))) (BTree.leaf (2095905, (96 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (507776, (69 : ℤ))) (BTree.leaf (2088608, (84 : ℤ)))) (BTree.node (BTree.leaf (1693112, (90 : ℤ))) (BTree.leaf (1048060, (348 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1023488, (14 : ℤ))) (BTree.leaf (2080512, (56 : ℤ)))) (BTree.node (BTree.leaf (1700641, (24 : ℤ))) (BTree.leaf (2072432, (144 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1894689, (30 : ℤ))) (BTree.leaf (2039664, (102 : ℤ)))) (BTree.node (BTree.leaf (1044256, (66 : ℤ))) (BTree.leaf (1961846, (276 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (964832, (28 : ℤ))) (BTree.leaf (1568672, (92 : ℤ)))) (BTree.node (BTree.leaf (2070176, (32 : ℤ))) (BTree.leaf (1830828, (198 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (981761, (46 : ℤ))) (BTree.leaf (1047920, (146 : ℤ)))) (BTree.node (BTree.leaf (1895078, (78 : ℤ))) (BTree.leaf (2097148, (480 : ℤ))))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1150752, (0 : ℤ))) (BTree.leaf (2026146, (48 : ℤ)))) (BTree.node (BTree.leaf (1303984, (62 : ℤ))) (BTree.leaf (1571312, (138 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1423232, (32 : ℤ))) (BTree.leaf (1947476, (124 : ℤ)))) (BTree.node (BTree.leaf (523144, (76 : ℤ))) (BTree.leaf (2080736, (192 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (1692172, (18 : ℤ))) (BTree.leaf (522068, (124 : ℤ)))) (BTree.node (BTree.leaf (1947520, (40 : ℤ))) (BTree.leaf (2092960, (108 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (2068224, (16 : ℤ))) (BTree.leaf (2080640, (92 : ℤ)))) (BTree.node (BTree.leaf (1570688, (64 : ℤ))) (BTree.leaf (2097008, (216 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (779780, (12 : ℤ))) (BTree.leaf (2072224, (60 : ℤ)))) (BTree.node (BTree.leaf (1569104, (40 : ℤ))) (BTree.leaf (2039288, (184 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1828000, (24 : ℤ))) (BTree.leaf (2028976, (84 : ℤ)))) (BTree.node (BTree.leaf (1014354, (78 : ℤ))) (BTree.leaf (1048056, (284 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (914592, (28 : ℤ))) (BTree.leaf (1048352, (90 : ℤ)))) (BTree.node (BTree.leaf (2027681, (36 : ℤ))) (BTree.leaf (1564152, (230 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (915104, (40 : ℤ))) (BTree.leaf (515820, (174 : ℤ)))) (BTree.node (BTree.leaf (1829650, (56 : ℤ))) (BTree.leaf (2097132, (384 : ℤ)))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (382736, (16 : ℤ))) (BTree.leaf (2051440, (60 : ℤ)))) (BTree.node (BTree.leaf (1530444, (36 : ℤ))) (BTree.leaf (2028788, (144 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1438276, (30 : ℤ))) (BTree.leaf (1963936, (72 : ℤ)))) (BTree.node (BTree.leaf (915824, (68 : ℤ))) (BTree.leaf (2095340, (186 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (505728, (41 : ℤ))) (BTree.leaf (1043824, (110 : ℤ)))) (BTree.node (BTree.leaf (1963524, (36 : ℤ))) (BTree.leaf (2096928, (96 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (515744, (60 : ℤ))) (BTree.leaf (2093857, (48 : ℤ)))) (BTree.node (BTree.leaf (1814432, (68 : ℤ))) (BTree.leaf (2096632, (330 : ℤ))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf (1543936, (12 : ℤ))) (BTree.leaf (2090656, (48 : ℤ)))) (BTree.node (BTree.leaf (1763092, (44 : ℤ))) (BTree.leaf (2078625, (132 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1943300, (24 : ℤ))) (BTree.leaf (2062568, (90 : ℤ)))) (BTree.node (BTree.leaf (1047712, (68 : ℤ))) (BTree.leaf (2088440, (276 : ℤ)))))) (BTree.node (BTree.node (BTree.node (BTree.leaf (979028, (34 : ℤ))) (BTree.leaf (1826416, (114 : ℤ)))) (BTree.node (BTree.leaf (2088448, (32 : ℤ))) (BTree.leaf (1964978, (168 : ℤ))))) (BTree.node (BTree.node (BTree.leaf (1030536, (48 : ℤ))) (BTree.leaf (1048480, (132 : ℤ)))) (BTree.leaf (1961760, (48 : ℤ))))))))))
def extRows1 : List (ℕ × List ℕ) := [(0, [0])]
lemma chk_ext1 : checkExtPairs 1 1 false tree1 extRows1 = true := by decide
lemma chk_rmatch1 : checkRowsMatchAux tree0 0 extRows1 = true := by decide
def extRows2 : List (ℕ × List ℕ) := [(0, [8192, 8193])]
lemma chk_ext2 : checkExtPairs 2 2 false tree2 extRows2 = true := by decide
lemma chk_rmatch2 : checkRowsMatchAux tree1 0 extRows2 = true := by decide
def extRows3 : List (ℕ × List ℕ) := [(0, [139264, 132097, 139265, 139266]), (1, [139267])]
lemma chk_ext3 : checkExtPairs 3 4 false tree3 extRows3 = true := by decide
lemma chk_rmatch3 : checkRowsMatchAux tree2 0 extRows3 = true := by decide
def extRows4 : List (ℕ × List ℕ) := [(0, [1712128, 1640449, 1654785, 1590275, 1712129, 1704963, 1712131, 1712134]), (4, [1712130, 1654788, 1712132, 1712133, 1712136]), (6, [1712135, 1712137]), (7, [1712138])]
lemma chk_ext4 : checkExtPairs 4 11 false tree4 extRows4 = true := by decide
lemma chk_rmatch4 : checkRowsMatchAux tree3 0 extRows4 = true := by decide
def extRows5 : List (ℕ × List ℕ) := [(0, [18489344, 17894401, 17915905, 17328131, 18030593, 17500163, 17514499, 16991239, 18489345, 18417667, 18432003, 18367495, 18489347, 18482183, 18489351, 18489357]), (32, [18482178, 18489346, 18489348, 18023429, 18030597, 18030602, 18482181, 18489349, 18489354, 18489350, 18482188, 18489356, 18489363]), (12, [8948744, 9178120, 17514507, 16919569, 18417675, 10575880, 17851409, 10690568, 18023441, 18489361, 18489368]), (48, [18432008, 18489352, 18489353, 18489359, 18432016, 18489360, 18489362, 18489369]), (44, [18489358, 18023445, 18489365, 13894678, 14819350, 18489371]), (52, [17514518, 18432022, 18489366, 18489367, 18489372]), (56, [18489364, 18489373]), (30, [8490010, 8948762, 10683418, 10690586, 18489374]), (60, [18489370, 18489375]), (62, [18489376]), (63, [18489377])]
lemma chk_ext5 : checkExtPairs 5 34 false tree5 extRows5 = true := by decide
lemma chk_rmatch5 : checkRowsMatchAux tree4 0 extRows5 = true := by decide
def extRows6 : List (ℕ × List ℕ) := [(0, [186261504, 181473281, 181501953, 176720899, 181673985, 176950275, 176971779, 172255240, 182591489, 178326531, 178348035, 174090248, 178462723, 174262280, 174276616, 170083345, 186261505, 185666563, 185688067, 185100296, 185802755, 185272328, 185286664, 184763409, 186261507, 186189832, 186204168, 186139665, 186261512, 186254353, 186261521, 186261536]), (512, [186189826, 186204162, 186139653, 186261506, 186254341, 186261509, 186261514, 182519814, 182534150, 182469646, 182591494, 182584334, 182591502, 182591513, 186189830, 186204166, 186139662, 186261510, 186254350, 186261518, 186261529, 186261511, 186189840, 186204176, 186139679, 186261520, 186254367, 186261535, 186261557]), (160, [186261508, 173703181, 181157901, 109936651, 176971802, 182534157, 111771659, 178348058, 178462735, 178462747, 173703197, 173703218, 186261517, 185688079, 185688091, 122953739, 185802778, 181157917, 181157938, 123871243, 186261530, 182534173, 182534194, 186261533, 186261554, 186261555, 186261580]), (768, [186261513, 185795595, 185802763, 185802773, 186254347, 186261515, 186261525, 186261516, 186254359, 186261527, 186261544, 186261528, 185795612, 185802780, 185802799, 186254364, 186261532, 186261551, 186261534, 186254388, 186261556, 186261581]), (224, [185100310, 122423315, 122437651, 184763430, 123799571, 123813907, 186139686, 156901394, 186254373, 186261541, 186261563, 185100336, 155912235, 155926571, 184763464, 156829739, 156844075, 186139720, 156901417, 186254407, 186261575, 186261602]), (672, [182534163, 186261523, 186261524, 186261539, 182534186, 182591531, 182534188, 182534208, 186204203, 186261546, 186261548, 186261568, 186261549, 149504046, 182534213, 156901422, 186261573, 186261577, 186261603]), (800, [186261522, 181674025, 182591529, 178455598, 178462766, 178462787, 186261545, 185795630, 185802798, 185802819, 186254382, 186261550, 186261571, 186261553, 186254410, 186261578, 186261604]), (896, [185286692, 186204196, 186261540, 186261543, 186261564, 185286726, 186204230, 186261574, 186261579, 186261605]), (368, [186261537, 181674046, 182584381, 145425473, 178462786, 178455640, 186261565, 185795650, 156442689, 185802840, 120129591, 123813943, 186261591, 123871288, 182584413, 186261597, 186261621]), (432, [109936697, 178348097, 178462785, 106266682, 173301851, 185688129, 185802817, 109936698, 176971867, 123871289, 123813946, 186204251, 123871290, 186261595, 186261598, 186261622]), (736, [186261558, 186139705, 156894263, 156901431, 186261587, 186261590, 186139744, 156894298, 156901466, 186261623]), (801, [186261538, 181674047, 182591551, 107743298, 107757634, 178462809, 186261567, 122423362, 122437698, 185802841, 123799618, 123813954, 186261593, 186261572, 186254431, 186261599, 186261624]), (928, [185802807, 186261559, 186261560, 186261562, 186261588, 185802842, 186261594, 186261596, 186261601, 186261625]), (960, [186261589, 186261626]), (236, [71595086, 73444430, 106238034, 107642962, 168922226, 109621330, 84741198, 122437714, 176434290, 123799634, 86597710, 178283634, 90382414, 185795698, 186261618, 186261636]), (496, [185286736, 156844110, 156901454, 156901455, 186261608, 185286766, 156844139, 156901483, 156901484, 186261637]), (880, [186261582, 182584427, 186261611, 186261613, 149554289, 156901489, 186261638]), (908, [185286738, 186204241, 186261585, 74211407, 186261609, 185286768, 186204271, 186261615, 186261619, 186261639]), (944, [186261583, 182591596, 186261612, 186204273, 186261617, 186261620, 186261640]), (992, [186261610, 186261641]), (504, [186261606, 182591613, 186261629, 123749500, 123864188, 123871356, 186261645]), (748, [186261607, 182534270, 186261630, 149439616, 156894336, 123871359, 186261646]), (884, [178462848, 185802879, 186261631, 186261633, 156901506, 186261647]), (948, [174276738, 185286786, 186204290, 186261634, 186261635, 186261648]), (972, [186261627, 186261649]), (1008, [186261628, 186261650]), (508, [174276748, 185286796, 123814026, 123871370, 123871371, 186261652]), (1004, [186261642, 186261653]), (1012, [186261643, 186261654]), (1016, [186261655]), (990, [186261651, 186261656]), (1020, [186261657]), (1022, [186261658]), (1023, [186261659])]
lemma chk_ext6 : checkExtPairs 6 156 false tree6 extRows6 = true := by decide
lemma chk_rmatch6 : checkRowsMatchAux tree5 0 extRows6 = true := by decide
def extRows7_0 : List (ℕ × List ℕ) := [(0, []), (16384, []), (4608, []), (24576, []), (1184, [1796874282]), (6656, []), (20992, []), (25088, []), (28672, []), (3840, [1796874245, 1766352927, 1796874271, 1796874343]), (7680, [1796874267, 1796874344]), (11008, []), (13056, []), (17568, [1796874246, 1767506976, 1796874272, 1796874345]), (23040, []), (25092, []), (29184, []), (30720, []), (3872, [1796874240, 1758797833, 1760174089, 1722556454, 1767514121, 1733566502, 1734484006, 1700995169, 1796874247, 1792286753, 1793204257, 1789075549, 1796874273, 1796415581, 1796874333, 1796874426]), (5792, [1796874241, 1729430538, 1760174090, 1722556455, 1767048200, 1733559331, 1734476837, 1700529247, 1796874248, 1792286757, 1793204259, 1789075551, 1796874274, 1767048286, 1796874334, 1796874427]), (6816, []), (12032, [1796874242, 1793204245, 1796874260, 1796874305, 1796874268, 1793204310, 1796874325, 1796874428]), (13057, [1296590848, 1378248713, 1379166217, 1722556452, 1502111753, 1733566504, 1734484008, 1693196384, 1560832009, 1792286760, 1793204264, 1722556512, 1796874276, 1796415584, 1796874336, 1796874429]), (15104, []), (20224, [1796874258, 1766352977, 1796874321, 1796874430]), (24064, [1796874259, 1796874306, 1796874322, 1796874431])]
lemma chk_ext7_0 : checkExtPairs 7 510 true tree7 extRows7_0 = true := by decide
lemma chk_rmatch7_0 : checkRowsMatchAux tree6 0 extRows7_0 = true := by decide
def extRows7_1 : List (ℕ × List ℕ) := [(25760, [1796874243, 1793146902, 1796874262, 1796874307, 1796874269, 1793146967, 1796874327, 1796874432]), (26116, [1796874244, 1793204247, 1796874263, 1796874308, 1796874270, 1793204312, 1796874328, 1796874433]), (27392, []), (28832, []), (29440, []), (31232, []), (31744, [1796874309, 1796874434]), (3440, [877047820, 811776016, 841308176, 1109305370, 1645507682, 822793232, 1120293914, 856016912, 1652862050, 896544784, 900236304, 1667262564, 1168842778, 1659506790, 1666875494, 1619767480, 1178784794, 940463120, 944154640, 1682279522, 984682512, 1286168602, 1718112358, 1017906192, 1784875108, 1784430694, 1678602424, 1297157146, 999391248, 1732806758, 1028923408, 1791756390, 1795899492, 1682279608, 1029840908, 1760102498, 1767456866, 1734362296, 1796874338, 1793197240, 1796874424, 1796874517]), (3873, [877047825, 879800337, 850139153, 850182161, 1646955621, 898150417, 861149201, 861192209, 1665305701, 862066705, 862109713, 1666223205, 1700995113, 1662653539, 1662689379, 1629136057, 1787333673, 977686545, 977700881, 1749379171, 980439057, 980453393, 1751672931, 1017913361, 1784875109, 1784889445, 1747544249, 998789137, 998803473, 1766352995, 1028923409, 1795885157, 1795899493, 1765894329, 1029840913, 1796802661, 1796816997, 1766353081, 1796874339, 1796867257, 1796874425, 1796874518]), (7840, [1787584536, 1286104078, 1554194448, 1784832058, 1561419792, 1297286158, 1795899450, 1561993227, 1793146937, 1796874297, 1796874365, 1787584601, 1554079819, 1554194508, 1784832177, 1561419852, 1561534539, 1795899569, 1561993286, 1793147056, 1796874416, 1796874519]), (14208, [1796415500, 1796874252, 1796874287, 1767048263, 1767507015, 1767507089, 1796415559, 1796874311, 1796874385, 1296590901, 1796415655, 1796874407, 1796874520]), (14560, [1552180249, 1554015257, 1789075482, 1784315968, 1560832017, 999556111, 1795899452, 1000473615, 1796816956, 1796874299, 1796874366, 1552180314, 1554015322, 1789075548, 1784316087, 1560832080, 1561004110, 1795899571, 1561921614, 1796817075, 1796874418, 1796874521]), (14728, [1175888920, 1788960793, 1789075481, 1784889407, 1296590864, 1296762896, 1795899454, 1297680397, 1796816957, 1796874301, 1796874367, 1787584603, 1788960858, 1789075546, 1784889526, 1560832079, 1561004111, 1795899573, 1561921613, 1796817076, 1796874420, 1796874522]), (15232, []), (16128, [1789075510, 1561534515, 1561993267, 1796874368, 1789075628, 1561534613, 1561993365, 1796874523]), (20256, [1796415501, 1796874253, 1796874288, 1767055437, 1767514189, 1767514262, 1796415560, 1796874312, 1796874386, 1796874323, 1796415656, 1796874408, 1796874524]), (22176, [1767048206, 1796874254, 1796874289, 1767048265, 1767507019, 1767048339, 1796415563, 1796874313, 1796874387, 1796874324, 1767048361, 1796874409, 1796874525]), (22288, [1796415504, 1796874255, 1796874290, 1767055439, 1767514190, 1767514263, 1796415564, 1796874314, 1796874388, 1561935956, 1796415659, 1796874410, 1796874526]), (23200, []), (26272, [1796874251, 1760052294, 1767507014, 1734412452, 1796874310, 1793147044, 1796874404, 1796874527]), (27424, []), (28416, [1796874291, 1796874293, 1796874369, 1796874389, 1796874405, 1796874528]), (29441, [1796415505, 1796874257, 1796874292, 1767055440, 1767514192, 1767514264, 1796415568, 1796874320, 1796874392, 1296590931, 1796415661, 1796874413, 1796874529]), (29472, []), (29856, [1789075512, 1796415543, 1796874295, 1796874370, 1789075631, 1796415662, 1796874414, 1796874530]), (30880, [])]
lemma chk_ext7_1 : checkExtPairs 7 510 true tree7 extRows7_1 = true := by decide
lemma chk_rmatch7_1 : checkRowsMatchAux tree6 26 extRows7_1 = true := by decide
def extRows7_2 : List (ℕ × List ℕ) := [(31488, []), (32256, [1796874371, 1796874531]), (7904, [1501774892, 1561871404, 1297744939, 1297752107, 1796874346, 1501774982, 1767392397, 1502807173, 1502814341, 1767055585, 1795376269, 1561871494, 1561986181, 1561993349, 1796874465, 1296590971, 1267402869, 1267417205, 1766016270, 1297680501, 1297694837, 1796752654, 1297752179, 1796867341, 1796874509, 1796874594]), (12192, [1796874283, 1760116873, 1767514245, 1470121117, 1734484126, 1734426867, 1796874372, 1793147036, 1558323353, 1793204465, 1297694842, 1297286260, 1796874479, 1297745015, 1796817156, 1796874499, 1796874595]), (14240, [1722556570, 1733559449, 1734476953, 1700988158, 1792286873, 1793204377, 1789075710, 1297752185, 1796415741, 1796874493, 1796874596]), (15240, [1796874284, 1760174215, 1767514246, 1734426781, 1734484125, 1734484210, 1796874374, 1793147037, 1793204381, 1793204466, 1297630328, 1297745016, 1796874480, 1297680502, 1796817157, 1796874501, 1796874597]), (15264, []), (15584, [1779534972, 1560495218, 1561871474, 1561986161, 1561993329, 1796874456, 1779535124, 1560495337, 1561871593, 1561986280, 1561993448, 1796874598]), (16256, [1796874347, 1561018480, 1561935984, 1561993328, 1796874457, 1796874466, 1561018599, 1561936103, 1561993447, 1796874599]), (19824, [377925675, 1168663597, 1286276141, 1554194478, 1796874348, 1468171408, 1436574858, 1767507086, 1436639371, 1767456995, 1556366480, 1796752526, 1554187402, 1554194571, 1796874467, 1502111907, 1561004195, 1296777375, 1795376403, 1297680542, 1268334745, 1767392528, 1297752217, 1796867344, 1796874511, 1796874600]), (20236, [864195627, 865120299, 1013254187, 1013727275, 1796874349, 1434546313, 1435012233, 1766460560, 1766940816, 1766353124, 1795369104, 1796752528, 1553728649, 1554194569, 1796874468, 1502111898, 1296763040, 1296777378, 1765887249, 1297680546, 1297694880, 1766353169, 1561993370, 1796408593, 1796874513, 1796874601]), (20257, [864202798, 865120302, 1013712942, 1013727278, 1796874350, 1434553484, 1435012236, 1766919311, 1766940815, 1766353125, 1795376271, 1796752527, 1554187404, 1554194572, 1796874469, 1502111899, 1296763041, 1296777377, 1765894418, 1297680545, 1297694881, 1766353170, 1561993371, 1796867346, 1796874514, 1796874602]), (24224, [1796874351, 1795899512, 1561935989, 1561993332, 1796874458, 1796874470, 1795899657, 1561936122, 1561993465, 1796874603]), (26276, [1796874285, 1760116874, 1767514250, 1730756768, 1734484128, 1734484214, 1796874376, 1286168733, 1793204383, 1793147124, 1796817055, 1297293469, 1796874484, 1796874406, 1793147142, 1796874502, 1796874604]), (27298, [1796874286, 1760116876, 1767514251, 1730756770, 1734484129, 1734484215, 1796874379, 1760116898, 1793204385, 1793204471, 1796817059, 1297286300, 1796874485, 1297745062, 1760117000, 1796874503, 1796874605]), (28448, [1793204339, 1796874355, 1796874358, 1796874459, 1793204472, 1796874488, 1796874495, 1796874606]), (29473, [1722556571, 1733566619, 1734484123, 1700995328, 1792286875, 1793204379, 1789075712, 1796874395, 1796415744, 1796874496, 1796874607]), (30368, [1793204341, 1796874356, 1796874359, 1796874460, 1793204474, 1796874489, 1796874497, 1796874608]), (30592, [1796874352, 1767507175, 1796874471, 1796415746, 1796874498, 1796874609]), (30944, [1796874353, 1795899514, 1796817018, 1796874361, 1796874461, 1796874472, 1795899659, 1796817163, 1796874506, 1796874610]), (31112, [1796874354, 1795899515, 1561871482, 1561986170, 1796874462, 1796874473, 1795899660, 1561871627, 1561986315, 1796874611]), (31392, []), (31520, []), (31616, []), (31904, [1796874463, 1796874612]), (32512, [1796874464, 1796874613])]
lemma chk_ext7_2 : checkExtPairs 7 510 true tree7 extRows7_2 = true := by decide
lemma chk_rmatch7_2 : checkRowsMatchAux tree6 52 extRows7_2 = true := by decide
def extRows7_3 : List (ℕ × List ℕ) := [(8048, [1450445037, 1468809453, 1734484203, 1429406971, 1436754171, 1700995402, 1792286954, 1290340553, 1286276302, 1286283473, 1789068614, 1297694921, 1297286353, 1297293518, 1796415814, 1026099397, 1029783749, 1796874565, 1029841094, 1793197403, 1796874587, 1796874651]), (8112, [1147052247, 1154392279, 1700880635, 1700995323, 1658159446, 1183752406, 1286168784, 1286283472, 1784889685, 1297178832, 1297293520, 1795899733, 1029841095, 1796817236, 1796874580, 1796874652]), (14164, [1148521672, 1733566701, 1734484205, 1123354828, 892674263, 1693189447, 1792286957, 1793204461, 1182075084, 951394519, 1722549575, 1297178824, 1028916439, 1296777420, 1796415815, 1029833943, 1297694924, 1796874567, 761471187, 1722549596, 1796874588, 1796874653]), (14220, [1110796490, 1733559532, 1697325294, 858654928, 1123369170, 1692730696, 1792286958, 1793204460, 1181616338, 947208400, 1722556744, 1296591050, 999033040, 1296777426, 1767048520, 1268320466, 1029783760, 1796874568, 761471188, 1767048541, 1796874589, 1796874654]), (14241, [1110796522, 1468795118, 1470171374, 866912507, 1700995324, 1700988235, 1556889838, 1558266094, 1789068540, 1013727483, 1789075787, 1296591051, 999033041, 1028407505, 1796415817, 1000409297, 1029783761, 1796874569, 1297752277, 1767507294, 1796874590, 1796874655]), (16096, [1793082568, 1561993412, 1561871559, 1297745093, 1297752261, 1796874541, 1793082687, 1561993530, 1561871678, 1561986365, 1561993533, 1796874656]), (16288, [1789075660, 1561534661, 1561993413, 1561993414, 1796874542, 1789075788, 1561534779, 1561993531, 1561993532, 1796874657]), (16320, [1796874435, 1767514425, 1796874553, 1296254264, 1297630520, 1297745208, 1297752376, 1796874658]), (24288, [1796874436, 1767055674, 1796874554, 1501775172, 1561871684, 1297745219, 1297752387, 1796874659]), (28016, [1793197257, 1796874441, 1202209997, 1558316239, 1561993423, 1796874543, 1793197376, 1796874560, 1796752735, 1558316368, 1561993552, 1796874660]), (28260, [1793204426, 1561534665, 1793082583, 1561986257, 1561993424, 1796874544, 1793204545, 1561534784, 1793082721, 1561986386, 1561993553, 1796874661]), (28449, [1793204427, 1796874443, 1796752598, 1561986258, 1561993426, 1796874545, 1793204546, 1796874562, 1796752736, 1561986387, 1561993555, 1796874662]), (28576, [1796874437, 1767514429, 1796874555, 1796874563, 1796817240, 1561993551, 1796874663]), (30128, [1789075662, 1796415694, 1796874445, 1796874451, 1796874546, 1789075790, 1796415822, 1796874573, 1796874583, 1796874664]), (30624, [1796874438, 1767507260, 1796874556, 1796415823, 1796874575, 1796874665]), (31088, [1789075665, 1796415696, 1796874447, 1796874452, 1796874547, 1789075794, 1796415825, 1796874576, 1796874585, 1796874666]), (31152, []), (31521, [1789075666, 1796415698, 1796874450, 1796874453, 1796874548, 1789075795, 1796415827, 1796874579, 1796874586, 1796874667]), (31624, [1796874439, 1767514430, 1796874558, 1796874564, 1297630552, 1297745240, 1796874668]), (31648, []), (31968, [1796874549, 1796874669]), (32416, [1796874550, 1796874670]), (32544, [1796874551, 1796874671]), (32640, [1796874552, 1796874672]), (7672, [840347940, 847687972, 598248747, 598478123, 598499627, 1619889559, 877048100, 745049387, 745278763, 745300267, 1678609815, 759729451, 759958827, 759980331, 1682279831, 1029769508, 1029783844, 1796752791, 1029841188, 1796867479, 1796874647, 1796874691]), (7916, [572773669, 587625765, 849924393, 861278505, 598040876, 1619817880, 876976425, 678472997, 745278764, 980582697, 1679928728, 759729452, 697109797, 999047465, 1694838168, 1029769513, 757686565, 1755866520, 761471269, 1767048600, 1796874648, 1796874692])]
lemma chk_ext7_3 : checkExtPairs 7 510 true tree7 extRows7_3 = true := by decide
lemma chk_rmatch7_3 : checkRowsMatchAux tree6 78 extRows7_3 = true := by decide
def extRows7_4 : List (ℕ × List ℕ) := [(15856, [1783914795, 1561018663, 1297695013, 1297752357, 1297752358, 1796874616, 1783914896, 1561018756, 1561936259, 1561993603, 1561993607, 1796874693]), (16268, [875922727, 1561018665, 1561936168, 1561993512, 1561993514, 1796874617, 1784889743, 1561018758, 1561936261, 1561993605, 1561993608, 1796874694]), (16352, [1796874532, 1767514496, 1796874624, 1297293693, 1297752445, 1297745279, 1297752447, 1796874695]), (24432, [1796874533, 1767514499, 1796874625, 1796415884, 1561993609, 1561986443, 1297752458, 1796874696]), (24496, [1796874534, 1767514503, 1796874626, 1795899793, 1561936266, 1561993610, 1796874697]), (28528, [1734362505, 1793197449, 1796874633, 1202210190, 1290405262, 1297752462, 1796874698]), (30548, [1796874535, 1767514500, 1796874628, 1296777612, 1297695116, 1796867482, 1297752465, 1796874699]), (30604, [1796874536, 1767048581, 1796874629, 1767048589, 1796874637, 1502807445, 1561993621, 1796874700]), (30625, [1796874537, 1767507334, 1796874630, 1296254349, 1297630605, 1503266198, 1561993622, 1796874701]), (30640, [1734484363, 1793204618, 1796874634, 1796874638, 1796874642, 1796874702]), (30956, [1784832300, 1795899692, 896631080, 900473128, 598499622, 1796874618, 1784832404, 1795899796, 1793147283, 1796874643, 1796874649, 1796874703]), (31628, [1796874538, 1767514504, 1796874632, 1795899798, 1796817301, 1796874645, 1796874704]), (31664, []), (32112, [1796874619, 1796874705]), (32176, [1796874620, 1796874706]), (32480, [1796874621, 1796874707]), (32545, [1796874622, 1796874708]), (32672, [1796874623, 1796874709]), (32704, [1796874710]), (16332, [1796874614, 1767514550, 1796874678, 1296182708, 1297114548, 1297286580, 1297752500, 1796874717]), (16368, [1734484409, 1793204665, 1297752498, 1297695155, 1297752499, 1297752501, 1796874718]), (24056, [877048182, 1767514551, 1796874679, 1795376578, 1297630649, 1297745337, 1297752505, 1796874719]), (24300, [1796874615, 1767048632, 1796874680, 1501768124, 1561871804, 1267926459, 1297752507, 1796874720]), (28532, [1734427067, 1793204667, 1796874682, 1503216061, 1561993661, 1297752510, 1796874721]), (28594, [1734484412, 1554194875, 1561534907, 1796817344, 1029834173, 1561993663, 1796874722]), (30580, [1693189565, 1722549693, 1796415933, 1796874685, 1186268609, 1297752513, 1796874723])]
lemma chk_ext7_4 : checkExtPairs 7 510 true tree7 extRows7_4 = true := by decide
lemma chk_rmatch7_4 : checkRowsMatchAux tree6 104 extRows7_4 = true := by decide
def extRows7_5 : List (ℕ × List ℕ) := [(30644, [1700995519, 1789075902, 1796415934, 1796874686, 1796874689, 1796874724]), (31668, []), (31980, [1796874673, 1796874725]), (32240, [1796874674, 1796874726]), (32624, [1796874675, 1796874727]), (32652, [1796874676, 1796874728]), (32688, [1796874677, 1796874729]), (32736, [1796874730]), (16364, [1700995547, 1789075931, 1297286616, 1297752536, 1028916697, 1029841369, 1796874732]), (16372, [1667449308, 1784889820, 1296777689, 1297695193, 1297752537, 1297752538, 1796874733]), (30581, [1123355099, 1182075355, 1296777691, 1297695195, 1186268636, 1297752540, 1796874734]), (32248, [1796874711, 1796874735]), (32492, [1796874712, 1796874736]), (32628, [1796874713, 1796874737]), (32692, [1796874714, 1796874738]), (32716, [1796874739]), (32752, [1796874740]), (16350, [544574955, 573935083, 759270891, 759729643, 761464299, 761471467, 1796874741]), (32252, [1796874731, 1796874742]), (32748, [1796874743]), (32756, [1796874744]), (32760, [1796874745]), (32734, [1796874746]), (32764, [1796874747]), (32766, [1796874748]), (32767, [1796874749])]
lemma chk_ext7_5 : checkExtPairs 7 510 true tree7 extRows7_5 = true := by decide
lemma chk_rmatch7_5 : checkRowsMatchAux tree6 130 extRows7_5 = true := by decide
def extRows7 : List (ℕ × List ℕ) := extRows7_0 ++ extRows7_1 ++ extRows7_2 ++ extRows7_3 ++ extRows7_4 ++ extRows7_5
lemma chk_ext7 : checkExtPairs 7 510 true tree7 extRows7 = true := by
  unfold checkExtPairs extRows7
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨chk_ext7_0, chk_ext7_1⟩, chk_ext7_2⟩, chk_ext7_3⟩, chk_ext7_4⟩, chk_ext7_5⟩
lemma chk_lt0 : checkTreeLtAux tree0 1 0 1 = true := by decide
lemma chk_lt1 : checkTreeLtAux tree1 1 0 1 = true := by decide
lemma chk_lt2 : checkTreeLtAux tree2 2 0 2 = true := by decide
lemma chk_lt3 : checkTreeLtAux tree3 8 0 4 = true := by decide
lemma chk_lt4 : checkTreeLtAux tree4 64 0 11 = true := by decide
lemma chk_lt5 : checkTreeLtAux tree5 1024 0 34 = true := by decide
lemma chk_lt6_0 : checkTreeLtAux tree6 (2 ^ 15) 0 78 = true := by decide
lemma chk_lt6_1 : checkTreeLtAux tree6 (2 ^ 15) 78 78 = true := by decide
def dcList1 : List (ℕ × ℕ × ℕ) := [(0, 0, 0)]
lemma chk_dc1 : checkDCList 1 1 tree0 tree1 0 dcList1 = true := by decide
def dcList2 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (33, 8, 0)]
lemma chk_dc2 : checkDCList 2 1 tree1 tree2 0 dcList2 = true := by decide
def dcList3 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (69, 136, 8), (2099265, 136, 8), (2101281, 136, 8)]
lemma chk_dc3 : checkDCList 3 2 tree2 tree3 0 dcList3 = true := by decide
def dcList4 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (105, 1672, 136), (2099269, 1602, 129), (2099301, 1672, 136), (4200517, 1665, 136), (2103365, 1672, 136), (4200545, 1672, 66), (6299713, 1616, 136), (4206661, 1672, 136), (6307905, 1672, 136), (6309921, 1672, 136)]
lemma chk_dc4 : checkDCList 4 4 tree3 tree4 0 dcList4 = true := by decide
def dcList5 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (141, 18056, 1672), (2099305, 17496, 1616), (2099337, 18056, 1672), (6297705, 16922, 1553), (6297705, 18000, 1672), (2103401, 18056, 1672), (6297733, 18056, 1112), (8398949, 17601, 1672), (10496101, 17608, 1672), (12597353, 17937, 1672), (10498081, 18056, 1672), (6305897, 18056, 1672), (12597377, 18056, 1091), (14696517, 17986, 1672), (16797797, 17608, 1672), (16801893, 18049, 1672), (8409157, 17986, 1224), (10510437, 18056, 1672), (12609641, 18056, 1672), (18905185, 18056, 1602), (18907205, 17986, 1672), (16810053, 18056, 1672), (10522693, 18056, 1672), (16816197, 17986, 1665), (16816229, 18056, 1672), (14721093, 18056, 1672), (18925637, 18049, 1672), (16828485, 18056, 1672), (18925665, 18056, 1602), (21026881, 18000, 1672), (18933829, 18056, 1672), (21035073, 18056, 1672), (21037089, 18056, 1672)]
lemma chk_dc5 : checkDCList 5 11 tree4 tree5 0 dcList5 = true := by decide
def dcList6_0 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (177, 181896, 18056), (2099341, 177416, 17608), (2099373, 181896, 18056), (4198505, 180762, 17937), (6297741, 172824, 17104), (6297741, 181448, 18056), (2103437, 181896, 18056), (6297769, 181896, 13576), (8398985, 181777, 18056), (14696589, 168218, 16593), (10498185, 178256, 18056), (12595337, 178312, 18056), (10498153, 180762, 17937), (14696589, 180944, 18056), (12597317, 181896, 18056), (6307981, 181896, 18056), (14696613, 181896, 13408), (8407145, 181896, 18056), (16795753, 181840, 18056), (18897001, 181336, 18056), (21000329, 178193, 18056), (18898977, 181896, 18056), (25194633, 178312, 18056), (21000329, 181777, 17608), (27297933, 180433, 18056), (21000297, 181273, 18000), (25198661, 181826, 18049), (25198729, 181840, 18056), (10514537, 181336, 14472), (12615817, 181896, 18056), (14715021, 181896, 18056), (27297953, 181896, 13380), (29399141, 176898, 18056), (23105569, 181896, 6352), (31500393, 181336, 18056), (31504517, 181889, 17496), (16820329, 180762, 14416), (31504481, 180944, 18056)]
lemma chk_dc6_0 : checkDCList 6 34 tree5 tree6 0 dcList6_0 = true := by decide
def dcList6_1 : List (ℕ × ℕ × ℕ) := [(37795973, 181896, 17496), (39897225, 178312, 18056), (21020777, 181896, 18056), (33603689, 181840, 18056), (33611877, 181441, 18056), (37806185, 181336, 18056), (33611881, 181777, 18056), (25223273, 181896, 18056), (39909513, 181777, 18056), (37810209, 181896, 18056), (12644457, 181896, 18056), (21022825, 181336, 18000), (25229417, 181336, 18000), (25229449, 181896, 18056), (27328653, 181896, 18056), (42016873, 180762, 18056), (31531113, 181840, 18056), (16851049, 181896, 18056), (42023009, 181896, 18056), (18954345, 181896, 18056), (31539305, 180762, 17937), (52510853, 181896, 17496), (44128357, 180930, 18056), (44126277, 181826, 18049), (35735585, 181896, 14472), (52525161, 181336, 18056), (46229573, 181896, 18056), (46231617, 146000, 13576), (39942249, 181896, 18056), (48334881, 181896, 18056), (33650793, 181840, 18056), (52535429, 181889, 17496), (33650793, 180762, 14416), (52535393, 180944, 18056), (37855337, 181840, 18056), (25272425, 181896, 18056), (37855365, 181896, 17496), (39954537, 181336, 18000), (39954569, 181896, 18056)]
lemma chk_dc6_1 : checkDCList 6 34 tree5 tree6 39 dcList6_1 = true := by decide
def dcList6_2 : List (ℕ × ℕ × ℕ) := [(54638693, 181441, 18056), (46250085, 181448, 17104), (54642757, 181889, 18056), (44152901, 153154, 17608), (54640673, 181896, 18056), (42066025, 181777, 18056), (31580265, 181896, 18056), (60940417, 181896, 17475), (60960873, 180762, 18056), (44171365, 181441, 18056), (56764485, 178242, 18056), (46274593, 181896, 18056), (52572265, 181840, 18056), (58861669, 181448, 18056), (33697897, 181896, 18056), (46278757, 181441, 14472), (48384101, 181448, 18056), (58871841, 181896, 18056), (60971105, 181896, 18056), (37902441, 181896, 18056), (52586601, 180762, 17937), (52586601, 181840, 18056), (40003689, 181896, 18056), (52586629, 181896, 17496), (63078497, 180944, 13380), (54685765, 181826, 1123), (54696037, 181448, 18056), (44210245, 181826, 17608), (42117225, 181896, 18056), (65196133, 181441, 18056), (58904677, 181448, 18056), (56807525, 181889, 14416), (65208389, 181889, 18056), (56807493, 153154, 17608), (65200161, 181896, 18056), (58908773, 181896, 18056), (54704197, 181826, 10440), (46334021, 181896, 13576), (48433253, 181896, 18056)]
lemma chk_dc6_2 : checkDCList 6 34 tree5 tree6 78 dcList6_2 = true := by decide
def dcList6_3 : List (ℕ × ℕ × ℕ) := [(56825957, 181441, 18056), (58923109, 181448, 18056), (61024361, 181777, 18056), (58925089, 181896, 18056), (52635753, 181896, 18056), (61024385, 181896, 17475), (54743109, 181826, 18049), (54743141, 181896, 18056), (67334241, 180944, 17986), (63133765, 181826, 14472), (65235013, 181896, 18056), (67340353, 181840, 18056), (65243205, 146049, 18056), (58951749, 181896, 18056), (48472133, 181896, 18056), (63154245, 181826, 18056), (65255525, 181448, 18056), (65259621, 181889, 18056), (56866885, 181826, 17608), (58968165, 181896, 18056), (61067369, 181896, 18056), (63168581, 181889, 13576), (54779973, 181896, 18056), (69470241, 181896, 18056), (67381345, 181896, 17986), (67383365, 181826, 18056), (65286213, 181896, 18056), (58998853, 181896, 18056), (65292357, 181826, 18049), (65292389, 181896, 18056), (67391553, 181840, 4378), (63203397, 181896, 18056), (67407941, 181889, 18056), (65310789, 181896, 18056), (67407969, 181896, 17986), (69511233, 181840, 18056), (67418181, 181896, 18056), (69519425, 181896, 18056), (69521441, 181896, 18056)]
set_option maxRecDepth 2000 in
lemma chk_dc6_3 : checkDCList 6 34 tree5 tree6 117 dcList6_3 = true := by decide
def dcList7_0 : List (ℕ × ℕ × ℕ) := [(46183018, 180762, 180762), (69245546, 104980, 181896), (113324682, 151761, 181896), (113318506, 152601, 181840), (77670726, 153217, 153217), (123810442, 180433, 181896), (73472618, 181777, 181777), (100762218, 180762, 180762), (128002666, 178186, 181896), (79770218, 178193, 178193), (127998310, 88075, 181889), (163703402, 120849, 181896), (163705222, 120072, 152664), (113357418, 181896, 181896), (163689066, 178242, 181896), (128051558, 120961, 120849), (163711302, 84673, 181896), (138547234, 88264, 88264), (174174858, 181896, 181448), (178381710, 151761, 181896), (113357450, 153224, 181896), (174180970, 181777, 181896), (174176874, 153105, 181840), (115456326, 181889, 181889), (167889222, 181441, 181896), (169982278, 104770, 181896), (172101698, 47874, 181896), (125952910, 180433, 180433), (180503178, 151761, 181896), (180486762, 152601, 181840)]
lemma chk_dc7_0 : checkDCList 7 156 tree6 tree7 0 dcList7_0 = true := by decide
def dcList7_1 : List (ℕ × ℕ × ℕ) := [(149043526, 153217, 153217), (205669002, 180433, 181896), (134349418, 181777, 181777), (151143018, 181777, 181777), (182598250, 178186, 181896), (182565222, 117258, 181896), (119654434, 120968, 120968), (184684902, 181777, 181896), (186781794, 120842, 181896), (184682822, 153217, 181889), (136448034, 181896, 181896), (142745634, 181896, 181896), (159539818, 181777, 181777), (167796841, 1754200, 180944), (214073442, 55322, 181896), (171989061, 1754760, 54944), (172134466, 46404, 46432), (218268038, 180944, 181336), (113283177, 1754760, 181896), (163614825, 1754704, 181896), (163737958, 181840, 181896), (222468746, 152776, 181896), (165836834, 181896, 181896), (174234250, 153224, 152776), (222472810, 181896, 181896), (174234218, 181840, 181840), (222470470, 153217, 181896), (163618921, 1754200, 153224), (218274150, 181336, 181896), (127967337, 1753626, 146056)]
lemma chk_dc7_1 : checkDCList 7 156 tree6 tree7 30 dcList7_1 = true := by decide
def dcList7_2 : List (ℕ × ℕ × ℕ) := [(184729958, 174168, 174280), (163737698, 120912, 153224), (218265634, 153224, 181896), (220371270, 181826, 181896), (220362786, 72472, 181896), (174234250, 181448, 181896), (178432910, 181896, 181896), (174234218, 181840, 181840), (176333126, 181889, 181889), (256026786, 181896, 177220), (224574058, 153168, 181896), (224575878, 152776, 152664), (180531818, 181896, 181896), (224565866, 178242, 181896), (182630758, 153224, 153168), (224572010, 181840, 181896), (224586054, 120961, 181896), (174234218, 178312, 178312), (182630758, 120898, 153154), (224581958, 153217, 181889), (195225634, 153224, 153224), (249737866, 181896, 181448), (256060302, 151761, 181896), (201523818, 181777, 181777), (228774506, 145930, 181896), (180531850, 153224, 181896), (249758314, 181777, 181896), (249746026, 153105, 181840), (188928326, 181889, 181889), (230883654, 181441, 181896)]
lemma chk_dc7_2 : checkDCList 7 156 tree6 tree7 60 dcList7_2 = true := by decide
def dcList7_3 : List (ℕ × ℕ × ℕ) := [(232974662, 173825, 181896), (230873122, 88264, 181896), (235075650, 153217, 181896), (205722218, 181896, 181896), (245568106, 178242, 181896), (245557574, 178305, 181896), (191027234, 181896, 181896), (251852866, 181889, 181896), (239255910, 169506, 181896), (199424034, 170192, 170192), (239253830, 181826, 181896), (186828866, 170178, 170192), (239265826, 170136, 181896), (205722250, 181896, 181896), (212020110, 180433, 180433), (207821418, 181777, 181777), (214005865, 1753626, 181896), (260157573, 1747144, 181336), (216109157, 1753794, 181896), (216107077, 1754690, 152776), (172064801, 1754760, 170192), (218208361, 1754200, 153224), (260260230, 153224, 181336), (163682409, 1753626, 178256), (218316898, 153105, 153224), (222406761, 1754760, 181896), (224503913, 1754704, 178305), (260266342, 120849, 181896), (222515818, 181896, 181896), (224615018, 178305, 178305)]
lemma chk_dc7_3 : checkDCList 7 156 tree6 tree7 90 dcList7_3 = true := by decide
def dcList7_4 : List (ℕ × ℕ × ℕ) := [(260264294, 181840, 181896), (182560873, 1753626, 146056), (224614758, 178256, 178312), (260268066, 120968, 181896), (167882821, 1754690, 109320), (218237033, 1754200, 181896), (184682601, 1753626, 174168), (218316898, 181777, 181896), (222433417, 1751176, 181896), (222515850, 181896, 181896), (174198889, 1754200, 181840), (178399373, 1754760, 181896), (230832233, 1754200, 180944), (218249321, 1754137, 178312), (262357090, 120849, 181896), (266487909, 1754312, 181336), (220344389, 1754760, 119904), (218253413, 1754305, 174168), (239218757, 1754753, 153224), (239308866, 152769, 152776), (220416034, 119904, 119904), (262369378, 180762, 181896), (264468578, 180762, 181826), (170016837, 1754690, 142024), (264460354, 152258, 181896), (279146886, 180944, 181336), (180521065, 1754760, 181896), (224561257, 1754704, 181896), (224614758, 181840, 181896), (287554186, 152776, 181896)]
lemma chk_dc7_4 : checkDCList 7 156 tree6 tree7 120 dcList7_4 = true := by decide
def dcList7_5 : List (ℕ × ℕ × ℕ) := [(174229609, 1753626, 178312), (224614758, 181777, 181889), (226713634, 181896, 181896), (266565990, 120912, 181896), (268661062, 120961, 181896), (241408034, 120968, 120968), (230912358, 181840, 181896), (266557798, 141912, 146056), (268664930, 120912, 153154), (266561862, 181896, 181896), (268654918, 174273, 181896), (233011266, 88264, 117384), (266559522, 88152, 181896), (268671010, 88264, 181896), (281242218, 181896, 181896), (249805450, 153224, 152776), (270764358, 144705, 181896), (224614790, 153224, 152664), (249805418, 181896, 181896), (281262698, 178242, 181896), (228813158, 153224, 181896), (281250118, 146049, 181896), (287560298, 181896, 181896), (237209634, 181896, 181896), (249805418, 181840, 181840), (287557958, 153217, 181896), (224569449, 1754200, 153224), (279165286, 181336, 181896), (182626409, 1753626, 178256), (245606758, 178256, 178312)]
lemma chk_dc7_5 : checkDCList 7 156 tree6 tree7 150 dcList7_5 = true := by decide
def dcList7_6 : List (ℕ × ℕ × ℕ) := [(224614498, 153105, 153224), (279142434, 153224, 181896), (283359558, 181826, 181896), (283351074, 181896, 181896), (239267941, 1749762, 181896), (251904034, 170192, 170192), (205731945, 1754760, 181896), (245577833, 1754704, 181896), (249805450, 181448, 181896), (247705634, 181896, 181896), (249805450, 181896, 181448), (256103310, 181896, 181896), (249805418, 181840, 181840), (254003526, 181889, 181889), (256102562, 181896, 177220), (295917697, 1754760, 144453), (262373481, 1753626, 120968), (218333289, 1754704, 153224), (163807337, 1754760, 181896), (262400098, 120968, 120968), (289652837, 1753794, 181840), (264480869, 1524418, 178256), (264478789, 1754690, 120898), (239310881, 1754760, 146056), (291745861, 1754760, 181896), (268673125, 1754312, 88152), (291747909, 1754760, 181896), (220438629, 1754305, 109152), (266582085, 1754753, 174280), (289667138, 87809, 181448)]
lemma chk_dc7_6 : checkDCList 7 156 tree6 tree7 180 dcList7_6 = true := by decide
def dcList7_7 : List (ℕ × ℕ × ℕ) := [(268697634, 88264, 88264), (291758438, 181336, 181896), (266598758, 174168, 174280), (291770402, 55504, 181896), (230928453, 1754690, 109320), (289660994, 181441, 181896), (218366057, 1753626, 181777), (260309125, 1754760, 181336), (260311145, 1754200, 181896), (222562409, 1754760, 181896), (224659561, 1754704, 178305), (224659561, 1753626, 178256), (260300898, 181777, 181896), (222566505, 1754200, 181840), (222566537, 1754760, 181896), (262441065, 1753626, 181896), (306536581, 1747144, 181336), (264544357, 1753794, 181896), (264542277, 1754690, 152776), (220500001, 1754760, 178312), (279226473, 1754200, 153224), (306456966, 153224, 181336), (224700521, 1753626, 181777), (279193698, 153105, 153224), (293920837, 1754690, 181840), (289732705, 1753808, 109124), (268759109, 1754690, 145937), (293922885, 1754690, 181840), (264554561, 1525328, 170178), (279263337, 1754200, 181896)]
lemma chk_dc7_7 : checkDCList 7 156 tree6 tree7 210 dcList7_7 = true := by decide
def dcList7_8 : List (ℕ × ℕ × ℕ) := [(295952482, 120849, 181896), (300236901, 1754312, 181840), (300238949, 1725640, 178256), (298057826, 145937, 178305), (266674245, 1754760, 181896), (268697666, 181889, 181896), (268771397, 1754690, 181896), (266598466, 178305, 178312), (287647849, 1754760, 181896), (281356393, 1754704, 181896), (306458982, 153168, 181896), (293863490, 51010, 177416), (293865506, 181896, 181896), (245708905, 1754760, 181896), (300157254, 181896, 181896), (287591018, 181896, 181896), (272896034, 181896, 181896), (281293418, 181896, 181896), (281293190, 153224, 152664), (224737385, 1754704, 153224), (279193958, 181896, 181896), (260300898, 120968, 120961), (300167494, 181448, 181896), (270796866, 120968, 177416), (300159010, 153224, 181896), (306465126, 181840, 181896), (228927593, 1753626, 146056), (281293158, 178256, 178312), (306462754, 153224, 181896), (260388969, 1753626, 120968)]
lemma chk_dc7_8 : checkDCList 7 156 tree6 tree7 240 dcList7_8 = true := by decide
def dcList7_9 : List (ℕ × ℕ × ℕ) := [(295970914, 178193, 181896), (266686565, 1753794, 120968), (298072162, 174105, 181889), (268781637, 1754690, 153224), (283392034, 178312, 178312), (298070082, 181826, 181889), (231039045, 1754690, 181889), (277207141, 1749762, 181896), (252039201, 1754760, 170192), (279306345, 1754200, 181896), (279193990, 181896, 181336), (245751913, 1753626, 178256), (279193698, 181777, 181896), (287701129, 1751176, 181896), (249950313, 1754760, 181896), (281407593, 1754704, 181896), (281293158, 181840, 181896), (281293418, 181896, 181896), (287591050, 181896, 181896), (285491234, 181896, 181896), (249952361, 1754200, 181840), (256249997, 1754760, 181896), (214308969, 1754760, 181896), (294004837, 1754305, 55504), (268839013, 1754312, 86808), (294008901, 1754753, 55504), (264644677, 1726018, 119568), (294006817, 1754760, 55504), (220608581, 1754760, 107360), (308713505, 1754760, 181896)]
lemma chk_dc7_9 : checkDCList 7 156 tree6 tree7 270 dcList7_9 = true := by decide
def dcList7_10 : List (ℕ × ℕ × ℕ) := [(308715553, 1754760, 181896), (262588521, 1754641, 178312), (218548329, 1754760, 181896), (264687717, 1754305, 178256), (289857605, 1751106, 181896), (268884001, 1754760, 174280), (291954789, 1754312, 181896), (266788965, 1754305, 174280), (291788834, 181896, 181896), (260505705, 1753626, 181777), (260505705, 1754704, 181896), (222756969, 1754760, 181896), (260505733, 1754760, 181336), (317132929, 1754760, 181315), (296171625, 1753626, 153224), (279394409, 1754704, 153224), (224868457, 1754760, 181896), (260520041, 1754641, 178312), (295987298, 153224, 153224), (313018469, 1753794, 181840), (298307685, 1524418, 181896), (298305605, 1754690, 153217), (266846241, 1754760, 181896), (306712681, 1754200, 181896), (316969058, 120849, 181896), (289896549, 1754305, 120912), (310911045, 1754690, 181896), (310913093, 1754690, 181896), (298326085, 1726018, 181448), (289925153, 1754760, 120968)]
lemma chk_dc7_10 : checkDCList 7 156 tree6 tree7 300 dcList7_10 = true := by decide
def dcList7_11 : List (ℕ × ℕ × ℕ) := [(310915137, 1751120, 174147), (294121505, 1754760, 181896), (315095109, 1754760, 181896), (300402789, 1754312, 153168), (315099205, 1754760, 181896), (281546857, 1754760, 181896), (266848357, 1754305, 178312), (300419141, 1754753, 178312), (312768578, 120065, 181448), (300185634, 153224, 153224), (300423269, 1754312, 180944), (300425285, 1754760, 180944), (310663202, 120968, 181896), (314872166, 181336, 181896), (306483558, 181896, 181896), (300185958, 178256, 178312), (314867746, 153224, 181896), (292034661, 1754305, 120968), (292038725, 1754753, 120968), (266870853, 1726081, 120072), (310671394, 170192, 181896), (312772706, 181896, 181826), (271054917, 1754690, 109320), (312774722, 181441, 181896), (296271977, 1753626, 181896), (279494761, 1754704, 181896), (245940329, 1754760, 181896), (295987298, 181896, 181896), (279500905, 1753626, 181777), (306763909, 1754760, 181336)]
lemma chk_dc7_11 : checkDCList 7 156 tree6 tree7 330 dcList7_11 = true := by decide
def dcList7_12 : List (ℕ × ℕ × ℕ) := [(298381413, 1753794, 181896), (298379333, 1754690, 181889), (283697185, 1754760, 178312), (306774121, 1754200, 181896), (300480581, 1754760, 181896), (300185666, 177409, 177416), (287899753, 1754760, 181896), (302284834, 181896, 181896), (281608297, 1754704, 181896), (306483590, 181896, 181336), (281608297, 1753626, 178256), (306483298, 181777, 181896), (287905897, 1754200, 181840), (287905929, 1754760, 181896), (262742085, 1754690, 69980), (290007109, 1754690, 34476), (294217829, 1754312, 170192), (264857669, 1754690, 176912), (290027589, 1754690, 105232), (290041957, 1754305, 181896), (292139109, 1754312, 181896), (296337513, 1754641, 146056), (292141089, 1754760, 181896), (260685929, 1754760, 181896), (262785129, 1754760, 181896), (311023717, 1754305, 153224), (300537957, 1754312, 152272), (311027813, 1754305, 153224), (311029829, 1754753, 153224), (298444869, 1754690, 152776)]
set_option maxRecDepth 2000 in
lemma chk_dc7_12 : checkDCList 7 156 tree6 tree7 360 dcList7_12 = true := by decide
def dcList7_13 : List (ℕ × ℕ × ℕ) := [(311025697, 1754760, 153224), (292153445, 1754312, 178312), (266989637, 1754760, 177416), (313137253, 1754753, 178256), (315258981, 1754312, 181896), (321169506, 120912, 181889), (321568837, 1754690, 181896), (313161797, 1467970, 181448), (300578917, 1754760, 153168), (313194565, 1754753, 181840), (319469601, 1754760, 181896), (315277381, 1754760, 181896), (314880358, 181896, 181896), (311066693, 1525314, 174280), (319473697, 1754760, 181896), (300597317, 1267329, 177416), (321171490, 120968, 181896), (319479905, 1753808, 177220), (294266949, 1754690, 105232), (292223045, 1754760, 109320), (321173570, 181896, 181889), (311105637, 1754305, 181896), (300619877, 1754312, 180944), (311109701, 1754753, 181896), (298522693, 1726018, 181448), (311107617, 1754760, 181896), (296433769, 1754641, 181896), (279656553, 1754760, 181896), (317405313, 1754760, 181315), (317425769, 1753626, 181896)]
set_option maxRecDepth 2000 in
lemma chk_dc7_13 : checkDCList 7 156 tree6 tree7 390 dcList7_13 = true := by decide
def dcList7_14 : List (ℕ × ℕ × ℕ) := [(298539109, 1754305, 181896), (313229381, 1751106, 181896), (300642337, 1754760, 181896), (306940009, 1754704, 181896), (315326565, 1754312, 181896), (281774185, 1754760, 181896), (300646501, 1754305, 178312), (314880034, 181896, 181896), (316979298, 181896, 181896), (306948201, 1753626, 181777), (306948201, 1754704, 181896), (288073833, 1754760, 181896), (306948229, 1754760, 181336), (309057605, 1754690, 181896), (311158885, 1754312, 146056), (311162981, 1754753, 146056), (290187333, 1754690, 181448), (292288613, 1754760, 181896), (294387781, 1754690, 180930), (319561825, 1753808, 119876), (309069893, 1754690, 178312), (323782753, 1753808, 181826), (313280581, 1754760, 120912), (311183429, 1754753, 152776), (319576129, 1754704, 120968), (321679429, 1718913, 181896), (315387973, 1754760, 181896), (323274818, 88257, 181896), (323784737, 1754760, 181896), (315396165, 1754760, 181896)]
set_option maxRecDepth 2000 in
lemma chk_dc7_14 : checkDCList 7 156 tree6 tree7 420 dcList7_14 = true := by decide
def dcList7_15 : List (ℕ × ℕ × ℕ) := [(323801121, 1754760, 181826), (319613025, 1753808, 177220), (311220293, 1754690, 164963), (311230565, 1754312, 181896), (298647621, 1754690, 181448), (296554601, 1754760, 181896), (321730661, 1754305, 181896), (315439205, 1754312, 181896), (313342053, 1754753, 178256), (321740869, 1754753, 181896), (313342021, 1726018, 181448), (321734689, 1754760, 181896), (315443301, 1754760, 181896), (311238725, 1754690, 174280), (300769349, 1754760, 177416), (313356389, 1754305, 181896), (315453541, 1754312, 181896), (317554793, 1754641, 181896), (315455521, 1754760, 181896), (307069033, 1754760, 181896), (317554817, 1754760, 181315), (319656033, 1754760, 109124), (319658053, 1754690, 109320), (311269445, 1754760, 146056), (292399173, 1754760, 181896), (323872833, 1467984, 180930), (325978145, 1754760, 181896), (311310405, 1754690, 181889), (311310437, 1754760, 181896), (323901537, 1753808, 181826)]
set_option maxRecDepth 2000 in
lemma chk_dc7_15 : checkDCList 7 156 tree6 tree7 450 dcList7_15 = true := by decide
def dcList7_16 : List (ℕ × ℕ × ℕ) := [(319701061, 1754690, 178312), (321802309, 1754760, 181896), (323907649, 1754704, 181896), (321810501, 1718913, 181896), (315519045, 1754760, 181896), (319719493, 1754690, 181896), (321820773, 1754312, 181896), (321824869, 1754753, 181896), (313432133, 1754690, 181448), (315533413, 1754760, 181896), (317632617, 1754760, 181896), (309246021, 1754760, 181896), (319746117, 1754753, 177416), (311357509, 1754760, 181896), (326047777, 1754760, 181896), (323956833, 1754760, 181826), (323958853, 1754690, 181896), (321861701, 1754760, 181896), (315574341, 1754760, 181896), (321867845, 1754690, 181889), (321867877, 1754760, 181896), (323969089, 1754704, 168218), (319780933, 1754760, 181896), (323985477, 1754753, 181896), (321888325, 1754760, 181896), (323985505, 1754760, 181826), (326088769, 1754704, 181896), (323995717, 1754760, 181896), (326096961, 1754760, 181896), (326098977, 1754760, 181896)]
set_option maxRecDepth 2000 in
lemma chk_dc7_16 : checkDCList 7 156 tree6 tree7 480 dcList7_16 = true := by decide
def S0 : List ℤ := [(0 : ℤ)]
def wit0 : List ℕ := [0]
lemma chk_sort0 : isSortedInt S0 = true := by decide
lemma chk_wit0 : checkWitList tree0 1 S0 wit0 = true := by decide
lemma chk_vin0 : checkValsInAux tree0 S0 0 1 = true := by decide
def S1 : List ℤ := [(1 : ℤ)]
def wit1 : List ℕ := [0]
lemma chk_sort1 : isSortedInt S1 = true := by decide
lemma chk_wit1 : checkWitList tree1 1 S1 wit1 = true := by decide
lemma chk_vin1 : checkValsInAux tree1 S1 0 1 = true := by decide
def S2 : List ℤ := [(-1 : ℤ), (0 : ℤ)]
def wit2 : List ℕ := [1, 0]
lemma chk_sort2 : isSortedInt S2 = true := by decide
lemma chk_wit2 : checkWitList tree2 2 S2 wit2 = true := by decide
lemma chk_vin2 : checkValsInAux tree2 S2 0 2 = true := by decide
def S3 : List ℤ := [(0 : ℤ), (1 : ℤ), (2 : ℤ)]
def wit3 : List ℕ := [0, 2, 3]
lemma chk_sort3 : isSortedInt S3 = true := by decide
lemma chk_wit3 : checkWitList tree3 4 S3 wit3 = true := by decide
lemma chk_vin3 : checkValsInAux tree3 S3 0 4 = true := by decide
def S4 : List ℤ := [(-6 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ)]
def wit4 : List ℕ := [10, 9, 7, 8, 4, 0]
lemma chk_sort4 : isSortedInt S4 = true := by decide
lemma chk_wit4 : checkWitList tree4 11 S4 wit4 = true := by decide
lemma chk_vin4 : checkValsInAux tree4 S4 0 11 = true := by decide
def S5 : List ℤ := [(0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (10 : ℤ), (12 : ℤ), (14 : ℤ), (18 : ℤ), (24 : ℤ)]
def wit5 : List ℕ := [0, 8, 16, 15, 14, 21, 20, 27, 26, 31, 30, 32, 33]
lemma chk_sort5 : isSortedInt S5 = true := by decide
lemma chk_wit5 : checkWitList tree5 34 S5 wit5 = true := by decide
lemma chk_vin5 : checkValsInAux tree5 S5 0 34 = true := by decide
def S6 : List ℤ := [(-120 : ℤ), (-96 : ℤ), (-78 : ℤ), (-72 : ℤ), (-64 : ℤ), (-60 : ℤ), (-54 : ℤ), (-48 : ℤ), (-46 : ℤ), (-42 : ℤ), (-38 : ℤ), (-36 : ℤ), (-34 : ℤ), (-32 : ℤ), (-31 : ℤ), (-30 : ℤ), (-28 : ℤ), (-26 : ℤ), (-24 : ℤ), (-22 : ℤ), (-20 : ℤ), (-18 : ℤ), (-17 : ℤ), (-16 : ℤ), (-15 : ℤ), (-14 : ℤ), (-12 : ℤ), (-10 : ℤ), (-9 : ℤ), (-8 : ℤ), (-7 : ℤ), (-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ)]
def wit6 : List ℕ := [155, 154, 152, 153, 147, 148, 149, 140, 138, 139, 125, 143, 126, 123, 102, 128, 127, 103, 104, 106, 105, 112, 80, 78, 85, 82, 81, 54, 62, 61, 57, 55, 33, 35, 36, 37, 19, 0]
lemma chk_sort6 : isSortedInt S6 = true := by decide
lemma chk_wit6 : checkWitList tree6 156 S6 wit6 = true := by decide
lemma chk_vin6_0 : checkValsInAux tree6 S6 0 78 = true := by decide
lemma chk_vin6_1 : checkValsInAux tree6 S6 78 78 = true := by decide
def S7 : List ℤ := [(0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ), (10 : ℤ), (12 : ℤ), (13 : ℤ), (14 : ℤ), (15 : ℤ), (16 : ℤ), (17 : ℤ), (18 : ℤ), (20 : ℤ), (21 : ℤ), (22 : ℤ), (24 : ℤ), (25 : ℤ), (26 : ℤ), (28 : ℤ), (30 : ℤ), (31 : ℤ), (32 : ℤ), (34 : ℤ), (36 : ℤ), (37 : ℤ), (38 : ℤ), (40 : ℤ), (41 : ℤ), (42 : ℤ), (44 : ℤ), (46 : ℤ), (48 : ℤ), (50 : ℤ), (52 : ℤ), (54 : ℤ), (56 : ℤ), (58 : ℤ), (60 : ℤ), (62 : ℤ), (64 : ℤ), (66 : ℤ), (68 : ℤ), (69 : ℤ), (70 : ℤ), (72 : ℤ), (74 : ℤ), (76 : ℤ), (78 : ℤ), (80 : ℤ), (82 : ℤ), (84 : ℤ), (86 : ℤ), (88 : ℤ), (90 : ℤ), (92 : ℤ), (94 : ℤ), (96 : ℤ), (98 : ℤ), (100 : ℤ), (102 : ℤ), (106 : ℤ), (108 : ℤ), (110 : ℤ), (114 : ℤ), (115 : ℤ), (116 : ℤ), (120 : ℤ), (122 : ℤ), (124 : ℤ), (126 : ℤ), (128 : ℤ), (130 : ℤ), (132 : ℤ), (138 : ℤ), (142 : ℤ), (144 : ℤ), (146 : ℤ), (150 : ℤ), (152 : ℤ), (156 : ℤ), (162 : ℤ), (168 : ℤ), (170 : ℤ), (174 : ℤ), (180 : ℤ), (184 : ℤ), (186 : ℤ), (192 : ℤ), (198 : ℤ), (204 : ℤ), (206 : ℤ), (210 : ℤ), (216 : ℤ), (222 : ℤ), (230 : ℤ), (234 : ℤ), (240 : ℤ), (252 : ℤ), (258 : ℤ), (264 : ℤ), (270 : ℤ), (276 : ℤ), (284 : ℤ), (288 : ℤ), (312 : ℤ), (330 : ℤ), (336 : ℤ), (348 : ℤ), (360 : ℤ), (384 : ℤ), (408 : ℤ), (426 : ℤ), (480 : ℤ), (504 : ℤ), (600 : ℤ), (720 : ℤ)]
def S7_0 : List ℤ := [(0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ), (4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ), (10 : ℤ), (12 : ℤ), (13 : ℤ), (14 : ℤ), (15 : ℤ), (16 : ℤ), (17 : ℤ), (18 : ℤ), (20 : ℤ), (21 : ℤ), (22 : ℤ), (24 : ℤ), (25 : ℤ), (26 : ℤ), (28 : ℤ), (30 : ℤ), (31 : ℤ), (32 : ℤ), (34 : ℤ), (36 : ℤ), (37 : ℤ), (38 : ℤ), (40 : ℤ), (41 : ℤ), (42 : ℤ), (44 : ℤ), (46 : ℤ), (48 : ℤ), (50 : ℤ), (52 : ℤ), (54 : ℤ), (56 : ℤ), (58 : ℤ), (60 : ℤ), (62 : ℤ), (64 : ℤ), (66 : ℤ), (68 : ℤ), (69 : ℤ), (70 : ℤ), (72 : ℤ), (74 : ℤ), (76 : ℤ), (78 : ℤ), (80 : ℤ), (82 : ℤ), (84 : ℤ), (86 : ℤ), (88 : ℤ), (90 : ℤ), (92 : ℤ)]
def S7_1 : List ℤ := [(94 : ℤ), (96 : ℤ), (98 : ℤ), (100 : ℤ), (102 : ℤ), (106 : ℤ), (108 : ℤ), (110 : ℤ), (114 : ℤ), (115 : ℤ), (116 : ℤ), (120 : ℤ), (122 : ℤ), (124 : ℤ), (126 : ℤ), (128 : ℤ), (130 : ℤ), (132 : ℤ), (138 : ℤ), (142 : ℤ), (144 : ℤ), (146 : ℤ), (150 : ℤ), (152 : ℤ), (156 : ℤ), (162 : ℤ), (168 : ℤ), (170 : ℤ), (174 : ℤ), (180 : ℤ), (184 : ℤ), (186 : ℤ), (192 : ℤ), (198 : ℤ), (204 : ℤ), (206 : ℤ), (210 : ℤ), (216 : ℤ), (222 : ℤ), (230 : ℤ), (234 : ℤ), (240 : ℤ), (252 : ℤ), (258 : ℤ), (264 : ℤ), (270 : ℤ), (276 : ℤ), (284 : ℤ), (288 : ℤ), (312 : ℤ), (330 : ℤ), (336 : ℤ), (348 : ℤ), (360 : ℤ), (384 : ℤ), (408 : ℤ), (426 : ℤ), (480 : ℤ), (504 : ℤ), (600 : ℤ), (720 : ℤ)]
def wit7_0 : List (ℕ × ℕ) := [(0, 0), (1, 32), (1, 53), (1, 42), (2, 4), (1, 33), (2, 9), (1, 60), (2, 42), (2, 5), (2, 8), (2, 99), (2, 2), (2, 36), (1, 85), (2, 105), (1, 80), (2, 97), (2, 96), (2, 21), (2, 19), (2, 193), (2, 12), (2, 14), (2, 189), (2, 102), (2, 69), (2, 194), (2, 100), (2, 289), (2, 54), (2, 58), (2, 182), (2, 47), (2, 181), (2, 177), (2, 184), (2, 367), (2, 160), (2, 136), (2, 268), (2, 285), (2, 141), (2, 279), (2, 277), (2, 261), (2, 275), (2, 244), (2, 107), (2, 273), (2, 373), (2, 270), (2, 242), (2, 251), (2, 197), (2, 228), (2, 364), (2, 225), (2, 234), (2, 360), (2, 359)]
def wit7_1 : List (ℕ × ℕ) := [(2, 196), (2, 431), (2, 361), (2, 312), (2, 354), (2, 348), (2, 432), (2, 314), (2, 325), (2, 195), (2, 326), (2, 424), (2, 301), (2, 327), (2, 421), (2, 386), (2, 313), (2, 415), (2, 416), (2, 380), (2, 469), (2, 418), (2, 404), (2, 413), (2, 466), (2, 470), (2, 461), (2, 376), (2, 437), (2, 459), (2, 407), (2, 463), (2, 489), (2, 453), (2, 452), (2, 434), (2, 433), (2, 490), (2, 450), (2, 451), (2, 486), (2, 498), (2, 478), (2, 480), (2, 476), (2, 472), (2, 479), (2, 471), (2, 500), (2, 496), (2, 495), (2, 494), (2, 491), (2, 504), (2, 505), (2, 502), (2, 501), (2, 507), (2, 506), (2, 508), (2, 509)]
lemma chk_sort7 : isSortedInt S7 = true := by decide
lemma chk_zero7 : (0 : ℤ) ∈ S7 := by decide
lemma chk_S7_split : S7 = S7_0 ++ S7_1 := by decide
lemma chk_wit7_0 : checkWit7 tree6 tree7 S7_0 wit7_0 = true := by decide
lemma chk_wit7_1 : checkWit7 tree6 tree7 S7_1 wit7_1 = true := by decide
lemma chk_nvin6_0 : checkNegValsInAux tree6 S7 0 78 = true := by decide
lemma chk_nvin6_1 : checkNegValsInAux tree6 S7 78 78 = true := by decide
lemma chk_vin7_0 : checkValsInAux tree7 S7 0 85 = true := by decide
lemma chk_vin7_1 : checkValsInAux tree7 S7 85 85 = true := by decide
lemma chk_vin7_2 : checkValsInAux tree7 S7 170 85 = true := by decide
lemma chk_vin7_3 : checkValsInAux tree7 S7 255 85 = true := by decide
lemma chk_vin7_4 : checkValsInAux tree7 S7 340 85 = true := by decide
lemma chk_vin7_5 : checkValsInAux tree7 S7 425 85 = true := by decide

lemma hval0 : ∀ j < 1, linCoeff (maskToEdges 0 (tree0.get j).1) = (tree0.get j).2 := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hempty : maskToEdges 0 0 = ∅ := by
    ext e; exact Fin.elim0 e.1
  change linCoeff (maskToEdges 0 0) = 0
  rw [hempty]
  exact linCoeff_empty_zero

lemma hval1 : ∀ j < 1, linCoeff (maskToEdges 1 (tree1.get j).1) = (tree1.get j).2 :=
  checkDC_sound 1 1 1 (by decide) (by decide) tree0 tree1 hval0
    (fun idx hidx => by simpa using checkDCList_mem 1 1 tree0 tree1 0 dcList1 chk_dc1 idx hidx)

lemma hval2 : ∀ j < 2, linCoeff (maskToEdges 2 (tree2.get j).1) = (tree2.get j).2 :=
  checkDC_sound 2 1 2 (by decide) (by decide) tree1 tree2 hval1
    (fun idx hidx => by simpa using checkDCList_mem 2 1 tree1 tree2 0 dcList2 chk_dc2 idx hidx)

lemma hval3 : ∀ j < 4, linCoeff (maskToEdges 3 (tree3.get j).1) = (tree3.get j).2 :=
  checkDC_sound 3 2 4 (by decide) (by decide) tree2 tree3 hval2
    (fun idx hidx => by simpa using checkDCList_mem 3 2 tree2 tree3 0 dcList3 chk_dc3 idx hidx)

lemma hval4 : ∀ j < 11, linCoeff (maskToEdges 4 (tree4.get j).1) = (tree4.get j).2 :=
  checkDC_sound 4 4 11 (by decide) (by decide) tree3 tree4 hval3
    (fun idx hidx => by simpa using checkDCList_mem 4 4 tree3 tree4 0 dcList4 chk_dc4 idx hidx)

lemma hval5 : ∀ j < 34, linCoeff (maskToEdges 5 (tree5.get j).1) = (tree5.get j).2 :=
  checkDC_sound 5 11 34 (by decide) (by decide) tree4 tree5 hval4
    (fun idx hidx => by simpa using checkDCList_mem 5 11 tree4 tree5 0 dcList5 chk_dc5 idx hidx)

lemma hval6 : ∀ j < 156, linCoeff (maskToEdges 6 (tree6.get j).1) = (tree6.get j).2 :=
  checkDC_sound 6 34 156 (by decide) (by decide) tree5 tree6 hval5 (fun idx hidx => by
    by_cases h0 : idx < 39
    · simpa using checkDCList_mem 6 34 tree5 tree6 0 dcList6_0 chk_dc6_0 idx h0
    · by_cases h1 : idx < 78
      · have hres := checkDCList_mem 6 34 tree5 tree6 39 dcList6_1 chk_dc6_1 (idx - 39) (by change idx - 39 < 39; omega)
        rwa [show 39 + (idx - 39) = idx by omega] at hres
      · by_cases h2 : idx < 117
        · have hres := checkDCList_mem 6 34 tree5 tree6 78 dcList6_2 chk_dc6_2 (idx - 78) (by change idx - 78 < 39; omega)
          rwa [show 78 + (idx - 78) = idx by omega] at hres
        · have hres := checkDCList_mem 6 34 tree5 tree6 117 dcList6_3 chk_dc6_3 (idx - 117) (by change idx - 117 < 39; omega)
          rwa [show 117 + (idx - 117) = idx by omega] at hres)

lemma hval7 : ∀ j < 510, linCoeff (maskToEdges 7 (tree7.get j).1) = (tree7.get j).2 :=
  checkDC_sound 7 156 510 (by decide) (by decide) tree6 tree7 hval6 (fun idx hidx => by
    by_cases h0 : idx < 30
    · simpa using checkDCList_mem 7 156 tree6 tree7 0 dcList7_0 chk_dc7_0 idx h0
    ·
      by_cases h1 : idx < 60
      · have hres := checkDCList_mem 7 156 tree6 tree7 30 dcList7_1 chk_dc7_1 (idx - 30) (by change idx - 30 < 30; omega)
        rwa [show 30 + (idx - 30) = idx by omega] at hres
      ·
        by_cases h2 : idx < 90
        · have hres := checkDCList_mem 7 156 tree6 tree7 60 dcList7_2 chk_dc7_2 (idx - 60) (by change idx - 60 < 30; omega)
          rwa [show 60 + (idx - 60) = idx by omega] at hres
        ·
          by_cases h3 : idx < 120
          · have hres := checkDCList_mem 7 156 tree6 tree7 90 dcList7_3 chk_dc7_3 (idx - 90) (by change idx - 90 < 30; omega)
            rwa [show 90 + (idx - 90) = idx by omega] at hres
          ·
            by_cases h4 : idx < 150
            · have hres := checkDCList_mem 7 156 tree6 tree7 120 dcList7_4 chk_dc7_4 (idx - 120) (by change idx - 120 < 30; omega)
              rwa [show 120 + (idx - 120) = idx by omega] at hres
            ·
              by_cases h5 : idx < 180
              · have hres := checkDCList_mem 7 156 tree6 tree7 150 dcList7_5 chk_dc7_5 (idx - 150) (by change idx - 150 < 30; omega)
                rwa [show 150 + (idx - 150) = idx by omega] at hres
              ·
                by_cases h6 : idx < 210
                · have hres := checkDCList_mem 7 156 tree6 tree7 180 dcList7_6 chk_dc7_6 (idx - 180) (by change idx - 180 < 30; omega)
                  rwa [show 180 + (idx - 180) = idx by omega] at hres
                ·
                  by_cases h7 : idx < 240
                  · have hres := checkDCList_mem 7 156 tree6 tree7 210 dcList7_7 chk_dc7_7 (idx - 210) (by change idx - 210 < 30; omega)
                    rwa [show 210 + (idx - 210) = idx by omega] at hres
                  ·
                    by_cases h8 : idx < 270
                    · have hres := checkDCList_mem 7 156 tree6 tree7 240 dcList7_8 chk_dc7_8 (idx - 240) (by change idx - 240 < 30; omega)
                      rwa [show 240 + (idx - 240) = idx by omega] at hres
                    ·
                      by_cases h9 : idx < 300
                      · have hres := checkDCList_mem 7 156 tree6 tree7 270 dcList7_9 chk_dc7_9 (idx - 270) (by change idx - 270 < 30; omega)
                        rwa [show 270 + (idx - 270) = idx by omega] at hres
                      ·
                        by_cases h10 : idx < 330
                        · have hres := checkDCList_mem 7 156 tree6 tree7 300 dcList7_10 chk_dc7_10 (idx - 300) (by change idx - 300 < 30; omega)
                          rwa [show 300 + (idx - 300) = idx by omega] at hres
                        ·
                          by_cases h11 : idx < 360
                          · have hres := checkDCList_mem 7 156 tree6 tree7 330 dcList7_11 chk_dc7_11 (idx - 330) (by change idx - 330 < 30; omega)
                            rwa [show 330 + (idx - 330) = idx by omega] at hres
                          ·
                            by_cases h12 : idx < 390
                            · have hres := checkDCList_mem 7 156 tree6 tree7 360 dcList7_12 chk_dc7_12 (idx - 360) (by change idx - 360 < 30; omega)
                              rwa [show 360 + (idx - 360) = idx by omega] at hres
                            ·
                              by_cases h13 : idx < 420
                              · have hres := checkDCList_mem 7 156 tree6 tree7 390 dcList7_13 chk_dc7_13 (idx - 390) (by change idx - 390 < 30; omega)
                                rwa [show 390 + (idx - 390) = idx by omega] at hres
                              ·
                                by_cases h14 : idx < 450
                                · have hres := checkDCList_mem 7 156 tree6 tree7 420 dcList7_14 chk_dc7_14 (idx - 420) (by change idx - 420 < 30; omega)
                                  rwa [show 420 + (idx - 420) = idx by omega] at hres
                                ·
                                  by_cases h15 : idx < 480
                                  · have hres := checkDCList_mem 7 156 tree6 tree7 450 dcList7_15 chk_dc7_15 (idx - 450) (by change idx - 450 < 30; omega)
                                    rwa [show 450 + (idx - 450) = idx by omega] at hres
                                  · have hres := checkDCList_mem 7 156 tree6 tree7 480 dcList7_16 chk_dc7_16 (idx - 480) (by change idx - 480 < 30; omega)
                                    rwa [show 480 + (idx - 480) = idx by omega] at hres)

lemma hcov0 : ∀ E ⊆ possibleEdges 0,
    ∃ i < 1, ∃ σ : Equiv.Perm (Fin 0),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 0 (tree0.get i).1)).Adj (σ a) (σ b) :=
  fun _ _ => ⟨0, by decide, Equiv.refl _, fun a => Fin.elim0 a⟩

lemma hcov1 : ∀ E ⊆ possibleEdges 1,
    ∃ i < 1, ∃ σ : Equiv.Perm (Fin 1),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 1 (tree1.get i).1)).Adj (σ a) (σ b) :=
  fun E hE =>
    checkExt_step 1 1 1 (by decide) (by decide) false tree0 tree1 extRows1 hcov0
      (fun i hi => by simpa using checkTreeLtAux_sound tree0 1 1 0 chk_lt0 i hi)
      (fun i hi => by simpa using checkRowsMatchAux_sound tree0 0 extRows1 chk_rmatch1 i hi)
      chk_ext1 E hE (fun h => absurd h Bool.false_ne_true)

lemma hcov2 : ∀ E ⊆ possibleEdges 2,
    ∃ i < 2, ∃ σ : Equiv.Perm (Fin 2),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 2 (tree2.get i).1)).Adj (σ a) (σ b) :=
  fun E hE =>
    checkExt_step 2 1 2 (by decide) (by decide) false tree1 tree2 extRows2 hcov1
      (fun i hi => by simpa using checkTreeLtAux_sound tree1 1 1 0 chk_lt1 i hi)
      (fun i hi => by simpa using checkRowsMatchAux_sound tree1 0 extRows2 chk_rmatch2 i hi)
      chk_ext2 E hE (fun h => absurd h Bool.false_ne_true)

lemma hcov3 : ∀ E ⊆ possibleEdges 3,
    ∃ i < 4, ∃ σ : Equiv.Perm (Fin 3),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 3 (tree3.get i).1)).Adj (σ a) (σ b) :=
  fun E hE =>
    checkExt_step 3 2 4 (by decide) (by decide) false tree2 tree3 extRows3 hcov2
      (fun i hi => by simpa using checkTreeLtAux_sound tree2 2 2 0 chk_lt2 i hi)
      (fun i hi => by simpa using checkRowsMatchAux_sound tree2 0 extRows3 chk_rmatch3 i hi)
      chk_ext3 E hE (fun h => absurd h Bool.false_ne_true)

lemma hcov4 : ∀ E ⊆ possibleEdges 4,
    ∃ i < 11, ∃ σ : Equiv.Perm (Fin 4),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 4 (tree4.get i).1)).Adj (σ a) (σ b) :=
  fun E hE =>
    checkExt_step 4 4 11 (by decide) (by decide) false tree3 tree4 extRows4 hcov3
      (fun i hi => by simpa using checkTreeLtAux_sound tree3 8 4 0 chk_lt3 i hi)
      (fun i hi => by simpa using checkRowsMatchAux_sound tree3 0 extRows4 chk_rmatch4 i hi)
      chk_ext4 E hE (fun h => absurd h Bool.false_ne_true)

lemma hcov5 : ∀ E ⊆ possibleEdges 5,
    ∃ i < 34, ∃ σ : Equiv.Perm (Fin 5),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 5 (tree5.get i).1)).Adj (σ a) (σ b) :=
  fun E hE =>
    checkExt_step 5 11 34 (by decide) (by decide) false tree4 tree5 extRows5 hcov4
      (fun i hi => by simpa using checkTreeLtAux_sound tree4 64 11 0 chk_lt4 i hi)
      (fun i hi => by simpa using checkRowsMatchAux_sound tree4 0 extRows5 chk_rmatch5 i hi)
      chk_ext5 E hE (fun h => absurd h Bool.false_ne_true)

lemma hcov6 : ∀ E ⊆ possibleEdges 6,
    ∃ i < 156, ∃ σ : Equiv.Perm (Fin 6),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 6 (tree6.get i).1)).Adj (σ a) (σ b) :=
  fun E hE =>
    checkExt_step 6 34 156 (by decide) (by decide) false tree5 tree6 extRows6 hcov5
      (fun i hi => by simpa using checkTreeLtAux_sound tree5 1024 34 0 chk_lt5 i hi)
      (fun i hi => by simpa using checkRowsMatchAux_sound tree5 0 extRows6 chk_rmatch6 i hi)
      chk_ext6 E hE (fun h => absurd h Bool.false_ne_true)

lemma hlt6 : ∀ i < 156, (tree6.get i).1 < 2 ^ 15 := fun i hi => by
  by_cases h0 : i < 78
  · simpa using checkTreeLtAux_sound tree6 (2 ^ 15) 78 0 chk_lt6_0 i h0
  · have hres := checkTreeLtAux_sound tree6 (2 ^ 15) 78 78 chk_lt6_1 (i - 78) (by omega)
    rwa [show 78 + (i - 78) = i by omega] at hres

lemma hrows7_match : ∀ i < 156, ∃ cs, ((tree6.get i).1, cs) ∈ extRows7 := fun i hi => by
  unfold extRows7
  by_cases h0 : i < 26
  · obtain ⟨cs, hc⟩ := checkRowsMatchAux_sound tree6 0 extRows7_0 chk_rmatch7_0 i h0
    exact ⟨cs, by simpa using List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hc))))⟩
  · by_cases h1 : i < 52
    · obtain ⟨cs, hc⟩ := checkRowsMatchAux_sound tree6 26 extRows7_1 chk_rmatch7_1 (i - 26) (by change i - 26 < 26; omega)
      rw [show 26 + (i - 26) = i by omega] at hc
      exact ⟨cs, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hc))))⟩
    · by_cases h2 : i < 78
      · obtain ⟨cs, hc⟩ := checkRowsMatchAux_sound tree6 52 extRows7_2 chk_rmatch7_2 (i - 52) (by change i - 52 < 26; omega)
        rw [show 52 + (i - 52) = i by omega] at hc
        exact ⟨cs, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hc)))⟩
      · by_cases h3 : i < 104
        · obtain ⟨cs, hc⟩ := checkRowsMatchAux_sound tree6 78 extRows7_3 chk_rmatch7_3 (i - 78) (by change i - 78 < 26; omega)
          rw [show 78 + (i - 78) = i by omega] at hc
          exact ⟨cs, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))⟩
        · by_cases h4 : i < 130
          · obtain ⟨cs, hc⟩ := checkRowsMatchAux_sound tree6 104 extRows7_4 chk_rmatch7_4 (i - 104) (by change i - 104 < 26; omega)
            rw [show 104 + (i - 104) = i by omega] at hc
            exact ⟨cs, List.mem_append_left _ (List.mem_append_right _ hc)⟩
          · obtain ⟨cs, hc⟩ := checkRowsMatchAux_sound tree6 130 extRows7_5 chk_rmatch7_5 (i - 130) (by change i - 130 < 26; omega)
            rw [show 130 + (i - 130) = i by omega] at hc
            exact ⟨cs, List.mem_append_right _ hc⟩

lemma hcov7_md2 : ∀ E ⊆ possibleEdges 7,
    (∀ v : Fin 7, 2 ≤ (open Classical in (Finset.univ.filter fun u : Fin 7 => (graph E).Adj u v).card)) →
    ∃ i < 510, ∃ σ : Equiv.Perm (Fin 7),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges 7 (tree7.get i).1)).Adj (σ a) (σ b) :=
  fun E hE hmd =>
    checkExt_step 7 156 510 (by decide) (by decide) true tree6 tree7 extRows7 hcov6
      hlt6 hrows7_match chk_ext7 E hE (fun _ => hmd)

lemma cc_of_tree (n len : ℕ) (t : BTree (ℕ × ℤ)) (S : List ℤ) (W : List ℕ)
    (hsort : isSortedInt S = true)
    (hval : ∀ i < len, linCoeff (maskToEdges n (t.get i).1) = (t.get i).2)
    (hcov : ∀ E ⊆ possibleEdges n, ∃ i < len, ∃ σ : Equiv.Perm (Fin n),
      ∀ a b, (graph E).Adj a b ↔ (graph (maskToEdges n (t.get i).1)).Adj (σ a) (σ b))
    (hvin : ∀ i < len, (t.get i).2 ∈ S)
    (hwit : checkWitList t len S W = true) :
    classCount n = S.length := by
  refine classCount_eq_of_list n S (isSortedInt_sound S hsort) ?_ ?_
  · intro E hE
    obtain ⟨i, hi, σ, hσ⟩ := hcov E hE
    rw [linCoeff_iso hE (maskToEdges_sub n _) σ hσ, hval i hi]
    exact hvin i hi
  · intro x hx
    obtain ⟨idx, hidx, heq⟩ := checkWitList_sound t len S W hwit x hx
    exact ⟨maskToEdges n (t.get idx).1, maskToEdges_sub n _, (hval idx hidx).trans heq⟩

lemma cc0 : classCount 0 = 1 :=
  cc_of_tree 0 1 tree0 S0 wit0 chk_sort0 hval0 hcov0
    (fun i hi => by simpa using checkValsInAux_sound tree0 S0 1 0 chk_vin0 i hi) chk_wit0

lemma cc1 : classCount 1 = 1 :=
  cc_of_tree 1 1 tree1 S1 wit1 chk_sort1 hval1 hcov1
    (fun i hi => by simpa using checkValsInAux_sound tree1 S1 1 0 chk_vin1 i hi) chk_wit1

lemma cc2 : classCount 2 = 2 :=
  cc_of_tree 2 2 tree2 S2 wit2 chk_sort2 hval2 hcov2
    (fun i hi => by simpa using checkValsInAux_sound tree2 S2 2 0 chk_vin2 i hi) chk_wit2

lemma cc3 : classCount 3 = 3 :=
  cc_of_tree 3 4 tree3 S3 wit3 chk_sort3 hval3 hcov3
    (fun i hi => by simpa using checkValsInAux_sound tree3 S3 4 0 chk_vin3 i hi) chk_wit3

lemma cc4 : classCount 4 = 6 :=
  cc_of_tree 4 11 tree4 S4 wit4 chk_sort4 hval4 hcov4
    (fun i hi => by simpa using checkValsInAux_sound tree4 S4 11 0 chk_vin4 i hi) chk_wit4

lemma cc5 : classCount 5 = 13 :=
  cc_of_tree 5 34 tree5 S5 wit5 chk_sort5 hval5 hcov5
    (fun i hi => by simpa using checkValsInAux_sound tree5 S5 34 0 chk_vin5 i hi) chk_wit5

lemma cc6 : classCount 6 = 38 :=
  cc_of_tree 6 156 tree6 S6 wit6 chk_sort6 hval6 hcov6 (fun i hi => by
    by_cases h0 : i < 78
    · simpa using checkValsInAux_sound tree6 S6 78 0 chk_vin6_0 i h0
    · have hres := checkValsInAux_sound tree6 S6 78 78 chk_vin6_1 (i - 78) (by omega)
      rwa [show 78 + (i - 78) = i by omega] at hres) chk_wit6

lemma cc7 : classCount 7 = 122 := by
  classical
  refine classCount_eq_of_list 7 S7 (isSortedInt_sound S7 chk_sort7) ?_ ?_
  · intro E hE
    by_cases hmd : ∀ v : Fin 7, 2 ≤ (Finset.univ.filter fun u : Fin 7 => (graph E).Adj u v).card
    · obtain ⟨i, hi, σ, hσ⟩ := hcov7_md2 E hE hmd
      rw [linCoeff_iso hE (maskToEdges_sub 7 _) σ hσ, hval7 i hi]
      by_cases c0 : i < 85
      · simpa using checkValsInAux_sound tree7 S7 85 0 chk_vin7_0 i c0
      · by_cases c1 : i < 170
        · have h := checkValsInAux_sound tree7 S7 85 85 chk_vin7_1 (i - 85) (by omega)
          rwa [show 85 + (i - 85) = i by omega] at h
        · by_cases c2 : i < 255
          · have h := checkValsInAux_sound tree7 S7 85 170 chk_vin7_2 (i - 170) (by omega)
            rwa [show 170 + (i - 170) = i by omega] at h
          · by_cases c3 : i < 340
            · have h := checkValsInAux_sound tree7 S7 85 255 chk_vin7_3 (i - 255) (by omega)
              rwa [show 255 + (i - 255) = i by omega] at h
            · by_cases c4 : i < 425
              · have h := checkValsInAux_sound tree7 S7 85 340 chk_vin7_4 (i - 340) (by omega)
                rwa [show 340 + (i - 340) = i by omega] at h
              · have h := checkValsInAux_sound tree7 S7 85 425 chk_vin7_5 (i - 425) (by omega)
                rwa [show 425 + (i - 425) = i by omega] at h
    · push Not at hmd
      obtain ⟨v, hv⟩ := hmd
      have hcases : (Finset.univ.filter fun u : Fin 7 => (graph E).Adj u v).card = 0 ∨
          (Finset.univ.filter fun u : Fin 7 => (graph E).Adj u v).card = 1 := by omega
      rcases hcases with h0 | h1
      · have hiso : ∀ u, ¬ (graph E).Adj v u := by
          intro u hu
          have hmem : u ∈ Finset.univ.filter fun x : Fin 7 => (graph E).Adj x v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty _ hmem
        rw [linCoeff_isolated (by decide) v hiso]
        exact chk_zero7
      · rw [linCoeff_leaf (n := 6) (by decide) hE v h1]
        obtain ⟨i, hi, σ, hσ⟩ := hcov6 (removeVertEdges E v) (removeVertEdges_sub E v)
        rw [linCoeff_iso (removeVertEdges_sub E v) (maskToEdges_sub 6 _) σ hσ, hval6 i hi]
        by_cases c0 : i < 78
        · simpa using checkNegValsInAux_sound tree6 S7 78 0 chk_nvin6_0 i c0
        · have h := checkNegValsInAux_sound tree6 S7 78 78 chk_nvin6_1 (i - 78) (by omega)
          rwa [show 78 + (i - 78) = i by omega] at h
  · intro x hx
    rw [chk_S7_split, List.mem_append] at hx
    rcases hx with hx0 | hx1
    · exact checkWit7_sound tree6 tree7 hlt6 hval6 hval7 S7_0 wit7_0 chk_wit7_0 x hx0
    · exact checkWit7_sound tree6 tree7 hlt6 hval6 hval7 S7_1 wit7_1 chk_wit7_1 x hx1

end OMA.P_mo_339464

theorem OMA.solution : type_of% @OMA.S_mo_339464.main := by
  refine ⟨OMA.P_mo_339464.part1, ?_⟩
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append,
    OMA.P_mo_339464.cc0, OMA.P_mo_339464.cc1, OMA.P_mo_339464.cc2, OMA.P_mo_339464.cc3,
    OMA.P_mo_339464.cc4, OMA.P_mo_339464.cc5, OMA.P_mo_339464.cc6, OMA.P_mo_339464.cc7]
