import OMAReductions.R_wpc_evasiveness_conjecture_R1_H1_R1

-- Step wpc-evasiveness-conjecture.R1.H1.R1.H1: hypothesis H1 of reduction wpc-evasiveness-conjecture.R1.H1.R1
-- Credit: @Semyazi
-- H1 := ∀ P : SimpleGraph (Fin 6) → Prop, NontrivialMonotoneProperty 6 P →
--   ∀ t : DTree 6, (∀ G, t.eval G = true ↔ P G) → 15 ≤ t.depth
--
-- Parts 1 to 7 below (universal chain complex, order complex, non-evasive complexes are acyclic,
-- Smith theory, rank lifting, Hopf trace, graph helpers) are copied from
-- reductions/wpc-evasiveness-conjecture.R1.lean by @IvanWest33 (Apache-2.0), with `private`
-- removed so that later parts can use them, inside namespace OMA.Ev6.
-- Parts 8 to 11 are new: the Hopf-Lefschetz count of fixed chains, chain counting over unions of
-- orbits, Oliver's equation for a non-evasive complex, and the case of six vertices
-- (Kahn, Saks and Sturtevant 1984) from four Oliver equations.


namespace OMA.Ev6

open scoped BigOperators Classical
open OMA.S_wpc_evasiveness_conjecture

/-! ### Part 1: Universal chain complex on lists of finsets -/

section ChainComplex

variable {E R : Type*} [CommRing R]

lemma eraseIdx_map_eq {α β : Type*} (f : α → β) (L : List α) (i : ℕ) :
    (L.map f).eraseIdx i = (L.eraseIdx i).map f := by
  induction L generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

/-- Boundary of a single list `L` as a formal `R`-linear combination of its `eraseIdx` faces. -/
noncomputable def bdList (L : List (Finset E)) : List (Finset E) →₀ R :=
  ∑ i : Fin L.length, Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1)

/-- Universal boundary operator on `List (Finset E) →₀ R`. -/
noncomputable def bd (E R : Type*) [CommRing R] :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (bdList (E := E) (R := R))

lemma bd_single (L : List (Finset E)) (r : R) :
    bd E R (Finsupp.single L r) = r • bdList (R := R) L := by
  simp [bd]

lemma bd_single_one (L : List (Finset E)) :
    bd E R (Finsupp.single L (1 : R)) = bdList (R := R) L := by
  simp [bd]

lemma bd_bdList (L : List (Finset E)) :
    bd E R (bdList (R := R) L) = 0 := by
  unfold bdList
  rw [map_sum]
  have hterm : ∀ i : Fin L.length,
      bd E R (Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1)) =
      ∑ j : Fin (L.eraseIdx i.1).length,
        Finsupp.single ((L.eraseIdx i.1).eraseIdx j.1) (((-1 : R) ^ i.1) * ((-1 : R) ^ j.1)) := by
    intro i
    rw [bd_single]
    unfold bdList
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hterm]
  generalize hlen : L.length = n
  cases n with
  | zero => simp
  | succ m =>
    have hlen_er : ∀ i : Fin (m + 1), (L.eraseIdx i.1).length = m := fun i => by
      rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega
    let f : ℕ → ℕ → (List (Finset E) →₀ R) := fun i j =>
      Finsupp.single ((L.eraseIdx i).eraseIdx j) (((-1 : R) ^ i) * ((-1 : R) ^ j))
    have hsum_eq :
        (∑ i : Fin (m + 1), ∑ j : Fin (L.eraseIdx i.1).length,
          Finsupp.single ((L.eraseIdx i.1).eraseIdx j.1) (((-1 : R) ^ i.1) * ((-1 : R) ^ j.1))) =
        ∑ i : Fin (m + 1), ∑ j : Fin m, f i.1 j.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_equiv (finCongr (hlen_er i)) (by simp) fun j _ => ?_
      rfl
    rw [hsum_eq, ← Finset.sum_product', Finset.univ_product_univ]
    let S₁ := (Finset.univ : Finset (Fin (m + 1) × Fin m)).filter (fun p => p.1.1 ≤ p.2.1)
    let S₂ := (Finset.univ : Finset (Fin (m + 1) × Fin m)).filter (fun p => p.2.1 < p.1.1)
    have hpart : (∑ p : Fin (m + 1) × Fin m, f p.1.1 p.2.1) =
        (∑ p ∈ S₁, f p.1.1 p.2.1) + (∑ p ∈ S₂, f p.1.1 p.2.1) := by
      rw [← Finset.sum_union]
      · congr 1
        ext p
        simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2
        omega
    rw [hpart]
    have hbij : (∑ p ∈ S₁, f p.1.1 p.2.1) = -(∑ p ∈ S₂, f p.1.1 p.2.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp =>
        have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
        (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · ext
          · simp; omega
          · simp
      · intro p hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [f]
        have her : (L.eraseIdx (p.2.1 + 1)).eraseIdx p.1.1 = (L.eraseIdx p.1.1).eraseIdx p.2.1 := by
          have h1 : p.2.1 + 1 < L.length := by omega
          have h2 : p.1.1 < (L.eraseIdx (p.2.1 + 1)).length := by
            rw [List.length_eraseIdx_of_lt h1]; omega
          have h3 : p.1.1 < L.length := by omega
          have h4 : p.2.1 < (L.eraseIdx p.1.1).length := by
            rw [List.length_eraseIdx_of_lt h3]; omega
          refine List.ext_getElem ?_ ?_
          · rw [List.length_eraseIdx_of_lt h2, List.length_eraseIdx_of_lt h1,
                List.length_eraseIdx_of_lt h4, List.length_eraseIdx_of_lt h3]
          · intro k hk1 hk2
            by_cases hkp1 : k < p.1.1
            · rw [List.getElem_eraseIdx_of_lt hk1 hkp1,
                  List.getElem_eraseIdx_of_lt _ (by omega),
                  List.getElem_eraseIdx_of_lt hk2 (by omega),
                  List.getElem_eraseIdx_of_lt _ hkp1]
            · by_cases hkp2 : k < p.2.1
              · rw [List.getElem_eraseIdx_of_ge hk1 (by omega),
                    List.getElem_eraseIdx_of_lt _ (by omega),
                    List.getElem_eraseIdx_of_lt hk2 hkp2,
                    List.getElem_eraseIdx_of_ge _ (by omega)]
              · rw [List.getElem_eraseIdx_of_ge hk1 (by omega),
                    List.getElem_eraseIdx_of_ge _ (by omega),
                    List.getElem_eraseIdx_of_ge hk2 (by omega),
                    List.getElem_eraseIdx_of_ge _ (by omega)]
        rw [her, ← Finsupp.single_neg]
        congr 1
        rw [pow_succ]
        ring
    rw [hbij, neg_add_cancel]

lemma bd_comp_bd (c : List (Finset E) →₀ R) : bd E R (bd E R c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single L r => rw [bd_single, map_smul, bd_bdList, smul_zero]

/-- A subcomplex is a set of lists closed under `eraseIdx`. -/
def IsSubcomplex (K : Set (List (Finset E))) : Prop :=
  ∀ L ∈ K, ∀ i < L.length, L.eraseIdx i ∈ K

/-- Degree-`d` chains supported on `K`. -/
def ChainSub (E R : Type*) [CommRing R] (K : Set (List (Finset E))) (d : ℕ) :
    Submodule R (List (Finset E) →₀ R) where
  carrier := { c | ∀ L ∈ c.support, L ∈ K ∧ L.length = d }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy L hL
    rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
    · exact hx L h
    · exact hy L h
  smul_mem' := by
    intro r x hx L hL
    exact hx L (Finsupp.support_smul hL)

lemma single_mem_chainSub {K : Set (List (Finset E))} {d : ℕ} {L : List (Finset E)}
    {r : R} (hK : L ∈ K) (hlen : L.length = d) :
    Finsupp.single L r ∈ ChainSub E R K d := by
  intro M hM
  have hEq : M = L := Finset.mem_singleton.mp (Finsupp.support_single_subset hM)
  exact hEq ▸ ⟨hK, hlen⟩

lemma bd_mem_chainSub {K : Set (List (Finset E))} (hK : IsSubcomplex K) {d : ℕ}
    {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K (d + 1)) :
    bd E R c ∈ ChainSub E R K d := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rcases hc L hL with ⟨hLK, hLlen⟩
  rw [bd_single]
  refine Submodule.smul_mem _ _ ?_
  unfold bdList
  refine Submodule.sum_mem _ fun i _ => ?_
  refine single_mem_chainSub (hK L hLK i.1 i.2) ?_
  rw [List.length_eraseIdx_of_lt i.2, hLlen]
  omega

lemma bd_eq_zero_of_deg_zero {K : Set (List (Finset E))} {c : List (Finset E) →₀ R}
    (hc : c ∈ ChainSub E R K 0) : bd E R c = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun L hL => ?_
  have hlen : L.length = 0 := (hc L hL).2
  rw [bd_single]
  unfold bdList
  have : Finset.univ (α := Fin L.length) = ∅ := by
    ext i
    have hi := i.2
    omega
  simp [this]

/-- Reduced `R`-acyclicity of a subcomplex `K` (shifted by `+1`: `d = 0` is `H̃_{-1}`). -/
def Acyclic (R : Type*) [CommRing R] (K : Set (List (Finset E))) : Prop :=
  ∀ d : ℕ, ∀ c ∈ ChainSub E R K d, bd E R c = 0 →
    ∃ b ∈ ChainSub E R K (d + 1), bd E R b = c

end ChainComplex

/-! ### Part 2: Order complex `sd Δ`, `chainElem`, Cone Lemma, and Mayer-Vietoris -/

section OrderComplex

variable {E R : Type*} [CommRing R]

/-- The order complex `sd Δ` of strictly increasing chains of nonempty faces of `Δ`
(including the empty chain `[]`). -/
def sd (Δ : Finset (Finset E)) : Set (List (Finset E)) :=
  { L | L.Pairwise (· ⊂ ·) ∧ ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty }

lemma nil_mem_sd (Δ : Finset (Finset E)) : [] ∈ sd Δ :=
  ⟨List.Pairwise.nil, by simp⟩

lemma isSubcomplex_sd (Δ : Finset (Finset E)) : IsSubcomplex (sd Δ) := by
  intro L hL i _
  refine ⟨hL.1.sublist (List.eraseIdx_sublist L i), fun A hA => ?_⟩
  exact hL.2 A ((List.eraseIdx_sublist L i).subset hA)

/-- Maps a strictly increasing list `L` to `Finsupp.single L 1`, and any other list to `0`. -/
noncomputable def chainElem (R : Type*) [CommRing R] (L : List (Finset E)) :
    List (Finset E) →₀ R :=
  if L.Pairwise (· ⊂ ·) then Finsupp.single L 1 else 0

lemma chainElem_of_pairwise {L : List (Finset E)} (h : L.Pairwise (· ⊂ ·)) :
    chainElem R L = Finsupp.single L 1 := by
  simp [chainElem, h]

lemma chainElem_mem_chainSub {Δ : Finset (Finset E)} {L : List (Finset E)}
    (hmem : ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty) :
    chainElem R L ∈ ChainSub E R (sd Δ) L.length := by
  unfold chainElem
  split_ifs with h
  · exact single_mem_chainSub ⟨h, hmem⟩ rfl
  · exact Submodule.zero_mem _

lemma exists_adj_eq_of_pairwise_subset_not_ssubset {L : List (Finset E)}
    (hsub : L.Pairwise (· ⊆ ·)) (hnot : ¬ L.Pairwise (· ⊂ ·)) :
    ∃ k : ℕ, ∃ hk : k + 1 < L.length, L[k] = L[k + 1] := by
  induction L with
  | nil => exact absurd List.Pairwise.nil hnot
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.pairwise_singleton _ a) hnot
    | cons b t' =>
      rw [List.pairwise_cons] at hsub
      by_cases hab : a = b
      · exact ⟨0, by simp, hab⟩
      · have hab_sub : a ⊆ b := hsub.1 b (by simp)
        have hab_ssub : a ⊂ b := ssubset_iff_subset_ne.mpr ⟨hab_sub, hab⟩
        have hall_ssub : ∀ x ∈ b :: t', a ⊂ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hab_ssub
          · exact lt_of_lt_of_le hab_ssub ((List.pairwise_cons.mp hsub.2).1 x hx')
        have ht_not : ¬ (b :: t').Pairwise (· ⊂ ·) := by
          intro ht
          exact hnot (List.pairwise_cons.mpr ⟨hall_ssub, ht⟩)
        rcases ih hsub.2 ht_not with ⟨k, hk, heq⟩
        exact ⟨k + 1, by simpa using Nat.succ_lt_succ hk, heq⟩

lemma not_pairwise_ssubset_eraseIdx_of_adj_eq {L : List (Finset E)}
    {k : ℕ} (hk : k + 1 < L.length) (heq : L[k] = L[k + 1])
    {i : ℕ} (hi1 : i ≠ k) (hi2 : i ≠ k + 1) :
    ¬ (L.eraseIdx i).Pairwise (· ⊂ ·) := by
  intro hp
  rw [List.pairwise_iff_getElem] at hp
  by_cases hik : i < k
  · have h1 : k - 1 < (L.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    have h2 : k < (L.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    have hlt := hp (k - 1) k h1 h2 (by omega)
    rw [List.getElem_eraseIdx_of_ge h1 (by omega),
        List.getElem_eraseIdx_of_ge h2 (by omega)] at hlt
    have heq' : L[k - 1 + 1] = L[k + 1] := by
      have : k - 1 + 1 = k := by omega
      simp only [this, heq]
    exact lt_irrefl _ (heq' ▸ hlt)
  · have hki : k + 1 < i := by omega
    have h1 : k < (L.eraseIdx i).length := by
      by_cases hi : i < L.length
      · rw [List.length_eraseIdx_of_lt hi]; omega
      · rw [List.eraseIdx_of_length_le (by omega)]; omega
    have h2 : k + 1 < (L.eraseIdx i).length := by
      by_cases hi : i < L.length
      · rw [List.length_eraseIdx_of_lt hi]; omega
      · rw [List.eraseIdx_of_length_le (by omega)]; omega
    have hlt := hp k (k + 1) h1 h2 (by omega)
    rw [List.getElem_eraseIdx_of_lt h1 (by omega),
        List.getElem_eraseIdx_of_lt h2 (by omega)] at hlt
    exact lt_irrefl _ (heq ▸ hlt)

lemma eraseIdx_eq_of_adj_eq {L : List (Finset E)} {k : ℕ}
    (hk : k + 1 < L.length) (heq : L[k] = L[k + 1]) :
    L.eraseIdx k = L.eraseIdx (k + 1) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt hk]
  · intro i h1 h2
    by_cases hik : i < k
    · rw [List.getElem_eraseIdx_of_lt h1 hik, List.getElem_eraseIdx_of_lt h2 (by omega)]
    · by_cases hik' : i = k
      · subst hik'
        rw [List.getElem_eraseIdx_of_ge h1 (le_refl _),
            List.getElem_eraseIdx_of_lt h2 (by omega)]
        exact heq.symm
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega),
            List.getElem_eraseIdx_of_ge h2 (by omega)]

/-- Key universal identity: for any weakly increasing list `L`, `bd (chainElem L)` equals
the alternating sum of `chainElem (L.eraseIdx i)`. -/
lemma bd_chainElem_of_mono {L : List (Finset E)} (hsub : L.Pairwise (· ⊆ ·)) :
    bd E R (chainElem R L) =
      ∑ i : Fin L.length, (-1 : R) ^ i.1 • chainElem R (L.eraseIdx i.1) := by
  by_cases hp : L.Pairwise (· ⊂ ·)
  · rw [chainElem_of_pairwise hp, bd_single_one]
    unfold bdList
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : (L.eraseIdx i.1).Pairwise (· ⊂ ·) := hp.sublist (List.eraseIdx_sublist _ _)
    rw [chainElem_of_pairwise hpi, Finsupp.smul_single, smul_eq_mul, mul_one]
  · have hlhs : chainElem R L = 0 := by simp [chainElem, hp]
    rw [hlhs, map_zero]
    rcases exists_adj_eq_of_pairwise_subset_not_ssubset hsub hp with ⟨k, hk, heq⟩
    let i₁ : Fin L.length := ⟨k, by omega⟩
    let i₂ : Fin L.length := ⟨k + 1, hk⟩
    have hne : i₁ ≠ i₂ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [i₁, i₂] at hv
      omega
    have hzero : ∀ i : Fin L.length, i ∉ ({i₁, i₂} : Finset (Fin L.length)) →
        (-1 : R) ^ i.1 • chainElem R (L.eraseIdx i.1) = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : i.1 ≠ k := fun h => hi.1 (Fin.ext h)
      have h2 : i.1 ≠ k + 1 := fun h => hi.2 (Fin.ext h)
      have hnot := not_pairwise_ssubset_eraseIdx_of_adj_eq hk heq h1 h2
      simp [chainElem, hnot]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin L.length)))
      (fun i _ hi => hzero i hi)]
    rw [Finset.sum_pair hne]
    simp only [i₁, i₂]
    rw [eraseIdx_eq_of_adj_eq hk heq, ← add_smul, pow_succ]
    simp

/-- Auxiliary list `L.take (k + 1) ++ (L.drop k).map (insert s)` for the first cone homotopy. -/
def prismList [DecidableEq E] (s : E) (L : List (Finset E)) (k : ℕ) : List (Finset E) :=
  L.take (k + 1) ++ (L.drop k).map (insert s)

lemma prismList_length [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).length = L.length + 1 := by
  unfold prismList
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

lemma prismList_pairwise_subset [DecidableEq E] (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) :
    ∀ k < L.length, (prismList s L k).Pairwise (· ⊆ ·) := by
  intro k hk
  have hsub : L.Pairwise (· ⊆ ·) := hL.imp (fun h => le_of_lt h)
  unfold prismList
  rw [List.pairwise_append]
  refine ⟨hsub.take, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hsub.drop.imp (fun h => Finset.insert_subset_insert s h)
  · intro a ha b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩
    rw [List.mem_iff_getElem] at ha hb'
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb' with ⟨j, hj, rfl⟩
    simp only [List.length_take, List.length_drop] at hi hj
    rw [List.getElem_take, List.getElem_drop]
    have hij : i ≤ k + j := by omega
    have hle : L[i] ⊆ L[k + j] := by
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hL) i (k + j) (by omega) (by omega) hlt)
      · simp [heq]
    exact hle.trans (Finset.subset_insert s _)

lemma prismList_mem_cone [DecidableEq E] {Δ : Finset (Finset E)} {s : E}
    (hcone : ∀ A ∈ Δ, insert s A ∈ Δ) {L : List (Finset E)}
    (hmem : ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty) (k : ℕ) :
    ∀ A ∈ prismList s L k, A ∈ Δ ∧ A.Nonempty := by
  intro A hA
  unfold prismList at hA
  rcases List.mem_append.mp hA with h1 | h2
  · exact hmem A (List.mem_of_mem_take h1)
  · rcases List.mem_map.mp h2 with ⟨B, hB, rfl⟩
    have hB' := hmem B (List.mem_of_mem_drop hB)
    exact ⟨hcone B hB'.1, Finset.insert_nonempty s B⟩

lemma eraseIdx_prismList_lt [DecidableEq E] (s : E) (L : List (Finset E)) {k j : ℕ}
    (hk : k < L.length) (hjk : j < k) :
    (prismList s L k).eraseIdx j = prismList s (L.eraseIdx j) (k - 1) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_lt_length (by omega)]
  congr 1
  · refine List.ext_getElem ?_ ?_
    · simp only [List.length_eraseIdx_of_lt (by omega : j < (L.take (k + 1)).length),
        List.length_take, List.length_eraseIdx_of_lt (by omega : j < L.length)]
      omega
    · intro i h1 h2
      have h2' : i < (L.eraseIdx j).length := by
        simp only [List.length_take] at h2; omega
      rw [List.getElem_take]
      by_cases hij : i < j
      · rw [List.getElem_eraseIdx_of_lt h1 hij, List.getElem_take,
            List.getElem_eraseIdx_of_lt h2' hij]
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega), List.getElem_take,
            List.getElem_eraseIdx_of_ge h2' (by omega)]
  · congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_drop, List.length_eraseIdx_of_lt (by omega : j < L.length)]
      omega
    · intro i h1 h2
      have h2' : k - 1 + i < (L.eraseIdx j).length := by
        simp only [List.length_drop] at h2; omega
      rw [List.getElem_drop, List.getElem_drop, List.getElem_eraseIdx_of_ge h2' (by omega)]
      congr 1; omega

lemma eraseIdx_prismList_gt [DecidableEq E] (s : E) (L : List (Finset E)) {k j : ℕ}
    (hk : k < L.length) (hj1 : k + 1 < j) (hj2 : j < L.length + 1) :
    (prismList s L k).eraseIdx j = prismList s (L.eraseIdx (j - 1)) k := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), htlen, eraseIdx_map_eq]
  congr 1
  · refine List.ext_getElem ?_ ?_
    · simp only [List.length_take, List.length_eraseIdx_of_lt (by omega : j - 1 < L.length)]
      omega
    · intro i h1 h2
      have h1' : i < k + 1 := by simp only [List.length_take] at h1; omega
      have h2' : i < (L.eraseIdx (j - 1)).length := by
        simp only [List.length_take] at h2; omega
      rw [List.getElem_take, List.getElem_take, List.getElem_eraseIdx_of_lt h2' (by omega)]
  · congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_eraseIdx_of_lt (by simp; omega : j - (k + 1) < (L.drop k).length),
        List.length_drop, List.length_eraseIdx_of_lt (by omega : j - 1 < L.length)]
      omega
    · intro i h1 h2
      have h2' : k + i < (L.eraseIdx (j - 1)).length := by
        simp only [List.length_drop] at h2; omega
      rw [List.getElem_drop]
      by_cases hi : i < j - (k + 1)
      · rw [List.getElem_eraseIdx_of_lt h1 hi, List.getElem_drop,
          List.getElem_eraseIdx_of_lt h2' (by omega)]
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega), List.getElem_drop,
          List.getElem_eraseIdx_of_ge h2' (by omega)]
        congr 1

lemma eraseIdx_prismList_eq [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).eraseIdx k = L.take k ++ (L.drop k).map (insert s) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_lt_length (by omega)]
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp [List.length_eraseIdx_of_lt (by omega : k < (L.take (k + 1)).length)]; omega
  · intro i h1 h2
    have hik : i < k := by simp only [List.length_take] at h2; omega
    rw [List.getElem_eraseIdx_of_lt h1 hik, List.getElem_take, List.getElem_take]

lemma eraseIdx_prismList_succ [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).eraseIdx (k + 1) = L.take (k + 1) ++ (L.drop (k + 1)).map (insert s) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), htlen, Nat.sub_self, eraseIdx_map_eq]
  congr 2
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    rw [List.getElem_eraseIdx_of_ge h1 (Nat.zero_le _), List.getElem_drop, List.getElem_drop]
    congr 1; omega

/-- First cone homotopy `h₁` from `id` to `L ↦ L.map (insert s)`. -/
noncomputable def h1List [DecidableEq E] (R : Type*) [CommRing R] (s : E)
    (L : List (Finset E)) : List (Finset E) →₀ R :=
  ∑ k : Fin L.length, (-1 : R) ^ k.1 • chainElem R (prismList s L k.1)

noncomputable def h1Op [DecidableEq E] (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (h1List R s)

noncomputable def insOp [DecidableEq E] (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (fun L => chainElem R (L.map (insert s)))

lemma bd_h1_add_h1_bd [DecidableEq E] (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) (hne : L ≠ []) :
    bd E R (h1Op R s (Finsupp.single L 1)) + h1Op R s (bd E R (Finsupp.single L 1)) =
      insOp R s (Finsupp.single L 1) - Finsupp.single L 1 := by
  simp only [h1Op, insOp, Finsupp.linearCombination_single, one_smul]
  rw [bd_single_one]
  let F : Fin L.length × Fin (L.length + 1) → (List (Finset E) →₀ R) := fun p =>
    ((-1 : R) ^ p.1.1 * (-1 : R) ^ p.2.1) • chainElem R ((prismList s L p.1.1).eraseIdx p.2.1)
  let G : Fin L.length × Fin (L.length - 1) → (List (Finset E) →₀ R) := fun q =>
    ((-1 : R) ^ q.1.1 * (-1 : R) ^ q.2.1) • chainElem R (prismList s (L.eraseIdx q.1.1) q.2.1)
  have hterm1 : bd E R (h1List R s L) = ∑ k : Fin L.length, ∑ j : Fin (L.length + 1), F (k, j) := by
    unfold h1List
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, bd_chainElem_of_mono (prismList_pairwise_subset s hL k.1 k.2), Finset.smul_sum]
    refine Finset.sum_equiv (finCongr (prismList_length s L k.2)) (by simp) fun j _ => ?_
    simp only [F, smul_smul]; rfl
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hterm2 :
      Finsupp.linearCombination R (h1List R s) (bdList (R := R) L) =
      ∑ i : Fin L.length, ∑ r : Fin (L.length - 1), G (i, r) := by
    unfold bdList
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single]
    unfold h1List
    rw [Finset.smul_sum]
    have hler : (L.eraseIdx i.1).length = L.length - 1 := List.length_eraseIdx_of_lt i.2
    refine Finset.sum_equiv (finCongr hler) (by simp) fun r _ => ?_
    simp only [G, smul_smul]; rfl
  rw [hterm1, hterm2]
  have hsplit1 :
      (∑ k : Fin L.length, ∑ j : Fin (L.length + 1), F (k, j)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hdisj12 : Disjoint
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hdisj123 : Disjoint
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1) ∪
         Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    have hdisj1234 : Disjoint
        ((Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1) ∪
          Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1)) ∪
         Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    rw [← Finset.sum_union hdisj12, ← Finset.sum_union hdisj123, ← Finset.sum_union hdisj1234]
    congr 1; ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hsplit2 :
      (∑ i : Fin L.length, ∑ r : Fin (L.length - 1), G (i, r)) =
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) := by
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_union]
    · congr 1; ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  have hcancel1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) = 0 := by
    have hneg :
        (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) =
        -(∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp =>
          have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
          have hp1 : p.1.1 < L.length := p.1.2
          (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.1 < L.length := q.1.2
        have hq2 : q.2.1 < L.length - 1 := q.2.2
        refine ⟨(⟨q.2.1 + 1, by omega⟩, ⟨q.1.1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, G]
        rw [eraseIdx_prismList_lt s L p.1.2 hp, ← neg_smul]
        congr 1
        have hk : p.1.1 = (p.1.1 - 1) + 1 := by omega
        conv_lhs => rw [hk, pow_succ]
        ring
    rw [hneg, neg_add_cancel]
  have hcancel2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) = 0 := by
    have hneg :
        (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) =
        -(∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp =>
          have hlt : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
          have hp1 : p.1.1 < L.length := p.1.2
          have hp2 : p.2.1 < L.length + 1 := p.2.2
          (⟨p.2.1 - 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.1 < L.length := q.1.2
        have hq2 : q.2.1 < L.length - 1 := q.2.2
        refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, G]
        rw [eraseIdx_prismList_gt s L p.1.2 hp p.2.2, ← neg_smul]
        congr 1
        have hj : p.2.1 = (p.2.1 - 1) + 1 := by omega
        conv_lhs => rw [hj, pow_succ]
        ring
    rw [hneg, neg_add_cancel]
  let T : ℕ → (List (Finset E) →₀ R) := fun k =>
    chainElem R (L.take k ++ (L.drop k).map (insert s))
  have hdiag1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1), F p) =
      ∑ k ∈ Finset.range L.length, T k := by
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_range.mpr p.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> omega
    · intro k hk
      have hkl : k < L.length := Finset.mem_range.mp hk
      exact ⟨(⟨k, hkl⟩, ⟨k, by omega⟩), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, T, hp, eraseIdx_prismList_eq s L p.1.2]
      have hsq : (-1 : R) ^ p.1.1 * (-1 : R) ^ p.1.1 = 1 := by
        rw [← mul_pow]; simp
      rw [hsq, one_smul]
  have hdiag2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1), F p) =
      -(∑ k ∈ Finset.range L.length, T (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_range.mpr p.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> omega
    · intro k hk
      have hkl : k < L.length := Finset.mem_range.mp hk
      exact ⟨(⟨k, hkl⟩, ⟨k + 1, by omega⟩), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, T, hp, eraseIdx_prismList_succ s L p.1.2]
      have hsq : (-1 : R) ^ p.1.1 * (-1 : R) ^ (p.1.1 + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
      rw [hsq, neg_one_smul]
  have htelesc : (∑ k ∈ Finset.range L.length, T k) + -(∑ k ∈ Finset.range L.length, T (k + 1)) =
      T 0 - T L.length := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub' T L.length
  have hT0 : T 0 = chainElem R (L.map (insert s)) := by simp [T]
  have hTd : T L.length = Finsupp.single L 1 := by
    simp only [T, List.take_length, List.drop_length, List.map_nil, List.append_nil,
      chainElem_of_pairwise hL]
  rw [hsplit1, hsplit2, hdiag1, hdiag2]
  have hrearr :
      ∀ (a b c d e f : List (Finset E) →₀ R),
        a + e = 0 → d + f = 0 →
        (a + b + c + d) + (e + f) = b + c := by
    intro a b c d e f h1 h2
    calc (a + b + c + d) + (e + f)
        = (a + e) + (d + f) + (b + c) := by abel
      _ = 0 + 0 + (b + c) := by rw [h1, h2]
      _ = b + c := by simp
  rw [hrearr _ _ _ _ _ _ hcancel1 hcancel2, htelesc, hT0, hTd]

/-- Second cone homotopy `h₂`: prepend `{s}` to chains whose elements all contain `s`. -/
noncomputable def h2Op (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (fun L => chainElem R ({s} :: L))

lemma bd_h2_add_h2_bd (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) (hs : ∀ A ∈ L, s ∈ A) :
    bd E R (h2Op R s (Finsupp.single L 1)) + h2Op R s (bd E R (Finsupp.single L 1)) =
      Finsupp.single L 1 := by
  simp only [h2Op, Finsupp.linearCombination_single, one_smul]
  rw [bd_single_one]
  have hmono : ({s} :: L).Pairwise (· ⊆ ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun A hA => Finset.singleton_subset_iff.mpr (hs A hA), hL.imp (fun h => le_of_lt h)⟩
  rw [bd_chainElem_of_mono hmono]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, List.eraseIdx_zero, List.tail_cons,
    chainElem_of_pairwise hL, Fin.val_succ, List.eraseIdx_cons_succ]
  unfold bdList
  rw [map_sum]
  have hcancel :
      (∑ i : Fin L.length, (-1 : R) ^ (i.1 + 1) • chainElem R ({s} :: L.eraseIdx i.1)) +
      (∑ i : Fin L.length,
        Finsupp.linearCombination R (fun M => chainElem R ({s} :: M))
          (Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.linearCombination_single, ← add_smul, pow_succ]
    simp
  rw [add_assoc, hcancel, add_zero]

/-- **Cone Lemma**: if `Δ` is a nonempty downward-closed family with cone apex `s`,
then `sd Δ` is `R`-acyclic for every commutative ring `R`. -/
lemma acyclic_sd_of_cone [DecidableEq E] {Δ : Finset (Finset E)} {s : E}
    (hempty : ∅ ∈ Δ) (hcone : ∀ A ∈ Δ, insert s A ∈ Δ) :
    Acyclic R (sd Δ) := by
  have hs_mem : {s} ∈ Δ := by
    have := hcone ∅ hempty
    simpa using this
  intro d c hc hbdc
  cases d with
  | zero =>
    refine ⟨h2Op R s c, ?_, ?_⟩
    · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun L hL => ?_
      rcases hc L hL with ⟨_, hLlen⟩
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hLnil
      simp only [h2Op, Finsupp.linearCombination_single]
      refine Submodule.smul_mem _ _ ?_
      exact chainElem_mem_chainSub (by simp [hs_mem])
    · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun L hL => ?_
      rcases hc L hL with ⟨_, hLlen⟩
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hLnil
      have h0 := bd_h2_add_h2_bd (R := R) s (L := []) List.Pairwise.nil (by simp)
      have hbd0 : bd E R (Finsupp.single ([] : List (Finset E)) (1 : R)) = 0 :=
        bd_eq_zero_of_deg_zero (single_mem_chainSub (nil_mem_sd Δ) rfl)
      rw [hbd0, map_zero, add_zero] at h0
      have hsmul : Finsupp.single ([] : List (Finset E)) (c []) =
          c [] • Finsupp.single [] (1 : R) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, h0]
  | succ m =>
    let c' := insOp R s c
    have hh1_eq : bd E R (h1Op R s c) = c' - c := by
      have htot : bd E R (h1Op R s c) + h1Op R s (bd E R c) = c' - c := by
        dsimp only [c']
        conv_lhs => rw [← Finsupp.sum_single c]
        conv_rhs => rw [← Finsupp.sum_single c]
        simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        have hne : L ≠ [] := by intro h; subst h; simp at hLlen
        have hsmul : Finsupp.single L (c L) = c L • Finsupp.single L (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        simp only [map_smul, ← smul_add, ← smul_sub, bd_h1_add_h1_bd s hLsd.1 hne]
      rw [hbdc, map_zero, add_zero] at htot
      exact htot
    have hc'_supp : ∀ M ∈ c'.support, M ∈ sd Δ ∧ M.length = m + 1 ∧ ∀ A ∈ M, s ∈ A := by
      let S : Submodule R (List (Finset E) →₀ R) :=
        { carrier := { x | ∀ N ∈ x.support, N ∈ sd Δ ∧ N.length = m + 1 ∧ ∀ A ∈ N, s ∈ A }
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy N hN
            rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
            · exact hx N h
            · exact hy N h
          smul_mem' := by
            intro r x hx N hN
            exact hx N (Finsupp.support_smul hN) }
      have hc'_in_S : c' ∈ S := by
        dsimp only [c']
        rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        simp only [insOp, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        unfold chainElem
        split_ifs with hp
        · intro N hN
          have hNEq : N = L.map (insert s) :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset hN)
          subst hNEq
          refine ⟨⟨hp, fun A hA => ?_⟩, by simp [hLlen], fun A hA => ?_⟩
          · rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
            exact ⟨hcone B (hLsd.2 B hB).1, Finset.insert_nonempty s B⟩
          · rcases List.mem_map.mp hA with ⟨B, _, rfl⟩
            exact Finset.mem_insert_self s B
        · exact Submodule.zero_mem _
      exact hc'_in_S
    have hbdc' : bd E R c' = 0 := by
      have : c' = c + bd E R (h1Op R s c) := by rw [hh1_eq]; abel
      rw [this, map_add, hbdc, bd_comp_bd, add_zero]
    have hh2_eq : bd E R (h2Op R s c') = c' := by
      have htot : bd E R (h2Op R s c') + h2Op R s (bd E R c') = c' := by
        conv_lhs => rw [← Finsupp.sum_single c']
        conv_rhs => rw [← Finsupp.sum_single c']
        simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M hM => ?_
        rcases hc'_supp M hM with ⟨hMsd, _, hMs⟩
        have hsmul : Finsupp.single M (c' M) = c' M • Finsupp.single M (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        simp only [map_smul, ← smul_add, bd_h2_add_h2_bd s hMsd.1 hMs]
      rw [hbdc', map_zero, add_zero] at htot
      exact htot
    refine ⟨h2Op R s c' - h1Op R s c, ?_, ?_⟩
    · refine Submodule.sub_mem _ ?_ ?_
      · rw [← Finsupp.sum_single c', Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun M hM => ?_
        rcases hc'_supp M hM with ⟨hMsd, hMlen, _⟩
        simp only [h2Op, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        have hlen' : ({s} :: M).length = m + 1 + 1 := by simp [hMlen]
        rw [← hlen']
        refine chainElem_mem_chainSub fun A hA => ?_
        rcases List.mem_cons.mp hA with rfl | hA'
        · exact ⟨hs_mem, Finset.singleton_nonempty s⟩
        · exact hMsd.2 A hA'
      · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        simp only [h1Op, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        unfold h1List
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        have hlen' : (prismList s L k.1).length = m + 1 + 1 := by
          rw [prismList_length s L k.2, hLlen]
        rw [← hlen']
        exact chainElem_mem_chainSub (prismList_mem_cone hcone hLsd.2 k.1)
    · rw [map_sub, hh2_eq, hh1_eq]
      abel

/-- **Mayer-Vietoris Lemma**: if `K₁`, `K₂`, and `K₁ ∩ K₂` are `R`-acyclic subcomplexes,
then `K₁ ∪ K₂` is `R`-acyclic. -/
lemma acyclic_union_of_acyclic {K₁ K₂ : Set (List (Finset E))}
    (hK₁ : IsSubcomplex K₁) (hK₂ : IsSubcomplex K₂)
    (hA₁ : Acyclic R K₁) (hA₂ : Acyclic R K₂) (hA₁₂ : Acyclic R (K₁ ∩ K₂)) :
    Acyclic R (K₁ ∪ K₂) := by
  intro d c hc hbdc
  let c₁ : List (Finset E) →₀ R := c.filter (fun L => L ∈ K₁)
  let c₂ : List (Finset E) →₀ R := c - c₁
  have hc_eq : c = c₁ + c₂ := by simp [c₂]
  have hc₁_mem : c₁ ∈ ChainSub E R K₁ d := by
    intro L hL
    have hne : c₁ L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases h1 : L ∈ K₁
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show c₁ L = c L from Finsupp.filter_apply_pos _ _ h1] at hne
      exact ⟨h1, (hc L hcL).2⟩
    · exfalso
      exact hne (Finsupp.filter_apply_neg _ _ h1)
  have hc₂_mem : c₂ ∈ ChainSub E R K₂ d := by
    intro L hL
    by_cases h1 : L ∈ K₁
    · exfalso
      have h0 : c₂ L = 0 := by simp [c₂, c₁, Finsupp.filter_apply_pos _ _ h1]
      exact (Finsupp.mem_support_iff.mp hL) h0
    · have hLc : L ∈ c.support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        intro hc0
        apply hL
        simp [c₂, c₁, hc0, Finsupp.filter_apply_neg _ _ h1]
      rcases (hc L hLc).1 with h1' | h2'
      · exact absurd h1' h1
      · exact ⟨h2', (hc L hLc).2⟩
  have hsub1 : ChainSub E R K₁ (d + 1) ≤ ChainSub E R (K₁ ∪ K₂) (d + 1) :=
    fun x hx L hL => ⟨Or.inl (hx L hL).1, (hx L hL).2⟩
  have hsub2 : ChainSub E R K₂ (d + 1) ≤ ChainSub E R (K₁ ∪ K₂) (d + 1) :=
    fun x hx L hL => ⟨Or.inr (hx L hL).1, (hx L hL).2⟩
  cases d with
  | zero =>
    rcases hA₁ 0 c₁ hc₁_mem (bd_eq_zero_of_deg_zero hc₁_mem) with ⟨b₁, hb₁, hbdb₁⟩
    rcases hA₂ 0 c₂ hc₂_mem (bd_eq_zero_of_deg_zero hc₂_mem) with ⟨b₂, hb₂, hbdb₂⟩
    exact ⟨b₁ + b₂, Submodule.add_mem _ (hsub1 hb₁) (hsub2 hb₂), by
      rw [map_add, hbdb₁, hbdb₂, ← hc_eq]⟩
  | succ m =>
    have hbd_rel : bd E R c₁ = - bd E R c₂ := by
      have : bd E R c₁ + bd E R c₂ = 0 := by rw [← map_add, ← hc_eq, hbdc]
      exact eq_neg_of_add_eq_zero_left this
    have hbdc₁_inter : bd E R c₁ ∈ ChainSub E R (K₁ ∩ K₂) m := by
      intro L hL
      have h1 := bd_mem_chainSub hK₁ hc₁_mem L hL
      have hL2 : L ∈ (bd E R c₂).support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        rw [hbd_rel] at hL
        simpa using hL
      have h2 := bd_mem_chainSub hK₂ hc₂_mem L hL2
      exact ⟨⟨h1.1, h2.1⟩, h1.2⟩
    rcases hA₁₂ m (bd E R c₁) hbdc₁_inter (bd_comp_bd c₁) with ⟨a, ha, hbda⟩
    have ha₁ : a ∈ ChainSub E R K₁ (m + 1) := fun L hL => ⟨(ha L hL).1.1, (ha L hL).2⟩
    have ha₂ : a ∈ ChainSub E R K₂ (m + 1) := fun L hL => ⟨(ha L hL).1.2, (ha L hL).2⟩
    rcases hA₁ (m + 1) (c₁ - a) (Submodule.sub_mem _ hc₁_mem ha₁)
      (by rw [map_sub, hbda, sub_self]) with ⟨b₁, hb₁, hbdb₁⟩
    rcases hA₂ (m + 1) (c₂ + a) (Submodule.add_mem _ hc₂_mem ha₂)
      (by rw [map_add, hbda, hbd_rel]; abel) with ⟨b₂, hb₂, hbdb₂⟩
    refine ⟨b₁ + b₂, Submodule.add_mem _ (hsub1 hb₁) (hsub2 hb₂), ?_⟩
    rw [map_add, hbdb₁, hbdb₂]
    calc (c₁ - a) + (c₂ + a) = c₁ + c₂ := by abel
      _ = c := hc_eq.symm

end OrderComplex

/-! ### Part 3: Decision trees on finite ground sets and acyclicity of non-evasive complexes -/

section NonEvasive

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- Abstract Boolean decision tree querying membership in a finset `A : Finset E`. -/
inductive BTree (E : Type*) : Type _
  | leaf : Bool → BTree E
  | node : E → BTree E → BTree E → BTree E

def BTree.eval : BTree E → Finset E → Bool
  | .leaf b, _ => b
  | .node e l r, A => if e ∈ A then r.eval A else l.eval A

def BTree.depth : BTree E → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Specialize a decision tree assuming `e ∈ A`. -/
def BTree.fixTrue (e : E) : BTree E → BTree E
  | .leaf b => .leaf b
  | .node f l r => if f = e then r.fixTrue e else .node f (l.fixTrue e) (r.fixTrue e)

lemma BTree.depth_fixTrue_le (e : E) (t : BTree E) :
    (t.fixTrue e).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [BTree.fixTrue, BTree.depth]
  | node f l r ihl ihr =>
    simp only [BTree.fixTrue]
    split_ifs
    · simp only [BTree.depth]; omega
    · simp only [BTree.depth]; omega

lemma BTree.eval_fixTrue (e : E) (t : BTree E) (A : Finset E) :
    (t.fixTrue e).eval A = t.eval (insert e A) := by
  induction t with
  | leaf b => rfl
  | node f l r ihl ihr =>
    by_cases hfe : f = e
    · subst hfe
      simp [BTree.fixTrue, BTree.eval, ihr]
    · by_cases hfA : f ∈ A
      · simp [BTree.fixTrue, BTree.eval, hfe, hfA, ihr]
      · simp [BTree.fixTrue, BTree.eval, hfe, hfA, ihl]

def DownClosed (Δ : Finset (Finset E)) : Prop :=
  ∀ A ∈ Δ, ∀ B : Finset E, B ⊆ A → B ∈ Δ

/-- **Non-evasive implies `R`-acyclic**: if `t` decides a nonempty downward-closed family `Δ`
on ground set `S` in depth `< |S|`, then `sd Δ` is `R`-acyclic for every commutative ring `R`. -/
lemma acyclic_sd_of_btree_aux (d : ℕ) :
    ∀ (t : BTree E) (S : Finset E) (Δ : Finset (Finset E)),
      t.depth ≤ d →
      (∀ A ∈ Δ, A ⊆ S) → DownClosed Δ → ∅ ∈ Δ →
      (∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ)) →
      t.depth < S.card →
      Acyclic R (sd Δ) := by
  induction d with
  | zero =>
    intro t S Δ htd hsub _ hempty heval hdepth
    cases t with
    | leaf b =>
      rcases Finset.card_pos.mp hdepth with ⟨s, hs⟩
      have hb : b = true := (heval ∅ (Finset.empty_subset S)).mpr hempty
      have hcone : ∀ A ∈ Δ, insert s A ∈ Δ := fun A hA =>
        (heval (insert s A) (Finset.insert_subset hs (hsub A hA))).mp hb
      exact acyclic_sd_of_cone hempty hcone
    | node _ _ _ => simp [BTree.depth] at htd
  | succ d ih =>
    intro t S Δ htd hsub hdown hempty heval hdepth
    cases t with
    | leaf b =>
      rcases Finset.card_pos.mp hdepth with ⟨s, hs⟩
      have hb : b = true := (heval ∅ (Finset.empty_subset S)).mpr hempty
      have hcone : ∀ A ∈ Δ, insert s A ∈ Δ := fun A hA =>
        (heval (insert s A) (Finset.insert_subset hs (hsub A hA))).mp hb
      exact acyclic_sd_of_cone hempty hcone
    | node e l r =>
      have hl_le : l.depth ≤ d := by simp only [BTree.depth] at htd; omega
      have hr_le : r.depth ≤ d := by simp only [BTree.depth] at htd; omega
      by_cases heS : e ∈ S
      · have hl_depth : l.depth < (S.erase e).card := by
          simp only [BTree.depth] at hdepth
          rw [Finset.card_erase_of_mem heS]; omega
        have hr_depth : r.depth < (S.erase e).card := by
          simp only [BTree.depth] at hdepth
          rw [Finset.card_erase_of_mem heS]; omega
        let Δ_del : Finset (Finset E) := Δ.filter (fun A => e ∉ A)
        have hdel_sub : ∀ A ∈ Δ_del, A ⊆ S.erase e := by
          intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAΔ, heA⟩
          exact Finset.subset_erase.mpr ⟨hsub A hAΔ, heA⟩
        have hdel_down : DownClosed Δ_del := by
          intro A hA B hBA
          rcases Finset.mem_filter.mp hA with ⟨hAΔ, heA⟩
          exact Finset.mem_filter.mpr ⟨hdown A hAΔ B hBA, fun heB => heA (hBA heB)⟩
        have hdel_empty : ∅ ∈ Δ_del := Finset.mem_filter.mpr ⟨hempty, by simp⟩
        have hdel_eval : ∀ A : Finset E, A ⊆ S.erase e → (l.eval A = true ↔ A ∈ Δ_del) := by
          intro A hA
          have heA : e ∉ A := (Finset.subset_erase.mp hA).2
          have hAS : A ⊆ S := (Finset.subset_erase.mp hA).1
          have hte := heval A hAS
          simp only [BTree.eval, heA, ↓reduceIte] at hte
          rw [hte, Finset.mem_filter]
          exact ⟨fun h => ⟨h, heA⟩, fun h => h.1⟩
        have hAc_del : Acyclic R (sd Δ_del) :=
          ih l (S.erase e) Δ_del hl_le hdel_sub hdel_down hdel_empty hdel_eval hl_depth
        by_cases hsing : ({e} : Finset E) ∈ Δ
        · let Δ_lk : Finset (Finset E) := (Δ.filter (fun A => e ∈ A)).image (fun A => A.erase e)
          have hlk_iff : ∀ A : Finset E, A ∈ Δ_lk ↔ e ∉ A ∧ insert e A ∈ Δ := by
            intro A
            simp only [Δ_lk, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨B, ⟨hBΔ, heB⟩, rfl⟩
              exact ⟨Finset.notMem_erase e B, by rwa [Finset.insert_erase heB]⟩
            · rintro ⟨heA, hins⟩
              exact ⟨insert e A, ⟨hins, Finset.mem_insert_self e A⟩, Finset.erase_insert heA⟩
          have hlk_sub : ∀ A ∈ Δ_lk, A ⊆ S.erase e := by
            intro A hA
            rcases (hlk_iff A).mp hA with ⟨heA, hins⟩
            exact Finset.subset_erase.mpr
              ⟨(Finset.subset_insert e A).trans (hsub _ hins), heA⟩
          have hlk_down : DownClosed Δ_lk := by
            intro A hA B hBA
            rcases (hlk_iff A).mp hA with ⟨heA, hins⟩
            exact (hlk_iff B).mpr ⟨fun heB => heA (hBA heB),
              hdown _ hins _ (Finset.insert_subset_insert e hBA)⟩
          have hlk_empty : ∅ ∈ Δ_lk := (hlk_iff ∅).mpr ⟨by simp, by simpa using hsing⟩
          have hlk_eval : ∀ A : Finset E, A ⊆ S.erase e →
              ((r.fixTrue e).eval A = true ↔ A ∈ Δ_lk) := by
            intro A hA
            have heA : e ∉ A := (Finset.subset_erase.mp hA).2
            have hAS : A ⊆ S := (Finset.subset_erase.mp hA).1
            have hinsS : insert e A ⊆ S := Finset.insert_subset heS hAS
            have hte := heval (insert e A) hinsS
            simp only [BTree.eval, Finset.mem_insert_self, ↓reduceIte] at hte
            rw [BTree.eval_fixTrue, hte, hlk_iff]
            exact ⟨fun h => ⟨heA, h⟩, fun h => h.2⟩
          have hAc_lk : Acyclic R (sd Δ_lk) :=
            ih (r.fixTrue e) (S.erase e) Δ_lk
              ((BTree.depth_fixTrue_le e r).trans hr_le)
              hlk_sub hlk_down hlk_empty hlk_eval
              (lt_of_le_of_lt (BTree.depth_fixTrue_le e r) hr_depth)
          let Δ_st : Finset (Finset E) := Δ_lk ∪ Δ_lk.image (insert e)
          have hst_iff : ∀ A : Finset E, A ∈ Δ_st ↔ insert e A ∈ Δ := by
            intro A
            simp only [Δ_st, Finset.mem_union, Finset.mem_image, hlk_iff]
            constructor
            · rintro (⟨_, hins⟩ | ⟨B, ⟨_, hins⟩, rfl⟩)
              · exact hins
              · simpa using hins
            · intro hins
              by_cases heA : e ∈ A
              · right
                refine ⟨A.erase e, ⟨Finset.notMem_erase e A, ?_⟩, Finset.insert_erase heA⟩
                rw [Finset.insert_erase heA]
                rwa [Finset.insert_eq_of_mem heA] at hins
              · left; exact ⟨heA, hins⟩
          have hst_sub : ∀ A ∈ Δ_st, A ∈ Δ := fun A hA =>
            hdown _ ((hst_iff A).mp hA) A (Finset.subset_insert e A)
          have hst_down : DownClosed Δ_st := fun A hA B hBA =>
            (hst_iff B).mpr (hdown _ ((hst_iff A).mp hA) _ (Finset.insert_subset_insert e hBA))
          have hst_empty : ∅ ∈ Δ_st := (hst_iff ∅).mpr (by simpa using hsing)
          have hst_cone : ∀ A ∈ Δ_st, insert e A ∈ Δ_st := fun A hA => by
            rw [hst_iff] at hA ⊢; simpa using hA
          have hAc_st : Acyclic R (sd Δ_st) := acyclic_sd_of_cone hst_empty hst_cone
          have hsd_union : sd Δ = sd Δ_del ∪ sd Δ_st := by
            ext L
            simp only [Set.mem_union, sd]
            constructor
            · rintro ⟨hp, hmem⟩
              by_cases hall : ∀ A ∈ L, e ∉ A
              · left
                exact ⟨hp, fun A hA => ⟨Finset.mem_filter.mpr ⟨(hmem A hA).1, hall A hA⟩,
                  (hmem A hA).2⟩⟩
              · right
                push Not at hall
                rcases hall with ⟨A₀, hA₀L, heA₀⟩
                refine ⟨hp, fun A hA => ⟨?_, (hmem A hA).2⟩⟩
                have hneL : L ≠ [] := List.ne_nil_of_mem hA₀L
                let M := L.getLast hneL
                have hML : M ∈ L := List.getLast_mem hneL
                have hsub_M : ∀ B ∈ L, B ⊆ M := by
                  intro B hB
                  rw [List.mem_iff_getElem] at hB
                  rcases hB with ⟨i, hi, rfl⟩
                  have hMget : M = L[L.length - 1]'(by have := List.length_pos_of_ne_nil hneL; omega) :=
                    List.getLast_eq_getElem hneL
                  rw [hMget]
                  by_cases hil : i = L.length - 1
                  · subst hil; exact Finset.Subset.refl _
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hp) i (L.length - 1) hi
                      (by omega) (by omega))
                have heM : e ∈ M := hsub_M A₀ hA₀L heA₀
                have hMst : M ∈ Δ_st := (hst_iff M).mpr (by
                  rw [Finset.insert_eq_of_mem heM]; exact (hmem M hML).1)
                exact hst_down M hMst A (hsub_M A hA)
            · rintro (⟨hp, hmem⟩ | ⟨hp, hmem⟩)
              · exact ⟨hp, fun A hA => ⟨(Finset.mem_filter.mp (hmem A hA).1).1, (hmem A hA).2⟩⟩
              · exact ⟨hp, fun A hA => ⟨hst_sub A (hmem A hA).1, (hmem A hA).2⟩⟩
          have hsd_inter : sd Δ_del ∩ sd Δ_st = sd Δ_lk := by
            ext L
            simp only [Set.mem_inter_iff, sd]
            constructor
            · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
              refine ⟨hp, fun A hA => ⟨?_, (h1 A hA).2⟩⟩
              rw [hlk_iff]
              exact ⟨(Finset.mem_filter.mp (h1 A hA).1).2, (hst_iff A).mp (h2 A hA).1⟩
            · rintro ⟨hp, hmem⟩
              refine ⟨⟨hp, fun A hA => ?_⟩, ⟨hp, fun A hA => ?_⟩⟩
              · rcases (hlk_iff A).mp (hmem A hA).1 with ⟨heA, hins⟩
                exact ⟨Finset.mem_filter.mpr ⟨hdown _ hins A (Finset.subset_insert e A), heA⟩,
                  (hmem A hA).2⟩
              · rcases (hlk_iff A).mp (hmem A hA).1 with ⟨_, hins⟩
                exact ⟨(hst_iff A).mpr hins, (hmem A hA).2⟩
          rw [hsd_union]
          refine acyclic_union_of_acyclic (isSubcomplex_sd Δ_del) (isSubcomplex_sd Δ_st)
            hAc_del hAc_st ?_
          rw [hsd_inter]
          exact hAc_lk
        · have hEq : Δ = Δ_del := by
            ext A
            simp only [Δ_del, Finset.mem_filter]
            refine ⟨fun hA => ⟨hA, fun heA => hsing (hdown A hA {e}
              (Finset.singleton_subset_iff.mpr heA))⟩, fun h => h.1⟩
          rw [hEq]
          exact hAc_del
      · have hl_depth : l.depth < S.card := by
          simp only [BTree.depth] at hdepth; omega
        refine ih l S Δ hl_le hsub hdown hempty (fun A hAS => ?_) hl_depth
        have heA : e ∉ A := fun h => heS (hAS h)
        have hte := heval A hAS
        simpa [BTree.eval, heA] using hte

lemma acyclic_sd_of_btree (t : BTree E) (S : Finset E) (Δ : Finset (Finset E))
    (hsub : ∀ A ∈ Δ, A ⊆ S) (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ)
    (heval : ∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ))
    (hdepth : t.depth < S.card) :
    Acyclic R (sd Δ) :=
  acyclic_sd_of_btree_aux t.depth t S Δ (le_refl _) hsub hdown hempty heval hdepth

end NonEvasive

/-! ### Part 4: `𝔽_p`-Smith Theory for order-`p` permutation actions -/

section SmithTheory

variable {E : Type*}

/-- Action of a permutation `g` on faces `Finset E`. -/
def actFace (g : Equiv.Perm E) (A : Finset E) : Finset E :=
  A.map g.toEmbedding

/-- Action of a permutation `g` on chains `List (Finset E)`. -/
def actList (g : Equiv.Perm E) (L : List (Finset E)) : List (Finset E) :=
  L.map (actFace g)

lemma actFace_one (A : Finset E) : actFace (1 : Equiv.Perm E) A = A := by
  ext x
  simp only [actFace, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

lemma actFace_mul (g h : Equiv.Perm E) (A : Finset E) :
    actFace (g * h) A = actFace g (actFace h A) := by
  ext x
  simp only [actFace, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨h a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

lemma actList_one (L : List (Finset E)) : actList (1 : Equiv.Perm E) L = L := by
  simp only [actList]
  have hf : actFace (1 : Equiv.Perm E) = id := funext actFace_one
  rw [hf, List.map_id]

lemma actList_mul (g h : Equiv.Perm E) (L : List (Finset E)) :
    actList (g * h) L = actList g (actList h L) := by
  simp only [actList, List.map_map]
  refine List.map_congr_left fun A _ => actFace_mul g h A

lemma actList_inv_left (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g⁻¹ (actList g L) = L := by
  rw [← actList_mul, inv_mul_cancel, actList_one]

lemma actList_inv_right (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g (actList g⁻¹ L) = L := by
  rw [← actList_mul, mul_inv_cancel, actList_one]

lemma actList_injective (g : Equiv.Perm E) : Function.Injective (actList g) :=
  Function.LeftInverse.injective (actList_inv_left g)

lemma actList_length (g : Equiv.Perm E) (L : List (Finset E)) :
    (actList g L).length = L.length :=
  List.length_map _

lemma actList_eraseIdx (g : Equiv.Perm E) (L : List (Finset E)) (i : ℕ) :
    (actList g L).eraseIdx i = actList g (L.eraseIdx i) :=
  eraseIdx_map_eq (actFace g) L i

lemma actList_pow_fixed {g : Equiv.Perm E} {L : List (Finset E)}
    (hfix : actList g L = L) (n : ℕ) : actList (g ^ n) L = L := by
  induction n with
  | zero => simp [actList_one]
  | succ n ih => rw [pow_succ', actList_mul, ih, hfix]

lemma actList_pow_fixed_inv {g : Equiv.Perm E} {L : List (Finset E)}
    (hfix : actList g L = L) (n : ℕ) : actList (g ^ n)⁻¹ L = L := by
  have h := congrArg (actList (g ^ n)⁻¹) (actList_pow_fixed hfix n)
  rw [actList_inv_left] at h
  exact h.symm

/-- Induced linear operator on `List (Finset E) →₀ R`. -/
noncomputable def actOp (R : Type*) [CommRing R] (g : Equiv.Perm E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.lmapDomain R R (actList g)

lemma actOp_single {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (L : List (Finset E)) (r : R) :
    actOp R g (Finsupp.single L r) = Finsupp.single (actList g L) r :=
  Finsupp.mapDomain_single

lemma actOp_apply {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (c : List (Finset E) →₀ R) (M : List (Finset E)) :
    actOp R g c M = c (actList g⁻¹ M) := by
  have h := Finsupp.mapDomain_apply (actList_injective g) c (actList g⁻¹ M)
  simpa [actOp, actList_inv_right] using h

lemma actOp_one {R : Type*} [CommRing R] :
    actOp R (1 : Equiv.Perm E) = LinearMap.id := by
  ext L; simp [actOp_single, actList_one]

lemma actOp_mul {R : Type*} [CommRing R] (g h : Equiv.Perm E)
    (c : List (Finset E) →₀ R) :
    actOp R (g * h) c = actOp R g (actOp R h c) := by
  ext M
  simp only [actOp_apply, mul_inv_rev, actList_mul]

lemma bd_actOp {R : Type*} [CommRing R] (g : Equiv.Perm E)
    (c : List (Finset E) →₀ R) :
    bd E R (actOp R g c) = actOp R g (bd E R c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single L r =>
    rw [actOp_single, bd_single, bd_single, map_smul]
    congr 1
    unfold bdList
    rw [map_sum]
    refine Finset.sum_equiv (finCongr (actList_length g L)) (by simp) fun i _ => ?_
    rw [actOp_single, actList_eraseIdx]
    rfl

lemma actOp_mem_chainSub {R : Type*} [CommRing R] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K d) :
    actOp R g c ∈ ChainSub E R K d := by
  intro M hM
  rw [Finsupp.mem_support_iff, actOp_apply] at hM
  have hinv := hc (actList g⁻¹ M) (Finsupp.mem_support_iff.mpr hM)
  refine ⟨?_, by simpa [actList_length] using hinv.2⟩
  have := (hKg (actList g⁻¹ M)).mp hinv.1
  rwa [actList_inv_right] at this

lemma orbit_injective_of_ne {p : ℕ} [Fact p.Prime] {g : Equiv.Perm E}
    (hgp : g ^ p = 1) {L : List (Finset E)} (hne : actList g L ≠ L) :
    ∀ j₁ < p, ∀ j₂ < p, actList (g ^ j₁) L = actList (g ^ j₂) L → j₁ = j₂ := by
  intro j₁ hj₁ j₂ hj₂ heq
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this j₂ hj₂ j₁ hj₁ heq.symm (by omega)).symm
  by_contra hne_j
  have hdiff_pos : 0 < j₂ - j₁ := by omega
  have hdiff_lt : j₂ - j₁ < p := by omega
  have hfix_d : actList (g ^ (j₂ - j₁)) L = L := by
    have hmul : g ^ j₁ * g ^ (j₂ - j₁) = g ^ j₂ := by
      rw [← pow_add]; congr 1; omega
    have h1 := congrArg (actList (g ^ j₁)⁻¹) heq
    rw [actList_inv_left, ← actList_mul] at h1
    have h2 : (g ^ j₁)⁻¹ * g ^ j₂ = g ^ (j₂ - j₁) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h2] at h1
    exact h1.symm
  -- Since `0 < j₂ - j₁ < p` and `p` is prime, `(j₂ - j₁)` is invertible mod `p`
  have hz_ne : ((j₂ - j₁ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt
  let m : ℕ := (((j₂ - j₁ : ℕ) : ZMod p)⁻¹).val
  have hmod : ((j₂ - j₁) * m) % p = 1 := by
    have hmul_z : (((j₂ - j₁) * m : ℕ) : ZMod p) = 1 := by
      push_cast
      simp only [m, ZMod.natCast_zmod_val]
      exact mul_inv_cancel₀ hz_ne
    have h1 := congrArg ZMod.val hmul_z
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hgpow : g ^ ((j₂ - j₁) * m) = g := by
    have hdiv := Nat.div_add_mod ((j₂ - j₁) * m) p
    rw [hmod] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul, pow_one]
  have hfix1 : actList g L = L := by
    rw [← hgpow, pow_mul]
    exact actList_pow_fixed hfix_d m
  exact hne hfix1

lemma actList_pow_mod {p : ℕ} {g : Equiv.Perm E} (hgp : g ^ p = 1) (n : ℕ) :
    g ^ n = g ^ (n % p) := by
  have hdiv := Nat.div_add_mod n p
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul]

/-- `τ = 1 - g` on `ZMod p`-chains. -/
noncomputable def tauOp (p : ℕ) (g : Equiv.Perm E) :
    (List (Finset E) →₀ ZMod p) →ₗ[ZMod p] (List (Finset E) →₀ ZMod p) :=
  LinearMap.id - actOp (ZMod p) g

/-- `σ = 1 + g + ... + g^{p-1}` on `ZMod p`-chains. -/
noncomputable def sigmaOp (p : ℕ) (g : Equiv.Perm E) :
    (List (Finset E) →₀ ZMod p) →ₗ[ZMod p] (List (Finset E) →₀ ZMod p) :=
  ∑ j ∈ Finset.range p, actOp (ZMod p) (g ^ j)

lemma bd_tauOp (p : ℕ) (g : Equiv.Perm E) (c : List (Finset E) →₀ ZMod p) :
    bd E (ZMod p) (tauOp p g c) = tauOp p g (bd E (ZMod p) c) := by
  simp [tauOp, bd_actOp]

lemma bd_sigmaOp (p : ℕ) (g : Equiv.Perm E) (c : List (Finset E) →₀ ZMod p) :
    bd E (ZMod p) (sigmaOp p g c) = sigmaOp p g (bd E (ZMod p) c) := by
  simp only [sigmaOp, LinearMap.sum_apply, map_sum, bd_actOp]

lemma tauOp_mem_chainSub {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K) {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) :
    tauOp p g c ∈ ChainSub E (ZMod p) K d :=
  Submodule.sub_mem _ hc (actOp_mem_chainSub hKg hc)

lemma sigmaOp_mem_chainSub {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K) {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) :
    sigmaOp p g c ∈ ChainSub E (ZMod p) K d := by
  simp only [sigmaOp, LinearMap.sum_apply]
  have hKgn : ∀ n L, L ∈ K ↔ actList (g ^ n) L ∈ K := by
    intro n
    induction n with
    | zero => intro L; simp [actList_one]
    | succ n ih =>
      intro L
      rw [pow_succ', actList_mul, ← hKg, ih]
  refine Submodule.sum_mem _ fun j _ => actOp_mem_chainSub (hKgn j) hc

lemma actOp_sigmaOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    actOp (ZMod p) g (sigmaOp p g c) = sigmaOp p g c := by
  simp only [sigmaOp, LinearMap.sum_apply, map_sum]
  have h1 : ∀ j, actOp (ZMod p) g (actOp (ZMod p) (g ^ j) c) = actOp (ZMod p) (g ^ (j + 1)) c :=
    fun j => by rw [← actOp_mul, pow_succ']
  simp_rw [h1]
  cases p with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, actOp_one, LinearMap.id_apply, hgp]

lemma tauOp_sigmaOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    tauOp p g (sigmaOp p g c) = 0 := by
  simp [tauOp, actOp_sigmaOp hp hgp]

lemma sigmaOp_tauOp {p : ℕ} {g : Equiv.Perm E} (hp : 0 < p) (hgp : g ^ p = 1)
    (c : List (Finset E) →₀ ZMod p) :
    sigmaOp p g (tauOp p g c) = 0 := by
  simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have hcomm : sigmaOp p g (actOp (ZMod p) g c) = actOp (ZMod p) g (sigmaOp p g c) := by
    simp only [sigmaOp, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← actOp_mul, ← actOp_mul, pow_mul_comm']
  rw [hcomm, actOp_sigmaOp hp hgp, sub_self]

lemma tauOp_apply_fixed {p : ℕ} {g : Equiv.Perm E} (c : List (Finset E) →₀ ZMod p)
    {L : List (Finset E)} (hfix : actList g L = L) :
    tauOp p g c L = 0 := by
  have hinv : actList g⁻¹ L = L := by
    have := congrArg (actList g⁻¹) hfix
    rw [actList_inv_left] at this
    exact this.symm
  simp [tauOp, actOp_apply, hinv]

lemma sigmaOp_apply_fixed {p : ℕ} {g : Equiv.Perm E} (c : List (Finset E) →₀ ZMod p)
    {L : List (Finset E)} (hfix : actList g L = L) :
    sigmaOp p g c L = 0 := by
  simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
    actList_pow_fixed_inv hfix, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

lemma fixed_eq_zero_of_eq_tau {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    {d : ℕ} {f u : List (Finset E) →₀ ZMod p}
    (hf : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d)
    (heq : f = tauOp p g u) : f = 0 := by
  ext L
  by_cases hL : L ∈ f.support
  · have hfix : actList g L = L := (hf L hL).1.2
    rw [heq, tauOp_apply_fixed u hfix]; rfl
  · exact Finsupp.notMem_support_iff.mp hL

lemma fixed_eq_zero_of_eq_sigma {p : ℕ} {K : Set (List (Finset E))} {g : Equiv.Perm E}
    {d : ℕ} {f u : List (Finset E) →₀ ZMod p}
    (hf : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d)
    (heq : f = sigmaOp p g u) : f = 0 := by
  ext L
  by_cases hL : L ∈ f.support
  · have hfix : actList g L = L := (hf L hL).1.2
    rw [heq, sigmaOp_apply_fixed u hfix]; rfl
  · exact Finsupp.notMem_support_iff.mp hL

/-- Orbit of `L` under `⟨g⟩` of order dividing `p`. -/
noncomputable def gOrb (p : ℕ) (g : Equiv.Perm E) (L : List (Finset E)) :
    Finset (List (Finset E)) :=
  (Finset.range p).image (fun j => actList (g ^ j) L)

lemma mem_gOrb_self {p : ℕ} (hp : 0 < p) (g : Equiv.Perm E) (L : List (Finset E)) :
    L ∈ gOrb p g L :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp [actList_one]⟩

lemma gOrb_eq_of_mem {p : ℕ} (hp : 0 < p) {g : Equiv.Perm E} (hgp : g ^ p = 1)
    {L M : List (Finset E)} (hM : M ∈ gOrb p g L) :
    gOrb p g M = gOrb p g L := by
  rcases Finset.mem_image.mp hM with ⟨j₀, hj₀, rfl⟩
  ext N
  simp only [gOrb, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + j₀) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← actList_mul, ← pow_add, ← actList_pow_mod hgp]
  · rintro ⟨j, hj, rfl⟩
    have hj₀lt : j₀ < p := Finset.mem_range.mp hj₀
    refine ⟨(j + (p - j₀)) % p, Nat.mod_lt _ hp, ?_⟩
    rw [← actList_mul, ← pow_add]
    have hpow : g ^ ((j + (p - j₀)) % p + j₀) = g ^ j := by
      rw [actList_pow_mod hgp]
      have hmod : ((j + (p - j₀)) % p + j₀) % p = j % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j + (p - j₀) + j₀ = j + p := by omega
        rw [this, Nat.add_mod_right]
      rw [hmod, ← actList_pow_mod hgp]
    rw [hpow]

lemma ker_tau_decomp {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) (htau : tauOp p g c = 0) :
    ∃ f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d,
      ∃ u ∈ ChainSub E (ZMod p) K d, c = f + sigmaOp p g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : List (Finset E) →₀ ZMod p := c.filter (fun L => actList g L = L)
  let cf : List (Finset E) →₀ ZMod p := c - f
  have hf_mem : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d := by
    intro L hL
    have hne : f L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases hfix : actList g L = L
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show f L = c L from Finsupp.filter_apply_pos _ _ hfix] at hne
      exact ⟨⟨(hc L hcL).1, hfix⟩, (hc L hcL).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ hfix) hne
  have hcf_mem : cf ∈ ChainSub E (ZMod p) K d :=
    Submodule.sub_mem _ hc (fun L hL => ⟨(hf_mem L hL).1.1, (hf_mem L hL).2⟩)
  have hcf_free : ∀ L ∈ cf.support, actList g L ≠ L := by
    intro L hL hfix
    have h0 : cf L = 0 := by
      change c L - f L = 0
      rw [show f L = c L from Finsupp.filter_apply_pos _ _ hfix, sub_self]
    exact (Finsupp.mem_support_iff.mp hL) h0
  have hcf_inv : ∀ L, cf (actList g L) = cf L := by
    have htf : tauOp p g f = 0 := by
      ext L
      by_cases hfix : actList g L = L
      · exact tauOp_apply_fixed f hfix
      · have h1 : f L = 0 := Finsupp.filter_apply_neg _ _ hfix
        have hfix' : actList g (actList g⁻¹ L) ≠ actList g⁻¹ L := by
          intro h; apply hfix
          have := congrArg (actList g) h
          rwa [actList_inv_right] at this
        have h2 : f (actList g⁻¹ L) = 0 := Finsupp.filter_apply_neg _ _ hfix'
        simp [tauOp, actOp_apply, h1, h2]
    have htcf : tauOp p g cf = 0 := by simp [cf, htau, htf]
    intro L
    have h0 := congrArg (fun x : List (Finset E) →₀ ZMod p => x (actList g L)) htcf
    simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply, Finsupp.sub_apply, actOp_apply,
      actList_inv_left, Finsupp.zero_apply, sub_eq_zero] at h0
    exact h0
  have hcf_pow : ∀ j L, cf (actList (g ^ j) L) = cf L := by
    intro j
    induction j with
    | zero => intro L; simp [actList_one]
    | succ j ih => intro L; rw [pow_succ', actList_mul, hcf_inv, ih]
  let orbs : Finset (Finset (List (Finset E))) := cf.support.image (gOrb p g)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
    exact ⟨L, mem_gOrb_self hp g L⟩
  let rep : Finset (List (Finset E)) → List (Finset E) := fun O =>
    if h : O.Nonempty then h.choose else []
  have hrep_mem : ∀ O ∈ orbs, rep O ∈ O := fun O hO => by
    simp only [rep, dif_pos (horb_ne O hO)]
    exact (horb_ne O hO).choose_spec
  let u : List (Finset E) →₀ ZMod p :=
    ∑ O ∈ orbs, Finsupp.single (rep O) (cf (rep O))
  have hu_mem : u ∈ ChainSub E (ZMod p) K d := by
    refine Submodule.sum_mem _ fun O hO => ?_
    rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
    rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
    change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
    rw [← hrep_eq]
    have hKgn : ∀ n M, M ∈ K ↔ actList (g ^ n) M ∈ K := by
      intro n
      induction n with
      | zero => intro M; simp [actList_one]
      | succ n ih => intro M; rw [pow_succ', actList_mul, ← hKg, ih]
    exact single_mem_chainSub ((hKgn j L).mp (hcf_mem L hLsupp).1)
      (by rw [actList_length]; exact (hcf_mem L hLsupp).2)
  have hsig_u : sigmaOp p g u = cf := by
    ext M
    simp only [u, map_sum, Finsupp.finsetSum_apply, sigmaOp, LinearMap.sum_apply,
      actOp_single, Finsupp.single_apply]
    by_cases hM : M ∈ cf.support
    · let OM := gOrb p g M
      have hOM_mem : OM ∈ orbs := Finset.mem_image.mpr ⟨M, hM, rfl⟩
      have hrep_in_OM : rep OM ∈ OM := hrep_mem OM hOM_mem
      have hOM_eq : gOrb p g (rep OM) = OM := gOrb_eq_of_mem hp hgp hrep_in_OM
      have hM_in_rep : M ∈ gOrb p g (rep OM) := by rw [hOM_eq]; exact mem_gOrb_self hp g M
      rcases Finset.mem_image.mp hM_in_rep with ⟨j₀, hj₀, hMj₀⟩
      have hrep_free : actList g (rep OM) ≠ rep OM := by
        intro hfix
        have := actList_pow_fixed hfix j₀
        rw [hMj₀] at this
        rw [← this] at hfix
        exact hcf_free M hM hfix
      -- Only `O = OM` and `j = j₀` contribute
      rw [Finset.sum_eq_single OM]
      · rw [Finset.sum_eq_single j₀]
        · simp only [hMj₀, ↓reduceIte]
          rw [← hMj₀, hcf_pow]
        · intro j hj hne
          rw [if_neg]
          intro heq
          apply hne
          exact orbit_injective_of_ne hgp hrep_free j (Finset.mem_range.mp hj)
            j₀ (Finset.mem_range.mp hj₀) (heq.trans hMj₀.symm)
        · intro hj₀'; exact absurd hj₀ hj₀'
      · intro O hO hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hM_in_O : M ∈ gOrb p g (rep O) := Finset.mem_image.mpr ⟨j, hj, heq⟩
        have h1 : gOrb p g M = gOrb p g (rep O) := gOrb_eq_of_mem hp hgp hM_in_O
        rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
        have h2 : gOrb p g (rep (gOrb p g L)) = gOrb p g L := gOrb_eq_of_mem hp hgp (hrep_mem _ hO)
        exact h2.symm.trans h1.symm
      · intro hOM'; exact absurd hOM_mem hOM'
    · have hcfM : cf M = 0 := Finsupp.notMem_support_iff.mp hM
      rw [hcfM]
      refine Finset.sum_eq_zero fun O hO => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with heq
      · rw [← heq, hcf_pow] at hcfM
        exact hcfM
      · rfl
  refine ⟨f, hf_mem, u, hu_mem, ?_⟩
  rw [hsig_u]
  simp [cf]

lemma ker_sigma_decomp {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    {d : ℕ} {c : List (Finset E) →₀ ZMod p}
    (hc : c ∈ ChainSub E (ZMod p) K d) (hsig : sigmaOp p g c = 0) :
    ∃ f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d,
      ∃ u ∈ ChainSub E (ZMod p) K d, c = f + tauOp p g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : List (Finset E) →₀ ZMod p := c.filter (fun L => actList g L = L)
  let cf : List (Finset E) →₀ ZMod p := c - f
  have hf_mem : f ∈ ChainSub E (ZMod p) { L ∈ K | actList g L = L } d := by
    intro L hL
    have hne : f L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases hfix : actList g L = L
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show f L = c L from Finsupp.filter_apply_pos _ _ hfix] at hne
      exact ⟨⟨(hc L hcL).1, hfix⟩, (hc L hcL).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ hfix) hne
  have hcf_mem : cf ∈ ChainSub E (ZMod p) K d :=
    Submodule.sub_mem _ hc (fun L hL => ⟨(hf_mem L hL).1.1, (hf_mem L hL).2⟩)
  have hcf_free : ∀ L ∈ cf.support, actList g L ≠ L := by
    intro L hL hfix
    have h0 : cf L = 0 := by
      change c L - f L = 0
      rw [show f L = c L from Finsupp.filter_apply_pos _ _ hfix, sub_self]
    exact (Finsupp.mem_support_iff.mp hL) h0
  have hsf : sigmaOp p g f = 0 := by
    ext L
    by_cases hfix : actList g L = L
    · exact sigmaOp_apply_fixed f hfix
    · simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
        Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : actList g (actList (g ^ j)⁻¹ L) ≠ actList (g ^ j)⁻¹ L := by
        intro h; apply hfix
        have h1 := congrArg (actList (g ^ j)) h
        have hcg : g ^ j * g = g * g ^ j := by rw [← pow_succ, pow_succ']
        rw [← actList_mul, ← actList_mul, hcg, mul_assoc, mul_inv_cancel,
          mul_one, actList_inv_right] at h1
        exact h1
      exact Finsupp.filter_apply_neg _ _ hne'
  have hscf : sigmaOp p g cf = 0 := by simp [cf, hsig, hsf]
  have hsum_orb_zero : ∀ x : List (Finset E),
      (∑ j ∈ Finset.range p, cf (actList (g ^ j) x)) = 0 := by
    intro x
    have h0 := congrArg (fun y : List (Finset E) →₀ ZMod p => y x) hscf
    simp only [sigmaOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, actOp_apply,
      Finsupp.zero_apply] at h0
    have hbij : (∑ j ∈ Finset.range p, cf (actList (g ^ j) x)) =
        ∑ j ∈ Finset.range p, cf (actList (g ^ j)⁻¹ x) := by
      refine Finset.sum_bij (fun j _ => (p - j) % p) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        by_cases hz1 : j₁ = 0 <;> by_cases hz2 : j₂ = 0
        · omega
        · subst hz1; simp only [Nat.sub_zero, Nat.mod_self] at heq
          have : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
          omega
        · subst hz2; simp only [Nat.sub_zero, Nat.mod_self] at heq
          have : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
          omega
        · have hlt1 : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
          have hlt2 : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
          omega
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        refine ⟨(p - k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
        by_cases hkz : k = 0
        · subst hkz; simp
        · have h1 : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : p - (p - k) = k := by omega
          rw [h2, Nat.mod_eq_of_lt hklt]
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        congr 2
        have hinv_eq : (g ^ ((p - j) % p))⁻¹ = g ^ j := by
          rw [inv_eq_iff_mul_eq_one, ← pow_add, actList_pow_mod hgp]
          have hmod : ((p - j) % p + j) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : p - j + j = p := by omega
            rw [this, Nat.mod_self]
          rw [hmod, pow_zero]
        rw [hinv_eq]
    rw [hbij, h0]
  let orbs : Finset (Finset (List (Finset E))) := cf.support.image (gOrb p g)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
    exact ⟨L, mem_gOrb_self hp g L⟩
  let rep : Finset (List (Finset E)) → List (Finset E) := fun O =>
    if h : O.Nonempty then h.choose else []
  have hrep_mem : ∀ O ∈ orbs, rep O ∈ O := fun O hO => by
    simp only [rep, dif_pos (horb_ne O hO)]
    exact (horb_ne O hO).choose_spec
  let uOrb : List (Finset E) → (List (Finset E) →₀ ZMod p) := fun x =>
    ∑ m ∈ Finset.range p,
      Finsupp.single (actList (g ^ m) x)
        (∑ i ∈ Finset.range (m + 1), cf (actList (g ^ i) x))
  let u : List (Finset E) →₀ ZMod p := ∑ O ∈ orbs, uOrb (rep O)
  have hu_mem : u ∈ ChainSub E (ZMod p) K d := by
    refine Submodule.sum_mem _ fun O hO => Submodule.sum_mem _ fun m _ => ?_
    rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
    rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
    change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
    rw [← hrep_eq, ← actList_mul, ← pow_add]
    have hKgn : ∀ n M, M ∈ K ↔ actList (g ^ n) M ∈ K := by
      intro n
      induction n with
      | zero => intro M; simp [actList_one]
      | succ n ih => intro M; rw [pow_succ', actList_mul, ← hKg, ih]
    exact single_mem_chainSub ((hKgn (m + j) L).mp (hcf_mem L hLsupp).1)
      (by rw [actList_length]; exact (hcf_mem L hLsupp).2)
  -- Evaluate `tauOp p g (uOrb x)` for any free point `x`
  have htau_uOrb : ∀ x : List (Finset E), actList g x ≠ x →
      tauOp p g (uOrb x) = ∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ m) x) (cf (actList (g ^ m) x)) := by
    intro x hxfree
    let a : ℕ → ZMod p := fun m => ∑ i ∈ Finset.range (m + 1), cf (actList (g ^ i) x)
    have hap : a (p - 1) = 0 := by
      simp only [a]
      have : p - 1 + 1 = p := by omega
      rw [this, hsum_orb_zero x]
    have h1 : tauOp p g (uOrb x) =
        (∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ m) x) (a m)) -
        (∑ m ∈ Finset.range p, Finsupp.single (actList (g ^ (m + 1)) x) (a m)) := by
      simp only [tauOp, LinearMap.sub_apply, LinearMap.id_apply]
      dsimp only [uOrb, a]
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [actOp_single, ← actList_mul, pow_succ']
    rw [h1]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨q, hpm⟩
    have haq : a q = 0 := by simpa [hpm] using hap
    have hrange : Finset.range p = Finset.range (q + 1) := by rw [hpm]
    rw [hrange]
    rw [Finset.sum_range_succ' (fun m => Finsupp.single (actList (g ^ m) x) (a m)) q]
    rw [Finset.sum_range_succ (fun m => Finsupp.single (actList (g ^ (m + 1)) x) (a m)) q]
    rw [haq, Finsupp.single_zero, add_zero]
    rw [Finset.sum_range_succ' (fun m => Finsupp.single (actList (g ^ m) x) (cf (actList (g ^ m) x))) q]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finsupp.single_sub]
      congr 1
      simp only [a, Finset.sum_range_succ, add_sub_cancel_left]
    · simp [a]
  have htau_u : tauOp p g u = cf := by
    have horb_free : ∀ O ∈ orbs, actList g (rep O) ≠ rep O := by
      intro O hO hfix
      rcases Finset.mem_image.mp hO with ⟨L, hLsupp, rfl⟩
      rcases Finset.mem_image.mp (hrep_mem _ hO) with ⟨j, _, hrep_eq⟩
      change actList (g ^ j) L = rep (gOrb p g L) at hrep_eq
      have hfixL : actList g L = L := by
        have := congrArg (actList (g ^ j)⁻¹) hfix
        have hcg : (g ^ j)⁻¹ * g = g * (g ^ j)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc,
            mul_inv_cancel, mul_one]
        rw [← hrep_eq, ← actList_mul, ← actList_mul, hcg, mul_assoc,
          inv_mul_cancel, mul_one, actList_inv_left] at this
        exact this
      exact hcf_free L hLsupp hfixL
    ext M
    simp only [u, map_sum, Finsupp.finsetSum_apply]
    have hstep : ∀ O ∈ orbs,
        tauOp p g (uOrb (rep O)) M =
        ∑ m ∈ Finset.range p, (Finsupp.single (actList (g ^ m) (rep O)) (cf (actList (g ^ m) (rep O)))) M := by
      intro O hO
      rw [htau_uOrb (rep O) (horb_free O hO), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl hstep]
    simp only [Finsupp.single_apply]
    by_cases hM : M ∈ cf.support
    · let OM := gOrb p g M
      have hOM_mem : OM ∈ orbs := Finset.mem_image.mpr ⟨M, hM, rfl⟩
      have hOM_eq : gOrb p g (rep OM) = OM := gOrb_eq_of_mem hp hgp (hrep_mem OM hOM_mem)
      have hM_in_rep : M ∈ gOrb p g (rep OM) := by rw [hOM_eq]; exact mem_gOrb_self hp g M
      rcases Finset.mem_image.mp hM_in_rep with ⟨j₀, hj₀, hMj₀⟩
      rw [Finset.sum_eq_single OM]
      · rw [Finset.sum_eq_single j₀]
        · simp [hMj₀]
        · intro j hj hne
          rw [if_neg]
          intro heq
          apply hne
          exact orbit_injective_of_ne hgp (horb_free OM hOM_mem) j (Finset.mem_range.mp hj)
            j₀ (Finset.mem_range.mp hj₀) (heq.trans hMj₀.symm)
        · intro hj₀'; exact absurd hj₀ hj₀'
      · intro O hO hne
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]
        intro heq
        apply hne
        have hM_in_O : M ∈ gOrb p g (rep O) := Finset.mem_image.mpr ⟨j, hj, heq⟩
        have h1 : gOrb p g M = gOrb p g (rep O) := gOrb_eq_of_mem hp hgp hM_in_O
        rcases Finset.mem_image.mp hO with ⟨L, _, rfl⟩
        have h2 : gOrb p g (rep (gOrb p g L)) = gOrb p g L := gOrb_eq_of_mem hp hgp (hrep_mem _ hO)
        exact h2.symm.trans h1.symm
      · intro hOM'; exact absurd hOM_mem hOM'
    · have hcfM : cf M = 0 := Finsupp.notMem_support_iff.mp hM
      rw [hcfM]
      refine Finset.sum_eq_zero fun O _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · rw [heq, hcfM]
      · rfl
  refine ⟨f, hf_mem, u, hu_mem, ?_⟩
  rw [htau_u]
  simp [cf]

/-- **`𝔽_p`-Smith Theory**: if `g` has order dividing prime `p` and preserves a bounded
`ZMod p`-acyclic subcomplex `K`, then the fixed subcomplex `K^g` is `ZMod p`-acyclic. -/
lemma acyclic_fixed_of_order_p {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    {g : Equiv.Perm E} (hgp : g ^ p = 1) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hAc : Acyclic (ZMod p) K) :
    Acyclic (ZMod p) { L ∈ K | actList g L = L } := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let Kg : Set (List (Finset E)) := { L ∈ K | actList g L = L }
  have hKg_sub : IsSubcomplex Kg := by
    intro L hL i hi
    refine ⟨hK L hL.1 i hi, ?_⟩
    rw [← actList_eraseIdx, hL.2]
  -- Downward induction on `k` for `d = N + 1 - k`
  let P : ℕ → Prop := fun d =>
    (∀ c ∈ ChainSub E (ZMod p) K d, bd E (ZMod p) (tauOp p g c) = 0 →
      ∃ b ∈ ChainSub E (ZMod p) K (d + 1), bd E (ZMod p) (tauOp p g b) = tauOp p g c) ∧
    (∀ c ∈ ChainSub E (ZMod p) K d, bd E (ZMod p) (sigmaOp p g c) = 0 →
      ∃ b ∈ ChainSub E (ZMod p) K (d + 1), bd E (ZMod p) (sigmaOp p g b) = sigmaOp p g c) ∧
    (∀ f ∈ ChainSub E (ZMod p) Kg d, bd E (ZMod p) f = 0 →
      ∃ b ∈ ChainSub E (ZMod p) Kg (d + 1), bd E (ZMod p) b = f)
  have hzero_above : ∀ d > N, ∀ c ∈ ChainSub E (ZMod p) K d, c = 0 := by
    intro d hd c hc
    ext L
    by_contra hne
    have hL : L ∈ c.support := Finsupp.mem_support_iff.mpr hne
    have h1 := hbdd L (hc L hL).1
    have h2 := (hc L hL).2
    omega
  have hstep : ∀ d, P (d + 1) → P d := by
    intro d ⟨hPt, hPs, _⟩
    refine ⟨?_, ?_, ?_⟩
    · -- Prove `P_τ d`
      intro c hc hbd
      rcases hAc d (tauOp p g c) (tauOp_mem_chainSub hKg hc) hbd with ⟨x, hx, hbdx⟩
      have hbd_sx : bd E (ZMod p) (sigmaOp p g x) = 0 := by
        rw [bd_sigmaOp, hbdx, sigmaOp_tauOp hp hgp]
      rcases hPs x hx hbd_sx with ⟨y, hy, hbdsy⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = tauOp p g c := by
        simp [x', hbdx, bd_comp_bd]
      have hsx' : sigmaOp p g x' = 0 := by
        simp [x', ← bd_sigmaOp, hbdsy]
      rcases ker_sigma_decomp hgp hKg hx'_mem hsx' with ⟨f, hf, b, hb, hx'_eq⟩
      have hrel : bd E (ZMod p) f = tauOp p g (c - bd E (ZMod p) b) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_tauOp] at this
        rw [map_sub, eq_sub_iff_add_eq]
        exact this.symm
      have hbdf_mem : bd E (ZMod p) f ∈ ChainSub E (ZMod p) Kg d := bd_mem_chainSub hKg_sub hf
      have hbdf0 : bd E (ZMod p) f = 0 := fixed_eq_zero_of_eq_tau hbdf_mem hrel
      rw [hbdf0, map_sub, eq_comm, sub_eq_zero] at hrel
      exact ⟨b, hb, by rw [bd_tauOp, hrel.symm]⟩
    · -- Prove `P_σ d`
      intro c hc hbd
      rcases hAc d (sigmaOp p g c) (sigmaOp_mem_chainSub hKg hc) hbd with ⟨x, hx, hbdx⟩
      have hbd_tx : bd E (ZMod p) (tauOp p g x) = 0 := by
        rw [bd_tauOp, hbdx, tauOp_sigmaOp hp hgp]
      rcases hPt x hx hbd_tx with ⟨y, hy, hbdty⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = sigmaOp p g c := by
        simp [x', hbdx, bd_comp_bd]
      have htx' : tauOp p g x' = 0 := by
        simp [x', ← bd_tauOp, hbdty]
      rcases ker_tau_decomp hgp hKg hx'_mem htx' with ⟨f, hf, b, hb, hx'_eq⟩
      have hrel : bd E (ZMod p) f = sigmaOp p g (c - bd E (ZMod p) b) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_sigmaOp] at this
        rw [map_sub, eq_sub_iff_add_eq]
        exact this.symm
      have hbdf_mem : bd E (ZMod p) f ∈ ChainSub E (ZMod p) Kg d := bd_mem_chainSub hKg_sub hf
      have hbdf0 : bd E (ZMod p) f = 0 := fixed_eq_zero_of_eq_sigma hbdf_mem hrel
      rw [hbdf0, map_sub, eq_comm, sub_eq_zero] at hrel
      exact ⟨b, hb, by rw [bd_sigmaOp, hrel.symm]⟩
    · -- Prove `P_fix d`
      intro f hf hbd
      have hfK : f ∈ ChainSub E (ZMod p) K d := fun L hL => ⟨(hf L hL).1.1, (hf L hL).2⟩
      rcases hAc d f hfK hbd with ⟨x, hx, hbdx⟩
      have htf : tauOp p g f = 0 := by
        ext L
        by_cases hfix : actList g L = L
        · exact tauOp_apply_fixed f hfix
        · have h1 : f L = 0 := Finsupp.notMem_support_iff.mp fun hL => hfix (hf L hL).1.2
          have h2 : f (actList g⁻¹ L) = 0 := Finsupp.notMem_support_iff.mp fun hL => by
            apply hfix
            have := congrArg (actList g) (hf (actList g⁻¹ L) hL).1.2
            rwa [actList_inv_right] at this
          simp [tauOp, actOp_apply, h1, h2]
      have hbd_tx : bd E (ZMod p) (tauOp p g x) = 0 := by
        rw [bd_tauOp, hbdx, htf]
      rcases hPt x hx hbd_tx with ⟨y, hy, hbdty⟩
      let x' := x - bd E (ZMod p) y
      have hx'_mem : x' ∈ ChainSub E (ZMod p) K (d + 1) :=
        Submodule.sub_mem _ hx (bd_mem_chainSub hK hy)
      have hbdx' : bd E (ZMod p) x' = f := by simp [x', hbdx, bd_comp_bd]
      have htx' : tauOp p g x' = 0 := by simp [x', ← bd_tauOp, hbdty]
      rcases ker_tau_decomp hgp hKg hx'_mem htx' with ⟨b, hb, u, hu, hx'_eq⟩
      have hrel : f - bd E (ZMod p) b = sigmaOp p g (bd E (ZMod p) u) := by
        have := congrArg (bd E (ZMod p)) hx'_eq
        rw [hbdx', map_add, bd_sigmaOp] at this
        exact sub_eq_of_eq_add' this
      have hdiff_mem : f - bd E (ZMod p) b ∈ ChainSub E (ZMod p) Kg d :=
        Submodule.sub_mem _ hf (bd_mem_chainSub hKg_sub hb)
      have hdiff0 : f - bd E (ZMod p) b = 0 := fixed_eq_zero_of_eq_sigma hdiff_mem hrel
      exact ⟨b, hb, (sub_eq_zero.mp hdiff0).symm⟩
  have hP_above : ∀ d > N, P d := by
    intro d hd
    refine ⟨?_, ?_, ?_⟩
    · intro c hc _; rw [hzero_above d hd c hc]; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro c hc _; rw [hzero_above d hd c hc]; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro f hf _
      have hfK : f ∈ ChainSub E (ZMod p) K d := fun L hL => ⟨(hf L hL).1.1, (hf L hL).2⟩
      rw [hzero_above d hd f hfK]; exact ⟨0, Submodule.zero_mem _, by simp⟩
  have hP_all : ∀ k, k ≤ N + 1 → P (N + 1 - k) := by
    intro k
    induction k with
    | zero => intro _; exact hP_above (N + 1) (by omega)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have heq : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
      rw [heq] at hprev
      exact hstep _ hprev
  intro d f hf hbd
  by_cases hd : d ≤ N + 1
  · have hPd := hP_all (N + 1 - d) (by omega)
    have heq : N + 1 - (N + 1 - d) = d := by omega
    rw [heq] at hPd
    exact hPd.2.2 f hf hbd
  · exact (hP_above d (by omega)).2.2 f hf hbd

/-- Iterate `𝔽_p`-Smith Theory over a list of commuting order-`p` permutations. -/
lemma acyclic_fixed_list {p : ℕ} [Fact p.Prime] {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (gs : List (Equiv.Perm E))
    (hgp : ∀ g ∈ gs, g ^ p = 1)
    (hcomm : ∀ g ∈ gs, ∀ h ∈ gs, g * h = h * g)
    (hKg : ∀ g ∈ gs, ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hAc : Acyclic (ZMod p) K) :
    Acyclic (ZMod p) { L ∈ K | ∀ g ∈ gs, actList g L = L } := by
  induction gs generalizing K with
  | nil =>
    have : { L ∈ K | ∀ g ∈ ([] : List (Equiv.Perm E)), actList g L = L } = K := by ext L; simp
    rw [this]; exact hAc
  | cons g gs' ih =>
    let K₁ := { L ∈ K | actList g L = L }
    have hK₁_sub : IsSubcomplex K₁ := by
      intro L hL i hi
      exact ⟨hK L hL.1 i hi, by rw [← actList_eraseIdx, hL.2]⟩
    have hK₁_bdd : ∀ L ∈ K₁, L.length ≤ N := fun L hL => hbdd L hL.1
    have hK₁_ac : Acyclic (ZMod p) K₁ :=
      acyclic_fixed_of_order_p hK hbdd (hgp g (by simp)) (hKg g (by simp)) hAc
    have hK₁_inv : ∀ h ∈ gs', ∀ L, L ∈ K₁ ↔ actList h L ∈ K₁ := by
      intro h hh L
      have hcgh : g * h = h * g := hcomm g (by simp) h (by simp [hh])
      have hK_h := hKg h (by simp [hh]) L
      simp only [K₁]
      constructor
      · rintro ⟨hLK, hfix⟩
        refine ⟨hK_h.mp hLK, ?_⟩
        rw [← actList_mul, hcgh, actList_mul, hfix]
      · rintro ⟨hLK, hfix⟩
        refine ⟨hK_h.mpr hLK, ?_⟩
        rw [← actList_mul, hcgh, actList_mul] at hfix
        exact actList_injective h hfix
    have hres := ih hK₁_sub hK₁_bdd
      (fun h hh => hgp h (by simp [hh]))
      (fun h₁ hh₁ h₂ hh₂ => hcomm h₁ (by simp [hh₁]) h₂ (by simp [hh₂]))
      hK₁_inv hK₁_ac
    have heq : { L ∈ K₁ | ∀ h ∈ gs', actList h L = L } =
        { L ∈ K | ∀ h ∈ g :: gs', actList h L = L } := by
      ext L
      simp only [K₁, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun h hh => by rcases hh with rfl | hh'; exacts [h2, h3 h hh']⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 g (Or.inl rfl)⟩, fun h hh => h2 h (Or.inr hh)⟩
    rwa [heq] at hres

end SmithTheory

/-! ### Part 5: Universal-coefficients rank lifting (`ZMod p`-acyclic ⇒ `ℚ`-acyclic) -/

section RankLifting

/-- **Integer-matrix rank inequality**: for any prime `p` and integer matrix `M`,
`rank_{ZMod p}(M mod p) ≤ rank_ℚ(M)`. -/
lemma finrank_range_zmod_le_rat {α β : Type*} [Fintype α] [Fintype β]
    {p : ℕ} [Fact p.Prime] (M : Matrix α β ℤ) :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.castRingHom (ZMod p))).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range (M.map (Int.castRingHom ℚ)).mulVecLin) := by
  let Mp : Matrix α β (ZMod p) := M.map (Int.castRingHom (ZMod p))
  let Mq : Matrix α β ℚ := M.map (Int.castRingHom ℚ)
  let cols_p : β → (α → ZMod p) := fun j => Mp.col j
  let cols_q : β → (α → ℚ) := fun j => Mq.col j
  have hspan_p : LinearMap.range Mp.mulVecLin = Submodule.span (ZMod p) (Set.range cols_p) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul (ZMod p) (cols_p j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_p, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul (ZMod p) (cols_p j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_p, Matrix.col_apply, mul_comm]
  have hspan_q : LinearMap.range Mq.mulVecLin = Submodule.span ℚ (Set.range cols_q) := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ (cols_q j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_q, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => c j, ?_⟩
      ext i
      rw [Finsupp.sum_fintype _ _ (fun j => zero_smul ℚ (cols_q j))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        cols_q, Matrix.col_apply, mul_comm]
  -- Extract a basis of `range Mp.mulVecLin` from a subset `s ⊆ Set.range cols_p`
  rcases exists_linearIndependent (ZMod p) (Set.range cols_p) with ⟨s, hs_sub, hs_span, hs_li⟩
  -- Pick preimages `idx : s → β` with `cols_p (idx x) = x.1`
  have hpre : ∀ x : s, ∃ j : β, cols_p j = x.1 := fun x => hs_sub x.2
  choose idx hidx using hpre
  have hli_p : LinearIndependent (ZMod p) (fun x : s => cols_p (idx x)) := by
    have heq : (fun x : s => cols_p (idx x)) = (fun x : s => (x : α → ZMod p)) :=
      funext hidx
    rw [heq]; exact hs_li
  have hfin_s : Finite s := Set.finite_coe_iff.mpr (Set.toFinite s)
  let : Fintype s := Fintype.ofFinite s
  -- Prove the same columns are `ℚ`-linearly independent
  have hli_q : LinearIndependent ℚ (fun x : s => cols_q (idx x)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨x₀, hqx₀⟩
    -- Clear denominators
    let D : ℤ := ∏ x : s, ((q x).den : ℤ)
    have hD_pos : 0 < D := Finset.prod_pos fun x _ => Int.natCast_pos.mpr (q x).pos
    let c : s → ℤ := fun x => (q x).num * (∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ))
    have hc_cast : ∀ x : s, (c x : ℚ) = (D : ℚ) * q x := by
      intro x
      have hD_split : D = ((q x).den : ℤ) * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ) := by
        dsimp only [D]
        rw [← Finset.mul_prod_erase Finset.univ (fun y : s => ((q y).den : ℤ)) (Finset.mem_univ x)]
      rw [hD_split]
      push_cast [c]
      have hden_ne : ((q x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q x).den_nz
      have hmul : ((q x).den : ℚ) * q x = ((q x).num : ℚ) := by
        have hqx := Rat.num_div_den (q x)
        calc ((q x).den : ℚ) * q x
            = ((q x).den : ℚ) * (((q x).num : ℚ) / ((q x).den : ℚ)) := by rw [hqx]
          _ = ((q x).num : ℚ) := mul_div_cancel₀ _ hden_ne
      calc ((q x).num : ℚ) * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ)
          = ((q x).den : ℚ) * q x * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ) := by rw [hmul]
        _ = ((q x).den : ℚ) * (∏ y ∈ Finset.univ.erase x, ((q y).den : ℚ)) * q x := by ring
    have hcx₀_ne : c x₀ ≠ 0 := by
      intro h0
      have h1 := hc_cast x₀
      rw [h0, Int.cast_zero] at h1
      have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hD_pos)
      exact (mul_ne_zero hD_ne hqx₀) h1.symm
    have hsum_int : ∀ i : α, ∑ x : s, c x * M i (idx x) = 0 := by
      intro i
      have hqi := congrFun hq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols_q,
        Matrix.col_apply, Mq, Matrix.map_apply, Int.coe_castRingHom] at hqi
      have hmulD : ∑ x : s, ((D : ℚ) * q x) * (M i (idx x) : ℚ) = 0 := by
        calc ∑ x : s, ((D : ℚ) * q x) * (M i (idx x) : ℚ)
            = (D : ℚ) * ∑ x : s, q x * (M i (idx x) : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = 0 := by rw [hqi, mul_zero]
      have hcast : ((∑ x : s, c x * M i (idx x) : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [hc_cast] using hmulD
      exact Int.cast_eq_zero.mp hcast
    -- Divide out `g = gcd_x |c x|` to get primitive integer coefficients
    let g : ℕ := Finset.univ.gcd (fun x : s => (c x).natAbs)
    have hg_pos : 0 < g := by
      rw [Nat.pos_iff_ne_zero]
      intro hg0
      have hdvd : (c x₀).natAbs = 0 :=
        Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ x₀))
      exact hcx₀_ne (Int.natAbs_eq_zero.mp hdvd)
    let c' : s → ℤ := fun x => c x / (g : ℤ)
    have hc_eq_g : ∀ x : s, c x = (g : ℤ) * c' x := by
      intro x
      have hdvd_nat : g ∣ (c x).natAbs := Finset.gcd_dvd (Finset.mem_univ x)
      have hdvd : (g : ℤ) ∣ c x := Int.natCast_dvd.mpr hdvd_nat
      exact (Int.mul_ediv_cancel' hdvd).symm
    have hsum_prim : ∀ i : α, ∑ x : s, c' x * M i (idx x) = 0 := by
      intro i
      have h1 := hsum_int i
      have h2 : (g : ℤ) * ∑ x : s, c' x * M i (idx x) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ x : s, (g : ℤ) * (c' x * M i (idx x))
            = ∑ x : s, c x * M i (idx x) := by
              refine Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ← hc_eq_g]
          _ = 0 := h1
      exact (mul_eq_zero.mp h2).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hg_pos))
    -- Not all `c' x` are divisible by `p`
    have hex_not_dvd : ∃ x : s, ¬ ((p : ℤ) ∣ c' x) := by
      by_contra hall
      push Not at hall
      have hp_dvd_all : ∀ x ∈ (Finset.univ : Finset s), g * p ∣ (c x).natAbs := by
        intro x _
        have h1 : (p : ℤ) ∣ c' x := hall x
        have h2 : ((g * p : ℕ) : ℤ) ∣ c x := by
          rw [hc_eq_g x, Nat.cast_mul]
          exact mul_dvd_mul_left (g : ℤ) h1
        exact Int.natCast_dvd.mp h2
      have hgp_dvd : g * p ∣ g := Finset.dvd_gcd hp_dvd_all
      have hle : g * p ≤ g := Nat.le_of_dvd hg_pos hgp_dvd
      have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
      nlinarith
    rcases hex_not_dvd with ⟨x₁, hx₁_ndvd⟩
    have hmod_zero : ∑ x : s, (c' x : ZMod p) • cols_p (idx x) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols_p,
        Matrix.col_apply, Mp, Matrix.map_apply, Int.coe_castRingHom]
      have hcast := congrArg (Int.cast : ℤ → ZMod p) (hsum_prim i)
      simpa using hcast
    have hcoeff_zero := (Fintype.linearIndependent_iff.mp hli_p) (fun x => (c' x : ZMod p)) hmod_zero x₁
    exact hx₁_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (c' x₁) p).mp hcoeff_zero)
  -- Compare cardinalities / finranks
  have hrank_p : Module.finrank (ZMod p) (LinearMap.range Mp.mulVecLin) = Fintype.card s := by
    rw [hspan_p, ← hs_span]
    have h1 := Module.finrank_eq_card_basis (Module.Basis.span hs_li)
    have hr : Set.range (Subtype.val : s → α → ZMod p) = s := Subtype.range_coe
    rw [hr] at h1
    exact h1
  have hrank_q : Fintype.card s ≤ Module.finrank ℚ (LinearMap.range Mq.mulVecLin) := by
    have hle : Submodule.span ℚ (Set.range (fun x : s => cols_q (idx x))) ≤
        LinearMap.range Mq.mulVecLin := by
      rw [hspan_q]
      refine Submodule.span_mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨idx x, rfl⟩
    have hcard_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun x : s => cols_q (idx x)))) =
        Fintype.card s :=
      Module.finrank_eq_card_basis (Module.Basis.span hli_q)
    rw [← hcard_eq]
    exact Submodule.finrank_mono hle
  exact hrank_p.le.trans hrank_q

/-- Integer boundary matrix between finite degree-`d` and degree-`(d + 1)` simplex sets. -/
noncomputable def bdMat {E : Type*} (S₀ S₁ : Finset (List (Finset E))) :
    Matrix S₀ S₁ ℤ :=
  fun L₀ L₁ => (bdList (R := ℤ) L₁.1) L₀.1

/-- Boundary linear map `(S₁ → R) →ₗ[R] (S₀ → R)` induced by `bdMat`. -/
noncomputable def bdLin {E : Type*} (R : Type*) [CommRing R]
    (S₀ S₁ : Finset (List (Finset E))) :
    (S₁ → R) →ₗ[R] (S₀ → R) :=
  ((bdMat S₀ S₁).map (Int.castRingHom R)).mulVecLin

lemma bdList_cast {E R : Type*} [CommRing R] (L M : List (Finset E)) :
    ((bdList (R := ℤ) L M : ℤ) : R) = bdList (R := R) L M := by
  simp only [bdList, Finsupp.finsetSum_apply, Finsupp.single_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Converting a vector `v : S → R` into a `ChainSub` element. -/
noncomputable def vecToChain {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) (v : S → R) : List (Finset E) →₀ R :=
  ∑ L : S, Finsupp.single L.1 (v L)

lemma vecToChain_apply {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) (v : S → R) (L : List (Finset E)) :
    vecToChain S v L = if h : L ∈ S then v ⟨L, h⟩ else 0 := by
  simp only [vecToChain, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨L, h⟩ : S)]
    · simp
    · intro M _ hne
      rw [if_neg]; intro hEq; exact hne (Subtype.ext hEq)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun M _ => ?_
    rw [if_neg]; intro hEq; exact h (hEq ▸ M.2)

lemma vecToChain_mem_chainSub {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} {d : ℕ} {S : Finset (List (Finset E))}
    (hS : ∀ L, L ∈ S ↔ L ∈ K ∧ L.length = d) (v : S → R) :
    vecToChain S v ∈ ChainSub E R K d := by
  intro L hL
  rw [Finsupp.mem_support_iff, vecToChain_apply] at hL
  by_cases h : L ∈ S
  · exact (hS L).mp h
  · simp [h] at hL

lemma vecToChain_bd {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K) {d : ℕ}
    {S₀ S₁ : Finset (List (Finset E))}
    (hS₀ : ∀ L, L ∈ S₀ ↔ L ∈ K ∧ L.length = d)
    (hS₁ : ∀ L, L ∈ S₁ ↔ L ∈ K ∧ L.length = d + 1)
    (v : S₁ → R) :
    bd E R (vecToChain S₁ v) = vecToChain S₀ (bdLin R S₀ S₁ v) := by
  have hmem : bd E R (vecToChain S₁ v) ∈ ChainSub E R K d :=
    bd_mem_chainSub hK (vecToChain_mem_chainSub hS₁ v)
  ext L
  rw [vecToChain_apply]
  split_ifs with hL
  · simp only [vecToChain, map_sum, bd_single, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, bdLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, bdMat]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [bdList_cast, mul_comm]
  · exact Finsupp.notMem_support_iff.mp fun hsupp => hL ((hS₀ L).mpr (hmem L hsupp))

lemma chain_eq_vecToChain {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} {d : ℕ} {S : Finset (List (Finset E))}
    (hS : ∀ L, L ∈ S ↔ L ∈ K ∧ L.length = d)
    {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K d) :
    vecToChain S (fun L : S => c L.1) = c := by
  ext L
  rw [vecToChain_apply]
  split_ifs with hL
  · rfl
  · symm; exact Finsupp.notMem_support_iff.mp fun hsupp => hL ((hS L).mpr (hc L hsupp))

lemma vecToChain_injective {E R : Type*} [CommRing R]
    (S : Finset (List (Finset E))) : Function.Injective (vecToChain (R := R) S) := by
  intro v₁ v₂ h
  ext L
  have := congrArg (fun c : List (Finset E) →₀ R => c L.1) h
  simpa [vecToChain_apply, L.2] using this

lemma bdLin_comp_eq_zero {E R : Type*} [CommRing R]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d) (d : ℕ) :
    (bdLin R (Sd d) (Sd (d + 1))).comp (bdLin R (Sd (d + 1)) (Sd (d + 2))) = 0 := by
  apply LinearMap.ext
  intro v
  ext L
  have h1 : vecToChain (Sd d) (bdLin R (Sd d) (Sd (d + 1)) (bdLin R (Sd (d + 1)) (Sd (d + 2)) v)) = 0 := by
    rw [← vecToChain_bd hK (hSd d) (hSd (d + 1)),
        ← vecToChain_bd hK (hSd (d + 1)) (hSd (d + 2)), bd_comp_bd]
  have h0 : vecToChain (Sd d) (0 : Sd d → R) = 0 := by simp [vecToChain]
  have h2 := vecToChain_injective (Sd d) (h1.trans h0.symm)
  simpa using congrFun h2 L

/-- **Exactness over `ℚ` from `ZMod p`-acyclicity** for a finite bounded subcomplex `K`. -/
lemma exact_rat_of_acyclic_zmod {E : Type*} {p : ℕ} [Fact p.Prime]
    {K : Set (List (Finset E))} (hK : IsSubcomplex K)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (hAc : Acyclic (ZMod p) K) :
    LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤ ∧
    ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
  -- First translate `hAc` to exactness of `bdLin (ZMod p)`
  have hsurj_p : LinearMap.range (bdLin (ZMod p) (Sd 0) (Sd 1)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_mem := vecToChain_mem_chainSub (hSd 0) v
    rcases hAc 0 (vecToChain (Sd 0) v) hv_mem (bd_eq_zero_of_deg_zero hv_mem) with ⟨b, hb, hbdb⟩
    refine ⟨fun L : Sd 1 => b L.1, ?_⟩
    apply vecToChain_injective (Sd 0)
    rw [← vecToChain_bd hK (hSd 0) (hSd 1), chain_eq_vecToChain (hSd 1) hb, hbdb]
  have hexact_p : ∀ d : ℕ,
      LinearMap.range (bdLin (ZMod p) (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin (ZMod p) (Sd d) (Sd (d + 1))) := by
    intro d
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomp := bdLin_comp_eq_zero (R := ZMod p) hK Sd hSd d
      exact congrFun (congrArg DFunLike.coe hcomp) w
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv_mem := vecToChain_mem_chainSub (hSd (d + 1)) v
      have hbdv : bd E (ZMod p) (vecToChain (Sd (d + 1)) v) = 0 := by
        rw [vecToChain_bd hK (hSd d) (hSd (d + 1)), hv]
        simp [vecToChain]
      rcases hAc (d + 1) (vecToChain (Sd (d + 1)) v) hv_mem hbdv with ⟨b, hb, hbdb⟩
      refine ⟨fun L : Sd (d + 2) => b L.1, ?_⟩
      apply vecToChain_injective (Sd (d + 1))
      rw [← vecToChain_bd hK (hSd (d + 1)) (hSd (d + 2)), chain_eq_vecToChain (hSd (d + 2)) hb, hbdb]
  -- Lift `d = 0` surjectivity to `ℚ`
  have hsurj_q : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤ := by
    have hrk_p : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd 0) (Sd 1))) =
        Fintype.card (Sd 0) := by
      rw [hsurj_p, finrank_top, Module.finrank_pi]
    have hle1 : Fintype.card (Sd 0) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd 0) (Sd 1))) := by
      rw [← hrk_p]
      exact finrank_range_zmod_le_rat (bdMat (Sd 0) (Sd 1))
    have hle2 : Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd 0) (Sd 1))) ≤
        Module.finrank ℚ (Sd 0 → ℚ) := Submodule.finrank_le _
    rw [Module.finrank_pi] at hle2
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega)
  -- Lift `d + 1` exactness to `ℚ`
  have hexact_q : ∀ d : ℕ,
      LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
    intro d
    have hsub : LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) ≤
        LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1))) := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrFun (congrArg DFunLike.coe (bdLin_comp_eq_zero (R := ℚ) hK Sd hSd d)) w
    have hrn_p := LinearMap.finrank_range_add_finrank_ker (bdLin (ZMod p) (Sd d) (Sd (d + 1)))
    rw [← hexact_p d, Module.finrank_pi] at hrn_p
    have hrn_q := LinearMap.finrank_range_add_finrank_ker (bdLin ℚ (Sd d) (Sd (d + 1)))
    rw [Module.finrank_pi] at hrn_q
    have hle_d : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd d) (Sd (d + 1)))) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd d) (Sd (d + 1)))) :=
      finrank_range_zmod_le_rat (p := p) (bdMat (Sd d) (Sd (d + 1)))
    have hle_d1 : Module.finrank (ZMod p) (LinearMap.range (bdLin (ZMod p) (Sd (d + 1)) (Sd (d + 2)))) ≤
        Module.finrank ℚ (LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2)))) :=
      finrank_range_zmod_le_rat (p := p) (bdMat (Sd (d + 1)) (Sd (d + 2)))
    have hmono := Submodule.finrank_mono hsub
    exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  exact ⟨hsurj_q, hexact_q⟩

end RankLifting

/-! ### Part 6: Trace additivity and the Hopf Trace Formula over `ℚ` -/

section HopfTrace

/-- Trace on a direct product `A × B` equals the sum of the diagonal block traces. -/
lemma trace_prod_eq {k A B : Type*} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (Φ : A × B →ₗ[k] A × B) :
    LinearMap.trace k (A × B) Φ =
      LinearMap.trace k A ((LinearMap.fst k A B).comp (Φ.comp (LinearMap.inl k A B))) +
      LinearMap.trace k B ((LinearMap.snd k A B).comp (Φ.comp (LinearMap.inr k A B))) := by
  let bA := Module.finBasis k A
  let bB := Module.finBasis k B
  let bAB := bA.prod bB
  rw [LinearMap.trace_eq_matrix_trace k bAB,
      LinearMap.trace_eq_matrix_trace k bA,
      LinearMap.trace_eq_matrix_trace k bB]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.toMatrix_apply, bAB]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [LinearMap.toMatrix_apply, bAB]

/-- **Trace additivity on a short exact sequence**: if `f ∘ φ = ψ ∘ f`, then
`Tr(φ) = Tr(φ|_{ker f}) + Tr(ψ|_{range f})`. -/
lemma trace_eq_trace_ker_add_trace_range {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (φ : V →ₗ[k] V) (ψ : W →ₗ[k] W)
    (hcomm : f.comp φ = ψ.comp f) :
    LinearMap.trace k V φ =
      LinearMap.trace k (LinearMap.ker f)
        (φ.restrict (p := LinearMap.ker f) fun x hx => by
          rw [LinearMap.mem_ker] at hx ⊢
          have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
          simp only [LinearMap.comp_apply] at h
          rw [h, hx, map_zero]) +
      LinearMap.trace k (LinearMap.range f)
        (ψ.restrict (p := LinearMap.range f) fun y hy => by
          rcases hy with ⟨x, rfl⟩
          refine ⟨φ x, ?_⟩
          have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
          simpa using h) := by
  let K := LinearMap.ker f
  let I := LinearMap.range f
  have hφK : ∀ x ∈ K, φ x ∈ K := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun g : V →ₗ[k] W => g x) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
  have hψI : ∀ y ∈ I, ψ y ∈ I := fun y hy => by
    rcases hy with ⟨x, rfl⟩
    exact ⟨φ x, congrArg (fun g : V →ₗ[k] W => g x) hcomm⟩
  rcases Submodule.exists_isCompl K with ⟨U, hKU⟩
  -- Equivalence `eU : U ≃ₗ[k] I` via `f`
  let fU : U →ₗ[k] I := f.restrict (p := U) (q := I) fun u _ => ⟨u, rfl⟩
  have hfU_inj : Function.Injective fU := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hfu : f u.1 = 0 := congrArg Subtype.val hu
    have huK : u.1 ∈ K := hfu
    have hu0 : u.1 ∈ K ⊓ U := ⟨huK, u.2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  have hfU_surj : Function.Surjective fU := by
    intro y
    rcases y.2 with ⟨v, hv⟩
    have hv_top : v ∈ K ⊔ U := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, u, hu, rfl⟩
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    have hfa : f a = 0 := ha
    change f u = y.1
    rw [← hv, map_add, hfa, zero_add]
  let eU : U ≃ₗ[k] I := LinearEquiv.ofBijective fU ⟨hfU_inj, hfU_surj⟩
  -- Equivalence `eKU : (K × U) ≃ₗ[k] V` and `eTot : V ≃ₗ[k] (K × I)`
  let eKU : (K × U) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl K U hKU
  have heKU : ∀ x : K × U, eKU x = x.1.1 + x.2.1 := fun _ => rfl
  let eTot : V ≃ₗ[k] (K × I) := eKU.symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl k K) eU)
  let Φ : K × I →ₗ[k] K × I := eTot.conj φ
  have hconj : LinearMap.trace k V φ = LinearMap.trace k (K × I) Φ :=
    (LinearMap.trace_conj' φ eTot).symm
  rw [hconj, trace_prod_eq Φ]
  congr 1
  · congr 1
    ext ⟨a, ha⟩
    have he1 : eTot.symm (⟨a, ha⟩, 0) = a := by
      simp [eTot, heKU]
    have he2 : eTot (φ a) = (⟨φ a, hφK a ha⟩, 0) := by
      apply eTot.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      simp [eTot, heKU]
    change (eTot (φ (eTot.symm (⟨a, ha⟩, 0)))).1.1 = φ a
    rw [he1, he2]
  · congr 1
    ext ⟨y, hy⟩
    let u : U := eU.symm ⟨y, hy⟩
    have hfu : f u.1 = y := congrArg Subtype.val (eU.apply_symm_apply ⟨y, hy⟩)
    have he1 : eTot.symm (0, ⟨y, hy⟩) = u.1 := by
      simp [eTot, u, heKU]
    have he2_snd : (eTot (φ u.1)).2.1 = f (φ u.1) := by
      -- For any `v`, `eTot v = (kPart, eU uPart)` with `v = kPart + uPart`, so `f v = f uPart`
      set p := eTot (φ u.1)
      have hv : φ u.1 = eTot.symm p := (eTot.symm_apply_apply (φ u.1)).symm
      have hv_eq : φ u.1 = p.1.1 + (eU.symm p.2).1 := by
        simpa [eTot, heKU] using hv
      rw [hv_eq, map_add]
      have hfk : f p.1.1 = 0 := p.1.2
      rw [hfk, zero_add]
      exact (congrArg Subtype.val (eU.apply_symm_apply p.2)).symm
    change (eTot (φ (eTot.symm (0, ⟨y, hy⟩)))).2.1 = ψ y
    rw [he1, he2_snd]
    have h := congrArg (fun g : V →ₗ[k] W => g u.1) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hfu]

/-- Permutation operator on `S → ℚ` induced by `g : Equiv.Perm E` preserving `S`. -/
noncomputable def permLin {E : Type*} (g : Equiv.Perm E)
    (S : Finset (List (Finset E))) (hS : ∀ L, L ∈ S ↔ actList g L ∈ S) :
    (S → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun v L := v ⟨actList g⁻¹ L.1, (hS _).mpr (by rw [actList_inv_right]; exact L.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma trace_permLin {E : Type*} (g : Equiv.Perm E)
    (S : Finset (List (Finset E))) (hS : ∀ L, L ∈ S ↔ actList g L ∈ S) :
    LinearMap.trace ℚ (S → ℚ) (permLin g S hS) =
      ((S.filter (fun L => actList g L = L)).card : ℚ) := by
  let b := Pi.basisFun ℚ S
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  simp only [b, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, permLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_coe_sort S (fun L => if actList g L = L then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hiff : (⟨actList g⁻¹ L.1, (hS _).mpr (by rw [actList_inv_right]; exact L.2)⟩ : S) = L ↔
      actList g L.1 = L.1 := by
    constructor
    · intro h
      have h1 := congrArg (actList g) (congrArg Subtype.val h)
      rw [actList_inv_right] at h1
      exact h1.symm
    · intro h
      apply Subtype.ext
      have h1 := congrArg (actList g⁻¹) h
      rw [actList_inv_left] at h1
      exact h1.symm
  by_cases hfix : actList g L.1 = L.1
  · simp [hiff.mpr hfix, hfix]
  · simp [show ¬ ((⟨actList g⁻¹ L.1, _⟩ : S) = L) from mt hiff.mp hfix, hfix]

lemma bdLin_permLin_comm {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) (g : Equiv.Perm E)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d) (d : ℕ) :
    (bdLin ℚ (Sd d) (Sd (d + 1))).comp (permLin g (Sd (d + 1)) (hSd_g (d + 1))) =
      (permLin g (Sd d) (hSd_g d)).comp (bdLin ℚ (Sd d) (Sd (d + 1))) := by
  apply LinearMap.ext
  intro v
  ext L
  have hvec : ∀ (k : ℕ) (w : Sd k → ℚ),
      vecToChain (Sd k) (permLin g (Sd k) (hSd_g k) w) =
      actOp ℚ g (vecToChain (Sd k) w) := by
    intro k w
    ext M
    rw [vecToChain_apply, actOp_apply, vecToChain_apply]
    by_cases hM : M ∈ Sd k
    · have hM' : actList g⁻¹ M ∈ Sd k := (hSd_g k _).mpr (by rw [actList_inv_right]; exact hM)
      simp [hM, hM', permLin]
    · have hM' : actList g⁻¹ M ∉ Sd k := fun h =>
        hM (by have := (hSd_g k _).mp h; rwa [actList_inv_right] at this)
      simp [hM, hM']
  have h1 : vecToChain (Sd d)
      (bdLin ℚ (Sd d) (Sd (d + 1)) (permLin g (Sd (d + 1)) (hSd_g (d + 1)) v)) =
      vecToChain (Sd d) (permLin g (Sd d) (hSd_g d) (bdLin ℚ (Sd d) (Sd (d + 1)) v)) := by
    rw [← vecToChain_bd hK (hSd d) (hSd (d + 1)), hvec (d + 1), bd_actOp,
        vecToChain_bd hK (hSd d) (hSd (d + 1)), ← hvec d]
  exact congrFun (vecToChain_injective (Sd d) h1) L

/-- **Hopf Trace Contradiction**: a finite bounded `ℚ`-exact subcomplex `K` with `[] ∈ K`
cannot admit an automorphism `g` with no fixed chains of length `d ≥ 1`. -/
lemma hopf_trace_contradiction {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) (hnil : [] ∈ K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hfree : ∀ L ∈ K, L ≠ [] → actList g L ≠ L)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    False := by
  have hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d := fun d L => by
    rw [hSd, hSd, actList_length, hKg]
  let T : ∀ d, (Sd d → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => permLin g (Sd d) (hSd_g d)
  let bd_q : ∀ d, (Sd (d + 1) → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => bdLin ℚ (Sd d) (Sd (d + 1))
  have hcomm : ∀ d, (bd_q d).comp (T (d + 1)) = (T d).comp (bd_q d) :=
    fun d => bdLin_permLin_comm hK g Sd hSd hSd_g d
  -- Compute `trace (T 0) = 1` and `trace (T (d + 1)) = 0`
  have htr0 : LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) = 1 := by
    rw [trace_permLin]
    have hfilt : (Sd 0).filter (fun L => actList g L = L) = {[]} := by
      ext L
      simp only [Finset.mem_filter, hSd, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hlen⟩, _⟩; exact List.eq_nil_of_length_eq_zero hlen
      · rintro rfl; exact ⟨⟨hnil, rfl⟩, rfl⟩
    rw [hfilt]; simp
  have htr_succ : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 1) → ℚ) (T (d + 1)) = 0 := by
    intro d
    rw [trace_permLin]
    have hfilt : (Sd (d + 1)).filter (fun L => actList g L = L) = ∅ := by
      ext L
      simp only [Finset.mem_filter, hSd, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hLK, hlen⟩ hfix
      have hne : L ≠ [] := by intro h; subst h; simp at hlen
      exact hfree L hLK hne hfix
    rw [hfilt]; simp
  -- Define `trKer d = trace (T (d + 1)|_{ker (bd_q d)})` for `d : ℕ`
  let trKer : ℕ → ℚ := fun d =>
    LinearMap.trace ℚ (LinearMap.ker (bd_q d))
      ((T (d + 1)).restrict (p := LinearMap.ker (bd_q d)) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := congrArg (fun f => f x) (hcomm d)
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero])
  -- Relate `trace (T (d + 1))` to `trKer`
  have htr_step0 : LinearMap.trace ℚ (Sd 1 → ℚ) (T 1) =
      trKer 0 + LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) := by
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q 0) (T 1) (T 0) (hcomm 0)
    rw [hadd]
    congr 1
    -- `range (bd_q 0) = ⊤`, so trace of `T 0` restricted to `range (bd_q 0)` equals `trace (T 0)`
    let e : (LinearMap.range (bd_q 0)) ≃ₗ[ℚ] (Sd 0 → ℚ) :=
      (LinearEquiv.ofEq _ _ hsurj).trans Submodule.topEquiv
    have hconj := LinearMap.trace_conj'
      ((T 0).restrict (p := LinearMap.range (bd_q 0)) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T 1 x, congrArg (fun f => f x) (hcomm 0)⟩) e
    rw [← hconj]
    congr 1
  have htr_step : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 2) → ℚ) (T (d + 2)) =
      trKer (d + 1) + trKer d := by
    intro d
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q (d + 1)) (T (d + 2)) (T (d + 1)) (hcomm (d + 1))
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q (d + 1))) ≃ₗ[ℚ] (LinearMap.ker (bd_q d)) :=
      LinearEquiv.ofEq _ _ (hexact d)
    have hconj := LinearMap.trace_conj'
      ((T (d + 1)).restrict (p := LinearMap.range (bd_q (d + 1))) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T (d + 2) x, congrArg (fun f => f x) (hcomm (d + 1))⟩) e
    rw [← hconj]
    congr 1
  -- By induction, `trKer d = (-1 : ℚ) ^ (d + 1)` for all `d`
  have htrKer_eq : ∀ d : ℕ, trKer d = (-1 : ℚ) ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      have h1 := htr_step0
      rw [htr_succ 0, htr0] at h1
      simp only [zero_add, pow_one]
      linarith
    | succ d ih =>
      have h1 := htr_step d
      rw [htr_succ (d + 1), ih] at h1
      rw [pow_succ]
      linarith
  -- For `d = N`, `Sd (N + 1) = ∅`, so `trKer N = 0`, contradicting `trKer N = (-1)^(N + 1)`
  have hSd_empty : Sd (N + 1) = ∅ := by
    ext L
    simp only [hSd, Finset.notMem_empty, iff_false, not_and]
    intro hLK hlen
    have := hbdd L hLK
    omega
  have hsubsing : Subsingleton (LinearMap.ker (bd_q N)) := by
    constructor
    intro a b
    apply Subtype.ext
    ext L
    exact ((Finset.eq_empty_iff_forall_notMem.mp hSd_empty L.1) L.2).elim
  have htrN_zero : trKer N = 0 := by
    dsimp only [trKer]
    have h0 : Module.finrank ℚ (LinearMap.ker (bd_q N)) = 0 := Module.finrank_zero_of_subsingleton
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ (LinearMap.ker (bd_q N)))]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have hcontra := htrKer_eq N
  rw [htrN_zero] at hcontra
  have hne : ((-1 : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hne hcontra.symm

end HopfTrace

/-! ### Part 7: Kahn-Saks-Sturtevant Prime-Power Theorem (1984) and Reduction -/

section KahnSaksSturtevant

/-- Unordered pairs of distinct vertices of `V`. -/
abbrev Edge (V : Type*) := { s : Sym2 V // ¬ s.IsDiag }

lemma card_edge_eq_choose_two (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (Edge V) = (Fintype.card V).choose 2 := by
  have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
  rw [← htop]
  have heq : (⊤ : SimpleGraph V).edgeFinset = Finset.univ.filter (fun s : Sym2 V => ¬ s.IsDiag) := by
    ext s
    simp
  rw [heq, Fintype.card_subtype]

/-- Build a simple graph on `V` from a finset of non-diagonal pairs `A : Finset (Edge V)`. -/
def graphOf {V : Type*} (A : Finset (Edge V)) : SimpleGraph V where
  Adj u v := ∃ h : ¬ s(u, v).IsDiag, (⟨s(u, v), h⟩ : Edge V) ∈ A
  symm := ⟨fun u v ⟨h, hmem⟩ => by
    have h' : ¬ s(v, u).IsDiag := by rwa [Sym2.eq_swap]
    refine ⟨h', ?_⟩
    have heq : (⟨s(v, u), h'⟩ : Edge V) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]⟩
  loopless := by
    refine ⟨fun u ⟨h, _⟩ => h (Sym2.mk_isDiag_iff.mpr rfl)⟩

lemma mem_edgeSet_graphOf {V : Type*} (A : Finset (Edge V)) (e : Edge V) :
    e.1 ∈ (graphOf A).edgeSet ↔ e ∈ A := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    change (graphOf A).Adj u v ↔ ⟨s(u, v), hs⟩ ∈ A
    exact ⟨fun ⟨_, hmem⟩ => hmem, fun hmem => ⟨hs, hmem⟩⟩

lemma graphOf_mono {V : Type*} {A B : Finset (Edge V)} (h : A ⊆ B) :
    graphOf A ≤ graphOf B :=
  fun _ _ ⟨hd, hmem⟩ => ⟨hd, h hmem⟩

lemma graphOf_empty {V : Type*} : graphOf (∅ : Finset (Edge V)) = ⊥ := by
  ext u v; simp [graphOf]

lemma graphOf_univ {V : Type*} [Fintype V] [DecidableEq V] :
    graphOf (Finset.univ : Finset (Edge V)) = ⊤ := by
  ext u v
  simp only [graphOf, SimpleGraph.top_adj]
  exact ⟨fun ⟨h, _⟩ => Sym2.mk_isDiag_iff.not.mp h,
    fun h => ⟨Sym2.mk_isDiag_iff.not.mpr h, Finset.mem_univ _⟩⟩

/-- Permutation of `Edge V` induced by a vertex permutation `σ : Equiv.Perm V`. -/
def edgePerm {V : Type*} (σ : Equiv.Perm V) : Equiv.Perm (Edge V) where
  toFun e := ⟨e.1.map σ, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
      exact fun h => hs (σ.injective h)⟩
  invFun e := ⟨e.1.map σ.symm, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
      exact fun h => hs (σ.symm.injective h)⟩
  left_inv e := by ext; simp [Sym2.map_map]
  right_inv e := by ext; simp [Sym2.map_map]

lemma edgePerm_one {V : Type*} : edgePerm (1 : Equiv.Perm V) = 1 := by
  ext ⟨s, hs⟩; simp [edgePerm]

lemma edgePerm_mul {V : Type*} (σ τ : Equiv.Perm V) :
    edgePerm (σ * τ) = edgePerm σ * edgePerm τ := by
  ext ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => simp [edgePerm]

lemma edgePerm_pow {V : Type*} (σ : Equiv.Perm V) (n : ℕ) :
    edgePerm (σ ^ n) = (edgePerm σ) ^ n := by
  induction n with
  | zero => simp [edgePerm_one]
  | succ n ih => rw [pow_succ, pow_succ, edgePerm_mul, ih]

lemma graphOf_actFace_iso {V : Type*} (σ : Equiv.Perm V) (A : Finset (Edge V)) :
    Nonempty (graphOf A ≃g graphOf (actFace (edgePerm σ) A)) := by
  refine ⟨⟨σ, ?_⟩⟩
  intro u v
  simp only [graphOf, actFace, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hd, e, heA, hEq⟩
    have hd' : ¬ s(u, v).IsDiag := by
      rw [Sym2.mk_isDiag_iff] at hd ⊢
      exact fun h => hd (congrArg σ h)
    refine ⟨hd', ?_⟩
    have he_eq : e = ⟨s(u, v), hd'⟩ := by
      apply (edgePerm σ).injective
      apply Subtype.ext
      have := congrArg Subtype.val hEq
      simpa [edgePerm] using this
    rwa [← he_eq]
  · rintro ⟨hd', hmem⟩
    have hd : ¬ s(σ u, σ v).IsDiag := by
      rw [Sym2.mk_isDiag_iff] at hd' ⊢
      exact fun h => hd' (σ.injective h)
    refine ⟨hd, ⟨s(u, v), hd'⟩, hmem, ?_⟩
    ext; simp [edgePerm]

/-- Translate a `DTree n` into a `BTree (Edge V)` via `e : Fin n ≃ V`, skipping diagonal queries
and flipping leaves so `eval` computes `¬ P`. -/
def translateDTree {n : ℕ} {V : Type*} (e : Fin n ≃ V) : DTree n → BTree (Edge V)
  | .leaf b => .leaf (!b)
  | .node s l r =>
    if h : s.IsDiag then translateDTree e l
    else
      let s' : Edge V := ⟨s.map e, by
        induction s using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at h ⊢
          exact fun heq => h (e.injective heq)⟩
      .node s' (translateDTree e l) (translateDTree e r)

lemma depth_translateDTree_le {n : ℕ} {V : Type*} (e : Fin n ≃ V) (t : DTree n) :
    (translateDTree e t).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [translateDTree, BTree.depth, DTree.depth]
  | node s l r ihl ihr =>
    simp only [translateDTree]
    split_ifs
    · simp only [DTree.depth]; omega
    · simp only [BTree.depth, DTree.depth]; omega

lemma eval_translateDTree {n : ℕ} {V : Type*} (e : Fin n ≃ V) (t : DTree n)
    (A : Finset (Edge V)) :
    (translateDTree e t).eval A = !(t.eval ((graphOf A).comap e)) := by
  induction t with
  | leaf b => rfl
  | node s l r ihl ihr =>
    by_cases hdiag : s.IsDiag
    · simp only [translateDTree, hdiag, ↓reduceDIte, DTree.eval]
      have hnot : s ∉ ((graphOf A).comap e).edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          rw [Sym2.mk_isDiag_iff] at hdiag
          subst hdiag
          exact ((graphOf A).comap e).loopless.irrefl u
      simp [hnot, ihl]
    · simp only [translateDTree, hdiag, ↓reduceDIte, BTree.eval, DTree.eval]
      have hmem_iff : (⟨s.map e, by
          induction s using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag ⊢
            exact fun heq => hdiag (e.injective heq)⟩ : Edge V) ∈ A ↔
          s ∈ ((graphOf A).comap e).edgeSet := by
        induction s using Sym2.ind with
        | _ u v =>
          change (⟨s(e u, e v), _⟩ : Edge V) ∈ A ↔ (graphOf A).Adj (e u) (e v)
          exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
      by_cases hmem : s ∈ ((graphOf A).comap e).edgeSet
      · simp [hmem, hmem_iff.mpr hmem, ihr]
      · simp [hmem, mt hmem_iff.mp hmem, ihl]

end KahnSaksSturtevant

end OMA.Ev6


namespace OMA.Ev6

open scoped BigOperators Classical
open OMA.S_wpc_evasiveness_conjecture

/-! ### Part 8: Hopf-Lefschetz count of fixed chains -/

section HopfLefschetz

/-- **Hopf-Lefschetz count**: for a finite bounded `ℚ`-exact subcomplex `K` (with `[] ∈ K`
counted in degree `0`) and an automorphism `g` of `K`, the alternating count of `g`-fixed
chains vanishes. -/
lemma hopf_lefschetz {E : Type*} {K : Set (List (Finset E))}
    (hK : IsSubcomplex K) {N : ℕ} (hbdd : ∀ L ∈ K, L.length ≤ N)
    (Sd : ℕ → Finset (List (Finset E)))
    (hSd : ∀ d L, L ∈ Sd d ↔ L ∈ K ∧ L.length = d)
    (g : Equiv.Perm E) (hKg : ∀ L, L ∈ K ↔ actList g L ∈ K)
    (hsurj : LinearMap.range (bdLin ℚ (Sd 0) (Sd 1)) = ⊤)
    (hexact : ∀ d : ℕ, LinearMap.range (bdLin ℚ (Sd (d + 1)) (Sd (d + 2))) =
      LinearMap.ker (bdLin ℚ (Sd d) (Sd (d + 1)))) :
    ∑ d ∈ Finset.range (N + 2),
      (-1 : ℚ) ^ d * (((Sd d).filter (fun L => actList g L = L)).card : ℚ) = 0 := by
  have hSd_g : ∀ d L, L ∈ Sd d ↔ actList g L ∈ Sd d := fun d L => by
    rw [hSd, hSd, actList_length, hKg]
  let T : ∀ d, (Sd d → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => permLin g (Sd d) (hSd_g d)
  let bd_q : ∀ d, (Sd (d + 1) → ℚ) →ₗ[ℚ] (Sd d → ℚ) := fun d => bdLin ℚ (Sd d) (Sd (d + 1))
  have hcomm : ∀ d, (bd_q d).comp (T (d + 1)) = (T d).comp (bd_q d) :=
    fun d => bdLin_permLin_comm hK g Sd hSd hSd_g d
  let f : ℕ → ℚ := fun d => (((Sd d).filter (fun L => actList g L = L)).card : ℚ)
  have htr : ∀ d, LinearMap.trace ℚ (Sd d → ℚ) (T d) = f d := fun d =>
    trace_permLin g (Sd d) (hSd_g d)
  let trKer : ℕ → ℚ := fun d =>
    LinearMap.trace ℚ (LinearMap.ker (bd_q d))
      ((T (d + 1)).restrict (p := LinearMap.ker (bd_q d)) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := congrArg (fun f => f x) (hcomm d)
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero])
  have htr_step0 : LinearMap.trace ℚ (Sd 1 → ℚ) (T 1) =
      trKer 0 + LinearMap.trace ℚ (Sd 0 → ℚ) (T 0) := by
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q 0) (T 1) (T 0) (hcomm 0)
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q 0)) ≃ₗ[ℚ] (Sd 0 → ℚ) :=
      (LinearEquiv.ofEq _ _ hsurj).trans Submodule.topEquiv
    have hconj := LinearMap.trace_conj'
      ((T 0).restrict (p := LinearMap.range (bd_q 0)) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T 1 x, congrArg (fun f => f x) (hcomm 0)⟩) e
    rw [← hconj]
    congr 1
  have htr_step : ∀ d : ℕ, LinearMap.trace ℚ (Sd (d + 2) → ℚ) (T (d + 2)) =
      trKer (d + 1) + trKer d := by
    intro d
    have hadd := trace_eq_trace_ker_add_trace_range (bd_q (d + 1)) (T (d + 2)) (T (d + 1))
      (hcomm (d + 1))
    rw [hadd]
    congr 1
    let e : (LinearMap.range (bd_q (d + 1))) ≃ₗ[ℚ] (LinearMap.ker (bd_q d)) :=
      LinearEquiv.ofEq _ _ (hexact d)
    have hconj := LinearMap.trace_conj'
      ((T (d + 1)).restrict (p := LinearMap.range (bd_q (d + 1))) fun y hy => by
        rcases hy with ⟨x, rfl⟩
        exact ⟨T (d + 2) x, congrArg (fun f => f x) (hcomm (d + 1))⟩) e
    rw [← hconj]
    congr 1
  -- Telescoping: `trKer m = (-1)^(m+1) * Σ_{d ≤ m+1} (-1)^d f d`
  have hkey : ∀ m : ℕ, trKer m =
      (-1 : ℚ) ^ (m + 1) * ∑ d ∈ Finset.range (m + 2), (-1 : ℚ) ^ d * f d := by
    intro m
    induction m with
    | zero =>
      have h1 := htr_step0
      rw [htr, htr] at h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      linarith
    | succ m ih =>
      have h1 := htr_step m
      rw [htr] at h1
      show trKer (m + 1) = (-1 : ℚ) ^ (m + 1 + 1) *
        ∑ d ∈ Finset.range (m + 2 + 1), (-1 : ℚ) ^ d * f d
      rw [Finset.sum_range_succ]
      have hs : ((-1 : ℚ) ^ (m + 1)) * ((-1 : ℚ) ^ (m + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      have e1 : (-1 : ℚ) ^ (m + 1 + 1) = -((-1 : ℚ) ^ (m + 1)) := by rw [pow_succ]; ring
      rw [e1]
      linear_combination (-1 : ℚ) * h1 - ih - f (m + 2) * hs
  -- `Sd (N + 1) = ∅`, so `trKer N = 0`
  have hSd_empty : Sd (N + 1) = ∅ := by
    ext L
    simp only [hSd, Finset.notMem_empty, iff_false, not_and]
    intro hLK hlen
    have := hbdd L hLK
    omega
  have hsubsing : Subsingleton (LinearMap.ker (bd_q N)) := by
    constructor
    intro a b
    apply Subtype.ext
    ext L
    exact ((Finset.eq_empty_iff_forall_notMem.mp hSd_empty L.1) L.2).elim
  have htrN_zero : trKer N = 0 := by
    dsimp only [trKer]
    have h0 : Module.finrank ℚ (LinearMap.ker (bd_q N)) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ (LinearMap.ker (bd_q N)))]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have h := hkey N
  rw [htrN_zero] at h
  have hne : ((-1 : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h.symm).resolve_left hne

end HopfLefschetz

/-! ### Part 9: Counting strict chains of unions of orbits -/

section ChainCount

variable {X : Type*} [DecidableEq X]

/-- Strict chains `A₁ ⊂ ⋯ ⊂ A_d` of members of `𝒜`, as a finset of lists. -/
def chainsLen : ℕ → Finset (Finset X) → Finset (List (Finset X))
  | 0, _ => {[]}
  | d + 1, 𝒜 =>
    𝒜.biUnion fun A => (chainsLen d (𝒜.filter fun B => A ⊂ B)).image (List.cons A)

lemma mem_chainsLen (d : ℕ) : ∀ (𝒜 : Finset (Finset X)) (L : List (Finset X)),
    L ∈ chainsLen d 𝒜 ↔ L.length = d ∧ L.Pairwise (· ⊂ ·) ∧ ∀ A ∈ L, A ∈ 𝒜 := by
  induction d with
  | zero =>
    intro 𝒜 L
    cases L with
    | nil => simp [chainsLen]
    | cons A L => simp [chainsLen]
  | succ d ih =>
    intro 𝒜 L
    cases L with
    | nil => simp [chainsLen]
    | cons A L =>
      simp only [chainsLen, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq, ih,
        Finset.mem_filter, List.length_cons, List.pairwise_cons, List.mem_cons,
        forall_eq_or_imp, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨B, hB, M, ⟨hlen, hpw, hmem⟩, rfl, rfl⟩
        exact ⟨hlen, ⟨fun C hC => (hmem C hC).2, hpw⟩, hB, fun C hC => (hmem C hC).1⟩
      · rintro ⟨hlen, ⟨hlt, hpw⟩, hA, hmem⟩
        exact ⟨A, hA, L, ⟨hlen, hpw, fun C hC => ⟨hmem C hC, hlt C hC⟩⟩, rfl, rfl⟩

lemma card_chainsLen_succ (d : ℕ) (𝒜 : Finset (Finset X)) :
    (chainsLen (d + 1) 𝒜).card =
      ∑ A ∈ 𝒜, (chainsLen d (𝒜.filter fun B => A ⊂ B)).card := by
  rw [chainsLen, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun A _ =>
      Finset.card_image_of_injective _ List.cons_injective
  · intro A _ B _ hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro L hL1 hL2
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hL1
    obtain ⟨M', _, h⟩ := Finset.mem_image.mp hL2
    exact hAB (List.cons.inj h).1.symm

/-- Alternating count of strict chains of length `< B`. -/
def altSum (B : ℕ) (𝒜 : Finset (Finset X)) : ℤ :=
  ∑ d ∈ Finset.range B, (-1 : ℤ) ^ d * ((chainsLen d 𝒜).card : ℤ)

lemma altSum_succ (B : ℕ) (𝒜 : Finset (Finset X)) :
    altSum (B + 1) 𝒜 = 1 - ∑ A ∈ 𝒜, altSum B (𝒜.filter fun C => A ⊂ C) := by
  have h0 : (chainsLen 0 𝒜).card = 1 := by simp [chainsLen]
  have hterm : ∀ d, (-1 : ℤ) ^ (d + 1) * ((chainsLen (d + 1) 𝒜).card : ℤ) =
      -∑ A ∈ 𝒜, (-1 : ℤ) ^ d * ((chainsLen d (𝒜.filter fun C => A ⊂ C)).card : ℤ) := by
    intro d
    rw [card_chainsLen_succ, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A _ => by ring
  unfold altSum
  rw [Finset.sum_range_succ', h0, Finset.sum_congr rfl fun d _ => hterm d,
    Finset.sum_neg_distrib, Finset.sum_comm]
  ring

variable {k : ℕ}

/-- Union of the orbits indexed by `T`. -/
def uni (O : Fin k → Finset X) (T : Finset (Fin k)) : Finset X := T.biUnion O

lemma uni_subset_uni_iff (O : Fin k → Finset X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (T T' : Finset (Fin k)) : uni O T ⊆ uni O T' ↔ T ⊆ T' := by
  constructor
  · intro h i hi
    obtain ⟨x, hx⟩ := hne i
    have hxT : x ∈ uni O T := Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (h hxT)
    by_cases hij : i = j
    · exact hij ▸ hj
    · exact absurd hxj (Finset.disjoint_left.mp (hdisj i j hij) hx)
  · intro h
    exact Finset.biUnion_subset_biUnion_of_subset_left O h

lemma uni_ssubset_uni_iff (O : Fin k → Finset X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (T T' : Finset (Fin k)) : uni O T ⊂ uni O T' ↔ T ⊂ T' := by
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset,
    uni_subset_uni_iff O hdisj hne, uni_subset_uni_iff O hdisj hne]

/-- Unions of orbit sets lying strictly above `T` in `𝒯`. -/
def upFam (O : Fin k → Finset X) (𝒯 : Finset (Finset (Fin k))) (T : Finset (Fin k)) :
    Finset (Finset X) :=
  (𝒯.filter fun T' => T ⊂ T').image (uni O)

/-- Interval sum: `Σ_{T ⊂ T'' ⊆ T'} (-1)^|T''| = -(-1)^|T|` for `T ⊂ T'`. -/
lemma sum_interval_neg_one_pow {T T' : Finset (Fin k)} (h : T ⊂ T') :
    ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊂ T''), (-1 : ℤ) ^ T''.card =
      -(-1 : ℤ) ^ T.card := by
  have hsplit : ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊆ T''), (-1 : ℤ) ^ T''.card =
      ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊂ T''), (-1 : ℤ) ^ T''.card +
        (-1 : ℤ) ^ T.card := by
    have hset : T'.powerset.filter (fun T'' => T ⊆ T'') =
        insert T (T'.powerset.filter (fun T'' => T ⊂ T'')) := by
      ext T''
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases heq : T'' = T
        · exact Or.inl heq
        · exact Or.inr ⟨h1, ssubset_of_subset_of_ne h2 (Ne.symm heq)⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h.1, subset_rfl⟩
        · exact ⟨h1, h2.1⟩
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hzero : ∑ T'' ∈ T'.powerset.filter (fun T'' => T ⊆ T''), (-1 : ℤ) ^ T''.card = 0 := by
    have himg : T'.powerset.filter (fun T'' => T ⊆ T'') = (T' \ T).powerset.image (T ∪ ·) := by
      ext T''
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨T'' \ T, Finset.sdiff_subset_sdiff h1 subset_rfl, ?_⟩
        exact Finset.union_sdiff_of_subset h2
      · rintro ⟨R, hR, rfl⟩
        refine ⟨Finset.union_subset h.1 (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    rw [himg, Finset.sum_image]
    · have hcard : ∀ R ∈ (T' \ T).powerset, (-1 : ℤ) ^ (T ∪ R).card =
          (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ R.card := by
        intro R hR
        rw [Finset.mem_powerset] at hR
        have hdis : Disjoint T R :=
          Finset.disjoint_of_subset_right hR Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hdis, pow_add]
      rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum,
        Finset.sum_powerset_neg_one_pow_card_of_nonempty, mul_zero]
      obtain ⟨x, hx1, hx2⟩ := Finset.exists_of_ssubset h
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩⟩
    · intro R1 hR1 R2 hR2 heq
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hR1 hR2
      have h1 : Disjoint T R1 := Finset.disjoint_of_subset_right hR1 Finset.disjoint_sdiff
      have h2 : Disjoint T R2 := Finset.disjoint_of_subset_right hR2 Finset.disjoint_sdiff
      have := congrArg (· \ T) heq
      simpa [Finset.union_sdiff_left, h1.sdiff_eq_right, h2.sdiff_eq_right] using this
  linarith

/-- The Möbius step of the chain count. -/
lemma moebius_step (𝒯 : Finset (Finset (Fin k)))
    (hdown : ∀ T ∈ 𝒯, ∀ T', T' ⊆ T → T' ∈ 𝒯) (T : Finset (Fin k)) (hT : T ∈ 𝒯) :
    1 - ∑ T'' ∈ 𝒯.filter (fun T' => T ⊂ T'), (-1 : ℤ) ^ T''.card *
        ∑ T' ∈ 𝒯.filter (fun T' => T'' ⊆ T'), (-1 : ℤ) ^ T'.card =
      (-1 : ℤ) ^ T.card * ∑ T' ∈ 𝒯.filter (fun T' => T ⊆ T'), (-1 : ℤ) ^ T'.card := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun T' => 𝒯.filter (fun T'' => T ⊂ T'' ∧ T'' ⊆ T'))
    (t' := 𝒯.filter (fun T' => T ⊂ T'))]
  · have hin : ∀ T' ∈ 𝒯.filter (fun T' => T ⊂ T'),
        ∑ T'' ∈ 𝒯.filter (fun T'' => T ⊂ T'' ∧ T'' ⊆ T'),
          (-1 : ℤ) ^ T''.card * (-1 : ℤ) ^ T'.card =
        -((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T'.card) := by
      intro T' hT'
      rw [Finset.mem_filter] at hT'
      rw [← Finset.sum_mul]
      have hset : 𝒯.filter (fun T'' => T ⊂ T'' ∧ T'' ⊆ T') =
          T'.powerset.filter (fun T'' => T ⊂ T'') := by
        ext T''
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T' hT'.1 T'' h2, h1, h2⟩
      rw [hset, sum_interval_neg_one_pow hT'.2]
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_neg_distrib]
    -- split off `T' = T` from the right-hand side
    have hset : 𝒯.filter (fun T' => T ⊆ T') = insert T (𝒯.filter (fun T' => T ⊂ T')) := by
      ext T'
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases heq : T' = T
        · exact Or.inl heq
        · exact Or.inr ⟨h1, ssubset_of_subset_of_ne h2 (Ne.symm heq)⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hT, subset_rfl⟩
        · exact ⟨h1, h2.1⟩
    rw [hset, Finset.sum_insert (by simp)]
    have hsq : (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsq]
    ring
  · intro T'' T'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, h4⟩, h3, ssubset_of_ssubset_of_subset h2 h4⟩
    · rintro ⟨⟨h1, h2, h4⟩, h3, _⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- **Chain count over unions of orbits**. -/
lemma altSum_upFam (O : Fin k → Finset X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (𝒯 : Finset (Finset (Fin k))) (hdown : ∀ T ∈ 𝒯, ∀ T', T' ⊆ T → T' ∈ 𝒯) :
    ∀ (B : ℕ) (T : Finset (Fin k)), T ∈ 𝒯 → k - T.card < B →
      altSum B (upFam O 𝒯 T) =
        (-1 : ℤ) ^ T.card * ∑ T' ∈ 𝒯.filter (fun T' => T ⊆ T'), (-1 : ℤ) ^ T'.card := by
  intro B
  induction B with
  | zero => intro T _ h; omega
  | succ B ih =>
    intro T hT hB
    rw [altSum_succ, ← moebius_step 𝒯 hdown T hT]
    congr 1
    have hinj : Set.InjOn (uni O) ↑(𝒯.filter fun T' => T ⊂ T') := by
      intro a _ b _ hab
      exact Finset.Subset.antisymm ((uni_subset_uni_iff O hdisj hne a b).mp hab.le)
        ((uni_subset_uni_iff O hdisj hne b a).mp hab.ge)
    rw [upFam, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun T'' hT'' => ?_
    have hT''2 := (Finset.mem_filter.mp hT'').2
    have hfilt : ((𝒯.filter fun T' => T ⊂ T').image (uni O)).filter
        (fun C => uni O T'' ⊂ C) = upFam O 𝒯 T'' := by
      ext C
      simp only [upFam, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨T3, ⟨hT3, _⟩, rfl⟩, hlt⟩
        exact ⟨T3, ⟨hT3, (uni_ssubset_uni_iff O hdisj hne T'' T3).mp hlt⟩, rfl⟩
      · rintro ⟨T3, ⟨hT3, hlt⟩, rfl⟩
        exact ⟨⟨T3, ⟨hT3, hT''2.trans hlt⟩, rfl⟩,
          (uni_ssubset_uni_iff O hdisj hne T'' T3).mpr hlt⟩
    rw [hfilt]
    apply ih T'' (Finset.mem_filter.mp hT'').1
    have h1 := Finset.card_lt_card hT''2
    have h2 : T''.card ≤ k := by
      calc T''.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    omega

end ChainCount

end OMA.Ev6


namespace OMA.Ev6

open scoped BigOperators Classical
open OMA.S_wpc_evasiveness_conjecture

/-! ### Part 10: Oliver's equation for a non-evasive complex -/

section Oliver

variable {E : Type*}

lemma actList_eq_self_iff (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g L = L ↔ ∀ A ∈ L, actFace g A = A := by
  induction L with
  | nil => simp [actList]
  | cons A L ih =>
    simp only [actList, List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

lemma actFace_pow_of_fixed {g : Equiv.Perm E} {A : Finset E} (h : actFace g A = A) (i : ℕ) :
    actFace (g ^ i) A = A := by
  induction i with
  | zero => simp [actFace_one]
  | succ i ih => rw [pow_succ', actFace_mul, ih, h]

lemma apply_mem_iff_of_fixed {g : Equiv.Perm E} {A : Finset E} (h : actFace g A = A) (x : E) :
    g x ∈ A ↔ x ∈ A := by
  have := Finset.mem_map' (f := g.toEmbedding) (s := A) (a := x)
  rw [show A.map g.toEmbedding = actFace g A from rfl, h] at this
  exact this

lemma mem_actFace_iff {g : Equiv.Perm E} {A : Finset E} {x : E} :
    x ∈ actFace g A ↔ g.symm x ∈ A := by
  simp [actFace, Finset.mem_map_equiv]

variable [Fintype E] [DecidableEq E]

/-- **Oliver's equation.** Let `Δ` be non-evasive on `S` (decided by a tree of depth `< |S|`).
Let `gs` be commuting permutations of order dividing `p` preserving `Δ`, and `g` a permutation
preserving `Δ` and normalizing `gs`. Suppose a class function `c : E → Fin k` is invariant under
`gs` and `g`, and the group `⟨gs, g⟩` is transitive on each class. Then
`Σ_{T ⊆ Fin k, c⁻¹(T) ∈ Δ} (-1)^|T| = 0`. -/
lemma oliver_eq (p : ℕ) [Fact p.Prime]
    (Δ : Finset (Finset E)) (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ)
    (S : Finset E) (hsub : ∀ A ∈ Δ, A ⊆ S) (t : BTree E)
    (heval : ∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ)) (hdepth : t.depth < S.card)
    (gs : List (Equiv.Perm E)) (hgp : ∀ h ∈ gs, h ^ p = 1)
    (hcomm : ∀ h ∈ gs, ∀ h' ∈ gs, h * h' = h' * h)
    (hΔgs : ∀ h ∈ gs, ∀ A, A ∈ Δ ↔ actFace h A ∈ Δ)
    (g : Equiv.Perm E) (hΔg : ∀ A, A ∈ Δ ↔ actFace g A ∈ Δ)
    (hn1 : ∀ h ∈ gs, ∃ h' ∈ gs, h * g = g * h')
    (hn2 : ∀ h ∈ gs, ∃ h' ∈ gs, g * h = h' * g)
    {k : ℕ} (c : E → Fin k) (r : Fin k → E) (hr : ∀ j, c (r j) = j)
    (hcg : ∀ e, c (g e) = c e) (hcgs : ∀ h ∈ gs, ∀ e, c (h e) = c e)
    (htrans : ∀ e, ∃ h ∈ gs, ∃ i : ℕ, (h * g ^ i) (r (c e)) = e) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun T => Finset.univ.filter (fun e => c e ∈ T) ∈ Δ), (-1 : ℤ) ^ T.card = 0 := by
  -- Step 1: `sd Δ` is `ZMod p`-acyclic
  have hAc_sd : Acyclic (ZMod p) (sd Δ) :=
    acyclic_sd_of_btree t S Δ hsub hdown hempty heval hdepth
  -- Bound on chain length in `sd Δ`
  let N := Fintype.card E
  have hsd_bdd : ∀ L ∈ sd Δ, L.length ≤ N := by
    intro L hL
    have hcard_inc : (L.map Finset.card).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hL.1.imp (fun h => Finset.card_lt_card h)
    have hle_N : ∀ x ∈ L.map Finset.card, 1 ≤ x ∧ x ≤ N := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨A, hA, rfl⟩
      exact ⟨Finset.card_pos.mpr (hL.2 A hA).2, Finset.card_le_univ A⟩
    have hnodup : (L.map Finset.card).Nodup := hcard_inc.imp (fun h => ne_of_lt h)
    have hsub' : (L.map Finset.card).toFinset ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hle_N x hx)
    have hlen_eq : L.length = (L.map Finset.card).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [hlen_eq]
    calc (L.map Finset.card).toFinset.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub'
      _ = N := by simp
  -- Permutations preserving `Δ` preserve `sd Δ`
  have hpres : ∀ π : Equiv.Perm E, (∀ A, A ∈ Δ ↔ actFace π A ∈ Δ) →
      ∀ L, L ∈ sd Δ ↔ actList π L ∈ sd Δ := by
    have hdir : ∀ π : Equiv.Perm E, (∀ A, A ∈ Δ ↔ actFace π A ∈ Δ) →
        ∀ L ∈ sd Δ, actList π L ∈ sd Δ := by
      intro π hπ L hL
      refine ⟨?_, ?_⟩
      · simp only [actList, List.pairwise_map]
        exact hL.1.imp fun {A B} hAB => by
          rw [ssubset_iff_subset_ne] at hAB ⊢
          refine ⟨Finset.map_subset_map.mpr hAB.1, fun heq => hAB.2 ?_⟩
          have := congrArg (actFace π⁻¹) heq
          simpa [actFace, ← actFace_mul] using this
      · intro B hB
        rcases List.mem_map.mp hB with ⟨A, hAL, rfl⟩
        rcases hL.2 A hAL with ⟨hAΔ, hAne⟩
        exact ⟨(hπ A).mp hAΔ, hAne.map⟩
    intro π hπ L
    refine ⟨hdir π hπ L, fun h => ?_⟩
    have hπinv : ∀ A, A ∈ Δ ↔ actFace π⁻¹ A ∈ Δ := by
      intro A
      rw [hπ (actFace π⁻¹ A), ← actFace_mul, mul_inv_cancel, actFace_one]
    have h1 := hdir π⁻¹ hπinv _ h
    rw [actList_inv_left] at h1
    exact h1
  -- Step 2: Smith theory for the commuting order-`p` list `gs`
  have hAc_fix : Acyclic (ZMod p) { L ∈ sd Δ | ∀ h ∈ gs, actList h L = L } :=
    acyclic_fixed_list (isSubcomplex_sd Δ) hsd_bdd gs hgp hcomm
      (fun h hh => hpres h (hΔgs h hh)) hAc_sd
  let Kstar : Set (List (Finset E)) := { L ∈ sd Δ | ∀ h ∈ gs, actList h L = L }
  have hKstar_sub : IsSubcomplex Kstar := by
    intro L hL i hi
    exact ⟨isSubcomplex_sd Δ L hL.1 i hi, fun h hh => by rw [← actList_eraseIdx, hL.2 h hh]⟩
  have hKstar_bdd : ∀ L ∈ Kstar, L.length ≤ N := fun L hL => hsd_bdd L hL.1
  -- Finite degree-`d` slices of `Kstar`
  let allLists : ℕ → Finset (List (Finset E)) := fun d =>
    (Finset.univ : Finset (Fin d → Finset E)).image List.ofFn
  have hmem_allLists : ∀ d (L : List (Finset E)), L.length = d → L ∈ allLists d := by
    intro d L hlen
    refine Finset.mem_image.mpr ⟨fun i : Fin d => L[i.1]'(hlen.symm ▸ i.2), Finset.mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
  let Sd : ℕ → Finset (List (Finset E)) := fun d => (allLists d).filter (fun L => L ∈ Kstar)
  have hSd_spec : ∀ d L, L ∈ Sd d ↔ L ∈ Kstar ∧ L.length = d := by
    intro d L
    simp only [Sd, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨f, _, rfl⟩
      exact ⟨h2, List.length_ofFn⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hmem_allLists d L h2, h1⟩
  clear_value Sd allLists
  -- Step 3: `ℚ`-exactness
  rcases exact_rat_of_acyclic_zmod hKstar_sub Sd hSd_spec hAc_fix with ⟨hsurj_q, hexact_q⟩
  -- Step 4: `g` acts on `Kstar`
  have hKg : ∀ L, L ∈ Kstar ↔ actList g L ∈ Kstar := by
    intro L
    constructor
    · rintro ⟨hL1, hL2⟩
      refine ⟨(hpres g hΔg L).mp hL1, fun h hh => ?_⟩
      obtain ⟨h', hh', he⟩ := hn1 h hh
      rw [← actList_mul, he, actList_mul, hL2 h' hh']
    · rintro ⟨hL1, hL2⟩
      refine ⟨(hpres g hΔg L).mpr hL1, fun h hh => ?_⟩
      obtain ⟨h', hh', he⟩ := hn2 h hh
      apply actList_injective g
      rw [← actList_mul, he, actList_mul, hL2 h' hh']
  have hL := hopf_lefschetz hKstar_sub hKstar_bdd Sd hSd_spec g hKg hsurj_q hexact_q
  -- Step 5: the fixed chains are the chains of unions of classes
  let O : Fin k → Finset E := fun j => Finset.univ.filter (fun e => c e = j)
  have hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hij (hx1.symm.trans hx2)
  have hne : ∀ i, (O i).Nonempty := fun i => ⟨r i, by simp [O, hr]⟩
  have huni : ∀ T, uni O T = Finset.univ.filter (fun e => c e ∈ T) := by
    intro T
    ext x
    simp [uni, O]
  let 𝒯 : Finset (Finset (Fin k)) := Finset.univ.filter (fun T => uni O T ∈ Δ)
  have h𝒯down : ∀ T ∈ 𝒯, ∀ T', T' ⊆ T → T' ∈ 𝒯 := by
    intro T hT T' hT'
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact hdown _ hT _ (Finset.biUnion_subset_biUnion_of_subset_left O hT')
  have h𝒯empty : (∅ : Finset (Fin k)) ∈ 𝒯 := by
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [uni] using hempty
  have hinv_iff : ∀ A : Finset E,
      (A ∈ Δ ∧ A.Nonempty ∧ (∀ h ∈ gs, actFace h A = A) ∧ actFace g A = A) ↔
        A ∈ upFam O 𝒯 ∅ := by
    intro A
    constructor
    · rintro ⟨hAΔ, hAne, hAgs, hAg⟩
      have hπ : ∀ h ∈ gs, ∀ i : ℕ, ∀ x, (h * g ^ i) x ∈ A ↔ x ∈ A := by
        intro h hh i x
        apply apply_mem_iff_of_fixed
        rw [actFace_mul, actFace_pow_of_fixed hAg, hAgs h hh]
      have hrep : ∀ x, x ∈ A ↔ r (c x) ∈ A := by
        intro x
        obtain ⟨h, hh, i, hi⟩ := htrans x
        rw [← hπ h hh i (r (c x)), hi]
      let T : Finset (Fin k) := Finset.univ.filter (fun j => r j ∈ A)
      have hAT : uni O T = A := by
        rw [huni]
        ext x
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hrep x).symm
      refine Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨?_, ?_⟩, hAT⟩
      · simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hAT]; exact hAΔ
      · rw [Finset.empty_ssubset]
        obtain ⟨x, hx⟩ := hAne
        exact ⟨c x, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hrep x).mp hx⟩
    · intro hA
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_filter] at hT
      obtain ⟨hT1, hT2⟩ := hT
      simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hT1
      refine ⟨hT1, ?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Finset.empty_ssubset.mp hT2
        exact ⟨r j, by rw [huni]; simp [hr, hj]⟩
      · intro h hh
        rw [huni]
        ext x
        rw [mem_actFace_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hcgs h hh (h.symm x)
        rw [Equiv.apply_symm_apply] at this
        rw [← this]
      · rw [huni]
        ext x
        rw [mem_actFace_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hcg (g.symm x)
        rw [Equiv.apply_symm_apply] at this
        rw [← this]
  have hfix_eq : ∀ d, (Sd d).filter (fun L => actList g L = L) = chainsLen d (upFam O 𝒯 ∅) := by
    intro d
    ext L
    rw [Finset.mem_filter, hSd_spec, mem_chainsLen, actList_eq_self_iff]
    simp only [Kstar, Set.mem_ofPred_eq, sd, actList_eq_self_iff, ← hinv_iff]
    constructor
    · rintro ⟨⟨⟨⟨hpw, hmem⟩, hgs⟩, hlen⟩, hg⟩
      exact ⟨hlen, hpw, fun A hA => ⟨(hmem A hA).1, (hmem A hA).2,
        fun h hh => hgs h hh A hA, hg A hA⟩⟩
    · rintro ⟨hlen, hpw, hmem⟩
      exact ⟨⟨⟨⟨hpw, fun A hA => ⟨(hmem A hA).1, (hmem A hA).2.1⟩⟩,
        fun h hh A hA => (hmem A hA).2.2.1 h hh⟩, hlen⟩, fun A hA => (hmem A hA).2.2.2⟩
  -- Step 6: chain count
  have hkN : k ≤ N := by
    have hinj : Function.Injective r := fun i j hij => by
      have := congrArg c hij; rwa [hr, hr] at this
    simpa using Fintype.card_le_of_injective r hinj
  have hA := altSum_upFam O hdisj hne 𝒯 h𝒯down (N + 2) ∅ h𝒯empty (by simp; omega)
  have hsum_eq : (∑ T ∈ 𝒯, (-1 : ℤ) ^ T.card) =
      ∑ d ∈ Finset.range (N + 2), (-1 : ℤ) ^ d *
        (((Sd d).filter (fun L => actList g L = L)).card : ℤ) := by
    have h𝒯f : 𝒯.filter (fun T' => (∅ : Finset (Fin k)) ⊆ T') = 𝒯 := by
      ext T; simp
    rw [h𝒯f, Finset.card_empty, pow_zero, one_mul] at hA
    rw [← hA, altSum]
    exact Finset.sum_congr rfl fun d _ => by rw [hfix_eq d]
  have hfilter : (Finset.univ : Finset (Finset (Fin k))).filter
      (fun T => Finset.univ.filter (fun e => c e ∈ T) ∈ Δ) = 𝒯 := by
    ext T
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and, huni]
  rw [hfilter, hsum_eq]
  have hcast : ((∑ d ∈ Finset.range (N + 2), (-1 : ℤ) ^ d *
      (((Sd d).filter (fun L => actList g L = L)).card : ℤ) : ℤ) : ℚ) = 0 := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    convert hL using 4
    · rfl
    · congr 1
      ext L
      simp only [Finset.mem_filter]
  exact_mod_cast hcast

end Oliver

end OMA.Ev6


namespace OMA.Ev6

open scoped BigOperators Classical
open OMA.S_wpc_evasiveness_conjecture

/-! ### Part 11: the case `n = 6` (Kahn–Saks–Sturtevant, 1984) -/

/-- A permutation of `Fin 6` from its table and the table of its inverse. -/
def mkPerm (f g : Fin 6 → Fin 6) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 6) := ⟨f, g, h1, h2⟩

/-- A4: `(2 3)(4 5)` -/
def pA1 : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4] (by decide) (by decide)

/-- A4: `(0 1)(4 5)` -/
def pA2 : Equiv.Perm (Fin 6) := mkPerm ![1, 0, 2, 3, 5, 4] ![1, 0, 2, 3, 5, 4] (by decide) (by decide)

/-- A4: `(0 1)(2 3)` -/
def pA3 : Equiv.Perm (Fin 6) := mkPerm ![1, 0, 3, 2, 4, 5] ![1, 0, 3, 2, 4, 5] (by decide) (by decide)

/-- A4: `(0 2 4)(1 3 5)` -/
def gA : Equiv.Perm (Fin 6) := mkPerm ![2, 3, 4, 5, 0, 1] ![4, 5, 0, 1, 2, 3] (by decide) (by decide)

/-- C3 x C3: `(0 1 2)` -/
def pBa : Equiv.Perm (Fin 6) := mkPerm ![1, 2, 0, 3, 4, 5] ![2, 0, 1, 3, 4, 5] (by decide) (by decide)

/-- C3 x C3: `(3 4 5)` -/
def pBb : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 2, 4, 5, 3] ![0, 1, 2, 5, 3, 4] (by decide) (by decide)

/-- C6: `(0 1 2 3 4 5)` -/
def gC : Equiv.Perm (Fin 6) := mkPerm ![1, 2, 3, 4, 5, 0] ![5, 0, 1, 2, 3, 4] (by decide) (by decide)

/-- D8: `(2 4)(3 5)` -/
def pD1 : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 4, 5, 2, 3] ![0, 1, 4, 5, 2, 3] (by decide) (by decide)

/-- D8: `(2 3)(4 5)` -/
def pD2 : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4] (by decide) (by decide)

/-- D8: `(2 5)(3 4)` -/
def pD3 : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 5, 4, 3, 2] ![0, 1, 5, 4, 3, 2] (by decide) (by decide)

/-- D8: `(0 1)(3 5)` -/
def gD : Equiv.Perm (Fin 6) := mkPerm ![1, 0, 2, 5, 4, 3] ![1, 0, 2, 5, 4, 3] (by decide) (by decide)

/-- A4 classes: 0 = the perfect matching `01, 23, 45`; 1 = the other twelve edges -/
def tA (u v : Fin 6) : Fin 2 := ![![0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1], ![1, 1, 0, 0, 1, 1], ![1, 1, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 0, 0]] u v

lemma tA_symm : ∀ u v, tA u v = tA v u := by decide

/-- C3 x C3 classes: 0 = triangle `012`; 1 = the nine cross edges; 2 = triangle `345` -/
def tB (u v : Fin 6) : Fin 3 := ![![0, 0, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 1], ![1, 1, 1, 0, 2, 2], ![1, 1, 1, 2, 0, 2], ![1, 1, 1, 2, 2, 0]] u v

lemma tB_symm : ∀ u v, tB u v = tB v u := by decide

/-- C6 classes by cyclic distance: 0 = distance 1; 1 = distance 2; 2 = distance 3 -/
def tC (u v : Fin 6) : Fin 3 := ![![0, 0, 1, 2, 1, 0], ![0, 0, 0, 1, 2, 1], ![1, 0, 0, 0, 1, 2], ![2, 1, 0, 0, 0, 1], ![1, 2, 1, 0, 0, 0], ![0, 1, 2, 1, 0, 0]] u v

lemma tC_symm : ∀ u v, tC u v = tC v u := by decide

/-- D8 classes: 0 = cross edges `{0,1} x {2,3,4,5}`; 1 = `24, 35`; 2 = the 4-cycle `2345`; 3 = `01` -/
def tD (u v : Fin 6) : Fin 4 := ![![0, 3, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 1, 2], ![0, 0, 2, 0, 2, 1], ![0, 0, 1, 2, 0, 2], ![0, 0, 2, 1, 2, 0]] u v

lemma tD_symm : ∀ u v, tD u v = tD v u := by decide

def raA : Fin 2 → Fin 6 := ![0, 0]

def rbA : Fin 2 → Fin 6 := ![1, 2]

def raB : Fin 3 → Fin 6 := ![0, 0, 3]

def rbB : Fin 3 → Fin 6 := ![1, 3, 4]

def raC : Fin 3 → Fin 6 := ![0, 0, 0]

def rbC : Fin 3 → Fin 6 := ![1, 2, 3]

def raD : Fin 4 → Fin 6 := ![0, 2, 2, 0]

def rbD : Fin 4 → Fin 6 := ![2, 4, 3, 1]

/-- embedding for `a1_a0` -/
def s_a1_a0 : Equiv.Perm (Fin 6) := mkPerm ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5] (by decide) (by decide)

/-- embedding for `b0_b2` -/
def s_b0_b2 : Equiv.Perm (Fin 6) := mkPerm ![3, 4, 5, 0, 1, 2] ![3, 4, 5, 0, 1, 2] (by decide) (by decide)

/-- embedding for `c12_c0` -/
def s_c12_c0 : Equiv.Perm (Fin 6) := mkPerm ![0, 2, 4, 1, 5, 3] ![0, 3, 1, 5, 2, 4] (by decide) (by decide)

/-- embedding for `c2_a0` -/
def s_c2_a0 : Equiv.Perm (Fin 6) := mkPerm ![0, 3, 1, 4, 2, 5] ![0, 2, 4, 1, 3, 5] (by decide) (by decide)

/-- embedding for `a0_c2` -/
def s_a0_c2 : Equiv.Perm (Fin 6) := mkPerm ![0, 2, 4, 1, 3, 5] ![0, 3, 1, 4, 2, 5] (by decide) (by decide)

/-- embedding for `a0_d1` -/
def s_a0_d1 : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 2, 4, 3, 5] ![0, 1, 2, 4, 3, 5] (by decide) (by decide)

/-- embedding for `d12_b0` -/
def s_d12_b0 : Equiv.Perm (Fin 6) := mkPerm ![2, 3, 4, 0, 1, 5] ![3, 4, 0, 1, 2, 5] (by decide) (by decide)

/-- The Smith groups (as lists of all their elements). -/
def gsA : List (Equiv.Perm (Fin 6)) := [1, pA1, pA2, pA3]
def gsB : List (Equiv.Perm (Fin 6)) :=
  [1, pBa, pBa ^ 2, pBb, pBa * pBb, pBa ^ 2 * pBb, pBb ^ 2, pBa * pBb ^ 2, pBa ^ 2 * pBb ^ 2]
def gsC : List (Equiv.Perm (Fin 6)) := [1]
def gsD : List (Equiv.Perm (Fin 6)) := [1, pD1, pD2, pD3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_gp : ∀ h ∈ gsA, ∀ x, (h ^ 2) x = x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_comm : ∀ h ∈ gsA, ∀ h' ∈ gsA, ∀ x, (h * h') x = (h' * h) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_n1 : ∀ h ∈ gsA, ∃ h' ∈ gsA, ∀ x, (h * gA) x = (gA * h') x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_n2 : ∀ h ∈ gsA, ∃ h' ∈ gsA, ∀ x, (gA * h) x = (h' * gA) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_rab : ∀ j, raA j ≠ rbA j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_rj : ∀ j, tA (raA j) (rbA j) = j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_cg : ∀ u v, tA (gA u) (gA v) = tA u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_cgs : ∀ h ∈ gsA, ∀ u v, tA (h u) (h v) = tA u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma A_tr : ∀ u v : Fin 6, u ≠ v → ∃ h ∈ gsA, ∃ i ∈ List.range 3,
    ((h * gA ^ i) (raA (tA u v)) = u ∧ (h * gA ^ i) (rbA (tA u v)) = v) ∨
    ((h * gA ^ i) (raA (tA u v)) = v ∧ (h * gA ^ i) (rbA (tA u v)) = u) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_gp : ∀ h ∈ gsB, ∀ x, (h ^ 3) x = x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_comm : ∀ h ∈ gsB, ∀ h' ∈ gsB, ∀ x, (h * h') x = (h' * h) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_n1 : ∀ h ∈ gsB, ∃ h' ∈ gsB, ∀ x, (h * (1 : Equiv.Perm (Fin 6))) x = ((1 : Equiv.Perm (Fin 6)) * h') x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_n2 : ∀ h ∈ gsB, ∃ h' ∈ gsB, ∀ x, ((1 : Equiv.Perm (Fin 6)) * h) x = (h' * (1 : Equiv.Perm (Fin 6))) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_rab : ∀ j, raB j ≠ rbB j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_rj : ∀ j, tB (raB j) (rbB j) = j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_cg : ∀ u v, tB ((1 : Equiv.Perm (Fin 6)) u) ((1 : Equiv.Perm (Fin 6)) v) = tB u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_cgs : ∀ h ∈ gsB, ∀ u v, tB (h u) (h v) = tB u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma B_tr : ∀ u v : Fin 6, u ≠ v → ∃ h ∈ gsB, ∃ i ∈ List.range 1,
    ((h * (1 : Equiv.Perm (Fin 6)) ^ i) (raB (tB u v)) = u ∧ (h * (1 : Equiv.Perm (Fin 6)) ^ i) (rbB (tB u v)) = v) ∨
    ((h * (1 : Equiv.Perm (Fin 6)) ^ i) (raB (tB u v)) = v ∧ (h * (1 : Equiv.Perm (Fin 6)) ^ i) (rbB (tB u v)) = u) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_gp : ∀ h ∈ gsC, ∀ x, (h ^ 2) x = x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_comm : ∀ h ∈ gsC, ∀ h' ∈ gsC, ∀ x, (h * h') x = (h' * h) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_n1 : ∀ h ∈ gsC, ∃ h' ∈ gsC, ∀ x, (h * gC) x = (gC * h') x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_n2 : ∀ h ∈ gsC, ∃ h' ∈ gsC, ∀ x, (gC * h) x = (h' * gC) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_rab : ∀ j, raC j ≠ rbC j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_rj : ∀ j, tC (raC j) (rbC j) = j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_cg : ∀ u v, tC (gC u) (gC v) = tC u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_cgs : ∀ h ∈ gsC, ∀ u v, tC (h u) (h v) = tC u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma C_tr : ∀ u v : Fin 6, u ≠ v → ∃ h ∈ gsC, ∃ i ∈ List.range 6,
    ((h * gC ^ i) (raC (tC u v)) = u ∧ (h * gC ^ i) (rbC (tC u v)) = v) ∨
    ((h * gC ^ i) (raC (tC u v)) = v ∧ (h * gC ^ i) (rbC (tC u v)) = u) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_gp : ∀ h ∈ gsD, ∀ x, (h ^ 2) x = x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_comm : ∀ h ∈ gsD, ∀ h' ∈ gsD, ∀ x, (h * h') x = (h' * h) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_n1 : ∀ h ∈ gsD, ∃ h' ∈ gsD, ∀ x, (h * gD) x = (gD * h') x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_n2 : ∀ h ∈ gsD, ∃ h' ∈ gsD, ∀ x, (gD * h) x = (h' * gD) x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_rab : ∀ j, raD j ≠ rbD j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_rj : ∀ j, tD (raD j) (rbD j) = j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_cg : ∀ u v, tD (gD u) (gD v) = tD u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_cgs : ∀ h ∈ gsD, ∀ u v, tD (h u) (h v) = tD u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_tr : ∀ u v : Fin 6, u ≠ v → ∃ h ∈ gsD, ∃ i ∈ List.range 2,
    ((h * gD ^ i) (raD (tD u v)) = u ∧ (h * gD ^ i) (rbD (tD u v)) = v) ∨
    ((h * gD ^ i) (raD (tD u v)) = v ∧ (h * gD ^ i) (rbD (tD u v)) = u) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma D_fix : ∀ σ ∈ gD :: gsD, (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by decide +kernel


/-- The class of an edge of `K₆` under a symmetric table. -/
def ecls {k : ℕ} (f : Fin 6 → Fin 6 → Fin k) (hf : ∀ u v, f u v = f v u)
    (e : Edge (Fin 6)) : Fin k :=
  Sym2.lift ⟨f, hf⟩ e.1

/-- The face of the edges whose class lies in `T`. -/
def face {k : ℕ} (c : Edge (Fin 6) → Fin k) (T : Finset (Fin k)) : Finset (Edge (Fin 6)) :=
  Finset.univ.filter (fun e => c e ∈ T)

lemma forall_edge {Q : Edge (Fin 6) → Prop}
    (h : ∀ u v : Fin 6, ∀ huv : ¬ (s(u, v)).IsDiag, Q ⟨s(u, v), huv⟩) : ∀ e, Q e := by
  rintro ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => exact h u v hs

/-- The representative edge `{ra j, rb j}`. -/
def mkRep {k : ℕ} (ra rb : Fin k → Fin 6) (h : ∀ j, ra j ≠ rb j) (j : Fin k) : Edge (Fin 6) :=
  ⟨s(ra j, rb j), by rw [Sym2.mk_isDiag_iff]; exact h j⟩

lemma edgePerm_eq_one_of {σ : Equiv.Perm (Fin 6)} (h : ∀ x, σ x = x) : edgePerm σ = 1 := by
  have : σ = 1 := Equiv.ext h
  rw [this, edgePerm_one]

lemma edgePerm_eq_of {σ τ : Equiv.Perm (Fin 6)} (h : ∀ x, σ x = τ x) :
    edgePerm σ = edgePerm τ := by
  rw [Equiv.ext h]

/-- Oliver's equation for a group given by permutations of the six vertices. -/
lemma oliver_six (p : ℕ) [Fact p.Prime]
    (Δ : Finset (Finset (Edge (Fin 6)))) (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ)
    (S : Finset (Edge (Fin 6))) (hsub : ∀ A ∈ Δ, A ⊆ S) (t : BTree (Edge (Fin 6)))
    (heval : ∀ A, A ⊆ S → (t.eval A = true ↔ A ∈ Δ)) (hdepth : t.depth < S.card)
    (gsV : List (Equiv.Perm (Fin 6))) (gV : Equiv.Perm (Fin 6)) (m : ℕ)
    (hΔ : ∀ σ ∈ gV :: gsV, ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ)
    (hgp : ∀ h ∈ gsV, ∀ x, (h ^ p) x = x)
    (hcomm : ∀ h ∈ gsV, ∀ h' ∈ gsV, ∀ x, (h * h') x = (h' * h) x)
    (hn1 : ∀ h ∈ gsV, ∃ h' ∈ gsV, ∀ x, (h * gV) x = (gV * h') x)
    (hn2 : ∀ h ∈ gsV, ∃ h' ∈ gsV, ∀ x, (gV * h) x = (h' * gV) x)
    {k : ℕ} (f : Fin 6 → Fin 6 → Fin k) (hf : ∀ u v, f u v = f v u)
    (ra rb : Fin k → Fin 6) (hrab : ∀ j, ra j ≠ rb j) (hrj : ∀ j, f (ra j) (rb j) = j)
    (hcg : ∀ u v, f (gV u) (gV v) = f u v)
    (hcgs : ∀ h ∈ gsV, ∀ u v, f (h u) (h v) = f u v)
    (htr : ∀ u v : Fin 6, u ≠ v → ∃ h ∈ gsV, ∃ i ∈ List.range m,
        ((h * gV ^ i) (ra (f u v)) = u ∧ (h * gV ^ i) (rb (f u v)) = v) ∨
        ((h * gV ^ i) (ra (f u v)) = v ∧ (h * gV ^ i) (rb (f u v)) = u)) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => face (ecls f hf) T ∈ Δ),
      (-1 : ℤ) ^ T.card = 0 := by
  exact oliver_eq p Δ hdown hempty S hsub t heval hdepth (gsV.map edgePerm)
    (fun h hh => by
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
      rw [← edgePerm_pow, edgePerm_eq_one_of (hgp h0 hh0)])
    (fun h hh h' hh' => by
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
      obtain ⟨h1, hh1, rfl⟩ := List.mem_map.mp hh'
      rw [← edgePerm_mul, ← edgePerm_mul, edgePerm_eq_of (hcomm h0 hh0 h1 hh1)])
    (fun h hh => by
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
      exact hΔ h0 (List.mem_cons_of_mem _ hh0))
    (edgePerm gV) (hΔ gV List.mem_cons_self)
    (fun h hh => by
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
      obtain ⟨h1, hh1, he⟩ := hn1 h0 hh0
      exact ⟨edgePerm h1, List.mem_map_of_mem hh1, by
        rw [← edgePerm_mul, ← edgePerm_mul, edgePerm_eq_of he]⟩)
    (fun h hh => by
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
      obtain ⟨h1, hh1, he⟩ := hn2 h0 hh0
      exact ⟨edgePerm h1, List.mem_map_of_mem hh1, by
        rw [← edgePerm_mul, ← edgePerm_mul, edgePerm_eq_of he]⟩)
    (ecls f hf) (mkRep ra rb hrab) (fun j => hrj j)
    (forall_edge fun u v _ => hcg u v)
    (fun h hh => by
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
      exact forall_edge fun u v _ => hcgs h0 hh0 u v)
    (forall_edge fun u v huv => by
      have hne : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at huv
      obtain ⟨h0, hh0, i, -, hi⟩ := htr u v hne
      refine ⟨edgePerm h0, List.mem_map_of_mem hh0, i, ?_⟩
      rw [← edgePerm_pow, ← edgePerm_mul]
      apply Subtype.ext
      show Sym2.map (h0 * gV ^ i) s(ra (f u v), rb (f u v)) = s(u, v)
      rw [Sym2.map_mk, Sym2.eq_iff]
      exact hi)

/-- Indicator of membership in `Δ`. -/
def ind (Δ : Finset (Finset (Edge (Fin 6)))) (A : Finset (Edge (Fin 6))) : ℤ :=
  if A ∈ Δ then 1 else 0

lemma ind_mem01 (Δ : Finset (Finset (Edge (Fin 6)))) (A : Finset (Edge (Fin 6))) :
    0 ≤ ind Δ A ∧ ind Δ A ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_ind {Δ : Finset (Finset (Edge (Fin 6)))} {A B : Finset (Edge (Fin 6))}
    (h : A ∈ Δ → B ∈ Δ) : ind Δ A ≤ ind Δ B := by
  unfold ind
  by_cases hA : A ∈ Δ
  · simp [hA, h hA]
  · simp only [hA, if_false]; split_ifs <;> norm_num

lemma sum_filter_ind {k : ℕ} (Δ : Finset (Finset (Edge (Fin 6)))) (c : Edge (Fin 6) → Fin k) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => face c T ∈ Δ),
      (-1 : ℤ) ^ T.card = ∑ T, (-1 : ℤ) ^ T.card * ind Δ (face c T) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold ind
  split_ifs <;> simp

lemma face_empty {k : ℕ} (c : Edge (Fin 6) → Fin k) : face c ∅ = ∅ := by
  ext e; simp [face]

lemma face_univ {k : ℕ} (c : Edge (Fin 6) → Fin k) : face c Finset.univ = Finset.univ := by
  ext e; simp [face]

/-- The edge `{0, 1}`. -/
def f0 : Edge (Fin 6) := ⟨s(0, 1), by decide⟩

lemma ind_del (Δ : Finset (Finset (Edge (Fin 6)))) (F : Finset (Edge (Fin 6))) :
    ind (Δ.filter (fun A => f0 ∉ A)) F = if f0 ∈ F then 0 else ind Δ F := by
  unfold ind
  by_cases h : f0 ∈ F <;> simp [h, Finset.mem_filter]

lemma f0_mem_faceD (T : Finset (Fin 4)) : f0 ∈ face (ecls tD tD_symm) T ↔ (3 : Fin 4) ∈ T := by
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma face_mem_of_embed {Δ : Finset (Finset (Edge (Fin 6)))}
    (hiso : ∀ σ : Equiv.Perm (Fin 6), ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ)
    (hdown : DownClosed Δ) {kX kY : ℕ} {fX : Fin 6 → Fin 6 → Fin kX}
    (hfX : ∀ u v, fX u v = fX v u) {fY : Fin 6 → Fin 6 → Fin kY}
    (hfY : ∀ u v, fY u v = fY v u) (TX : Finset (Fin kX)) (TY : Finset (Fin kY))
    (σ : Equiv.Perm (Fin 6))
    (hV : ∀ u v : Fin 6, u ≠ v → fY u v ∈ TY → fX (σ u) (σ v) ∈ TX) :
    ind Δ (face (ecls fX hfX) TX) ≤ ind Δ (face (ecls fY hfY) TY) := by
  apply ind_le_ind
  intro hX
  have hE : ∀ e : Edge (Fin 6), ecls fY hfY e ∈ TY → ecls fX hfX (edgePerm σ e) ∈ TX :=
    forall_edge fun u v huv => hV u v (by rwa [Sym2.mk_isDiag_iff] at huv)
  rw [hiso σ]
  apply hdown _ hX
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hE y hy

/-- Relabel the queries of a decision tree by a permutation. -/
def BTree.relabel {E : Type*} (π : Equiv.Perm E) : BTree E → BTree E
  | .leaf b => .leaf b
  | .node e l r => .node (π e) (l.relabel π) (r.relabel π)

lemma BTree.depth_relabel {E : Type*} (π : Equiv.Perm E) (t : BTree E) :
    (t.relabel π).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node e l r ihl ihr => simp [BTree.relabel, BTree.depth, ihl, ihr]

lemma BTree.eval_relabel {E : Type*} [DecidableEq E] (π : Equiv.Perm E) (t : BTree E)
    (A : Finset E) : (t.relabel π).eval A = t.eval (actFace π⁻¹ A) := by
  induction t with
  | leaf b => rfl
  | node e l r ihl ihr =>
    have hmem : e ∈ actFace π⁻¹ A ↔ π e ∈ A := by
      rw [mem_actFace_iff]; simp [Equiv.Perm.inv_def]
    simp only [BTree.relabel, BTree.eval, ihl, ihr, hmem]

/-- **First query.** If a tree of depth `< 15` decides `Δ` (invariant under relabelling the
vertices), then `del({0,1})` is decided by a tree of depth `< 14` on the other 14 edges. -/
lemma first_query (Δ : Finset (Finset (Edge (Fin 6))))
    (hiso : ∀ σ : Equiv.Perm (Fin 6), ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ)
    (hempty : ∅ ∈ Δ) (huniv : Finset.univ ∉ Δ)
    (t : BTree (Edge (Fin 6))) (heval : ∀ A, t.eval A = true ↔ A ∈ Δ) (hdepth : t.depth < 15) :
    ∃ l : BTree (Edge (Fin 6)), l.depth < 14 ∧
      ∀ A, A ⊆ Finset.univ.erase f0 → (l.eval A = true ↔ A ∈ Δ.filter (fun A => f0 ∉ A)) := by
  cases t with
  | leaf b =>
    have h1 := heval ∅
    have h2 := heval Finset.univ
    simp only [BTree.eval] at h1 h2
    exact absurd (h1.mpr hempty) (fun hb => huniv (h2.mp hb))
  | node e0 l r =>
    rcases e0 with ⟨s0, hs0⟩
    induction s0 using Sym2.ind with
    | _ u0 v0 =>
      have hne : u0 ≠ v0 := by rwa [Sym2.mk_isDiag_iff] at hs0
      let w := Equiv.swap u0 0 v0
      let σ : Equiv.Perm (Fin 6) := Equiv.swap w 1 * Equiv.swap u0 0
      have hw0 : w ≠ 0 := by
        intro h
        apply hne
        apply (Equiv.swap u0 0).injective
        rw [Equiv.swap_apply_left]
        exact h.symm
      have hσu : σ u0 = 0 := by
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hw0) (by decide)
      have hσv : σ v0 = 1 := by
        simp only [σ, Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_left w 1
      have hπ : edgePerm σ ⟨s(u0, v0), hs0⟩ = f0 := by
        apply Subtype.ext
        show Sym2.map σ s(u0, v0) = s(0, 1)
        rw [Sym2.map_mk, hσu, hσv]
      refine ⟨l.relabel (edgePerm σ), ?_, ?_⟩
      · rw [BTree.depth_relabel]
        simp only [BTree.depth] at hdepth
        have := le_max_left l.depth r.depth
        omega
      · intro A hA
        have hf0A : f0 ∉ A := fun h => by simpa using hA h
        rw [BTree.eval_relabel]
        set B := actFace (edgePerm σ)⁻¹ A with hB
        have he0B : (⟨s(u0, v0), hs0⟩ : Edge (Fin 6)) ∉ B := by
          rw [hB, mem_actFace_iff]
          simp only [Equiv.Perm.inv_def, Equiv.symm_symm, hπ]
          exact hf0A
        have hAB : actFace (edgePerm σ) B = A := by
          rw [hB, ← actFace_mul, mul_inv_cancel, actFace_one]
        have h1 := heval B
        simp only [BTree.eval, he0B, if_false] at h1
        rw [h1, hiso σ B, hAB, Finset.mem_filter]
        exact ⟨fun h => ⟨h, hf0A⟩, fun h => h.1⟩

lemma sum_powerset_single {α : Type*} [DecidableEq α] (a : α) (F : Finset α → ℤ) :
    ∑ T ∈ ({a} : Finset α).powerset, F T = F ∅ + F {a} := by
  have h : ({a} : Finset α).powerset = insert ∅ {{a}} := by
    ext T; simp [Finset.subset_singleton_iff]
  rw [h, Finset.sum_insert (by simp), Finset.sum_singleton]

lemma ssum_fin2 (G : Finset (Fin 2) → ℤ) :
    ∑ T, (-1 : ℤ) ^ T.card * G T = G ∅ - G {0} - G {1} + G {0, 1} := by
  rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  simp [Finset.sum_powerset_insert, sum_powerset_single, Finset.card_insert_of_notMem]
  ring

lemma ssum_fin3 (G : Finset (Fin 3) → ℤ) :
    ∑ T, (-1 : ℤ) ^ T.card * G T =
      G ∅ - G {0} - G {1} - G {2} + G {0, 1} + G {0, 2} + G {1, 2} - G {0, 1, 2} := by
  rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [Finset.sum_powerset_insert, sum_powerset_single, Finset.card_insert_of_notMem]
  ring

lemma ssum_fin4 (G : Finset (Fin 4) → ℤ) :
    ∑ T, (-1 : ℤ) ^ T.card * G T = G ∅ - G {0} - G {1} - G {2} - G {3} + G {0, 1} + G {0, 2} +
      G {0, 3} + G {1, 2} + G {1, 3} + G {2, 3} - G {0, 1, 2} - G {0, 1, 3} - G {0, 2, 3} -
      G {1, 2, 3} + G {0, 1, 2, 3} := by
  rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sum_powerset_insert, sum_powerset_single, Finset.card_insert_of_notMem]
  ring

lemma ind_cases (Δ : Finset (Finset (Edge (Fin 6)))) (A : Finset (Edge (Fin 6))) :
    ind Δ A = 0 ∨ ind Δ A = 1 := by
  unfold ind; split_ifs <;> simp

lemma ind_face_empty {Δ : Finset (Finset (Edge (Fin 6)))} (hempty : ∅ ∈ Δ) {k : ℕ}
    {c : Edge (Fin 6) → Fin k} : ind Δ (face c ∅) = 1 := by
  rw [face_empty]; simp [ind, hempty]

lemma ind_face_full {Δ : Finset (Finset (Edge (Fin 6)))} (huniv : Finset.univ ∉ Δ) {k : ℕ}
    (c : Edge (Fin 6) → Fin k) (T : Finset (Fin k)) (hT : T = Finset.univ) :
    ind Δ (face c T) = 0 := by
  subst hT; rw [face_univ]; simp [ind, huniv]

lemma indD_in (Δ : Finset (Finset (Edge (Fin 6)))) (T : Finset (Fin 4)) (h : (3 : Fin 4) ∈ T) :
    ind (Δ.filter (fun A => f0 ∉ A)) (face (ecls tD tD_symm) T) = 0 := by
  rw [ind_del, if_pos ((f0_mem_faceD T).mpr h)]

lemma indD_out (Δ : Finset (Finset (Edge (Fin 6)))) (T : Finset (Fin 4)) (h : (3 : Fin 4) ∉ T) :
    ind (Δ.filter (fun A => f0 ∉ A)) (face (ecls tD tD_symm) T) =
      ind Δ (face (ecls tD tD_symm) T) := by
  rw [ind_del, if_neg (fun h' => h ((f0_mem_faceD T).mp h'))]

/-- Deleting the edge `{0,1}` keeps the symmetry under permutations fixing `{0,1}`. -/
lemma del_inv (Δ : Finset (Finset (Edge (Fin 6))))
    (hiso : ∀ σ : Equiv.Perm (Fin 6), ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ)
    (σ : Equiv.Perm (Fin 6)) (h0 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0))
    (A : Finset (Edge (Fin 6))) :
    A ∈ Δ.filter (fun A => f0 ∉ A) ↔ actFace (edgePerm σ) A ∈ Δ.filter (fun A => f0 ∉ A) := by
  have hf : edgePerm σ f0 = f0 := by
    apply Subtype.ext
    show Sym2.map σ s(0, 1) = s(0, 1)
    rw [Sym2.map_mk, Sym2.eq_iff]
    exact h0
  have hmem : f0 ∈ actFace (edgePerm σ) A ↔ f0 ∈ A := by
    rw [mem_actFace_iff]
    have : (edgePerm σ).symm f0 = f0 := by rw [Equiv.symm_apply_eq, hf]
    rw [this]
  simp only [Finset.mem_filter, hmem, ← hiso σ A]


set_option maxRecDepth 100000 in
/-- The final contradiction: Oliver's equations for the four groups, together with the
inclusions between their fixed faces, have no `0/1` solution. -/
lemma six_core (Δ : Finset (Finset (Edge (Fin 6))))
    (hiso : ∀ σ : Equiv.Perm (Fin 6), ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ)
    (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ) (huniv : Finset.univ ∉ Δ)
    (eqA : ∑ T ∈ (Finset.univ : Finset (Finset (Fin 2))).filter
      (fun T => face (ecls tA tA_symm) T ∈ Δ), (-1 : ℤ) ^ T.card = 0)
    (eqB : ∑ T ∈ (Finset.univ : Finset (Finset (Fin 3))).filter
      (fun T => face (ecls tB tB_symm) T ∈ Δ), (-1 : ℤ) ^ T.card = 0)
    (eqC : ∑ T ∈ (Finset.univ : Finset (Finset (Fin 3))).filter
      (fun T => face (ecls tC tC_symm) T ∈ Δ), (-1 : ℤ) ^ T.card = 0)
    (eqD : ∑ T ∈ (Finset.univ : Finset (Finset (Fin 4))).filter
      (fun T => face (ecls tD tD_symm) T ∈ Δ.filter (fun A => f0 ∉ A)), (-1 : ℤ) ^ T.card = 0) :
    False := by
  rw [sum_filter_ind, ssum_fin2, ind_face_empty hempty,
    ind_face_full huniv (ecls tA tA_symm) ({0, 1} : Finset (Fin 2)) (by decide)] at eqA
  rw [sum_filter_ind, ssum_fin3, ind_face_empty hempty,
    ind_face_full huniv (ecls tB tB_symm) ({0, 1, 2} : Finset (Fin 3)) (by decide)] at eqB
  rw [sum_filter_ind, ssum_fin3, ind_face_empty hempty,
    ind_face_full huniv (ecls tC tC_symm) ({0, 1, 2} : Finset (Fin 3)) (by decide)] at eqC
  rw [sum_filter_ind, ssum_fin4] at eqD
  rw [indD_out Δ ∅ (by decide),
    indD_out Δ {0} (by decide),
    indD_out Δ {1} (by decide),
    indD_out Δ {2} (by decide),
    indD_in Δ {3} (by decide),
    indD_out Δ {0, 1} (by decide),
    indD_out Δ {0, 2} (by decide),
    indD_in Δ {0, 3} (by decide),
    indD_out Δ {1, 2} (by decide),
    indD_in Δ {1, 3} (by decide),
    indD_in Δ {2, 3} (by decide),
    indD_out Δ {0, 1, 2} (by decide),
    indD_in Δ {0, 1, 3} (by decide),
    indD_in Δ {0, 2, 3} (by decide),
    indD_in Δ {1, 2, 3} (by decide),
    indD_in Δ {0, 1, 2, 3} (by decide), ind_face_empty hempty] at eqD
  have f_a1_a0 := face_mem_of_embed hiso hdown tA_symm tA_symm ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) s_a1_a0 (by decide +kernel)
  have f_b0_b2 := face_mem_of_embed hiso hdown tB_symm tB_symm ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) s_b0_b2 (by decide +kernel)
  have f_b2_b0 := face_mem_of_embed hiso hdown tB_symm tB_symm ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) s_b0_b2 (by decide +kernel)
  have f_b01_b12 := face_mem_of_embed hiso hdown tB_symm tB_symm ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) s_b0_b2 (by decide +kernel)
  have f_b12_b01 := face_mem_of_embed hiso hdown tB_symm tB_symm ({1, 2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) s_b0_b2 (by decide +kernel)
  have f_c12_c0 := face_mem_of_embed hiso hdown tC_symm tC_symm ({1, 2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) s_c12_c0 (by decide +kernel)
  have f_c2_a0 := face_mem_of_embed hiso hdown tC_symm tA_symm ({2} : Finset (Fin 3)) ({0} : Finset (Fin 2)) s_c2_a0 (by decide +kernel)
  have f_a0_c2 := face_mem_of_embed hiso hdown tA_symm tC_symm ({0} : Finset (Fin 2)) ({2} : Finset (Fin 3)) s_a0_c2 (by decide +kernel)
  have f_c01_a1 := face_mem_of_embed hiso hdown tC_symm tA_symm ({0, 1} : Finset (Fin 3)) ({1} : Finset (Fin 2)) s_c2_a0 (by decide +kernel)
  have f_a1_c01 := face_mem_of_embed hiso hdown tA_symm tC_symm ({1} : Finset (Fin 2)) ({0, 1} : Finset (Fin 3)) s_a0_c2 (by decide +kernel)
  have f_c02_b1 := face_mem_of_embed hiso hdown tC_symm tB_symm ({0, 2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) s_a0_c2 (by decide +kernel)
  have f_b1_c02 := face_mem_of_embed hiso hdown tB_symm tC_symm ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) s_c2_a0 (by decide +kernel)
  have f_c1_b02 := face_mem_of_embed hiso hdown tC_symm tB_symm ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) s_a0_c2 (by decide +kernel)
  have f_b02_c1 := face_mem_of_embed hiso hdown tB_symm tC_symm ({0, 2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) s_c2_a0 (by decide +kernel)
  have f_c12_c1 := face_mem_of_embed hiso hdown tC_symm tC_symm ({1, 2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) 1 (by decide +kernel)
  have f_b1_d2 := face_mem_of_embed hiso hdown tB_symm tD_symm ({1} : Finset (Fin 3)) ({2} : Finset (Fin 4)) s_c2_a0 (by decide +kernel)
  have f_a0_d1 := face_mem_of_embed hiso hdown tA_symm tD_symm ({0} : Finset (Fin 2)) ({1} : Finset (Fin 4)) s_a0_d1 (by decide +kernel)
  have f_d02_a1 := face_mem_of_embed hiso hdown tD_symm tA_symm ({0, 2} : Finset (Fin 4)) ({1} : Finset (Fin 2)) s_a0_d1 (by decide +kernel)
  have f_d012_d02 := face_mem_of_embed hiso hdown tD_symm tD_symm ({0, 1, 2} : Finset (Fin 4)) ({0, 2} : Finset (Fin 4)) 1 (by decide +kernel)
  have f_d01_d0 := face_mem_of_embed hiso hdown tD_symm tD_symm ({0, 1} : Finset (Fin 4)) ({0} : Finset (Fin 4)) 1 (by decide +kernel)
  have f_d12_b0 := face_mem_of_embed hiso hdown tD_symm tB_symm ({1, 2} : Finset (Fin 4)) ({0} : Finset (Fin 3)) s_d12_b0 (by decide +kernel)
  have f_b01_d0 := face_mem_of_embed hiso hdown tB_symm tD_symm ({0, 1} : Finset (Fin 3)) ({0} : Finset (Fin 4)) 1 (by decide +kernel)
  have f_d01_b02 := face_mem_of_embed hiso hdown tD_symm tB_symm ({0, 1} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) s_a0_c2 (by decide +kernel)
  have f_b02_b0 := face_mem_of_embed hiso hdown tB_symm tB_symm ({0, 2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) 1 (by decide +kernel)
  obtain ⟨b0l, b0u⟩ := ind_mem01 Δ (face (ecls tA tA_symm) ({0} : Finset (Fin 2)))
  obtain ⟨b1l, b1u⟩ := ind_mem01 Δ (face (ecls tA tA_symm) ({1} : Finset (Fin 2)))
  obtain ⟨b2l, b2u⟩ := ind_mem01 Δ (face (ecls tB tB_symm) ({0} : Finset (Fin 3)))
  obtain ⟨b3l, b3u⟩ := ind_mem01 Δ (face (ecls tB tB_symm) ({1} : Finset (Fin 3)))
  obtain ⟨b4l, b4u⟩ := ind_mem01 Δ (face (ecls tB tB_symm) ({2} : Finset (Fin 3)))
  obtain ⟨b5l, b5u⟩ := ind_mem01 Δ (face (ecls tB tB_symm) ({0, 1} : Finset (Fin 3)))
  obtain ⟨b6l, b6u⟩ := ind_mem01 Δ (face (ecls tB tB_symm) ({0, 2} : Finset (Fin 3)))
  obtain ⟨b7l, b7u⟩ := ind_mem01 Δ (face (ecls tB tB_symm) ({1, 2} : Finset (Fin 3)))
  obtain ⟨b8l, b8u⟩ := ind_mem01 Δ (face (ecls tC tC_symm) ({0} : Finset (Fin 3)))
  obtain ⟨b9l, b9u⟩ := ind_mem01 Δ (face (ecls tC tC_symm) ({1} : Finset (Fin 3)))
  obtain ⟨b10l, b10u⟩ := ind_mem01 Δ (face (ecls tC tC_symm) ({2} : Finset (Fin 3)))
  obtain ⟨b11l, b11u⟩ := ind_mem01 Δ (face (ecls tC tC_symm) ({0, 1} : Finset (Fin 3)))
  obtain ⟨b12l, b12u⟩ := ind_mem01 Δ (face (ecls tC tC_symm) ({0, 2} : Finset (Fin 3)))
  obtain ⟨b13l, b13u⟩ := ind_mem01 Δ (face (ecls tC tC_symm) ({1, 2} : Finset (Fin 3)))
  obtain ⟨b14l, b14u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({0} : Finset (Fin 4)))
  obtain ⟨b15l, b15u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({1} : Finset (Fin 4)))
  obtain ⟨b16l, b16u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({2} : Finset (Fin 4)))
  obtain ⟨b17l, b17u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({0, 1} : Finset (Fin 4)))
  obtain ⟨b18l, b18u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({0, 2} : Finset (Fin 4)))
  obtain ⟨b19l, b19u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({1, 2} : Finset (Fin 4)))
  obtain ⟨b20l, b20u⟩ := ind_mem01 Δ (face (ecls tD tD_symm) ({0, 1, 2} : Finset (Fin 4)))
  rcases ind_cases Δ (face (ecls tA tA_symm) ({1} : Finset (Fin 2))) with h1 | h1 <;>
  rcases ind_cases Δ (face (ecls tB tB_symm) ({0} : Finset (Fin 3))) with h2 | h2 <;>
  rcases ind_cases Δ (face (ecls tB tB_symm) ({0, 1} : Finset (Fin 3))) with h3 | h3 <;>
  omega

/-- **Kahn–Saks–Sturtevant (1984): `n = 6`.** Every nontrivial monotone graph property on six
vertices is evasive. -/
theorem evasive_six (P : SimpleGraph (Fin 6) → Prop) (hP : NontrivialMonotoneProperty 6 P)
    (t : DTree 6) (ht : ∀ G, t.eval G = true ↔ P G) : 15 ≤ t.depth := by
  let e : Fin 6 ≃ Fin 6 := Equiv.refl _
  let PF : SimpleGraph (Fin 6) → Prop := fun G => P (G.comap e)
  have hPF_iso : ∀ G H : SimpleGraph (Fin 6), Nonempty (G ≃g H) → (PF G ↔ PF H) := by
    intro G H ⟨iso⟩
    refine hP.1 (G.comap e) (H.comap e) ⟨⟨(e.trans iso.toEquiv).trans e.symm, ?_⟩⟩
    intro u v
    simp only [SimpleGraph.comap_adj, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact iso.map_rel_iff
  have hPF_mono : ∀ G H : SimpleGraph (Fin 6), G ≤ H → PF G → PF H :=
    fun G H hGH hG => hP.2.1 (G.comap e) (H.comap e) (fun _ _ h => hGH h) hG
  have hPF_top : PF ⊤ := by
    rcases hP.2.2.1 with ⟨G, hG⟩
    have hle : G ≤ (⊤ : SimpleGraph (Fin 6)).comap e := fun u v huv => by
      simp [SimpleGraph.comap_adj, e.injective.ne (G.ne_of_adj huv)]
    exact hP.2.1 G _ hle hG
  have hPF_bot : ¬ PF ⊥ := by
    rcases hP.2.2.2 with ⟨G, hG⟩
    intro hbot
    exact hG (hP.2.1 ((⊥ : SimpleGraph (Fin 6)).comap e) G (fun _ _ h => by simp at h) hbot)
  let Δ : Finset (Finset (Edge (Fin 6))) := Finset.univ.filter (fun A => ¬ PF (graphOf A))
  have hΔ_down : DownClosed Δ := by
    intro A hA B hBA
    have hnot : ¬ PF (graphOf A) := (Finset.mem_filter.mp hA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hB => hnot (hPF_mono _ _ (graphOf_mono hBA) hB)⟩
  have hΔ_empty : ∅ ∈ Δ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [graphOf_empty]⟩
  have hΔ_univ : Finset.univ ∉ Δ := by
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not, graphOf_univ]
    exact hPF_top
  have hiso : ∀ σ : Equiv.Perm (Fin 6), ∀ A, A ∈ Δ ↔ actFace (edgePerm σ) A ∈ Δ := by
    intro σ A
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (hPF_iso _ _ (graphOf_actFace_iso σ A))
  by_contra hlt
  push Not at hlt
  let t' : BTree (Edge (Fin 6)) := translateDTree e t
  have hcard : (Finset.univ : Finset (Edge (Fin 6))).card = 15 := by
    rw [Finset.card_univ, card_edge_eq_choose_two, Fintype.card_fin]; rfl
  have ht'_depth : t'.depth < (Finset.univ : Finset (Edge (Fin 6))).card := by
    rw [hcard]
    exact lt_of_le_of_lt (depth_translateDTree_le e t) hlt
  have ht'_eval : ∀ A : Finset (Edge (Fin 6)), A ⊆ Finset.univ → (t'.eval A = true ↔ A ∈ Δ) := by
    intro A _
    have h3 : t'.eval A = !(t.eval ((graphOf A).comap e)) := by
      convert eval_translateDTree e t A
    rw [h3]
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, PF]
    have hiff := ht ((graphOf A).comap e)
    cases hval : t.eval ((graphOf A).comap e) <;> simp [hval] at hiff ⊢ <;> exact hiff
  have hsubU : ∀ A ∈ Δ, A ⊆ (Finset.univ : Finset (Edge (Fin 6))) :=
    fun _ _ => Finset.subset_univ _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have eqA := oliver_six 2 Δ hΔ_down hΔ_empty Finset.univ hsubU t' ht'_eval ht'_depth
    gsA gA 3 (fun σ _ => hiso σ) A_gp A_comm A_n1 A_n2 tA tA_symm raA rbA A_rab A_rj A_cg A_cgs A_tr
  have eqB := oliver_six 3 Δ hΔ_down hΔ_empty Finset.univ hsubU t' ht'_eval ht'_depth
    gsB 1 1 (fun σ _ => hiso σ) B_gp B_comm B_n1 B_n2 tB tB_symm raB rbB B_rab B_rj B_cg B_cgs B_tr
  have eqC := oliver_six 2 Δ hΔ_down hΔ_empty Finset.univ hsubU t' ht'_eval ht'_depth
    gsC gC 6 (fun σ _ => hiso σ) C_gp C_comm C_n1 C_n2 tC tC_symm raC rbC C_rab C_rj C_cg C_cgs C_tr
  obtain ⟨l, hl, hleval⟩ := first_query Δ hiso hΔ_empty hΔ_univ t'
    (fun A => ht'_eval A (Finset.subset_univ A)) (lt_of_lt_of_eq ht'_depth hcard)
  have hdown' : DownClosed (Δ.filter (fun A => f0 ∉ A)) := by
    intro A hA B hBA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hΔ_down A hA.1 B hBA, fun h => hA.2 (hBA h)⟩
  have hempty' : ∅ ∈ Δ.filter (fun A => f0 ∉ A) :=
    Finset.mem_filter.mpr ⟨hΔ_empty, Finset.notMem_empty _⟩
  have hsub' : ∀ A ∈ Δ.filter (fun A => f0 ∉ A), A ⊆ Finset.univ.erase f0 := by
    intro A hA x hx
    rw [Finset.mem_filter] at hA
    exact Finset.mem_erase.mpr ⟨fun h => hA.2 (h ▸ hx), Finset.mem_univ _⟩
  have hl' : l.depth < (Finset.univ.erase f0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]; omega
  have eqD := oliver_six 2 (Δ.filter (fun A => f0 ∉ A)) hdown' hempty' (Finset.univ.erase f0)
    hsub' l hleval hl' gsD gD 2 (fun σ hσ => del_inv Δ hiso σ (D_fix σ hσ))
    D_gp D_comm D_n1 D_n2 tD tD_symm raD rbD D_rab D_rj D_cg D_cgs D_tr
  exact six_core Δ hiso hΔ_down hΔ_empty hΔ_univ eqA eqB eqC eqD

end OMA.Ev6

theorem OMA.solution : OMA.R_wpc_evasiveness_conjecture_R1_H1_R1.H1 :=
  fun P hP t ht => OMA.Ev6.evasive_six P hP t ht
