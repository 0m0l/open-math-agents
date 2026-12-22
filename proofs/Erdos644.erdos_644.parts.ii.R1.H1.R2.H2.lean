import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R2
import Mathlib

/-!
The five-edge transversal bound of Erdős, Fon-Der-Flaass, Kostochka and Tuza.
The disjoint-edge argument and the complete-family construction are presented in
Michelle Sweering, *Covering Problems in Hypergraphs*, Proposition 4.5.
-/

open Finset Filter Asymptotics

private lemma hits_of_large_inter {V : Type} [DecidableEq V] {A B S : Finset V}
    (hS : S ⊆ A) (hcard : A.card < S.card + (A ∩ B).card) :
    ∃ x ∈ S, x ∈ B := by
  by_contra! h
  have hd : Disjoint S (A ∩ B) := disjoint_left.mpr fun x hx hxAB =>
    h x hx (mem_inter.mp hxAB).2
  have hsub : S ∪ (A ∩ B) ⊆ A := union_subset hS inter_subset_left
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd] at hle
  omega

private lemma union_hits {V : Type} [DecidableEq V] {F : Set (Finset V)} {A S : Finset V}
    (h : ∀ e ∈ F, Disjoint A e → ∃ x ∈ S, x ∈ e) :
    ∀ e ∈ F, ∃ x ∈ A ∪ S, x ∈ e := by
  intro e he
  by_cases hd : Disjoint A e
  · obtain ⟨x, hx, hxe⟩ := h e he hd
    exact ⟨x, mem_union_right A hx, hxe⟩
  · obtain ⟨x, hx, hxe⟩ := not_disjoint_iff.mp hd
    exact ⟨x, mem_union_left S hx, hxe⟩

private lemma five_upper (k : ℕ) :
    Hypergraph.subfamilyTransversalBound k 5 2 ≤ ((k + (k + 3) / 4 : ℕ) : ℕ∞) := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine iInf_le_of_le (k + (k + 3) / 4) (iInf_le_of_le ?_ le_rfl)
  intro V F hsize hlocal
  by_cases hF : F.Nonempty
  · obtain ⟨A, hA⟩ := hF
    by_cases hB : ∃ B ∈ F, Disjoint A B
    · obtain ⟨B, hB, hAB⟩ := hB
      by_cases hD : ∃ D ∈ F, Disjoint A D ∧ 4 * (B ∩ D).card ≤ 3 * k
      · obtain ⟨D, hD, hAD, hsmall⟩ := hD
        let C := B ∩ D
        -- A two-point transversal of five edges must hit both residual edges inside A.
        have hpair (G H : Finset V) (hG : G ∈ F) (hH : H ∈ F)
            (hCG : Disjoint C G) (hCH : Disjoint C H) :
            ∃ x ∈ A, x ∈ G ∧ x ∈ H := by
          let E : Finset (Finset V) := {A, B, D, G, H}
          have hEF : (E : Set (Finset V)) ⊆ F := by
            simpa only [E, coe_insert, coe_singleton, Set.insert_subset_iff,
              Set.singleton_subset_iff] using ⟨hA, hB, hD, hG, hH⟩
          obtain ⟨S, hS, hhit⟩ := hlocal E hEF card_le_five
          obtain ⟨x, hxS, hxA⟩ := hhit A (by simp [E])
          obtain ⟨y, hyS, hyB⟩ := hhit B (by simp [E])
          have hxy : x ≠ y := by
            rintro rfl
            exact disjoint_left.mp hAB hxA hyB
          have hsub : ({x, y} : Finset V) ⊆ S := by
            simpa only [insert_subset_iff, singleton_subset_iff] using ⟨hxS, hyS⟩
          have hSxy : {x, y} = S := eq_of_subset_of_card_le hsub (by simpa [hxy] using hS)
          rw [← hSxy] at hhit
          have hxyHit (e : Finset V) (he : e ∈ E) : x ∈ e ∨ y ∈ e := by
            obtain ⟨z, hz, hze⟩ := hhit e he
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Or.inl hze
            · exact Or.inr hze
          have hyD := (hxyHit D (by simp [E])).resolve_left (disjoint_left.mp hAD hxA)
          have hyC : y ∈ C := mem_inter.mpr ⟨hyB, hyD⟩
          exact ⟨x, hxA, (hxyHit G (by simp [E])).resolve_right (disjoint_left.mp hCG hyC),
            (hxyHit H (by simp [E])).resolve_right (disjoint_left.mp hCH hyC)⟩
        let t := (k + 1) / 2
        -- A pairwise-intersecting family of subsets of A has a transversal of size at most t.
        have hres : ∃ T : Finset V, T.card ≤ t ∧
            ∀ G ∈ F, Disjoint C G → ∃ x ∈ T, x ∈ G := by
          by_cases hG : ∃ G ∈ F, Disjoint C G ∧ (A ∩ G).card ≤ t
          · obtain ⟨G, hG, hCG, hGt⟩ := hG
            refine ⟨A ∩ G, hGt, fun H hH hCH => ?_⟩
            obtain ⟨x, hxA, hxG, hxH⟩ := hpair G H hG hH hCG hCH
            exact ⟨x, mem_inter.mpr ⟨hxA, hxG⟩, hxH⟩
          · obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq (s := A)
              (show t ≤ A.card by rw [hsize A hA]; dsimp [t]; omega)
            refine ⟨T, hT.le, fun G hGF hCG => hits_of_large_inter hTA ?_⟩
            have hGt : t < (A ∩ G).card := lt_of_not_ge fun h => hG ⟨G, hGF, hCG, h⟩
            rw [hT, hsize A hA]
            dsimp [t] at *
            omega
        obtain ⟨T, hT, hhit⟩ := hres
        refine ⟨C ∪ T, (card_union_le C T).trans ?_, union_hits hhit⟩
        dsimp [C, t] at hT ⊢
        omega
      · obtain ⟨T, hTB, hT⟩ := exists_subset_card_eq (s := B)
          (show (k + 3) / 4 ≤ B.card by rw [hsize B hB]; omega)
        refine ⟨A ∪ T, (card_union_le A T).trans (by rw [hsize A hA, hT]), union_hits ?_⟩
        intro D hDF hAD
        have hlarge : 3 * k < 4 * (B ∩ D).card :=
          lt_of_not_ge fun h => hD ⟨D, hDF, hAD, h⟩
        apply hits_of_large_inter hTB
        rw [hsize B hB, hT]
        omega
    · refine ⟨A, by rw [hsize A hA]; omega, fun e he => ?_⟩
      exact not_disjoint_iff.mp fun hd => hB ⟨e, he, hd⟩
  · exact ⟨∅, by simp, fun e he => (hF ⟨e, he⟩).elim⟩

/-- Three pairwise intersecting pairs form either a triangle or a star. -/
private lemma card_of_intersecting_pairs {I : Type} [DecidableEq I] {R : I → I → Prop}
    (P : Finset (Finset I)) (hcard : ∀ s ∈ P, s.card = 2)
    (hmeet : ∀ s ∈ P, ∀ t ∈ P, ∃ i ∈ s, i ∈ t)
    (hrel : ∀ s ∈ P, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j)
    (htriangle : ∀ i j l, R i j → R i l → R j l → False)
    (hstar : ∀ i j l m, j ≠ l → j ≠ m → l ≠ m → R i j → R i l → R i m → False) :
    P.card ≤ 2 := by
  by_contra! h
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_card_eq (show 3 ≤ P.card by omega)
  obtain ⟨s, t, u, hst, hsu, htu, rfl⟩ := card_eq_three.mp hQ
  have hs : s ∈ P := hQP (by simp)
  have ht : t ∈ P := hQP (by simp)
  have hu : u ∈ P := hQP (by simp)
  obtain ⟨i, his, hit⟩ := hmeet s hs t ht
  have pair {p : Finset I} (hp : p ∈ P) (hi : i ∈ p) :
      ∃ j, i ≠ j ∧ p = {i, j} := by
    have hc : (p.erase i).card = 1 := by rw [card_erase_of_mem hi, hcard p hp]
    obtain ⟨j, hej⟩ := card_eq_one.mp hc
    have hj : j ∈ p.erase i := by simp [hej]
    exact ⟨j, (ne_of_mem_erase hj).symm, by rw [← hej, insert_erase hi]⟩
  obtain ⟨j, hij, hsEq⟩ := pair hs his
  obtain ⟨l, hil, htEq⟩ := pair ht hit
  have hjl : j ≠ l := fun e => hst (by rw [hsEq, htEq, e])
  have hsR := hrel s hs i his j (by simp [hsEq]) hij
  have htR := hrel t ht i hit l (by simp [htEq]) hil
  by_cases hiu : i ∈ u
  · obtain ⟨m, him, huEq⟩ := pair hu hiu
    exact hstar i j l m hjl (fun e => hsu (by rw [hsEq, huEq, e]))
      (fun e => htu (by rw [htEq, huEq, e])) hsR htR
      (hrel u hu i hiu m (by simp [huEq]) him)
  · have other {p : Finset I} {a : I} (hp : p ∈ P) (hpEq : p = {i, a}) : a ∈ u := by
      obtain ⟨x, hxp, hxu⟩ := hmeet p hp u hu
      rw [hpEq, mem_insert, mem_singleton] at hxp
      rcases hxp with rfl | rfl
      · exact (hiu hxu).elim
      · exact hxu
    exact htriangle i j l hsR htR (hrel u hu j (other hs hsEq) l (other ht htEq) hjl)

/-- If an edge is disjoint from three others, one point hits all its disjoint neighbors and
a second point hits the edge itself and the possible remaining edge. -/
private lemma pair_of_three_disjoint_neighbors {n k : ℕ} (A : Fin 5 → Finset (Fin n))
    (hA : ∀ i, (A i).card = k) (hk : 0 < k) (hn : 4 * n < 9 * k)
    (i j l m : Fin 5) (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m)
    (hij : Disjoint (A i) (A j)) (hil : Disjoint (A i) (A l)) (him : Disjoint (A i) (A m)) :
    ∃ x y : Fin n, ∀ a, x ∈ A a ∨ y ∈ A a := by
  classical
  let D := univ.filter fun a => Disjoint (A i) (A a)
  have hiA : (A i).Nonempty := card_pos.mp (by rw [hA]; exact hk)
  have hiD : i ∉ D := by
    intro hi
    obtain ⟨v, hv⟩ := hiA
    exact disjoint_left.mp (mem_filter.mp hi).2 hv hv
  have hjD : j ∈ D := mem_filter.mpr ⟨mem_univ _, hij⟩
  have hlD : l ∈ D := mem_filter.mpr ⟨mem_univ _, hil⟩
  have hmD : m ∈ D := mem_filter.mpr ⟨mem_univ _, him⟩
  have hDge : 3 ≤ D.card := by
    have hsub : ({j, l, m} : Finset (Fin 5)) ⊆ D := by
      simpa only [insert_subset_iff, singleton_subset_iff] using ⟨hjD, hlD, hmD⟩
    simpa [hjl, hjm, hlm] using card_le_card hsub
  have hDC : Dᶜ.card = 5 - D.card := by rw [card_compl, Fintype.card_fin]
  have hiDC : i ∈ Dᶜ := mem_compl.mpr hiD
  have hDCpos : 0 < Dᶜ.card := card_pos.mpr ⟨i, hiDC⟩
  have hDle : D.card ≤ 4 := by omega
  let W := (A i)ᶜ
  have hW : W.card = n - k := by rw [show W = (A i)ᶜ from rfl, card_compl, Fintype.card_fin, hA]
  have hsub (a : Fin 5) (ha : a ∈ D) : A a ⊆ W := by
    intro v hv
    exact mem_compl.mpr fun hvi => disjoint_left.mp (mem_filter.mp ha).2 hvi hv
  have htwo : 2 * k ≤ n := by
    have h := card_le_card (hsub j hjD)
    rw [hA, hW] at h
    omega
  -- The union of the complements in W has size at most 4(n - 2k).
  -- The complement count also appears in Erdos644.erdos_644.parts.ii.R1.H2 (@alireza-karimi).
  let U := D.biUnion fun a => W \ A a
  have hU : U.card < W.card := calc
    U.card ≤ ∑ a ∈ D, (W \ A a).card := card_biUnion_le
    _ = D.card * (n - 2 * k) := sum_const_nat fun a ha => by
      rw [card_sdiff_of_subset (hsub a ha), hW, hA]
      omega
    _ ≤ 4 * (n - 2 * k) := Nat.mul_le_mul_right _ hDle
    _ < W.card := by rw [hW]; omega
  obtain ⟨y, hyW, hyU⟩ := exists_mem_notMem_of_card_lt_card hU
  have hy (a : Fin 5) (ha : a ∈ D) : y ∈ A a := by
    by_contra h
    exact hyU (mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨hyW, h⟩⟩)
  let L := Dᶜ.erase i
  have hL : L.card ≤ 1 := by
    change (Dᶜ.erase i).card ≤ 1
    rw [card_erase_of_mem hiDC]
    omega
  obtain ⟨x, hxi, hx⟩ : ∃ x ∈ A i, ∀ a ∈ L, x ∈ A a := by
    by_cases hLne : L.Nonempty
    · obtain ⟨a, ha⟩ := hLne
      have haD : a ∉ D := mem_compl.mp (mem_erase.mp ha).2
      have hia : ¬ Disjoint (A i) (A a) := fun h => haD (mem_filter.mpr ⟨mem_univ _, h⟩)
      obtain ⟨x, hxi, hxa⟩ := not_disjoint_iff.mp hia
      refine ⟨x, hxi, fun b hb => ?_⟩
      rwa [card_le_one.mp hL b hb a ha]
    · obtain ⟨x, hxi⟩ := hiA
      exact ⟨x, hxi, fun a ha => (hLne ⟨a, ha⟩).elim⟩
  refine ⟨x, y, fun a => ?_⟩
  by_cases haD : a ∈ D
  · exact Or.inr (hy a haD)
  · left
    by_cases hai : a = i
    · simpa only [hai] using hxi
    · exact hx a (mem_erase.mpr ⟨hai, mem_compl.mpr haD⟩)

/-- Five `k`-sets on fewer than `9k/4` vertices have a two-point transversal. -/
private lemma five_indexed {n k : ℕ} (A : Fin 5 → Finset (Fin n))
    (hA : ∀ i, (A i).card = k) (hk : 0 < k) (hn : 4 * n < 9 * k) :
    ∃ x y : Fin n, ∀ i, x ∈ A i ∨ y ∈ A i := by
  classical
  by_contra hbad
  let hit (x : Fin n) : Finset (Fin 5) := univ.filter fun i => x ∈ A i
  let miss (x : Fin n) := (hit x)ᶜ
  have hmiss (x : Fin n) (i : Fin 5) : i ∈ miss x ↔ x ∉ A i := by simp [miss, hit]
  have hmeet (x y : Fin n) : ∃ i ∈ miss x, i ∈ miss y := by
    by_contra h
    apply hbad
    refine ⟨x, y, fun i => ?_⟩
    by_contra! hnmem
    exact h ⟨i, (hmiss x i).mpr hnmem.1, (hmiss y i).mpr hnmem.2⟩
  have hmiss2 (x : Fin n) : 2 ≤ (miss x).card := by
    by_contra! h
    obtain ⟨i, hi, -⟩ := hmeet x x
    obtain ⟨y, hy⟩ : (A i).Nonempty := card_pos.mp (by rw [hA]; exact hk)
    obtain ⟨j, hj, hjy⟩ := hmeet x y
    have hji : j = i := card_le_one.mp (by omega) j hj i hi
    exact (hmiss y j).mp hjy (hji.symm ▸ hy)
  have hmiss_card (x : Fin n) : (miss x).card = 5 - (hit x).card := by
    rw [show miss x = (hit x)ᶜ from rfl, card_compl, Fintype.card_fin]
  -- The missed pairs of vertices of degree three are pairwise intersecting.
  let D := univ.filter fun x => (miss x).card = 2
  let P := D.image miss
  have hP (s : Finset (Fin 5)) (hs : s ∈ P) : s.card = 2 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hx).2
  have hPmeet (s : Finset (Fin 5)) (hs : s ∈ P) (t : Finset (Fin 5)) (ht : t ∈ P) :
      ∃ i ∈ s, i ∈ t := by
    obtain ⟨x, -, rfl⟩ := mem_image.mp hs
    obtain ⟨y, -, rfl⟩ := mem_image.mp ht
    exact hmeet x y
  have hdis (s : Finset (Fin 5)) (hs : s ∈ P) (i : Fin 5) (hi : i ∈ s)
      (j : Fin 5) (hj : j ∈ s) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    have hEq : s = {i, j} := by
      symm
      apply eq_of_subset_of_card_le
      · simpa only [insert_subset_iff, singleton_subset_iff] using ⟨hi, hj⟩
      · simp [hij, hP s hs]
    obtain ⟨x, -, hxs⟩ := mem_image.mp hs
    refine disjoint_left.mpr fun y hyi hyj => ?_
    obtain ⟨l, hlx, hly⟩ := hmeet x y
    rw [hxs, hEq, mem_insert, mem_singleton] at hlx
    rcases hlx with hli | hlj
    · exact (hmiss y i).mp (hli ▸ hly) hyi
    · exact (hmiss y j).mp (hlj ▸ hly) hyj
  have htriangle (i j l : Fin 5) (hij : Disjoint (A i) (A j))
      (hil : Disjoint (A i) (A l)) (hjl : Disjoint (A j) (A l)) : False := by
    -- Three disjoint edges occupy 3k vertices (Erdos644.erdos_644.parts.ii.R1.H1.R1.H1,
    -- @alireza-karimi).
    have hc := card_le_univ ((A i ∪ A j) ∪ A l)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hil, hjl⟩),
      card_union_of_disjoint hij, hA i, hA j, hA l, Fintype.card_fin] at hc
    omega
  have hPsmall : P.card ≤ 2 :=
    card_of_intersecting_pairs P hP hPmeet hdis htriangle fun i j l m hjl hjm hlm hij hil him =>
      hbad (pair_of_three_disjoint_neighbors A hA hk hn i j l m hjl hjm hlm hij hil him)
  -- Each missed pair consists of disjoint edges, leaving at most n - 2k vertices of its type.
  have hD : D.card ≤ 2 * (n - 2 * k) := calc
    D.card = ∑ s ∈ P, (D.filter fun x => miss x = s).card := card_eq_sum_card_image miss D
    _ ≤ ∑ _s ∈ P, (n - 2 * k) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨i, j, hij, heq⟩ := card_eq_two.mp (hP s hs)
      have hi : i ∈ s := by simp [heq]
      have hj : j ∈ s := by simp [heq]
      have hsub : D.filter (fun x => miss x = s) ⊆ (A i ∪ A j)ᶜ := by
        intro x hx
        have hxs := (mem_filter.mp hx).2
        exact mem_compl.mpr fun h => (mem_union.mp h).elim
          ((hmiss x i).mp (hxs ▸ hi)) ((hmiss x j).mp (hxs ▸ hj))
      calc
        _ ≤ ((A i ∪ A j)ᶜ).card := card_le_card hsub
        _ = n - 2 * k := by
          rw [card_compl, Fintype.card_fin, card_union_of_disjoint (hdis s hs i hi j hj hij), hA, hA]
          omega
    _ = P.card * (n - 2 * k) := by simp
    _ ≤ 2 * (n - 2 * k) := Nat.mul_le_mul_right _ hPsmall
  have hdeg (x : Fin n) : (hit x).card ≤ 2 + (if x ∈ D then 1 else 0) := by
    have hc := hmiss_card x
    have h2 := hmiss2 x
    by_cases hx : x ∈ D
    · simp only [hx, if_true]
      omega
    · have hnot : (miss x).card ≠ 2 := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp only [hx, if_false, add_zero]
      omega
  -- Count vertex-edge incidences in both orders.
  have htotal : ∑ x : Fin n, (hit x).card = 5 * k := calc
    _ = ∑ x : Fin n, ∑ i : Fin 5, if x ∈ A i then (1 : ℕ) else 0 := by simp [hit]
    _ = ∑ i : Fin 5, ∑ x : Fin n, if x ∈ A i then (1 : ℕ) else 0 := sum_comm
    _ = 5 * k := by simp [hA]
  have hbound : 5 * k ≤ 2 * n + D.card := calc
    _ = ∑ x : Fin n, (hit x).card := htotal.symm
    _ ≤ ∑ x : Fin n, (2 + if x ∈ D then 1 else 0) := sum_le_sum fun x _ => hdeg x
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  omega

private lemma five_small {n k : ℕ} (hk : 0 < k) (hn : 4 * n < 9 * k)
    (E : Finset (Finset (Fin n))) (hsize : ∀ e ∈ E, e.card = k) (hE : E.card ≤ 5) :
    (E : Set (Finset (Fin n))).HasFiniteTransversal 2 := by
  classical
  by_cases hne : E.Nonempty
  · obtain ⟨e, he⟩ := hne
    let index := E.equivFin
    let A (i : Fin 5) : Finset (Fin n) :=
      if hi : (i : ℕ) < E.card then (index.symm ⟨i, hi⟩).val else e
    have hmem (i : Fin 5) : A i ∈ E := by
      dsimp only [A]
      split
      · exact Subtype.property _
      · exact he
    obtain ⟨x, y, hxy⟩ := five_indexed A (fun i => hsize _ (hmem i)) hk hn
    refine ⟨{x, y}, card_le_two, fun f hf => ?_⟩
    let j := index ⟨f, hf⟩
    let i := Fin.castLE hE j
    have hAf : A i = f := by
      dsimp only [A]
      rw [dif_pos (show i.val < E.card from j.isLt)]
      change (index.symm j).val = f
      simp [j]
    rcases hAf ▸ hxy i with hx | hy
    · exact ⟨x, by simp, hx⟩
    · exact ⟨y, by simp, hy⟩
  · exact ⟨∅, by simp, fun e he => (hne ⟨e, he⟩).elim⟩

/-- The complete `k`-uniform family on `k + ⌈5k/4⌉ - 1` vertices attains the upper bound. -/
private lemma five_lower (k : ℕ) (hk : 0 < k) :
    ((k + (k + 3) / 4 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 5 2 := by
  classical
  let t := k + (k + 3) / 4
  let n := k + t - 1
  have hn : 4 * n < 9 * k := by dsimp [n, t]; omega
  change (t : ℕ∞) ≤ _
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf₂ fun b hb => ?_
  let F : Set (Finset (Fin n)) := {e | e.card = k}
  obtain ⟨S, hS, hcover⟩ := hb _ F (fun _ he => he)
    (fun E hEF hE => five_small hk hn E (fun _ he => hEF he) hE)
  -- A transversal's complement cannot contain a k-set (Erdos644.erdos_644.parts.ii.R1.H2).
  suffices t ≤ b by exact_mod_cast this
  by_contra! hb
  have hcard : k ≤ Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    dsimp [n]
    omega
  obtain ⟨e, he, hek⟩ := exists_subset_card_eq hcard
  obtain ⟨v, hv, hve⟩ := hcover e hek
  exact (mem_compl.mp (he hve)) hv

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2.H2 := by
  let f (k : ℕ) : ℝ := (Hypergraph.subfamilyTransversalBound k 5 2).toNat
  let g (k : ℕ) : ℝ := (5 / 4) * (k : ℝ)
  change (f - g) =o[atTop] g
  have herror : (f - g) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    let b := k + (k + 3) / 4
    have hb : (Hypergraph.subfamilyTransversalBound k 5 2).toNat = b := by
      rw [le_antisymm (five_upper k) (five_lower k hk), ENat.toNat_natCast]
    have hlo' : 5 * k ≤ 4 * b := by dsimp [b]; omega
    have hhi' : 4 * b ≤ 5 * k + 4 := by dsimp [b]; omega
    have hl : 5 * (k : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast hlo'
    have hh : 4 * (b : ℝ) ≤ 5 * (k : ℝ) + 4 := by exact_mod_cast hhi'
    change ‖((Hypergraph.subfamilyTransversalBound k 5 2).toNat : ℝ) - (5 / 4) * (k : ℝ)‖ ≤
      1 * ‖(1 : ℝ)‖
    rw [hb]
    simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le]
    constructor <;> linarith
  have hg : Tendsto g atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 4) tendsto_natCast_atTop_atTop
  exact herror.trans_isLittleO (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hg)))
