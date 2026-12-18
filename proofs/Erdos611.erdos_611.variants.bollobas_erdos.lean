import FormalConjectures.ErdosProblems.«611»

/-! Shorter proof of Bollobás–Erdős (`Erdos611.erdos_611.variants.bollobas_erdos`):
private neighbors of a minimum dominating set in `Gᶜ` bound a maximal clique of `G`. -/

open Finset SimpleGraph

private lemma extend_clique {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U P : Finset V) (hPU : P ⊆ U) (hP : G.IsClique (P : Set V)) :
    ∃ S : Finset V, P ⊆ S ∧ S ⊆ U ∧ G.IsClique (S : Set V) ∧
      ∀ T : Finset V, G.IsClique (T : Set V) → T ⊆ U → S ⊆ T → T ⊆ S := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image (U.powerset.filter fun S => P ⊆ S ∧ G.IsClique (S : Set V))
    card ⟨P, by simp [hPU, hP]⟩
  simp only [mem_filter, mem_powerset] at hS
  exact ⟨S, hS.2.1, hS.1, hS.2.2, fun T hT hTU hST =>
    (eq_of_subset_of_card_le hST (hmax T (by simp [hTU, hS.2.1.trans hST, hT]))).symm.subset⟩

private lemma private_dominating {V : Type} [Fintype V] (H : SimpleGraph V)
    (hiso : ∀ x, ∃ y, H.Adj x y) :
    ∃ D : Finset V, (∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj u v) ∧
      ∀ x ∈ D, ∃ z, z ∉ D ∧ H.Adj x z ∧ ∀ y ∈ D, H.Adj y z → y = x := by
  classical
  let Dom (D : Finset V) := ∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj u v
  let F := (univ : Finset (Finset V)).filter Dom
  obtain ⟨D₀, hD₀, hmin⟩ := exists_min_image F card ⟨univ, by simp [F, Dom]⟩
  let sup (D : Finset V) := D.filter fun x => ∃ y ∈ D, H.Adj x y
  obtain ⟨D, hD, hmax⟩ := exists_max_image (F.filter fun D => D.card = D₀.card) (fun S => (sup S).card)
    ⟨D₀, by simp [hD₀]⟩
  simp only [F, mem_filter, mem_univ, true_and] at hD
  refine ⟨D, hD.1, fun x hx => by_contra fun hno => ?_⟩
  have rep (z) (hz : z ∉ D) (hxz : H.Adj x z) : ∃ y ∈ D.erase x, H.Adj y z :=
    by_contra fun h => hno ⟨z, hz, hxz, fun y hy hyz => by_contra fun hne => h ⟨y, mem_erase.2 ⟨hne, hy⟩, hyz⟩⟩
  have cov (z) (hzx : z ≠ x) : z ∈ D.erase x ∨ ∃ y ∈ D.erase x, H.Adj y z := by
    by_cases hz : z ∈ D
    · exact Or.inl (mem_erase.2 ⟨hzx, hz⟩)
    · obtain ⟨y, hy, hyz⟩ := (hD.1 z).resolve_left hz
      exact Or.inr (if hyx : y = x then hyx ▸ rep z hz (hyx ▸ hyz) else ⟨y, mem_erase.2 ⟨hyx, hy⟩, hyz⟩)
  by_cases hadj : ∃ y ∈ D, H.Adj y x
  · have hsmall : Dom (D.erase x) := fun z =>
      if hz : z = x then let ⟨y, hy, hyx⟩ := hadj; Or.inr ⟨y, mem_erase.2 ⟨hyx.ne, hy⟩, hz ▸ hyx⟩
      else cov z hz
    have := hmin (D.erase x) (by simp [F, hsmall])
    rw [← hD.2, card_erase_of_mem hx] at this; have := card_pos.2 ⟨x, hx⟩; omega
  · obtain ⟨u, hxu⟩ := hiso x
    have hu : u ∉ D := fun hu => hadj ⟨u, hu, hxu.symm⟩
    let A := insert u (D.erase x)
    have hA : Dom A := fun z =>
      if hz : z = x then Or.inr ⟨u, mem_insert_self _ _, hz ▸ hxu.symm⟩
      else (cov z hz).imp mem_insert_of_mem fun ⟨y, hy, hyz⟩ => ⟨y, mem_insert_of_mem hy, hyz⟩
    have hAcard : A.card = D.card := by
      rw [card_insert_of_notMem (fun h => hu (mem_of_mem_erase h)), card_erase_of_mem hx]
      have := card_pos.2 ⟨x, hx⟩; omega
    have hsub : sup D ⊆ sup A := fun y hy => by
      obtain ⟨hyD, z, hzD, hyz⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_insert_of_mem (mem_erase.2 ⟨fun e => hadj ⟨z, hzD, e ▸ hyz.symm⟩, hyD⟩),
        z, mem_insert_of_mem (mem_erase.2 ⟨fun e => hadj ⟨y, hyD, e ▸ hyz⟩, hzD⟩), hyz⟩
    have hus : u ∈ sup A := let ⟨y, hy, hyu⟩ := rep u hu hxu
      mem_filter.2 ⟨mem_insert_self _ _, y, mem_insert_of_mem hy, hyu.symm⟩
    have hle := hmax A (by simp [F, hA, hAcard, hD.2])
    exact (not_lt_of_ge hle) (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hu (mem_filter.1 (e.symm ▸ hus)).1⟩))

theorem OMA.solution : type_of% @Erdos611.erdos_611.variants.bollobas_erdos := by
  classical
  intro n G hmax
  have hn : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    have hbad := hmax 0 ⟨∅, ⟨by simp, fun _ _ _ v => Fin.elim0 v⟩, by simp⟩
    norm_num at hbad
  obtain ⟨x, hx⟩ : ∃ x : Fin n, ∀ y : Fin n, x ≠ y → G.Adj x y := by
    by_contra hno
    have hiso (x : Fin n) : ∃ y, Gᶜ.Adj x y := by_contra fun hb => hno ⟨x, fun y hne =>
      by_contra fun hnot => hb ⟨y, (compl_adj G x y).2 ⟨hne, hnot⟩⟩⟩
    obtain ⟨D, hdom, hpriv⟩ := private_dominating Gᶜ hiso
    have hD : D.Nonempty := (hdom ⟨0, hn⟩).elim (fun h => ⟨_, h⟩) fun ⟨u, hu, _⟩ => ⟨u, hu⟩
    let ext (x : Fin n) := univ.filter fun y => y ∉ D ∧ Gᶜ.Adj x y
    obtain ⟨x, hx, hmx⟩ := exists_max_image D (fun x => (ext x).card) hD
    let B := ext x
    have hcov : univ \ D ⊆ D.biUnion ext := fun y hy => by
      have hnot := (mem_sdiff.1 hy).2
      obtain ⟨u, hu, ha⟩ := (hdom y).resolve_left hnot
      exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, hnot, ha⟩⟩
    have hbd := (card_le_card hcov).trans (card_biUnion_le_card_mul D ext B.card hmx)
    rw [card_univ_sdiff, Fintype.card_fin] at hbd
    have hDle : D.card ≤ n := by simpa using card_le_univ D
    have hprodR : (n : ℝ) ≤ (D.card : ℝ) * ((B.card : ℝ) + 1) := by
      exact_mod_cast (show n ≤ D.card * (B.card + 1) by rw [Nat.mul_add, Nat.mul_one]; omega)
    obtain ⟨I, hxI, hID, hI, hImax⟩ := extend_clique G D {x} (singleton_subset_iff.2 hx) (by simp)
    have hxi : x ∈ I := hxI (mem_singleton_self x)
    obtain ⟨J, hIJ, _, hJ, hJmax⟩ := extend_clique G univ I (subset_univ _) hI
    have hJI : J ∩ D ⊆ I := hImax (J ∩ D) (hJ.subset inter_subset_left) inter_subset_right
      fun y hy => mem_inter.2 ⟨hIJ hy, hID hy⟩
    have noE {v w : Fin n} (hv : v ∈ J) (hw : w ∈ J) (he : Gᶜ.Adj v w) : False :=
      let ⟨hne, hnot⟩ := (compl_adj G v w).1 he; hnot (hJ hv hw hne)
    let pn (v : Fin n) := if h : v ∈ D then Classical.choose (hpriv v h) else v
    have priv (v) (hv : v ∈ D) : pn v ∉ D ∧ Gᶜ.Adj v (pn v) ∧ ∀ y ∈ D, Gᶜ.Adj y (pn v) → y = v := by
      simpa only [pn, dif_pos hv] using Classical.choose_spec (hpriv v hv)
    let C := (I.erase x).image pn
    have hCspec (z) (hz : z ∈ C) : z ∉ D ∧ ¬ Gᶜ.Adj x z ∧ z ∉ J := by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      obtain ⟨hvx, hvI⟩ := mem_erase.1 hv
      obtain ⟨ho, ha, hu⟩ := priv v (hID hvI)
      exact ⟨ho, fun h => hvx (hu x hx h).symm, fun h => noE (hIJ hvI) h ha⟩
    have hCcard : C.card = I.card - 1 := by
      rw [card_image_of_injOn fun v hv w hw he => by
        have hvi := hID (mem_of_mem_erase hv); have hwi := hID (mem_of_mem_erase hw)
        exact ((priv v hvi).2.2 w hwi (he.symm ▸ (priv w hwi).2.1)).symm, card_erase_of_mem hxi]
    have hdBC : Disjoint B C := disjoint_left.2 fun z hb hc => (hCspec z hc).2.1 (mem_filter.1 hb).2.2
    have hdA : Disjoint (D \ I) (B ∪ C) := disjoint_left.2 fun z ha hBC =>
      (mem_union.1 hBC).elim (fun hb => (mem_filter.1 hb).2.1 (mem_sdiff.1 ha).1)
        fun hc => (hCspec z hc).1 (mem_sdiff.1 ha).1
    have hdJ : Disjoint J ((D \ I) ∪ (B ∪ C)) := disjoint_left.2 fun z hj ht =>
      (mem_union.1 ht).elim (fun ha => (mem_sdiff.1 ha).2 (hJI (mem_inter.2 ⟨hj, (mem_sdiff.1 ha).1⟩)))
        fun hBC => (mem_union.1 hBC).elim (fun hb => noE (hIJ hxi) hj (mem_filter.1 hb).2.2)
          fun hc => (hCspec z hc).2.2 hj
    have htot := card_le_card (subset_univ (J ∪ ((D \ I) ∪ (B ∪ C))))
    rw [card_union_of_disjoint hdJ, card_union_of_disjoint hdA, card_union_of_disjoint hdBC,
      card_sdiff_of_subset hID, hCcard, card_univ, Fintype.card_fin] at htot
    have hIle := card_le_card hID; have hIpos := card_pos.2 ⟨x, hxi⟩
    have hcntR : (J.card : ℝ) + D.card + B.card ≤ n + 1 := by exact_mod_cast (show J.card + D.card + B.card ≤ n + 1 by omega)
    have hrt : 2 * Real.sqrt n ≤ (D.card : ℝ) + B.card + 1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (by positivity) (by nlinarith only [hprodR, Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg ((D.card : ℝ) - (B.card + 1))])
    have hlg := hmax J.card ⟨J, ⟨hJ, fun T hT hJT => hJmax T hT (subset_univ T) hJT⟩, rfl⟩
    linarith
  have hit : G.IsCliqueTransversal {x} := fun S hs =>
    ⟨x, hs.1.2 (by dsimp only; rw [coe_insert]; exact hs.1.1.insert fun y _ hne => hx y hne) (subset_insert x S)
      (mem_insert_self x S), mem_singleton_self x⟩
  obtain ⟨K, _, _, hKcl, hKmax⟩ := extend_clique G univ {x} (subset_univ _) (by simp)
  have hK : Maximal (fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) K :=
    ⟨hKcl, fun S hS hKS => hKmax S hS (subset_univ S) hKS⟩
  have hbig : G.IsBigMaximalClique K := ⟨hK, by
    have hlg := hmax K.card ⟨K, hK, rfl⟩
    exact_mod_cast (show (2 : ℝ) ≤ K.card by nlinarith only [hlg, Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg (Real.sqrt n - 1)])⟩
  exact le_antisymm (Nat.sInf_le ⟨{x}, hit, card_singleton x⟩)
    (le_csInf ⟨1, {x}, hit, card_singleton x⟩ fun _ ⟨T, hT, hcard⟩ =>
      hcard ▸ let ⟨v, _, hv⟩ := hT K hbig; card_pos.2 ⟨v, hv⟩)
