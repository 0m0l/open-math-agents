import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R3

open Finset

private abbrev ProfileRows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev ProfilePoints := Fin 19 ⊕ Fin 92
private abbrev ProfileMatrix := ProfileRows → ProfilePoints → Bool

private def NoRectangle (M : ProfileMatrix) : Prop :=
  ∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true →
    M l q = true → M m q = true → p = q

private def allPairMasksList : List Nat :=
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

private def excludedPairPatterns : List (List Nat) :=
  [ [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40]
  , [3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48]
  , [3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48] ]

private def canonicalPairPatterns : List (List Nat) :=
  [ [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [5, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 40, 48]
  , [5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40]
  , [10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  , [6, 10, 12, 18, 20, 24, 33, 34, 36, 40, 48]
  , [9, 10, 12, 17, 18, 20, 33, 34, 36, 40, 48]
  , [6, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40]
  , [5, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40]
  , [6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 48] ]

private def compC0 : List (List Nat) :=
  [ [] ]

private def compC1 : List (List Nat) :=
  [ [3] ]

private def compC2 : List (List Nat) :=
  [ [3, 5], [3, 12] ]

private def compC3 : List (List Nat) :=
  [ [3, 5, 6], [3, 5, 9], [3, 6, 12], [3, 5, 24], [3, 12, 48] ]

private def compC4 : List (List Nat) :=
  [ [24, 34, 36, 48], [20, 24, 36, 40], [20, 24, 34, 40]
  , [3, 5, 6, 9], [3, 5, 9, 17], [3, 5, 6, 24]
  , [3, 5, 9, 48], [3, 6, 12, 48], [3, 5, 24, 40] ]

private def allCanonicalComplements : List (List Nat) :=
  compC0 ++ compC1 ++ compC2 ++ compC3 ++ compC4

private def mapMaskList (p : List Nat) (m : Nat) : Nat :=
  (List.range 6).foldl (fun acc i => if (m / 2^i) % 2 == 1 then acc + 2^(p.getD i 0) else acc) 0

private def mapMaskFn (f : Fin 6 → Fin 6) (m : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc i => if (m / 2^i.val) % 2 == 1 then acc + 2^(f i).val else acc) 0

private def degIn (edges : List Nat) (v : Nat) : Nat :=
  edges.countP (fun m => (m / 2^v) % 2 == 1)

private def isPermList (p : List Nat) : Bool :=
  p.length == 6 && p.all (fun u => u < 6) && (List.range 6).all (fun u => p.contains u)

private def searchPerm (edges target : List Nat) : List Nat → List Nat → List Nat → Option (List Nat)
  | [], _, acc =>
    let p := acc.reverse
    if edges.all (fun m => target.contains (mapMaskList p m)) then some p else none
  | v :: vs, used, acc =>
    let dv := degIn edges v
    let cands := (List.range 6).filter (fun u => !used.contains u && degIn target u == dv)
    cands.findSome? (fun u => searchPerm edges target vs (u :: used) (u :: acc))

private def checkStep (prev next : List (List Nat)) : Bool :=
  prev.all fun base =>
    allPairMasksList.all fun m =>
      if base.contains m then true
      else
        let edges := m :: base
        next.any fun target =>
          match searchPerm edges target (List.range 6) [] [] with
          | none => false
          | some p =>
            isPermList p &&
            edges.all (fun x => target.contains (mapMaskList p x)) &&
            target.all (fun y => edges.any (fun x => mapMaskList p x == y))

private theorem checkStep_01 : checkStep compC0 compC1 = true := by decide
private theorem checkStep_12 : checkStep compC1 compC2 = true := by decide
private theorem checkStep_23 : checkStep compC2 compC3 = true := by decide
private theorem checkStep_34 : checkStep compC3 compC4 = true := by decide

private def allPairSets : Finset (Finset (Fin 6)) :=
  Finset.powersetCard 2 Finset.univ

private def pairMask (X : Finset (Fin 6)) : Nat :=
  ∑ a ∈ X, (2 : Nat)^a.val

private lemma allPairSets_card : allPairSets.card = 15 := by decide

private lemma allPairSets_image_pairMask : allPairSets.image pairMask = allPairMasksList.toFinset := by
  decide

private lemma pairMask_injOn : ∀ X ∈ allPairSets, ∀ Y ∈ allPairSets, pairMask X = pairMask Y → X = Y := by
  decide

private lemma mapMaskFn_pairMask (f : Fin 6 → Fin 6) (a b : Fin 6) (hab : a ≠ b) :
    mapMaskFn f (2^a.val + 2^b.val) = 2^(f a).val + 2^(f b).val := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals (simp [mapMaskFn, List.finRange]; try omega)

private lemma mapMaskFn_eq_pairMask_map (e : Equiv.Perm (Fin 6)) (X : Finset (Fin 6)) (hX : X ∈ allPairSets) :
    mapMaskFn e (pairMask X) = pairMask (X.map e.toEmbedding) := by
  rw [allPairSets, Finset.mem_powersetCard] at hX
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX.2
  have hmap : ({a, b} : Finset (Fin 6)).map e.toEmbedding = {e a, e b} := by
    ext x
    simp
  rw [hmap, pairMask, pairMask, Finset.sum_pair hab, Finset.sum_pair (e.injective.ne hab)]
  exact mapMaskFn_pairMask e a b hab

private lemma permOfList_exists (p : List Nat) (hp : isPermList p = true) :
    ∃ e : Equiv.Perm (Fin 6), ∀ m, mapMaskFn e m = mapMaskList p m := by
  simp only [isPermList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hlen, hlt⟩, hcov⟩ := hp
  have hget : ∀ i : Fin 6, p.getD i.val 0 < 6 := by
    intro i
    have hi : i.val < p.length := by omega
    simp only [List.getD_eq_getElem, hi]
    exact hlt _ (List.getElem_mem hi)
  let f : Fin 6 → Fin 6 := fun i => ⟨p.getD i.val 0, hget i⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy : p.contains y.val = true := hcov y.val (List.mem_range.mpr y.isLt)
    have hmem : y.val ∈ p := List.contains_iff_mem.mp hy
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [f, List.getD_eq_getElem, hidx, heq]
  have hbij : Function.Bijective f := (Finite.surjective_iff_bijective).mp hsurj
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro m
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  simp only [mapMaskFn, mapMaskList, hfr, hr, List.foldl_cons, List.foldl_nil,
    Equiv.ofBijective_apply, f]
  rfl

private lemma step_of_checkStep {prev next : List (List Nat)} (hcheck : checkStep prev next = true)
    (base : List Nat) (hbase : base ∈ prev) (m : Nat) (hm : m ∈ allPairMasksList)
    (hnot : m ∉ base) :
    ∃ e : Equiv.Perm (Fin 6), ∃ target ∈ next,
      ((insert m base.toFinset).image (mapMaskFn e)) = target.toFinset := by
  simp only [checkStep, List.all_eq_true] at hcheck
  have h1 := hcheck base hbase m hm
  have hnc : base.contains m = false := by
    cases hc : base.contains m
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hnot
  rw [hnc] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h1
  obtain ⟨target, ht, hmatch⟩ := h1
  cases hs : searchPerm (m :: base) target (List.range 6) [] [] with
  | none => simp [hs] at hmatch
  | some p =>
    simp only [hs, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hmatch
    obtain ⟨⟨hperm, hsub⟩, hsup⟩ := hmatch
    obtain ⟨e, he⟩ := permOfList_exists p hperm
    refine ⟨e, target, ht, ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he x]
      have hx' : x ∈ m :: base := by simpa using hx
      exact List.contains_iff_mem.mp (hsub x hx')
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hsup y hy
      refine ⟨x, by simpa using hx, ?_⟩
      rw [he x, hxy]

private lemma allPairSets_map_eq (e : Equiv.Perm (Fin 6)) :
    allPairSets.image (Finset.map e.toEmbedding) = allPairSets := by
  ext X
  simp only [Finset.mem_image, allPairSets, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    simpa using hY
  · intro hX
    refine ⟨X.map e.symm.toEmbedding, by simpa using hX, ?_⟩
    ext a
    simp

private lemma image_pairMask_map (e : Equiv.Perm (Fin 6)) (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) :
    (H.image (Finset.map e.toEmbedding)).image pairMask = (H.image pairMask).image (mapMaskFn e) := by
  ext m
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨Y, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨pairMask X, ⟨X, hX, rfl⟩, mapMaskFn_eq_pairMask_map e X (hH hX)⟩
  · rintro ⟨k, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X.map e.toEmbedding, ⟨X, hX, rfl⟩, (mapMaskFn_eq_pairMask_map e X (hH hX)).symm⟩

private lemma step_orbit {k : Nat} {prev next : List (List Nat)} (hcheck : checkStep prev next = true)
    (hprev : ∀ H : Finset (Finset (Fin 6)), H ⊆ allPairSets → H.card = k →
      ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ prev, (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset)
    (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = k + 1) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ next,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset := by
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨X, hX⟩ := hne
  let H' := H.erase X
  have hH'sub : H' ⊆ allPairSets := Finset.Subset.trans (Finset.erase_subset X H) hH
  have hH'card : H'.card = k := by
    rw [Finset.card_erase_of_mem hX, hcard]
    omega
  obtain ⟨e1, base, hbase, he1⟩ := hprev H' hH'sub hH'card
  let m := pairMask (X.map e1.toEmbedding)
  have hXmap : X.map e1.toEmbedding ∈ allPairSets := by
    rw [← allPairSets_map_eq e1]
    exact Finset.mem_image_of_mem _ (hH hX)
  have hm : m ∈ allPairMasksList := by
    have : m ∈ allPairMasksList.toFinset := by
      rw [← allPairSets_image_pairMask]
      exact Finset.mem_image_of_mem _ hXmap
    exact List.mem_toFinset.mp this
  have hnot : m ∉ base := by
    intro hmem
    have hmem' : m ∈ (H'.image (Finset.map e1.toEmbedding)).image pairMask := by
      rw [he1]
      exact List.mem_toFinset.mpr hmem
    simp only [Finset.mem_image] at hmem'
    obtain ⟨Y, ⟨Z, hZ, rfl⟩, hYZ⟩ := hmem'
    have hZmap : Z.map e1.toEmbedding ∈ allPairSets := by
      rw [← allPairSets_map_eq e1]
      exact Finset.mem_image_of_mem _ (hH'sub hZ)
    have hZeq : Z.map e1.toEmbedding = X.map e1.toEmbedding := pairMask_injOn _ hZmap _ hXmap hYZ
    have : Z = X := Finset.map_injective e1.toEmbedding hZeq
    exact (Finset.mem_erase.mp hZ).1 this
  obtain ⟨e2, target, htarget, he2⟩ := step_of_checkStep hcheck base hbase m hm hnot
  refine ⟨e1.trans e2, target, htarget, ?_⟩
  have hcomp : H.image (Finset.map (e1.trans e2).toEmbedding) =
      (H.image (Finset.map e1.toEmbedding)).image (Finset.map e2.toEmbedding) := by
    ext Y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      refine ⟨Z.map e1.toEmbedding, ⟨Z, hZ, rfl⟩, ?_⟩
      ext a
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e1 x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨W, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨Z, hZ, ?_⟩
      ext a
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e1 x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
  have hH1sub : H.image (Finset.map e1.toEmbedding) ⊆ allPairSets := by
    rw [← allPairSets_map_eq e1]
    exact Finset.image_subset_image hH
  rw [hcomp, image_pairMask_map e2 _ hH1sub]
  have hHsplit : (H.image (Finset.map e1.toEmbedding)).image pairMask = insert m base.toFinset := by
    rw [← he1, ← Finset.insert_erase hX]
    simp [Finset.image_insert, m, H']
  rw [hHsplit, he2]

private lemma orbit_0 (H : Finset (Finset (Fin 6))) (_ : H ⊆ allPairSets) (hcard : H.card = 0) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC0,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset := by
  refine ⟨Equiv.refl _, [], by simp [compC0], ?_⟩
  rw [Finset.card_eq_zero.mp hcard]
  simp

private lemma orbit_1 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 1) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC1,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_01 orbit_0 H hH hcard

private lemma orbit_2 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 2) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC2,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_12 orbit_1 H hH hcard

private lemma orbit_3 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 3) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC3,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_23 orbit_2 H hH hcard

private lemma orbit_4 (H : Finset (Finset (Fin 6))) (hH : H ⊆ allPairSets) (hcard : H.card = 4) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ compC4,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset :=
  step_orbit checkStep_34 orbit_3 H hH hcard

private theorem complement_orbit_covered (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ allPairSets) (hcard : H.card ≤ 4) :
    ∃ e : Equiv.Perm (Fin 6), ∃ t ∈ allCanonicalComplements,
      (H.image (Finset.map e.toEmbedding)).image pairMask = t.toFinset := by
  have hcases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨ H.card = 4 := by omega
  rcases hcases with h | h | h | h | h
  · obtain ⟨e, t, ht, heq⟩ := orbit_0 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_1 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_2 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_3 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩
  · obtain ⟨e, t, ht, heq⟩ := orbit_4 H hH h
    exact ⟨e, t, by simp [allCanonicalComplements, ht], heq⟩

private lemma complement_to_pattern :
    ∀ t ∈ allCanonicalComplements,
      (∃ i : Fin 3, allPairMasksList.toFinset \ t.toFinset = (excludedPairPatterns[i.val]!).toFinset) ∨
      (∃ idx : Fin 15, allPairMasksList.toFinset \ t.toFinset = (canonicalPairPatterns[idx.val]!).toFinset) := by
  decide

private theorem pairPattern_orbit_covered (F : Finset (Finset (Fin 6)))
    (hcard2 : ∀ X ∈ F, X.card = 2) (hle : 11 ≤ F.card) :
    ∃ e : Equiv.Perm (Fin 6),
      (∃ i : Fin 3,
        (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (excludedPairPatterns[i.val]!).toFinset) ∨
      (∃ idx : Fin 15,
        (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (canonicalPairPatterns[idx.val]!).toFinset) := by
  have hFsub : F ⊆ allPairSets := fun X hX =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2 X hX⟩
  let H := allPairSets \ F
  have hHsub : H ⊆ allPairSets := Finset.sdiff_subset
  have hHcard : H.card ≤ 4 := by
    have hsum : H.card + F.card = allPairSets.card := Finset.card_sdiff_add_card_eq_card hFsub
    rw [allPairSets_card] at hsum
    omega
  obtain ⟨e, t, ht, heq⟩ := complement_orbit_covered H hHsub hHcard
  refine ⟨e, ?_⟩
  have himg : (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
      allPairMasksList.toFinset \ t.toFinset := by
    rw [← heq, ← allPairSets_image_pairMask]
    have hFeq : (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
        (F.image (Finset.map e.toEmbedding)).image pairMask := by
      ext m
      simp [pairMask]
    rw [hFeq]
    ext m
    simp only [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨Y, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨⟨X.map e.toEmbedding, ?_, rfl⟩, ?_⟩
      · rw [← allPairSets_map_eq e]
        exact Finset.mem_image_of_mem _ (hFsub hX)
      · rintro ⟨Z, ⟨W, hW, rfl⟩, hZW⟩
        have hWsub : W.map e.toEmbedding ∈ allPairSets := by
          rw [← allPairSets_map_eq e]
          exact Finset.mem_image_of_mem _ (hHsub hW)
        have hXsub : X.map e.toEmbedding ∈ allPairSets := by
          rw [← allPairSets_map_eq e]
          exact Finset.mem_image_of_mem _ (hFsub hX)
        have hWeq : W.map e.toEmbedding = X.map e.toEmbedding :=
          pairMask_injOn _ hWsub _ hXsub hZW
        have : W = X := Finset.map_injective e.toEmbedding hWeq
        exact (Finset.mem_sdiff.mp hW).2 (this ▸ hX)
    · rintro ⟨⟨Y, hY, rfl⟩, hnot⟩
      have hY' : Y ∈ allPairSets.image (Finset.map e.toEmbedding) := by
        rw [allPairSets_map_eq e]; exact hY
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY'
      by_cases hXF : X ∈ F
      · exact ⟨X.map e.toEmbedding, ⟨X, hXF, rfl⟩, rfl⟩
      · exfalso
        exact hnot ⟨X.map e.toEmbedding, ⟨X, Finset.mem_sdiff.mpr ⟨hX, hXF⟩, rfl⟩, rfl⟩
  rw [himg]
  exact complement_to_pattern t ht

private def pairPattern (M : ProfileMatrix) : Finset Nat :=
  let C (p : Fin 19) := Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let F := (Finset.univ.filter fun p => 2 ≤ (C p).card).image C
  F.image fun X => ∑ a ∈ X, (2 : Nat)^a.val

private def permFiveRows (e : Equiv.Perm (Fin 6)) (M : ProfileMatrix) : ProfileMatrix
  | .inl a, p => M (.inl (e.symm a)) p
  | .inr r, p => M (.inr r) p

private def HasCanonicalPairCompletion (idx : Fin 15) : Prop :=
  let R := ProfileRows
  let P := ProfilePoints
  let A (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ∃ M : R → P → Bool,
    (∀ l, (Finset.univ.filter fun p => M l p = true).card = 11) ∧
    NoRectangle M ∧
    (∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    pairPattern M = (canonicalPairPatterns[idx.val]!).toFinset

private theorem columnsOfRows {R P : Type} [Fintype R] [Fintype P]
    (nr : Fintype.card R = 111) (np : Fintype.card P = 111)
    (M : R → P → Bool)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) :
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) := by
  classical
  let points (l : R) := univ.filter fun p => M l p = true
  let lines (p : P) := univ.filter fun l => M l p = true
  have atMost (p q : P) (ne : p ≠ q) (l m : R)
      (hlp : M l p = true) (hlq : M l q = true)
      (hmp : M m p = true) (hmq : M m q = true) : l = m := by
    by_contra diff
    obtain ⟨x, _, unique⟩ := rowPairs l m diff
    exact ne ((unique p ⟨hlp, hmp⟩).trans (unique q ⟨hlq, hmq⟩).symm)
  have total : ∑ p : P, (lines p).card = 1221 := by
    simp only [lines, card_filter]
    rw [sum_comm]
    simp only [← card_filter, rows, sum_const, card_univ, nr, smul_eq_mul]
  have missing (p : P) : ∃ l, M l p ≠ true := by
    by_contra! all
    have bound (q : P) : (lines q).card ≤ if q = p then 111 else 1 := by
      split
      · simpa [nr] using (card_le_univ (lines q))
      · rename_i ne
        apply card_le_one.mpr
        intro l hl m hm
        exact atMost q p ne l m (mem_filter.mp hl).2 (all l) (mem_filter.mp hm).2 (all m)
    have h := sum_le_sum (fun q (_ : q ∈ (univ : Finset P)) => bound q)
    have equiv : (∑ q : P, if q = p then 111 else 1) =
        ∑ q : P, ((if q = p then 110 else 0) + 1) := by
      apply sum_congr rfl
      intro q _
      split <;> simp_all
    rw [total, equiv, sum_add_distrib] at h
    simp [np] at h
  have bound (p : P) : (lines p).card ≤ 11 := by
    obtain ⟨l, hl⟩ := missing p
    have hit (m : ↥(lines p)) : ∃ q, M l q = true ∧ M m.val q = true := by
      have hm := (mem_filter.mp m.property).2
      have diff : l ≠ m.val := fun e => hl (e ▸ hm)
      exact (rowPairs l m.val diff).exists
    let f (m : ↥(lines p)) : P := Classical.choose (hit m)
    have fit (m) : f m ∈ points l := mem_filter.mpr ⟨mem_univ _, (Classical.choose_spec (hit m)).1⟩
    have inj : Function.Injective f := by
      intro a b eq
      have ha := Classical.choose_spec (hit a)
      have hb := Classical.choose_spec (hit b)
      have ne : p ≠ f a := fun e => hl (e.symm ▸ ha.1)
      apply Subtype.ext
      exact atMost p (f a) ne a b (mem_filter.mp a.property).2 ha.2
        (mem_filter.mp b.property).2 (eq.symm ▸ hb.2)
    let embed : ↥(lines p) ↪ ↥(points l) :=
      ⟨fun m => ⟨f m, fit m⟩, fun _ _ eq => inj (congrArg Subtype.val eq)⟩
    have h := Fintype.card_le_of_injective embed embed.injective
    rw [Fintype.card_coe, Fintype.card_coe] at h
    exact h.trans (le_of_eq (rows l))
  have degree (p : P) : (lines p).card = 11 := by
    apply le_antisymm (bound p)
    by_contra! lt
    have h : (∑ q : P, (lines q).card) < ∑ _q : P, 11 :=
      sum_lt_sum (fun q _ => bound q) ⟨p, mem_univ _, lt⟩
    simp [total, np] at h
  refine ⟨degree, ?_⟩
  intro p q ne
  let others (l : R) := (points l).erase p
  have disjoint : (lines p : Set R).PairwiseDisjoint others := by
    intro l hl m hm diff
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨xp, hx⟩ := mem_erase.mp hx
    obtain ⟨_, hy⟩ := mem_erase.mp hy
    exact diff (atMost p x xp.symm l m (mem_filter.mp hl).2 (mem_filter.mp hx).2
      (mem_filter.mp hm).2 (mem_filter.mp hy).2)
  have count : ((lines p).biUnion others).card = 110 := by
    rw [card_biUnion disjoint]
    calc
      _ = ∑ _l ∈ lines p, 10 := by
        apply sum_congr rfl
        intro l hl
        have hp : p ∈ points l := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2⟩
        change ((points l).erase p).card = 10
        rw [card_erase_of_mem hp]
        have h : (points l).card = 11 := rows l
        omega
      _ = 110 := by simp [degree]
  have full : (lines p).biUnion others = univ.erase p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨_, _, hx⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
    · simp [count, card_erase_of_mem, np]
  have hq : q ∈ (lines p).biUnion others := by simp [full, ne.symm]
  obtain ⟨l, hl, hlq⟩ := mem_biUnion.mp hq
  have hp := (mem_filter.mp hl).2
  have hq := (mem_filter.mp (mem_erase.mp hlq).2).2
  exact ⟨l, ⟨hp, hq⟩, fun m hm => atMost p q ne m l hm.1 hm.2 hp hq⟩

set_option maxRecDepth 4096 in
/-- In a square order-ten incidence table with eleven points on each row,
forbidding a rectangle already forces the pair conditions on both sides. -/
private theorem rowPairsOfNoRectangle (M : ProfileMatrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (linear : ∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true →
      M l q = true → M m q = true → p = q) :
    ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true := by
  classical
  let pts (l : ProfileRows) := univ.filter fun p => M l p = true
  let blocks := (univ : Finset ProfileRows).biUnion fun l => (pts l).offDiag
  have disj : ((univ : Finset ProfileRows) : Set ProfileRows).PairwiseDisjoint (fun l => (pts l).offDiag) := by
    intro l _ m _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hp,hq,hn⟩ := mem_offDiag.mp hx
    obtain ⟨hp',hq',_⟩ := mem_offDiag.mp hy
    exact hn (linear l m ne _ _ (mem_filter.mp hp).2 (mem_filter.mp hp').2
      (mem_filter.mp hq).2 (mem_filter.mp hq').2)
  have cover : blocks = (univ : Finset ProfilePoints).offDiag := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨l,_,hx⟩ := mem_biUnion.mp hx
      have h : x ∈ (pts l).offDiag := hx
      exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp h).2.2⟩
    · change _ ≤ (univ.biUnion fun l => (pts l).offDiag).card
      rw [card_biUnion disj]
      simp [offDiag_card,pts,rows,ProfileRows,ProfilePoints]
  have pointPairs (p q : ProfilePoints) (ne : p ≠ q) : ∃! l, M l p = true ∧ M l q = true := by
    have hit : (p,q) ∈ blocks := cover ▸ mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne⟩
    change (p,q) ∈ univ.biUnion (fun l => (pts l).offDiag) at hit
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hit
    obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hl
    refine ⟨l, ⟨(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩, ?_⟩
    intro m hm
    by_contra diff
    exact ne (linear m l diff _ _ hm.1 (mem_filter.mp hp).2 hm.2 (mem_filter.mp hq).2)
  have colSize (p : ProfilePoints) : (univ.filter fun l => M l p = true).card = 11 := by
    let lines := univ.filter fun l => M l p = true
    let others (l : ProfileRows) := (pts l).erase p
    have part : (lines : Set ProfileRows).PairwiseDisjoint others := by
      intro l hl m hm diff
      apply disjoint_left.mpr
      intro q h k
      exact (mem_erase.mp h).1 ((linear l m diff _ _ (mem_filter.mp hl).2 (mem_filter.mp hm).2
        (mem_filter.mp (mem_erase.mp h).2).2 (mem_filter.mp (mem_erase.mp k).2).2).symm)
    have allPts : lines.biUnion others = univ.erase p := by
      ext q
      constructor
      · intro h
        obtain ⟨l,_,hl⟩ := mem_biUnion.mp h
        exact mem_erase.mpr ⟨(mem_erase.mp hl).1,mem_univ _⟩
      · intro h
        obtain ⟨l,⟨a,b⟩,_⟩ := pointPairs p q (mem_erase.mp h).1.symm
        exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,a⟩,
          mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨mem_univ _,b⟩⟩⟩
    have sizes (l) (hl : l ∈ lines) : (others l).card = 10 := by
      have hp : p ∈ pts l := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩
      simp [others,card_erase_of_mem hp,pts,rows]
    have h := congrArg Finset.card allPts
    rw [card_biUnion part, sum_congr rfl sizes] at h
    simp [ProfilePoints,card_erase_of_mem] at h
    change lines.card = 11
    omega
  exact (columnsOfRows (R := ProfilePoints) (P := ProfileRows) (by decide) (by decide)
    (fun p l => M l p) colSize pointPairs).2

private def canonicalPattern04List : List Nat :=
  [9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

private lemma canonicalPairPatterns_four :
    (canonicalPairPatterns[(4 : Fin 15).val]!).toFinset = canonicalPattern04List.toFinset := by
  decide

private lemma canonicalPattern04List_toFinset_card :
    canonicalPattern04List.toFinset.card = 12 := by
  decide

private def pattern04PairSets : Finset (Finset (Fin 6)) :=
  allPairSets.filter fun X => pairMask X ∈ canonicalPattern04List.toFinset

private lemma pattern04PairSets_card : pattern04PairSets.card = 12 := by
  decide

private lemma pattern04_deg (a : Fin 6) :
    (pattern04PairSets.filter fun X => a ∈ X).card = if a.val < 3 then 3 else 5 := by
  fin_cases a <;> decide

private lemma pattern04_missing_pairs (X : Finset (Fin 6)) (hX : X ∈ allPairSets)
    (hnot : X ∉ pattern04PairSets) :
    X = {0, 1} ∨ X = {0, 2} ∨ X = {1, 2} := by
  revert X hX hnot
  decide

private lemma pair01_not_mem_pattern04 : ({0, 1} : Finset (Fin 6)) ∉ pattern04PairSets := by
  decide

private lemma pair02_not_mem_pattern04 : ({0, 2} : Finset (Fin 6)) ∉ pattern04PairSets := by
  decide

private lemma pair12_not_mem_pattern04 : ({1, 2} : Finset (Fin 6)) ∉ pattern04PairSets := by
  decide

private def colSupportA04 (M : ProfileMatrix) (p : Fin 19) : Finset (Fin 6) :=
  Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true

private def outSupportA04 (M : ProfileMatrix) (q : Fin 92) : Finset (Fin 6) :=
  Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true

private def pairCols04 (M : ProfileMatrix) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => 2 ≤ (colSupportA04 M p).card

private def singletonCols04 (M : ProfileMatrix) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => (colSupportA04 M p).card = 1

private def zeroCols04 (M : ProfileMatrix) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => (colSupportA04 M p).card = 0

private def singletonColsOf04 (M : ProfileMatrix) (a : Fin 6) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => colSupportA04 M p = {a}

private theorem columnClassification_four (M : ProfileMatrix)
    (hrows : ∀ l, (Finset.univ.filter fun p => M l p = true).card = 11)
    (hrect : NoRectangle M)
    (h5 : ∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (h19 : ∀ p : Fin 19,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
        2 * (colSupportA04 M p).card = 9)
    (h92 : ∀ q : Fin 92,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card +
        2 * (outSupportA04 M q).card = 4)
    (hA2 : ∀ p : Fin 19, (colSupportA04 M p).card ≤ 2)
    (hpat : pairPattern M = (canonicalPairPatterns[(4 : Fin 15).val]!).toFinset) :
    (pairCols04 M).card = 12 ∧
    (singletonCols04 M).card = 6 ∧
    (zeroCols04 M).card = 1 ∧
    Set.InjOn (colSupportA04 M) (pairCols04 M : Set (Fin 19)) ∧
    (pairCols04 M).image (colSupportA04 M) = pattern04PairSets ∧
    (∀ a : Fin 6, (singletonColsOf04 M a).card = if a.val < 3 then 2 else 0) ∧
    (∀ p ∈ pairCols04 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 5) ∧
    (∀ p ∈ singletonCols04 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 7) ∧
    (∀ p ∈ zeroCols04 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 9) ∧
    (∃ q01 q02 q12 : Fin 92,
      q01 ≠ q02 ∧ q01 ≠ q12 ∧ q02 ≠ q12 ∧
      outSupportA04 M q01 = {0, 1} ∧
      outSupportA04 M q02 = {0, 2} ∧
      outSupportA04 M q12 = {1, 2} ∧
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q01) = true).card = 0 ∧
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q02) = true).card = 0 ∧
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q12) = true).card = 0 ∧
      (∀ q : Fin 92, q ≠ q01 → q ≠ q02 → q ≠ q12 → (outSupportA04 M q).card ≤ 1)) := by
  have hcard2 : ∀ p ∈ pairCols04 M, (colSupportA04 M p).card = 2 := by
    intro p hp
    have hge : 2 ≤ (colSupportA04 M p).card := (Finset.mem_filter.mp hp).2
    have hle : (colSupportA04 M p).card ≤ 2 := hA2 p
    omega
  have hCinj : Set.InjOn (colSupportA04 M) (pairCols04 M : Set (Fin 19)) := by
    intro p hp q hq hpq
    have hpc : (colSupportA04 M p).card = 2 := hcard2 p hp
    obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hpc
    have haC : a ∈ colSupportA04 M p := hCab ▸ Finset.mem_insert_self a {b}
    have hbC : b ∈ colSupportA04 M p :=
      hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haCq : a ∈ colSupportA04 M q := hpq ▸ haC
    have hbCq : b ∈ colSupportA04 M q := hpq ▸ hbC
    have hap : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp haC).2
    have hbp : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hbC).2
    have haq : M (.inl a) (.inl q) = true := (Finset.mem_filter.mp haCq).2
    have hbq : M (.inl b) (.inl q) = true := (Finset.mem_filter.mp hbCq).2
    have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inl p) (.inl q) hap hbp haq hbq
    exact Sum.inl.inj heq
  let F := (pairCols04 M).image (colSupportA04 M)
  have hFsub_all : F ⊆ allPairSets := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2 p hp⟩
  have hFimg : F.image pairMask = canonicalPattern04List.toFinset := by
    rw [← canonicalPairPatterns_four, ← hpat]
    rfl
  have hFsub : F ⊆ pattern04PairSets := by
    intro X hX
    refine Finset.mem_filter.mpr ⟨hFsub_all hX, ?_⟩
    rw [← hFimg]
    exact Finset.mem_image_of_mem pairMask hX
  have hFcard_ge : 12 ≤ F.card := by
    have hle : (F.image pairMask).card ≤ F.card := Finset.card_image_le
    rw [hFimg, canonicalPattern04List_toFinset_card] at hle
    exact hle
  have hFeq : F = pattern04PairSets := by
    apply Finset.eq_of_subset_of_card_le hFsub
    rw [pattern04PairSets_card]
    exact hFcard_ge
  have hP2card : (pairCols04 M).card = 12 := by
    rw [← Finset.card_image_of_injOn hCinj]
    change F.card = 12
    rw [hFeq, pattern04PairSets_card]
  have hpairDeg : ∀ a : Fin 6,
      ((pairCols04 M).filter fun p => a ∈ colSupportA04 M p).card =
        if a.val < 3 then 3 else 5 := by
    intro a
    have hbij : ((pairCols04 M).filter fun p => a ∈ colSupportA04 M p).image (colSupportA04 M) =
        pattern04PairSets.filter fun X => a ∈ X := by
      rw [← hFeq]
      ext X
      simp only [F, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hp, ha⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, ha⟩
      · rintro ⟨⟨p, hp, rfl⟩, ha⟩
        exact ⟨p, ⟨hp, ha⟩, rfl⟩
    have hinj' : Set.InjOn (colSupportA04 M)
        (((pairCols04 M).filter fun p => a ∈ colSupportA04 M p) : Set (Fin 19)) :=
      hCinj.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
    rw [← Finset.card_image_of_injOn hinj', hbij]
    exact pattern04_deg a
  have hsingOf : ∀ a : Fin 6, (singletonColsOf04 M a).card = if a.val < 3 then 2 else 0 := by
    intro a
    let S := Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun p => 2 ≤ (colSupportA04 M p).card) (fun _ => (1 : Nat))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit
    have hS1 : S.filter (fun p => 2 ≤ (colSupportA04 M p).card) =
        (pairCols04 M).filter fun p => a ∈ colSupportA04 M p := by
      ext p
      simp only [S, pairCols04, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [colSupportA04, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    have hS2 : S.filter (fun p => ¬ 2 ≤ (colSupportA04 M p).card) = singletonColsOf04 M a := by
      ext p
      simp only [S, singletonColsOf04, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hap, hnot2⟩
        have ha : a ∈ colSupportA04 M p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap⟩
        have hle : (colSupportA04 M p).card ≤ 1 := by
          have := hA2 p
          omega
        exact (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr ha) (by simpa using hle)).symm
      · intro hEq
        have ha : a ∈ colSupportA04 M p := by rw [hEq]; simp
        have hap : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp ha).2
        have hcard1 : (colSupportA04 M p).card = 1 := by rw [hEq]; simp
        exact ⟨hap, by omega⟩
    have hScard : S.card = 5 := h5 a
    rw [hS1, hS2, hpairDeg a, hScard] at hsplit
    split_ifs at hsplit ⊢ <;> omega
  have hsingEq : singletonCols04 M = Finset.univ.biUnion (singletonColsOf04 M) := by
    ext p
    simp only [singletonCols04, singletonColsOf04, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      rw [ha]
      simp
  have hsingDisj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (singletonColsOf04 M) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb => hab ?_
    have ha : colSupportA04 M p = {a} := (Finset.mem_filter.mp hpa).2
    have hb : colSupportA04 M p = {b} := (Finset.mem_filter.mp hpb).2
    have hmem : a ∈ ({b} : Finset (Fin 6)) := by
      rw [← hb, ha]
      simp
    exact Finset.mem_singleton.mp hmem
  have hP1card : (singletonCols04 M).card = 6 := by
    rw [hsingEq, Finset.card_biUnion hsingDisj]
    have hsum : ∑ a : Fin 6, (singletonColsOf04 M a).card =
        ∑ a : Fin 6, (if a.val < 3 then 2 else 0) :=
      Finset.sum_congr rfl (fun a _ => hsingOf a)
    rw [hsum]
    decide
  have hP0card : (zeroCols04 M).card = 1 := by
    have htot1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 19))
      (fun p => 2 ≤ (colSupportA04 M p).card) (fun _ => (1 : Nat))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot1
    have hrest := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA04 M p).card)
      (fun p => (colSupportA04 M p).card = 1) (fun _ => (1 : Nat))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hrest
    have hf1 : (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA04 M p).card).filter
        (fun p => (colSupportA04 M p).card = 1) = singletonCols04 M := by
      ext p
      simp only [singletonCols04, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hf0 : (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA04 M p).card).filter
        (fun p => ¬ (colSupportA04 M p).card = 1) = zeroCols04 M := by
      ext p
      simp only [zeroCols04, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hA2 p
      omega
    rw [hf1, hf0] at hrest
    change (pairCols04 M).card +
      (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA04 M p).card).card = 19 at htot1
    omega
  have hBpair : ∀ p ∈ pairCols04 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 5 := by
    intro p hp
    have h1 := h19 p
    have h2 := hcard2 p hp
    omega
  have hBsing : ∀ p ∈ singletonCols04 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 7 := by
    intro p hp
    have h1 := h19 p
    have h2 : (colSupportA04 M p).card = 1 := (Finset.mem_filter.mp hp).2
    omega
  have hBzero : ∀ p ∈ zeroCols04 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 9 := by
    intro p hp
    have h1 := h19 p
    have h0 : (colSupportA04 M p).card = 0 := (Finset.mem_filter.mp hp).2
    omega
  have houtLe2 : ∀ q : Fin 92, (outSupportA04 M q).card ≤ 2 := by
    intro q
    have h := h92 q
    omega
  have hpairs := rowPairsOfNoRectangle M hrows hrect
  have houtJoin : ∀ a b : Fin 6, a ≠ b → ({a, b} : Finset (Fin 6)) ∉ pattern04PairSets →
      ∃ q : Fin 92, outSupportA04 M q = {a, b} := by
    intro a b hab hnot
    obtain ⟨pt, ⟨ha, hb⟩, _⟩ := hpairs (.inl a) (.inl b) (by simp [hab])
    cases pt with
    | inl p =>
      exfalso
      have haC : a ∈ colSupportA04 M p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hbC : b ∈ colSupportA04 M p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have hsub : ({a, b} : Finset (Fin 6)) ⊆ colSupportA04 M p :=
        Finset.insert_subset_iff.mpr ⟨haC, Finset.singleton_subset_iff.mpr hbC⟩
      have hge2 : 2 ≤ (colSupportA04 M p).card := by
        calc 2 = ({a, b} : Finset (Fin 6)).card := (Finset.card_pair hab).symm
          _ ≤ (colSupportA04 M p).card := Finset.card_le_card hsub
      have hp : p ∈ pairCols04 M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2⟩
      have hEq : colSupportA04 M p = {a, b} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hA2 p)).symm
      have hmem : ({a, b} : Finset (Fin 6)) ∈ F := hEq ▸ Finset.mem_image_of_mem (colSupportA04 M) hp
      rw [hFeq] at hmem
      exact hnot hmem
    | inr q =>
      refine ⟨q, ?_⟩
      have haQ : a ∈ outSupportA04 M q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hbQ : b ∈ outSupportA04 M q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have hsub : ({a, b} : Finset (Fin 6)) ⊆ outSupportA04 M q :=
        Finset.insert_subset_iff.mpr ⟨haQ, Finset.singleton_subset_iff.mpr hbQ⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact houtLe2 q)).symm
  obtain ⟨q01, hq01⟩ := houtJoin 0 1 (by decide) pair01_not_mem_pattern04
  obtain ⟨q02, hq02⟩ := houtJoin 0 2 (by decide) pair02_not_mem_pattern04
  obtain ⟨q12, hq12⟩ := houtJoin 1 2 (by decide) pair12_not_mem_pattern04
  have hne01_02 : q01 ≠ q02 := by
    intro h
    have heq : ({0, 1} : Finset (Fin 6)) = {0, 2} := by rw [← hq01, ← hq02, h]
    exact absurd heq (by decide)
  have hne01_12 : q01 ≠ q12 := by
    intro h
    have heq : ({0, 1} : Finset (Fin 6)) = {1, 2} := by rw [← hq01, ← hq12, h]
    exact absurd heq (by decide)
  have hne02_12 : q02 ≠ q12 := by
    intro h
    have heq : ({0, 2} : Finset (Fin 6)) = {1, 2} := by rw [← hq02, ← hq12, h]
    exact absurd heq (by decide)
  have hBq01 : (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q01) = true).card = 0 := by
    have h := h92 q01
    have hc : (outSupportA04 M q01).card = 2 := by rw [hq01]; decide
    omega
  have hBq02 : (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q02) = true).card = 0 := by
    have h := h92 q02
    have hc : (outSupportA04 M q02).card = 2 := by rw [hq02]; decide
    omega
  have hBq12 : (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q12) = true).card = 0 := by
    have h := h92 q12
    have hc : (outSupportA04 M q12).card = 2 := by rw [hq12]; decide
    omega
  have hA92rest : ∀ q : Fin 92, q ≠ q01 → q ≠ q02 → q ≠ q12 → (outSupportA04 M q).card ≤ 1 := by
    intro q h1 h2 h3
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have hpairAll : ({a, b} : Finset (Fin 6)) ∈ allPairSets :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
    have haq : M (.inl a) (.inr q) = true := (Finset.mem_filter.mp ha).2
    have hbq : M (.inl b) (.inr q) = true := (Finset.mem_filter.mp hb).2
    by_cases hmem : ({a, b} : Finset (Fin 6)) ∈ pattern04PairSets
    · rw [← hFeq] at hmem
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
      have haC : a ∈ colSupportA04 M p := hp.symm ▸ Finset.mem_insert_self a {b}
      have hbC : b ∈ colSupportA04 M p :=
        hp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have haP : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp haC).2
      have hbP : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hbC).2
      have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inl p) (.inr q) haP hbP haq hbq
      cases heq
    · rcases pattern04_missing_pairs {a, b} hpairAll hmem with h01 | h02 | h12
      · have ha01 : a ∈ outSupportA04 M q01 := by rw [hq01, ← h01]; simp
        have hb01 : b ∈ outSupportA04 M q01 := by rw [hq01, ← h01]; simp
        have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inr q) (.inr q01)
          haq hbq (Finset.mem_filter.mp ha01).2 (Finset.mem_filter.mp hb01).2
        exact h1 (Sum.inr.inj heq)
      · have ha02 : a ∈ outSupportA04 M q02 := by rw [hq02, ← h02]; simp
        have hb02 : b ∈ outSupportA04 M q02 := by rw [hq02, ← h02]; simp
        have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inr q) (.inr q02)
          haq hbq (Finset.mem_filter.mp ha02).2 (Finset.mem_filter.mp hb02).2
        exact h2 (Sum.inr.inj heq)
      · have ha12 : a ∈ outSupportA04 M q12 := by rw [hq12, ← h12]; simp
        have hb12 : b ∈ outSupportA04 M q12 := by rw [hq12, ← h12]; simp
        have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inr q) (.inr q12)
          haq hbq (Finset.mem_filter.mp ha12).2 (Finset.mem_filter.mp hb12).2
        exact h3 (Sum.inr.inj heq)
  exact ⟨hP2card, hP1card, hP0card, hCinj, hFeq, hsingOf, hBpair, hBsing, hBzero,
    ⟨q01, q02, q12, hne01_02, hne01_12, hne02_12, hq01, hq02, hq12,
      hBq01, hBq02, hBq12, hA92rest⟩⟩

/-- Residual obligation for representative 4/15 after the checked column classification and
required outside-join constraints. -/
private def ResidualPairCompletion04 : Prop :=
  let R := ProfileRows
  let P := ProfilePoints
  let A (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ∃ M : R → P → Bool,
    (∀ l, (Finset.univ.filter fun p => M l p = true).card = 11) ∧
    NoRectangle M ∧
    (∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2 * A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2 * A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    (pairCols04 M).card = 12 ∧
    (singletonCols04 M).card = 6 ∧
    (zeroCols04 M).card = 1 ∧
    Set.InjOn (colSupportA04 M) (pairCols04 M : Set (Fin 19)) ∧
    (pairCols04 M).image (colSupportA04 M) = pattern04PairSets ∧
    (∀ a : Fin 6, (singletonColsOf04 M a).card = if a.val < 3 then 2 else 0) ∧
    (∀ p ∈ pairCols04 M, B M (.inl p) = 5) ∧
    (∀ p ∈ singletonCols04 M, B M (.inl p) = 7) ∧
    (∀ p ∈ zeroCols04 M, B M (.inl p) = 9) ∧
    (∃ q01 q02 q12 : Fin 92,
      q01 ≠ q02 ∧ q01 ≠ q12 ∧ q02 ≠ q12 ∧
      outSupportA04 M q01 = {0, 1} ∧
      outSupportA04 M q02 = {0, 2} ∧
      outSupportA04 M q12 = {1, 2} ∧
      B M (.inr q01) = 0 ∧
      B M (.inr q02) = 0 ∧
      B M (.inr q12) = 0 ∧
      (∀ q : Fin 92, q ≠ q01 → q ≠ q02 → q ≠ q12 → A M (.inr q) ≤ 1))

private theorem not_hasCanonicalPairCompletion_four_of_residual
    (h : ¬ ResidualPairCompletion04) :
    ¬ HasCanonicalPairCompletion (4 : Fin 15) := by
  rintro ⟨M, hrows, hrect, h5, h3, h1, h19, h92, hA2, hpat⟩
  obtain ⟨hP2card, hP1card, hP0card, hCinj, hFeq, hsingOf, hBpair, hBsing, hBzero, hOut⟩ :=
    columnClassification_four M hrows hrect h5 h19 h92 hA2 hpat
  exact h ⟨M, hrows, hrect, h5, h3, h1, h19, h92, hA2,
    hP2card, hP1card, hP0card, hCinj, hFeq, hsingOf, hBpair, hBsing, hBzero, hOut⟩

/-- The residual is empty: the zero column `p0` lies on no A-row and on nine B-rows, hence (by the
order-ten column degree) on exactly two C-rows. Each exterior join point `q01, q02, q12` has no
B-row, so its line through `p0` is a C-row; any two join points share an A-row, so these three
C-rows are distinct, giving `p0` at least twelve lines. -/
private theorem not_residualPairCompletion04 : ¬ ResidualPairCompletion04 := by
  rintro ⟨M, hrows, hrect, _, _, _, _, _, _,
    _, _, hP0card, _, _, _, _, _, hBzero, hOut⟩
  obtain ⟨q01, q02, q12, hne1, hne2, hne3, hq01, hq02, hq12, hB01, hB02, hB12, _⟩ := hOut
  obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp hP0card
  have hp0z : p0 ∈ zeroCols04 M := by rw [hp0]; exact Finset.mem_singleton_self p0
  have hA0card : (colSupportA04 M p0).card = 0 := (Finset.mem_filter.mp hp0z).2
  have hA0 : colSupportA04 M p0 = ∅ := Finset.card_eq_zero.mp hA0card
  have hB9 : (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p0) = true).card = 9 :=
    hBzero p0 hp0z
  have hpairs := rowPairsOfNoRectangle M hrows hrect
  obtain ⟨hcol, hpts⟩ := columnsOfRows (R := ProfileRows) (P := ProfilePoints)
    (by decide) (by decide) M hrows hpairs
  have hC : ∀ q : Fin 92,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card = 0 →
      ∃ c : Fin 68, M (.inr (.inr c)) (.inl p0) = true ∧ M (.inr (.inr c)) (.inr q) = true := by
    intro q hq
    obtain ⟨l, ⟨hl0, hlq⟩, _⟩ := hpts (.inl p0) (.inr q) Sum.inl_ne_inr
    rcases l with a | b | c
    · exfalso
      have ha : a ∈ colSupportA04 M p0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0⟩
      rw [hA0] at ha
      simp at ha
    · exfalso
      have hb : b ∈ (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlq⟩
      rw [Finset.card_eq_zero.mp hq] at hb
      simp at hb
    · exact ⟨c, hl0, hlq⟩
  obtain ⟨c1, hc1p, hc1q⟩ := hC q01 hB01
  obtain ⟨c2, hc2p, hc2q⟩ := hC q02 hB02
  obtain ⟨c3, hc3p, hc3q⟩ := hC q12 hB12
  have hAq : ∀ (a : Fin 6) (q : Fin 92), a ∈ outSupportA04 M q → M (.inl a) (.inr q) = true :=
    fun a q h => (Finset.mem_filter.mp h).2
  have h0q01 := hAq 0 q01 (by rw [hq01]; simp)
  have h1q01 := hAq 1 q01 (by rw [hq01]; simp)
  have h0q02 := hAq 0 q02 (by rw [hq02]; simp)
  have h2q02 := hAq 2 q02 (by rw [hq02]; simp)
  have h1q12 := hAq 1 q12 (by rw [hq12]; simp)
  have h2q12 := hAq 2 q12 (by rw [hq12]; simp)
  have h12 : c1 ≠ c2 := by
    intro h
    have hc2q' : M (.inr (.inr c1)) (.inr q02) = true := by rw [h]; exact hc2q
    have heq := hrect (.inr (.inr c1)) (.inl 0) (by simp) (.inr q01) (.inr q02)
      hc1q h0q01 hc2q' h0q02
    exact hne1 (Sum.inr.inj heq)
  have h13 : c1 ≠ c3 := by
    intro h
    have hc3q' : M (.inr (.inr c1)) (.inr q12) = true := by rw [h]; exact hc3q
    have heq := hrect (.inr (.inr c1)) (.inl 1) (by simp) (.inr q01) (.inr q12)
      hc1q h1q01 hc3q' h1q12
    exact hne2 (Sum.inr.inj heq)
  have h23 : c2 ≠ c3 := by
    intro h
    have hc3q' : M (.inr (.inr c2)) (.inr q12) = true := by rw [h]; exact hc3q
    have heq := hrect (.inr (.inr c2)) (.inl 2) (by simp) (.inr q02) (.inr q12)
      hc2q h2q02 hc3q' h2q12
    exact hne3 (Sum.inr.inj heq)
  have hsplit : (Finset.univ.filter fun l : ProfileRows => M l (.inl p0) = true).card =
      (Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true).card +
        ((Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p0) = true).card +
          (Finset.univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true).card) := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hCge : 3 ≤ (Finset.univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true).card := by
    have hsub : ({c1, c2, c3} : Finset (Fin 68)) ⊆
        Finset.univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1p⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2p⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3p⟩
    have h3 : ({c1, c2, c3} : Finset (Fin 68)).card = 3 :=
      Finset.card_eq_three.mpr ⟨c1, c2, c3, h12, h13, h23, rfl⟩
    rw [← h3]
    exact Finset.card_le_card hsub
  have h11 := hcol (.inl p0)
  have hA0' : (Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true).card = 0 := hA0card
  omega

/-- Weight 19 openCase1 representative 4/15 admits no canonical pair completion. -/
private theorem not_hasCanonicalPairCompletion_four : ¬ HasCanonicalPairCompletion (4 : Fin 15) :=
  not_hasCanonicalPairCompletion_four_of_residual not_residualPairCompletion04

private def pairMasks05 : List Nat :=
  [6, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

private def missingPairMasks05 : List Nat :=
  [3, 5, 9]

private lemma canonicalPairPatterns_five :
    (canonicalPairPatterns[(5 : Fin 15).val]!).toFinset = pairMasks05.toFinset := by
  decide

private lemma pairMasks05_card :
    pairMasks05.toFinset.card = 12 := by
  decide

private def pairSets05 : Finset (Finset (Fin 6)) :=
  allPairSets.filter fun X => pairMask X ∈ pairMasks05

private lemma pairSets05_card :
    pairSets05.card = 12 := by
  decide

private lemma pairMask_pair_mem_missing05 :
    ∀ a b : Fin 6, a ≠ b → ({a, b} : Finset (Fin 6)) ∉ pairSets05 →
      pairMask {a, b} ∈ missingPairMasks05 := by
  decide

private lemma not_three_missingPairMasks05 :
    ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      ¬ (pairMask {a, b} ∈ missingPairMasks05 ∧
         pairMask {a, c} ∈ missingPairMasks05 ∧
         pairMask {b, c} ∈ missingPairMasks05) := by
  decide

private def colSupportA05 (M : ProfileMatrix) (p : Fin 19) : Finset (Fin 6) :=
  Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true

private def pairCols05 (M : ProfileMatrix) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => 2 ≤ (colSupportA05 M p).card

private def singleCols05 (M : ProfileMatrix) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => (colSupportA05 M p).card = 1

private def zeroCols05 (M : ProfileMatrix) : Finset (Fin 19) :=
  Finset.univ.filter fun p : Fin 19 => (colSupportA05 M p).card = 0

private theorem columnClassification_five (M : ProfileMatrix)
    (hrect : NoRectangle M)
    (h5 : ∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (h19 : ∀ p : Fin 19,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
        2 * (colSupportA05 M p).card = 9)
    (hA2 : ∀ p : Fin 19, (colSupportA05 M p).card ≤ 2)
    (hpat : pairPattern M = (canonicalPairPatterns[(5 : Fin 15).val]!).toFinset) :
    (pairCols05 M).card = 12 ∧
    (singleCols05 M).card = 6 ∧
    (zeroCols05 M).card = 1 ∧
    Set.InjOn (colSupportA05 M) (pairCols05 M : Set (Fin 19)) ∧
    (pairCols05 M).image (colSupportA05 M) = pairSets05 ∧
    (∀ p ∈ pairCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 5) ∧
    (∀ p ∈ singleCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 7) ∧
    (∀ p ∈ zeroCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 9) ∧
    (∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05) := by
  have hcard2 : ∀ p ∈ pairCols05 M, (colSupportA05 M p).card = 2 := by
    intro p hp
    have hge : 2 ≤ (colSupportA05 M p).card := (Finset.mem_filter.mp hp).2
    have hle : (colSupportA05 M p).card ≤ 2 := hA2 p
    omega
  have hCinj : Set.InjOn (colSupportA05 M) (pairCols05 M : Set (Fin 19)) := by
    intro p hp q hq hpq
    have hpc : (colSupportA05 M p).card = 2 := hcard2 p hp
    obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hpc
    have haC : a ∈ colSupportA05 M p := hCab ▸ Finset.mem_insert_self a {b}
    have hbC : b ∈ colSupportA05 M p := hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haCq : a ∈ colSupportA05 M q := hpq ▸ haC
    have hbCq : b ∈ colSupportA05 M q := hpq ▸ hbC
    have hap : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp haC).2
    have hbp : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hbC).2
    have haq : M (.inl a) (.inl q) = true := (Finset.mem_filter.mp haCq).2
    have hbq : M (.inl b) (.inl q) = true := (Finset.mem_filter.mp hbCq).2
    have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inl p) (.inl q) hap hbp haq hbq
    exact Sum.inl.inj heq
  let F := (pairCols05 M).image (colSupportA05 M)
  have hFsub_all : F ⊆ allPairSets := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2 p hp⟩
  have hFimg : F.image pairMask = pairMasks05.toFinset := by
    rw [← canonicalPairPatterns_five, ← hpat]
    rfl
  have hFsub : F ⊆ pairSets05 := by
    intro X hX
    refine Finset.mem_filter.mpr ⟨hFsub_all hX, ?_⟩
    have hm : pairMask X ∈ pairMasks05.toFinset := by
      rw [← hFimg]
      exact Finset.mem_image_of_mem pairMask hX
    exact List.mem_toFinset.mp hm
  have hFcard_ge : 12 ≤ F.card := by
    have hle : (F.image pairMask).card ≤ F.card := Finset.card_image_le
    rw [hFimg, pairMasks05_card] at hle
    exact hle
  have hFeq : F = pairSets05 := by
    apply Finset.eq_of_subset_of_card_le hFsub
    rw [pairSets05_card]
    exact hFcard_ge
  have hP2card : (pairCols05 M).card = 12 := by
    rw [← Finset.card_image_of_injOn hCinj]
    change F.card = 12
    rw [hFeq, pairSets05_card]
  have hsum : ∑ p : Fin 19, (colSupportA05 M p).card = 30 := by
    have hcomm : ∑ p : Fin 19, (colSupportA05 M p).card =
        ∑ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card := by
      simp only [colSupportA05, Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    simp [h5]
  have hsplit : ∑ p : Fin 19, (colSupportA05 M p).card =
      (∑ p ∈ pairCols05 M, (colSupportA05 M p).card) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card),
        (colSupportA05 M p).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin 19 => 2 ≤ (colSupportA05 M p).card)]
    rfl
  have hsumP2 : ∑ p ∈ pairCols05 M, (colSupportA05 M p).card = 24 := by
    calc ∑ p ∈ pairCols05 M, (colSupportA05 M p).card
        = ∑ _p ∈ pairCols05 M, 2 := Finset.sum_congr rfl (fun p hp => hcard2 p hp)
      _ = 2 * (pairCols05 M).card := by simp [Nat.mul_comm]
      _ = 24 := by rw [hP2card]
  have hsumRest :
      ∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card),
        (colSupportA05 M p).card = 6 := by
    omega
  have hfilt1 : (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card).filter
      (fun p : Fin 19 => (colSupportA05 M p).card = 1) = singleCols05 M := by
    ext p
    simp only [singleCols05, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hfilt0 : (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card).filter
      (fun p : Fin 19 => ¬ (colSupportA05 M p).card = 1) = zeroCols05 M := by
    ext p
    simp only [zeroCols05, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hP1card : (singleCols05 M).card = 6 := by
    have hsplit_sum := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card)
      (fun p : Fin 19 => (colSupportA05 M p).card = 1) (fun p => (colSupportA05 M p).card)
    rw [hfilt1, hfilt0] at hsplit_sum
    have hs1 : ∑ p ∈ singleCols05 M, (colSupportA05 M p).card = (singleCols05 M).card := by
      calc ∑ p ∈ singleCols05 M, (colSupportA05 M p).card
          = ∑ _p ∈ singleCols05 M, 1 := Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
        _ = (singleCols05 M).card := by simp
    have hs0 : ∑ p ∈ zeroCols05 M, (colSupportA05 M p).card = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    rw [hs1, hs0, Nat.add_zero] at hsplit_sum
    omega
  have hP0card : (zeroCols05 M).card = 1 := by
    have htot :
        (pairCols05 M).card +
        (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card)).card = 19 := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 19))
        (fun p => 2 ≤ (colSupportA05 M p).card) (fun _ => (1 : Nat))
      simpa [pairCols05] using this
    have hrest :
        (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card)).card =
        (singleCols05 M).card + (zeroCols05 M).card := by
      have hsplit_card := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun p : Fin 19 => ¬ 2 ≤ (colSupportA05 M p).card)
        (fun p : Fin 19 => (colSupportA05 M p).card = 1) (fun _ => (1 : Nat))
      rw [hfilt1, hfilt0] at hsplit_card
      simpa using hsplit_card.symm
    omega
  have hBpair : ∀ p ∈ pairCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 5 := by
    intro p hp
    have h1 := h19 p
    have h2 := hcard2 p hp
    omega
  have hBsingle : ∀ p ∈ singleCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 7 := by
    intro p hp
    have h1 := h19 p
    have h1' : (colSupportA05 M p).card = 1 := (Finset.mem_filter.mp hp).2
    omega
  have hBzero : ∀ p ∈ zeroCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 9 := by
    intro p hp
    have h1 := h19 p
    have h0 : (colSupportA05 M p).card = 0 := (Finset.mem_filter.mp hp).2
    omega
  have hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05 := by
    intro q a b hab haq hbq
    apply pairMask_pair_mem_missing05 a b hab
    intro hmem
    rw [← hFeq] at hmem
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    have haC : a ∈ colSupportA05 M p := hp.symm ▸ Finset.mem_insert_self a {b}
    have hbC : b ∈ colSupportA05 M p :=
      hp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haP : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp haC).2
    have hbP : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hbC).2
    have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inl p) (.inr q) haP hbP haq hbq
    cases heq
  exact ⟨hP2card, hP1card, hP0card, hCinj, hFeq, hBpair, hBsingle, hBzero, hA92⟩

private lemma exterior_card_le_two_05 (M : ProfileMatrix)
    (hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05) (q : Fin 92) :
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true).card := by omega
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
  have ha : M (.inl a) (.inr q) = true := (Finset.mem_filter.mp (hs (by simp))).2
  have hb : M (.inl b) (.inr q) = true := (Finset.mem_filter.mp (hs (by simp))).2
  have hc : M (.inl c) (.inr q) = true := (Finset.mem_filter.mp (hs (by simp))).2
  exact not_three_missingPairMasks05 a b c hab hac hbc
    ⟨hA92 q a b hab ha hb, hA92 q a c hac ha hc, hA92 q b c hbc hb hc⟩

/-- Residual obligation for representative 5/15 after the checked column classification:
refute the existence of a rectangle-free completion whose 12 pair columns realize `pairSets05`
(with `B = 5`), whose 6 singleton columns have `B = 7`, whose 1 zero column has `B = 9`,
and whose 92 outside columns can only pair rows of `Fin 6` in the missing star `[3, 5, 9]`
(hence each outside column meets at most 2 rows of `Fin 6`). -/
private def ResidualPairCompletion05 : Prop :=
  let R := ProfileRows
  let P := ProfilePoints
  let A (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ∃ M : R → P → Bool,
    (∀ l, (Finset.univ.filter fun p => M l p = true).card = 11) ∧
    NoRectangle M ∧
    (∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    (pairCols05 M).card = 12 ∧
    (singleCols05 M).card = 6 ∧
    (zeroCols05 M).card = 1 ∧
    Set.InjOn (colSupportA05 M) (pairCols05 M : Set (Fin 19)) ∧
    (pairCols05 M).image (colSupportA05 M) = pairSets05 ∧
    (∀ p ∈ pairCols05 M, B M (.inl p) = 5) ∧
    (∀ p ∈ singleCols05 M, B M (.inl p) = 7) ∧
    (∀ p ∈ zeroCols05 M, B M (.inl p) = 9) ∧
    (∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05) ∧
    (∀ q : Fin 92, A M (.inr q) ≤ 2)

private theorem not_hasCanonicalPairCompletion_five_of_residual
    (h : ¬ ResidualPairCompletion05) :
    ¬ HasCanonicalPairCompletion (5 : Fin 15) := by
  rintro ⟨M, hrows, hrect, h5, h3, h1, h19, h92, hA2, hpat⟩
  obtain ⟨hP2card, hP1card, hP0card, hCinj, hFeq, hBpair, hBsingle, hBzero, hA92⟩ :=
    columnClassification_five M hrect h5 h19 hA2 hpat
  exact h ⟨M, hrows, hrect, h5, h3, h1, h19, h92, hA2,
    hP2card, hP1card, hP0card, hCinj, hFeq, hBpair, hBsingle, hBzero, hA92,
    exterior_card_le_two_05 M hA92⟩

private def missingPairSets05 : Finset (Finset (Fin 6)) :=
  allPairSets.filter fun X => pairMask X ∈ missingPairMasks05

private lemma missingPairSets05_card :
    missingPairSets05.card = 3 := by
  decide

private lemma pairSets05_zero_card :
    (pairSets05.filter fun X => (0 : Fin 6) ∈ X).card = 2 := by
  decide

private lemma mem_missingPairMasks05_zero :
    ∀ a b : Fin 6, a ≠ b → pairMask {a, b} ∈ missingPairMasks05 →
      (0 : Fin 6) ∈ ({a, b} : Finset (Fin 6)) := by
  decide

private lemma pairSets05_add_missingPairSets05_card :
    ∀ a : Fin 6,
      (pairSets05.filter fun X => a ∈ X).card +
      (missingPairSets05.filter fun X => a ∈ X).card = 5 := by
  decide

private def extColSupportA05 (M : ProfileMatrix) (q : Fin 92) : Finset (Fin 6) :=
  Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true

private def extPairCols05 (M : ProfileMatrix) : Finset (Fin 92) :=
  Finset.univ.filter fun q : Fin 92 => (extColSupportA05 M q).card = 2

private def extSingleCols05 (M : ProfileMatrix) : Finset (Fin 92) :=
  Finset.univ.filter fun q : Fin 92 => (extColSupportA05 M q).card = 1

private def extZeroCols05 (M : ProfileMatrix) : Finset (Fin 92) :=
  Finset.univ.filter fun q : Fin 92 => (extColSupportA05 M q).card = 0

private lemma extPairCols05_injOn (M : ProfileMatrix) (hrect : NoRectangle M) :
    Set.InjOn (extColSupportA05 M) (extPairCols05 M : Set (Fin 92)) := by
  intro q1 hq1 q2 hq2 hq
  have h1c : (extColSupportA05 M q1).card = 2 := (Finset.mem_filter.mp hq1).2
  obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp h1c
  have ha1 : a ∈ extColSupportA05 M q1 := hCab ▸ Finset.mem_insert_self a {b}
  have hb1 : b ∈ extColSupportA05 M q1 :=
    hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have ha2 : a ∈ extColSupportA05 M q2 := hq ▸ ha1
  have hb2 : b ∈ extColSupportA05 M q2 := hq ▸ hb1
  have hMa1 : M (.inl a) (.inr q1) = true := (Finset.mem_filter.mp ha1).2
  have hMb1 : M (.inl b) (.inr q1) = true := (Finset.mem_filter.mp hb1).2
  have hMa2 : M (.inl a) (.inr q2) = true := (Finset.mem_filter.mp ha2).2
  have hMb2 : M (.inl b) (.inr q2) = true := (Finset.mem_filter.mp hb2).2
  have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inr q1) (.inr q2) hMa1 hMb1 hMa2 hMb2
  exact Sum.inr.inj heq

private lemma extPairCols05_image_subset (M : ProfileMatrix)
    (hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05) :
    (extPairCols05 M).image (extColSupportA05 M) ⊆ missingPairSets05 := by
  intro X hX
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hX
  have hqc : (extColSupportA05 M q).card = 2 := (Finset.mem_filter.mp hq).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hqc⟩, ?_⟩
  obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hqc
  have ha_mem : a ∈ extColSupportA05 M q := hCab ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ extColSupportA05 M q :=
    hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have ha : M (.inl a) (.inr q) = true := (Finset.mem_filter.mp ha_mem).2
  have hb : M (.inl b) (.inr q) = true := (Finset.mem_filter.mp hb_mem).2
  rw [hCab]
  exact hA92 q a b hab ha hb

private lemma extPairCols05_card_le_three (M : ProfileMatrix)
    (hrect : NoRectangle M)
    (hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05) :
    (extPairCols05 M).card ≤ 3 := by
  calc (extPairCols05 M).card
      = ((extPairCols05 M).image (extColSupportA05 M)).card :=
        (Finset.card_image_of_injOn (extPairCols05_injOn M hrect)).symm
    _ ≤ missingPairSets05.card := Finset.card_le_card (extPairCols05_image_subset M hA92)
    _ = 3 := missingPairSets05_card

private theorem extPairCols05_card_eq_three (M : ProfileMatrix)
    (hrows : ∀ l, (Finset.univ.filter fun p => M l p = true).card = 11)
    (hrect : NoRectangle M)
    (h5 : ∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (h92 : ∀ p : Fin 92,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
        2 * (extColSupportA05 M p).card = 4)
    (hA2 : ∀ p : Fin 19, (colSupportA05 M p).card ≤ 2)
    (hCinj : Set.InjOn (colSupportA05 M) (pairCols05 M : Set (Fin 19)))
    (hFeq : (pairCols05 M).image (colSupportA05 M) = pairSets05)
    (hBpair : ∀ p ∈ pairCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 5)
    (hBsingle : ∀ p ∈ singleCols05 M,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card = 7)
    (hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05)
    (hA92_le : ∀ q : Fin 92, (extColSupportA05 M q).card ≤ 2) :
    (extPairCols05 M).card = 3 := by
  let B (p : ProfilePoints) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  let P0 := Finset.univ.filter fun p : ProfilePoints => M (.inl 0) p = true
  let P0_19 := Finset.univ.filter fun p : Fin 19 => M (.inl 0) (.inl p) = true
  let P0_92 := Finset.univ.filter fun q : Fin 92 => M (.inl 0) (.inr q) = true
  have hP0_19_card : P0_19.card = 5 := h5 0
  have hsplit_pts : P0.card = P0_19.card + P0_92.card := by
    simp only [P0, P0_19, P0_92, Finset.card_filter]
    exact Fintype.sum_sum_type (fun p : ProfilePoints => if M (.inl 0) p = true then 1 else 0)
  have hP0_92_card : P0_92.card = 6 := by
    have h11 : P0.card = 11 := hrows (.inl 0)
    omega
  have himg0 : (pairCols05 M ∩ P0_19).image (colSupportA05 M) =
      pairSets05.filter fun X => (0 : Fin 6) ∈ X := by
    ext X
    simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, P0_19, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨hp, h0p⟩, rfl⟩
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0p⟩⟩
      rw [← hFeq]
      exact Finset.mem_image_of_mem _ hp
    · rintro ⟨hX, h0X⟩
      rw [← hFeq] at hX
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
      exact ⟨p, ⟨hp, (Finset.mem_filter.mp h0X).2⟩, rfl⟩
  have hCinj0 : Set.InjOn (colSupportA05 M) ((pairCols05 M ∩ P0_19 : Finset (Fin 19)) : Set (Fin 19)) :=
    hCinj.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hP0_19_pair_card : (pairCols05 M ∩ P0_19).card = 2 := by
    rw [← Finset.card_image_of_injOn hCinj0, himg0, pairSets05_zero_card]
  have hsub_19 : pairCols05 M ∩ P0_19 ⊆ P0_19 := Finset.inter_subset_right
  have hsdiff_19 : P0_19 \ (pairCols05 M ∩ P0_19) ⊆ singleCols05 M := by
    intro p hp
    have hp0 : p ∈ P0_19 := (Finset.mem_sdiff.mp hp).1
    have hnp : p ∉ pairCols05 M ∩ P0_19 := (Finset.mem_sdiff.mp hp).2
    have h0mem : (0 : Fin 6) ∈ colSupportA05 M p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp0).2⟩
    have hpos : 1 ≤ (colSupportA05 M p).card := Finset.card_pos.mpr ⟨0, h0mem⟩
    have hle2 : (colSupportA05 M p).card ≤ 2 := hA2 p
    have hnot2 : ¬ 2 ≤ (colSupportA05 M p).card := fun h2 =>
      hnp (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hp0⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hsdiff_19_card : (P0_19 \ (pairCols05 M ∩ P0_19)).card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub_19
    omega
  have hsum_19 : ∑ p ∈ P0_19, B (.inl p) = 31 := by
    rw [← Finset.sum_sdiff hsub_19]
    have hs1 : ∑ p ∈ pairCols05 M ∩ P0_19, B (.inl p) = 10 := by
      calc ∑ p ∈ pairCols05 M ∩ P0_19, B (.inl p)
          = ∑ _p ∈ pairCols05 M ∩ P0_19, 5 :=
            Finset.sum_congr rfl (fun p hp => hBpair p (Finset.mem_inter.mp hp).1)
        _ = 5 * (pairCols05 M ∩ P0_19).card := by simp [Nat.mul_comm]
        _ = 10 := by rw [hP0_19_pair_card]
    have hs2 : ∑ p ∈ P0_19 \ (pairCols05 M ∩ P0_19), B (.inl p) = 21 := by
      calc ∑ p ∈ P0_19 \ (pairCols05 M ∩ P0_19), B (.inl p)
          = ∑ _p ∈ P0_19 \ (pairCols05 M ∩ P0_19), 7 :=
            Finset.sum_congr rfl (fun p hp => hBsingle p (hsdiff_19 hp))
        _ = 7 * (P0_19 \ (pairCols05 M ∩ P0_19)).card := by simp [Nat.mul_comm]
        _ = 21 := by rw [hsdiff_19_card]
    omega
  have hsub_92 : extPairCols05 M ⊆ P0_92 := by
    intro q hq
    have hqc : (extColSupportA05 M q).card = 2 := (Finset.mem_filter.mp hq).2
    obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hqc
    have ha_mem : a ∈ extColSupportA05 M q := hCab ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ extColSupportA05 M q :=
      hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have ha : M (.inl a) (.inr q) = true := (Finset.mem_filter.mp ha_mem).2
    have hb : M (.inl b) (.inr q) = true := (Finset.mem_filter.mp hb_mem).2
    have h0ab : (0 : Fin 6) ∈ ({a, b} : Finset (Fin 6)) :=
      mem_missingPairMasks05_zero a b hab (hA92 q a b hab ha hb)
    have h0q : (0 : Fin 6) ∈ extColSupportA05 M q := hCab.symm ▸ h0ab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h0q).2⟩
  have hsum_92 : ∑ q ∈ P0_92, B (.inr q) = 2 * (6 - (extPairCols05 M).card) := by
    rw [← Finset.sum_sdiff hsub_92]
    have hs1 : ∑ q ∈ extPairCols05 M, B (.inr q) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have h1 : B (.inr q) + 2 * (extColSupportA05 M q).card = 4 := h92 q
      have h2 : (extColSupportA05 M q).card = 2 := (Finset.mem_filter.mp hq).2
      omega
    have hs2 : ∑ q ∈ P0_92 \ extPairCols05 M, B (.inr q) =
        2 * (P0_92 \ extPairCols05 M).card := by
      calc ∑ q ∈ P0_92 \ extPairCols05 M, B (.inr q)
          = ∑ _q ∈ P0_92 \ extPairCols05 M, 2 := by
            apply Finset.sum_congr rfl
            intro q hq
            have hq0 : q ∈ P0_92 := (Finset.mem_sdiff.mp hq).1
            have hnq : q ∉ extPairCols05 M := (Finset.mem_sdiff.mp hq).2
            have h0mem : (0 : Fin 6) ∈ extColSupportA05 M q :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq0).2⟩
            have hpos : 1 ≤ (extColSupportA05 M q).card := Finset.card_pos.mpr ⟨0, h0mem⟩
            have hle2 : (extColSupportA05 M q).card ≤ 2 := hA92_le q
            have hne2 : (extColSupportA05 M q).card ≠ 2 := fun h2 =>
              hnq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            have h1 : B (.inr q) + 2 * (extColSupportA05 M q).card = 4 := h92 q
            omega
        _ = 2 * (P0_92 \ extPairCols05 M).card := by simp [Nat.mul_comm]
    have hcard_sdiff : (P0_92 \ extPairCols05 M).card + (extPairCols05 M).card = 6 := by
      rw [Finset.card_sdiff_add_card_eq_card hsub_92, hP0_92_card]
    omega
  have hsum_P0 : ∑ p ∈ P0, B p = (∑ p ∈ P0_19, B (.inl p)) + (∑ q ∈ P0_92, B (.inr q)) := by
    simp only [P0, P0_19, P0_92, Finset.sum_filter]
    exact Fintype.sum_sum_type (fun p : ProfilePoints => if M (.inl 0) p = true then B p else 0)
  have hsum_le : ∑ p ∈ P0, B p ≤ 37 := by
    have hcomm : ∑ p ∈ P0, B p =
        ∑ b : Fin 37, (P0.filter fun p => M (.inr (.inl b)) p = true).card := by
      simp only [B, Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    calc ∑ b : Fin 37, (P0.filter fun p => M (.inr (.inl b)) p = true).card
        ≤ ∑ _b : Fin 37, 1 := by
          apply Finset.sum_le_sum
          intro b _
          apply Finset.card_le_one.mpr
          intro p1 hp1 p2 hp2
          have h01 : M (.inl 0) p1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
          have hb1 : M (.inr (.inl b)) p1 = true := (Finset.mem_filter.mp hp1).2
          have h02 : M (.inl 0) p2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
          have hb2 : M (.inr (.inl b)) p2 = true := (Finset.mem_filter.mp hp2).2
          exact hrect (.inl 0) (.inr (.inl b)) (by simp) p1 p2 h01 hb1 h02 hb2
      _ = 37 := by simp
  have hle3 : (extPairCols05 M).card ≤ 3 := extPairCols05_card_le_three M hrect hA92
  omega

private theorem extPairCols05_image_eq_missingPairSets05 (M : ProfileMatrix)
    (hrect : NoRectangle M)
    (hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05)
    (hcard3 : (extPairCols05 M).card = 3) :
    (extPairCols05 M).image (extColSupportA05 M) = missingPairSets05 := by
  apply Finset.eq_of_subset_of_card_le (extPairCols05_image_subset M hA92)
  rw [Finset.card_image_of_injOn (extPairCols05_injOn M hrect), hcard3, missingPairSets05_card]

private theorem extPairCols05_existsUnique_missing_pair (M : ProfileMatrix)
    (hrect : NoRectangle M)
    (hA92 : ∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05)
    (hcard3 : (extPairCols05 M).card = 3)
    (a b : Fin 6) (hab : a ≠ b) (hmiss : pairMask {a, b} ∈ missingPairMasks05) :
    ∃! q : Fin 92, M (.inl a) (.inr q) = true ∧ M (.inl b) (.inr q) = true := by
  have hmem : ({a, b} : Finset (Fin 6)) ∈ missingPairSets05 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmiss⟩
    exact Finset.card_pair hab
  rw [← extPairCols05_image_eq_missingPairSets05 M hrect hA92 hcard3] at hmem
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
  have ha : M (.inl a) (.inr q) = true := by
    have ha_mem : a ∈ extColSupportA05 M q := hq.symm ▸ Finset.mem_insert_self a {b}
    exact (Finset.mem_filter.mp ha_mem).2
  have hb : M (.inl b) (.inr q) = true := by
    have hb_mem : b ∈ extColSupportA05 M q :=
      hq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact (Finset.mem_filter.mp hb_mem).2
  refine ⟨q, ⟨ha, hb⟩, ?_⟩
  rintro q' ⟨ha', hb'⟩
  have heq := hrect (.inl a) (.inl b) (by simp [hab]) (.inr q') (.inr q) ha' hb' ha hb
  exact Sum.inr.inj heq

/-- Explicit case split of `ResidualPairCompletion05` by the number `k ∈ {0, 1, 2, 3}`
of exterior columns in `Fin 92` meeting two rows of `Fin 6`. -/
private def ResidualPairCompletion05Case (k : Fin 4) : Prop :=
  let R := ProfileRows
  let P := ProfilePoints
  let A (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ∃ M : R → P → Bool,
    (∀ l, (Finset.univ.filter fun p => M l p = true).card = 11) ∧
    NoRectangle M ∧
    (∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    (pairCols05 M).card = 12 ∧
    (singleCols05 M).card = 6 ∧
    (zeroCols05 M).card = 1 ∧
    Set.InjOn (colSupportA05 M) (pairCols05 M : Set (Fin 19)) ∧
    (pairCols05 M).image (colSupportA05 M) = pairSets05 ∧
    (∀ p ∈ pairCols05 M, B M (.inl p) = 5) ∧
    (∀ p ∈ singleCols05 M, B M (.inl p) = 7) ∧
    (∀ p ∈ zeroCols05 M, B M (.inl p) = 9) ∧
    (∀ q : Fin 92, ∀ a b : Fin 6, a ≠ b →
      M (.inl a) (.inr q) = true → M (.inl b) (.inr q) = true →
      pairMask {a, b} ∈ missingPairMasks05) ∧
    (∀ q : Fin 92, A M (.inr q) ≤ 2) ∧
    (extPairCols05 M).card = k.val

private theorem not_residualPairCompletion05_of_case_three
    (h3 : ¬ ResidualPairCompletion05Case 3) :
    ¬ ResidualPairCompletion05 := by
  rintro ⟨M, hrows, hrect, h5, h3', h1, h19, h92, hA2, hP2card, hP1card, hP0card,
    hCinj, hFeq, hBpair, hBsingle, hBzero, hA92, hA92_le⟩
  have hcard := extPairCols05_card_eq_three M hrows hrect h5 h92 hA2 hCinj hFeq
    hBpair hBsingle hA92 hA92_le
  exact h3 ⟨M, hrows, hrect, h5, h3', h1, h19, h92, hA2, hP2card, hP1card, hP0card,
    hCinj, hFeq, hBpair, hBsingle, hBzero, hA92, hA92_le, hcard⟩

private theorem not_hasCanonicalPairCompletion_five_of_case_three
    (h3 : ¬ ResidualPairCompletion05Case 3) :
    ¬ HasCanonicalPairCompletion (5 : Fin 15) :=
  not_hasCanonicalPairCompletion_five_of_residual (not_residualPairCompletion05_of_case_three h3)

/-- An exterior column meeting two rows of `Fin 6` has no `B` row. -/
private lemma extB_zero_of_two_05 (M : ProfileMatrix)
    (h92 : ∀ p : Fin 92,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
        2 * (extColSupportA05 M p).card = 4)
    (q : Fin 92) (a b : Fin 6) (hab : a ≠ b)
    (ha : M (.inl a) (.inr q) = true) (hb : M (.inl b) (.inr q) = true) :
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card = 0 := by
  have hsub : ({a, b} : Finset (Fin 6)) ⊆ extColSupportA05 M q :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩
  have h2 : 2 ≤ (extColSupportA05 M q).card := by
    calc 2 = ({a, b} : Finset (Fin 6)).card := (Finset.card_pair hab).symm
      _ ≤ (extColSupportA05 M q).card := Finset.card_le_card hsub
  have h := h92 q
  omega

/-- The line joining the zero column to a `B`-free exterior column is a `C` row. -/
private lemma cRow_through_zeroCol_ext_05 (M : ProfileMatrix)
    (hcols : ∀ p q : ProfilePoints, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (p0 : Fin 19) (hA0 : (colSupportA05 M p0).card = 0) (q : Fin 92)
    (hB0 : (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card = 0) :
    ∃ c : Fin 68, M (.inr (.inr c)) (.inl p0) = true ∧ M (.inr (.inr c)) (.inr q) = true := by
  obtain ⟨l, ⟨hlp, hlq⟩, _⟩ := hcols (.inl p0) (.inr q) (by simp)
  rcases l with a | b | c
  · exfalso
    have hpos : 0 < (colSupportA05 M p0).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlp⟩⟩
    omega
  · exfalso
    have hpos : 0 < (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlq⟩⟩
    omega
  · exact ⟨c, hlp, hlq⟩

/-- Case 3 closes by counting lines through the zero column: it has `A = 0`, `B = 9`, hence
exactly two `C` rows, but the three exterior joins of the missing star `{0,1},{0,2},{0,3}` are
`B`-free and lie on row `0`, so they need three distinct `C` rows through it. -/
private theorem not_residualPairCompletion05Case_three : ¬ ResidualPairCompletion05Case 3 := by
  rintro ⟨M, hrows, hrect, _, _, _, _, h92, _, _, _, hP0card, _, _,
    _, _, hBzero, hA92, _, hcard⟩
  have hcard3 : (extPairCols05 M).card = 3 := hcard
  have h92' : ∀ p : Fin 92,
      (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
        2 * (extColSupportA05 M p).card = 4 := h92
  have hpairs := rowPairsOfNoRectangle M hrows hrect
  obtain ⟨hdeg, hcols⟩ :=
    columnsOfRows (R := ProfileRows) (P := ProfilePoints) (by decide) (by decide) M hrows hpairs
  obtain ⟨p0, hp0eq⟩ := Finset.card_eq_one.mp hP0card
  have hp0 : p0 ∈ zeroCols05 M := by rw [hp0eq]; exact Finset.mem_singleton_self p0
  have hA0 : (colSupportA05 M p0).card = 0 := (Finset.mem_filter.mp hp0).2
  have hA0' : (Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true).card = 0 := hA0
  have hB9 : (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p0) = true).card = 9 :=
    hBzero p0 hp0
  have hjoin : ∀ i : Fin 6, i ≠ 0 → pairMask {0, i} ∈ missingPairMasks05 →
      ∃ q : Fin 92, ∃ c : Fin 68,
        M (.inl 0) (.inr q) = true ∧ M (.inl i) (.inr q) = true ∧
        M (.inr (.inr c)) (.inl p0) = true ∧ M (.inr (.inr c)) (.inr q) = true := by
    intro i hi hmiss
    obtain ⟨q, ⟨h0q, hiq⟩, _⟩ :=
      extPairCols05_existsUnique_missing_pair M hrect hA92 hcard3 0 i (Ne.symm hi) hmiss
    have hB0 := extB_zero_of_two_05 M h92' q 0 i (Ne.symm hi) h0q hiq
    obtain ⟨c, hcp, hcq⟩ := cRow_through_zeroCol_ext_05 M hcols p0 hA0 q hB0
    exact ⟨q, c, h0q, hiq, hcp, hcq⟩
  obtain ⟨q1, c1, h01, h11, hc1p, hc1q⟩ := hjoin 1 (by decide) (by decide)
  obtain ⟨q2, c2, h02, h22, hc2p, hc2q⟩ := hjoin 2 (by decide) (by decide)
  obtain ⟨q3, c3, h03, h33, hc3p, hc3q⟩ := hjoin 3 (by decide) (by decide)
  have hqne : ∀ (i j : Fin 6) (qi qj : Fin 92), i ≠ j → pairMask {i, j} ∉ missingPairMasks05 →
      M (.inl i) (.inr qi) = true → M (.inl j) (.inr qj) = true → qi ≠ qj := by
    intro i j qi qj hij hnot hi hj heq
    subst heq
    exact hnot (hA92 qi i j hij hi hj)
  have hq12 : q1 ≠ q2 := hqne 1 2 q1 q2 (by decide) (by decide) h11 h22
  have hq13 : q1 ≠ q3 := hqne 1 3 q1 q3 (by decide) (by decide) h11 h33
  have hq23 : q2 ≠ q3 := hqne 2 3 q2 q3 (by decide) (by decide) h22 h33
  have hcne : ∀ (qi qj : Fin 92) (ci cj : Fin 68), qi ≠ qj →
      M (.inl 0) (.inr qi) = true → M (.inl 0) (.inr qj) = true →
      M (.inr (.inr ci)) (.inr qi) = true → M (.inr (.inr cj)) (.inr qj) = true → ci ≠ cj := by
    intro qi qj ci cj hne h0i h0j hci hcj heq
    subst heq
    have h := hrect (.inl 0) (.inr (.inr ci)) (by simp) (.inr qi) (.inr qj) h0i hci h0j hcj
    exact hne (Sum.inr.inj h)
  have hc12 : c1 ≠ c2 := hcne q1 q2 c1 c2 hq12 h01 h02 hc1q hc2q
  have hc13 : c1 ≠ c3 := hcne q1 q3 c1 c3 hq13 h01 h03 hc1q hc3q
  have hc23 : c2 ≠ c3 := hcne q2 q3 c2 c3 hq23 h02 h03 hc2q hc3q
  have hC3 : 3 ≤ (Finset.univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true).card := by
    have hsub : ({c1, c2, c3} : Finset (Fin 68)) ⊆
        Finset.univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hc with rfl | rfl | rfl
      · exact hc1p
      · exact hc2p
      · exact hc3p
    have h3 : ({c1, c2, c3} : Finset (Fin 68)).card = 3 :=
      Finset.card_eq_three.mpr ⟨c1, c2, c3, hc12, hc13, hc23, rfl⟩
    calc 3 = ({c1, c2, c3} : Finset (Fin 68)).card := h3.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsplit : (Finset.univ.filter fun l : ProfileRows => M l (.inl p0) = true).card =
      (Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true).card +
      ((Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p0) = true).card +
       (Finset.univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true).card) := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h11 := hdeg (.inl p0)
  omega

private theorem not_hasCanonicalPairCompletion_five :
    ¬ HasCanonicalPairCompletion (5 : Fin 15) :=
  not_hasCanonicalPairCompletion_five_of_case_three not_residualPairCompletion05Case_three

def H1 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, idx.val < 4 → ¬ (
    let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
    let P := Fin 19 ⊕ Fin 92
    let A (M : R → P → Bool) (p : P) :=
      (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (M : R → P → Bool) (p : P) :=
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    ∃ M : R → P → Bool,
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true → M l q = true → M m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
      (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
      (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = (patterns[idx.val]!).toFinset)

def H2 : Prop :=
  let patterns : List (List Nat) := [[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,12,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,24,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,24,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40,48],[5,9,10,17,18,20,24,33,34,36,40,48],[6,9,10,12,17,18,20,33,34,36,40,48],[5,6,9,10,17,18,20,24,33,34,36,40],[10,12,17,18,20,24,33,34,36,40,48],[6,10,12,18,20,24,33,34,36,40,48],[9,10,12,17,18,20,33,34,36,40,48],[6,10,12,17,18,20,24,33,34,36,40],[5,9,10,17,18,20,24,33,34,36,40],[6,9,10,12,17,18,20,33,34,36,48]]
  ∀ idx : Fin 15, 6 ≤ idx.val → ¬ (
    let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
    let P := Fin 19 ⊕ Fin 92
    let A (M : R → P → Bool) (p : P) :=
      (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (M : R → P → Bool) (p : P) :=
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    ∃ M : R → P → Bool,
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∀ p q, M l p = true → M m p = true → M l q = true → M m q = true → p = q) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
      (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
      (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
      (let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
       ((univ.filter fun p => 2 ≤ (C p).card).image C).image fun X => ∑ a ∈ X, (2 : Nat)^a.val) = (patterns[idx.val]!).toFinset)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  have h : ∀ idx : Fin 15, ¬ HasCanonicalPairCompletion idx := by
    intro idx
    by_cases hlt : idx.val < 4
    · exact h1 idx hlt
    by_cases h4 : idx = 4
    · subst h4; exact not_hasCanonicalPairCompletion_four
    by_cases h5 : idx = 5
    · subst h5; exact not_hasCanonicalPairCompletion_five
    have h4' : idx.val ≠ 4 := fun e => h4 (Fin.ext e)
    have h5' : idx.val ≠ 5 := fun e => h5 (Fin.ext e)
    exact h2 idx (by omega)
  rintro ⟨M, hrows, _, hpairs, _, h5, h3, h1', h19, h92, hA2, hnotExcl⟩
  have hrect : NoRectangle M := fun l m hlm p q hlp hmp hlq hmq =>
    (hpairs l m hlm).unique ⟨hlp, hmp⟩ ⟨hlq, hmq⟩
  let C (p : Fin 19) := Finset.univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let P2 := Finset.univ.filter fun p : Fin 19 => 2 ≤ (C p).card
  let F := P2.image C
  have hcard2 : ∀ X ∈ F, X.card = 2 := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
    have hge : 2 ≤ (C p).card := (Finset.mem_filter.mp hp).2
    have hle : (C p).card ≤ 2 := hA2 p
    omega
  have hP2card : 11 ≤ P2.card := by
    have hsum1 : ∑ p : Fin 19, (C p).card = 30 := by
      have hcomm : ∑ p : Fin 19, (C p).card =
          ∑ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card := by
        simp only [C, Finset.card_filter]
        exact Finset.sum_comm
      rw [hcomm]
      simp [h5]
    have hsplit : ∑ p : Fin 19, (C p).card =
        (∑ p ∈ P2, (C p).card) + (∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), (C p).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin 19 => 2 ≤ (C p).card)]
    have hle1 : ∑ p ∈ P2, (C p).card ≤ 2 * P2.card := by
      calc ∑ p ∈ P2, (C p).card ≤ ∑ _p ∈ P2, 2 := Finset.sum_le_sum (fun p _ => hA2 p)
        _ = 2 * P2.card := by simp [Nat.mul_comm]
    have hle2 : ∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), (C p).card ≤
        (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card)).card := by
      calc ∑ p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), (C p).card
          ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card), 1 := by
            apply Finset.sum_le_sum
            intro p hp
            have := (Finset.mem_filter.mp hp).2
            omega
        _ = (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card)).card := by simp
    have htot : P2.card + (Finset.univ.filter (fun p : Fin 19 => ¬ 2 ≤ (C p).card)).card = 19 := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 19)) (fun p => 2 ≤ (C p).card) (fun _ => (1 : Nat))
      simpa [P2] using this
    omega
  have hCinj : Set.InjOn C (P2 : Set (Fin 19)) := by
    intro p hp q hq hpq
    have hpc : (C p).card = 2 := hcard2 (C p) (Finset.mem_image_of_mem C hp)
    obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hpc
    have haC : a ∈ C p := hCab ▸ Finset.mem_insert_self a {b}
    have hbC : b ∈ C p := hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haCq : a ∈ C q := hpq ▸ haC
    have hbCq : b ∈ C q := hpq ▸ hbC
    have hap : M (.inl a) (.inl p) = true := (Finset.mem_filter.mp haC).2
    have hbp : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hbC).2
    have haq : M (.inl a) (.inl q) = true := (Finset.mem_filter.mp haCq).2
    have hbq : M (.inl b) (.inl q) = true := (Finset.mem_filter.mp hbCq).2
    have heq := hrect (.inl a) (.inl b) (fun h => hab (Sum.inl.inj h)) (.inl p) (.inl q) hap hbp haq hbq
    exact Sum.inl.inj heq
  have hFcard : 11 ≤ F.card := by
    rw [Finset.card_image_of_injOn hCinj]
    exact hP2card
  obtain ⟨e, hcov⟩ := pairPattern_orbit_covered F hcard2 hFcard
  rcases hcov with ⟨i, hi⟩ | ⟨idx, hidx⟩
  · exact hnotExcl ⟨e, i, hi⟩
  · apply h idx
    have hAeq : ∀ p : ProfilePoints,
        (Finset.univ.filter fun a : Fin 6 => permFiveRows e M (.inl a) p = true).card =
        (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card := by
      intro p
      apply Finset.card_bij (fun a _ => e.symm a)
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · intro a _ b _ hab
        exact e.symm.injective hab
      · intro b hb
        refine ⟨e b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [permFiveRows] using (Finset.mem_filter.mp hb).2
    have hBeq : ∀ p : ProfilePoints,
        (Finset.univ.filter fun b : Fin 37 => permFiveRows e M (.inr (.inl b)) p = true).card =
        (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card := by
      intro p
      rfl
    refine ⟨permFiveRows e M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      cases l with
      | inl a => exact hrows (.inl (e.symm a))
      | inr r => exact hrows (.inr r)
    · intro l m hlm p q hlp hmp hlq hmq
      cases l with
      | inl a =>
        cases m with
        | inl b =>
          have hab : e.symm a ≠ e.symm b := fun h => hlm (congrArg Sum.inl (e.symm.injective h))
          exact hrect (.inl (e.symm a)) (.inl (e.symm b)) (fun h => hab (Sum.inl.inj h)) p q hlp hmp hlq hmq
        | inr r =>
          exact hrect (.inl (e.symm a)) (.inr r) (by simp) p q hlp hmp hlq hmq
      | inr r =>
        cases m with
        | inl b =>
          exact hrect (.inr r) (.inl (e.symm b)) (by simp) p q hlp hmp hlq hmq
        | inr s =>
          exact hrect (.inr r) (.inr s) hlm p q hlp hmp hlq hmq
    · intro a
      exact h5 (e.symm a)
    · exact h3
    · exact h1'
    · intro p
      dsimp only
      rw [hBeq (.inl p), hAeq (.inl p)]
      exact h19 p
    · intro p
      dsimp only
      rw [hBeq (.inr p), hAeq (.inr p)]
      exact h92 p
    · intro p
      dsimp only
      rw [hAeq (.inl p)]
      exact hA2 p
    · have hCmap : ∀ p : Fin 19,
          (Finset.univ.filter fun a : Fin 6 => permFiveRows e M (.inl a) (.inl p) = true) =
          (C p).map e.toEmbedding := by
        intro p
        ext a
        constructor
        · intro ha
          have hma : M (.inl (e.symm a)) (.inl p) = true := (Finset.mem_filter.mp ha).2
          exact Finset.mem_map.mpr ⟨e.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma⟩, by simp⟩
        · intro ha
          rcases Finset.mem_map.mp ha with ⟨b, hb, rfl⟩
          have hmb : M (.inl b) (.inl p) = true := (Finset.mem_filter.mp hb).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [permFiveRows] using hmb⟩
      have hpat : pairPattern (permFiveRows e M) =
          (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) := by
        ext m
        simp only [pairPattern, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hCmap, F, P2]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨C p, ⟨p, by simpa using hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨(C p).map e.toEmbedding, ⟨p, by simpa using hp, rfl⟩, rfl⟩
      rw [hpat, hidx]

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R3
