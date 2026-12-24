import OMAStatements.S_mo_296519

namespace OMA.S_mo_296519

open Classical

/-! ### Elementary finite-index and Finsupp helpers (zero extra imports) -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

private lemma fin_sum_2 (f : Fin 2 → ℤ) : Finset.univ.sum f = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  simp

private lemma fin_sum_3 (f : Fin 3 → ℤ) : Finset.univ.sum f = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [add_assoc]

private lemma fin_sum_4 (f : Fin 4 → ℤ) : Finset.univ.sum f = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [add_assoc]

private lemma mapDomain_sub {α β : Type} (f : α → β) (c₁ c₂ : α →₀ ℤ) :
    Finsupp.mapDomain f (c₁ - c₂) = Finsupp.mapDomain f c₁ - Finsupp.mapDomain f c₂ := by
  apply eq_sub_of_add_eq
  rw [← Finsupp.mapDomain_add, sub_add_cancel]

private lemma scaleFinsupp_zero_left {α : Type} (c : α →₀ ℤ) : scaleFinsupp 0 c = 0 := by
  ext x; simp [scaleFinsupp]

private lemma scaleFinsupp_zero_right {α : Type} (k : ℤ) :
    scaleFinsupp k (0 : α →₀ ℤ) = 0 := by
  ext x; simp [scaleFinsupp]

private lemma scaleFinsupp_add_right {α : Type} (k : ℤ) (c₁ c₂ : α →₀ ℤ) :
    scaleFinsupp k (c₁ + c₂) = scaleFinsupp k c₁ + scaleFinsupp k c₂ := by
  ext x; simp [scaleFinsupp, mul_add]

private lemma scaleFinsupp_apply {α : Type} (k : ℤ) (c : α →₀ ℤ) (x : α) :
    scaleFinsupp k c x = k * c x := rfl

private lemma scaleFinsupp_add_left {α : Type} (a b : ℤ) (c : α →₀ ℤ) :
    scaleFinsupp (a + b) c = scaleFinsupp a c + scaleFinsupp b c := by
  ext x; simp [scaleFinsupp, add_mul]

/-! ### Part 1: Sphere spectrum Hurewicz map & degree-2 homology of $S^2$ -/

private lemma ncA_ne_ncB : ncA ≠ ncB := by
  intro h
  have h1 : ncA.1 1 = ncB.1 1 := congrArg (fun x => x.1 1) h
  exact absurd h1 (by decide)

private lemma s2Upper_ne_s2Lower : s2Upper ≠ s2Lower := by
  intro h
  have h0 : ncA = ncB := congrArg (fun p => match p with | none => ncA | some α => α 0) h
  exact ncA_ne_ncB h0

private lemma nonConstTwo_2_cases (α : NonConstTwo 2) : α = ncA ∨ α = ncB := by
  rcases α with ⟨f, hf0, hf2⟩
  rcases fin2_cases (f 1) with h1 | h1
  · right
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hf0
    · exact h1
    · exact hf2
  · left
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hf0
    · exact h1
    · exact hf2

private lemma s2Map_face_s2Upper_eq_s2Lower (i : Fin 3) :
    (sphereSSet 2).map (cofaceHom i) s2Upper = (sphereSSet 2).map (cofaceHom i) s2Lower := by
  rcases fin3_cases i with rfl | rfl | rfl
  · have hU : ¬ (∀ j : Fin 2,
        ((if j.val = 0 then ncA else ncB).1 (cofaceHom (q := 1) 0 0) = 0) ∧
        ((if j.val = 0 then ncA else ncB).1 (cofaceHom (q := 1) 0 (Fin.last 1)) = 1)) := by
      intro h
      exact absurd (h 0).1 (by decide)
    have hL : ¬ (∀ j : Fin 2,
        ((if j.val = 0 then ncB else ncA).1 (cofaceHom (q := 1) 0 0) = 0) ∧
        ((if j.val = 0 then ncB else ncA).1 (cofaceHom (q := 1) 0 (Fin.last 1)) = 1)) := by
      intro h
      exact absurd (h 1).1 (by decide)
    dsimp only [sphereSSet, s2Upper, s2Lower]
    rw [dif_neg hU, dif_neg hL]
  · have hU : ∀ j : Fin 2,
        ((if j.val = 0 then ncA else ncB).1 (cofaceHom (q := 1) 1 0) = 0) ∧
        ((if j.val = 0 then ncA else ncB).1 (cofaceHom (q := 1) 1 (Fin.last 1)) = 1) := by
      intro j
      rcases fin2_cases j with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hL : ∀ j : Fin 2,
        ((if j.val = 0 then ncB else ncA).1 (cofaceHom (q := 1) 1 0) = 0) ∧
        ((if j.val = 0 then ncB else ncA).1 (cofaceHom (q := 1) 1 (Fin.last 1)) = 1) := by
      intro j
      rcases fin2_cases j with rfl | rfl <;> exact ⟨rfl, rfl⟩
    dsimp only [sphereSSet, s2Upper, s2Lower]
    rw [dif_pos hU, dif_pos hL]
    congr 1
    funext j
    apply Subtype.ext
    apply OrderHom.ext
    funext k
    rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;> rfl
  · have hU : ¬ (∀ j : Fin 2,
        ((if j.val = 0 then ncA else ncB).1 (cofaceHom (q := 1) 2 0) = 0) ∧
        ((if j.val = 0 then ncA else ncB).1 (cofaceHom (q := 1) 2 (Fin.last 1)) = 1)) := by
      intro h
      exact absurd (h 1).2 (by decide)
    have hL : ¬ (∀ j : Fin 2,
        ((if j.val = 0 then ncB else ncA).1 (cofaceHom (q := 1) 2 0) = 0) ∧
        ((if j.val = 0 then ncB else ncA).1 (cofaceHom (q := 1) 2 (Fin.last 1)) = 1)) := by
      intro h
      exact absurd (h 0).2 (by decide)
    dsimp only [sphereSSet, s2Upper, s2Lower]
    rw [dif_neg hU, dif_neg hL]

private lemma part1_cycle : reducedBoundary (sphereSSet 2) 1 s2FundCycle = 0 := by
  apply Subtype.ext
  change Finset.univ.sum (fun i : Fin 3 =>
    scaleFinsupp ((-1 : ℤ) ^ i.val)
      ((Finsupp.mapDomain ((sphereSSet 2).map (cofaceHom i))
        (Finsupp.single s2Upper (1 : ℤ) - Finsupp.single s2Lower (1 : ℤ))).erase
        ((sphereSSet 2).pt 1))) = 0
  apply Finset.sum_eq_zero
  intro i _
  have hm : Finsupp.mapDomain ((sphereSSet 2).map (cofaceHom i))
      (Finsupp.single s2Upper (1 : ℤ) - Finsupp.single s2Lower (1 : ℤ)) = 0 := by
    rw [mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        s2Map_face_s2Upper_eq_s2Lower i, sub_self]
  rw [hm, Finsupp.erase_zero, scaleFinsupp_zero_right]

private lemma s2Map3_eq_s2Upper_iff (α : Fin 2 → NonConstTwo 3) (i : Fin 4) :
    (sphereSSet 2).map (cofaceHom i) (some α) = s2Upper ↔
      (α 0).1 (cofaceHom i 0) = 0 ∧ (α 0).1 (cofaceHom i 1) = 1 ∧ (α 0).1 (cofaceHom i 2) = 1 ∧
      (α 1).1 (cofaceHom i 0) = 0 ∧ (α 1).1 (cofaceHom i 1) = 0 ∧ (α 1).1 (cofaceHom i 2) = 1 := by
  constructor
  · intro h
    change (if hc : ∀ j : Fin 2,
        (α j).1 (cofaceHom i 0) = 0 ∧ (α j).1 (cofaceHom i (Fin.last 2)) = 1
      then some (fun j => ⟨(α j).1.comp (cofaceHom i), hc j⟩)
      else none) = s2Upper at h
    split_ifs at h with hc
    · have h0 : (α 0).1.comp (cofaceHom i) = ncA.1 :=
        congrArg (fun p => match p with | none => ncA.1 | some β => (β 0).1) h
      have h1 : (α 1).1.comp (cofaceHom i) = ncB.1 :=
        congrArg (fun p => match p with | none => ncB.1 | some β => (β 1).1) h
      exact ⟨congrArg (fun f => f 0) h0, congrArg (fun f => f 1) h0, congrArg (fun f => f 2) h0,
             congrArg (fun f => f 0) h1, congrArg (fun f => f 1) h1, congrArg (fun f => f 2) h1⟩
    · exact absurd h (Option.some_ne_none _).symm
  · rintro ⟨h00, h01, h02, h10, h11, h12⟩
    have hc : ∀ j : Fin 2,
        (α j).1 (cofaceHom i 0) = 0 ∧ (α j).1 (cofaceHom i (Fin.last 2)) = 1 := by
      intro j
      rcases fin2_cases j with rfl | rfl
      · exact ⟨h00, h02⟩
      · exact ⟨h10, h12⟩
    change (if hc : ∀ j : Fin 2,
        (α j).1 (cofaceHom i 0) = 0 ∧ (α j).1 (cofaceHom i (Fin.last 2)) = 1
      then some (fun j => ⟨(α j).1.comp (cofaceHom i), hc j⟩)
      else none) = s2Upper
    rw [dif_pos hc]
    congr 1
    funext j
    apply Subtype.ext
    apply OrderHom.ext
    funext k
    rcases fin2_cases j with rfl | rfl
    · rcases fin3_cases k with rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h02
    · rcases fin3_cases k with rfl | rfl | rfl
      · exact h10
      · exact h11
      · exact h12

private lemma s2_deg_boundary_simplex (x : (sphereSSet 2).simplex 3) :
    Finset.univ.sum (fun i : Fin 4 =>
      ((-1 : ℤ) ^ i.val) *
        (if (sphereSSet 2).map (cofaceHom i) x = s2Upper then (1 : ℤ) else 0)) = 0 := by
  cases x with
  | none =>
      apply Finset.sum_eq_zero
      intro i _
      have hne : (sphereSSet 2).map (cofaceHom i) ((sphereSSet 2).pt 3) ≠ s2Upper := by
        rw [(sphereSSet 2).map_pt]
        exact (Option.some_ne_none _).symm
      change ((-1 : ℤ) ^ i.val) *
        (if (sphereSSet 2).map (cofaceHom i) ((sphereSSet 2).pt 3) = s2Upper then (1 : ℤ) else 0) = 0
      simp [hne]
  | some α =>
      have h00 : (α 0).1 0 = 0 := (α 0).2.1
      have h03 : (α 0).1 3 = 1 := (α 0).2.2
      have h10 : (α 1).1 0 = 0 := (α 1).2.1
      have h13 : (α 1).1 3 = 1 := (α 1).2.2
      rw [fin_sum_4]
      have hc0 : ((sphereSSet 2).map (cofaceHom (0 : Fin 4)) (some α) = s2Upper) ↔
          ((α 0).1 1 = 0 ∧ (α 0).1 2 = 1 ∧ (α 1).1 1 = 0 ∧ (α 1).1 2 = 0) := by
        rw [s2Map3_eq_s2Upper_iff]
        change ((α 0).1 1 = 0 ∧ (α 0).1 2 = 1 ∧ (α 0).1 3 = 1 ∧
                (α 1).1 1 = 0 ∧ (α 1).1 2 = 0 ∧ (α 1).1 3 = 1) ↔ _
        simp [h03, h13]
      have hc1 : ((sphereSSet 2).map (cofaceHom (1 : Fin 4)) (some α) = s2Upper) ↔
          ((α 0).1 2 = 1 ∧ (α 1).1 2 = 0) := by
        rw [s2Map3_eq_s2Upper_iff]
        change ((α 0).1 0 = 0 ∧ (α 0).1 2 = 1 ∧ (α 0).1 3 = 1 ∧
                (α 1).1 0 = 0 ∧ (α 1).1 2 = 0 ∧ (α 1).1 3 = 1) ↔ _
        simp [h00, h03, h10, h13]
      have hc2 : ((sphereSSet 2).map (cofaceHom (2 : Fin 4)) (some α) = s2Upper) ↔
          ((α 0).1 1 = 1 ∧ (α 1).1 1 = 0) := by
        rw [s2Map3_eq_s2Upper_iff]
        change ((α 0).1 0 = 0 ∧ (α 0).1 1 = 1 ∧ (α 0).1 3 = 1 ∧
                (α 1).1 0 = 0 ∧ (α 1).1 1 = 0 ∧ (α 1).1 3 = 1) ↔ _
        simp [h00, h03, h10, h13]
      have hc3 : ((sphereSSet 2).map (cofaceHom (3 : Fin 4)) (some α) = s2Upper) ↔
          ((α 0).1 1 = 1 ∧ (α 0).1 2 = 1 ∧ (α 1).1 1 = 0 ∧ (α 1).1 2 = 1) := by
        rw [s2Map3_eq_s2Upper_iff]
        change ((α 0).1 0 = 0 ∧ (α 0).1 1 = 1 ∧ (α 0).1 2 = 1 ∧
                (α 1).1 0 = 0 ∧ (α 1).1 1 = 0 ∧ (α 1).1 2 = 1) ↔ _
        simp [h00, h10]
      have hmono0 : (α 0).1 1 ≤ (α 0).1 2 := (α 0).1.monotone (by decide)
      have hmono1 : (α 1).1 1 ≤ (α 1).1 2 := (α 1).1.monotone (by decide)
      simp only [hc0, hc1, hc2, hc3]
      rcases fin2_cases ((α 0).1 1) with ha1 | ha1 <;>
      rcases fin2_cases ((α 0).1 2) with ha2 | ha2 <;>
      rcases fin2_cases ((α 1).1 1) with hb1 | hb1 <;>
      rcases fin2_cases ((α 1).1 2) with hb2 | hb2 <;>
      simp_all

private lemma part1_deg_boundary (c : ReducedChain (sphereSSet 2) 3) :
    s2Deg (reducedBoundary (sphereSSet 2) 2 c) = 0 := by
  change (Finset.univ.sum (fun i : Fin 4 =>
    scaleFinsupp ((-1 : ℤ) ^ i.val)
      ((Finsupp.mapDomain ((sphereSSet 2).map (cofaceHom i)) c.1).erase
        ((sphereSSet 2).pt 2)))) s2Upper = 0
  rw [Finsupp.finsetSum_apply]
  have hne : s2Upper ≠ (sphereSSet 2).pt 2 := Option.some_ne_none _
  have hstep : ∀ i : Fin 4,
      (scaleFinsupp ((-1 : ℤ) ^ i.val)
        ((Finsupp.mapDomain ((sphereSSet 2).map (cofaceHom i)) c.1).erase
          ((sphereSSet 2).pt 2))) s2Upper =
      c.1.support.sum (fun x =>
        c.1 x * (((-1 : ℤ) ^ i.val) *
          (if (sphereSSet 2).map (cofaceHom i) x = s2Upper then (1 : ℤ) else 0))) := by
    intro i
    rw [scaleFinsupp_apply, Finsupp.erase_ne hne, Finsupp.mapDomain, Finsupp.sum,
        Finsupp.finsetSum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : (sphereSSet 2).map (cofaceHom i) x = s2Upper
    · rw [h, Finsupp.single_eq_same, if_pos rfl, mul_one, mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), if_neg h, mul_zero, mul_zero]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [← Finset.mul_sum, s2_deg_boundary_simplex x, mul_zero]

private lemma evalLinChainMap_hurewicz (X : PointedSSet) (q : ℕ) (c : ReducedChain X q) :
    evalLinChainMap (hurewiczMap X) q c = c := by
  apply Subtype.ext
  ext y
  change (c.1.sum (fun x a => scaleFinsupp a ((hurewiczMap X).toFun q x).1)) y = c.1 y
  rw [Finsupp.sum_apply]
  by_cases hy : y = X.pt q
  · subst hy
    rw [c.2]
    apply Finset.sum_eq_zero
    intro x _
    simp [scaleFinsupp, hurewiczMap, Finsupp.erase_same]
  · simp only [scaleFinsupp, Finsupp.mapRange_apply, hurewiczMap, Finsupp.erase_ne hy]
    rw [Finsupp.sum]
    by_cases hmem : y ∈ c.1.support
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        rw [Finsupp.single_eq_of_ne hxy.symm, mul_zero]
      · intro hy'; exact absurd hmem hy'
    · have hcy : c.1 y = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hcy]
      apply Finset.sum_eq_zero
      intro x hx
      have hxy : x ≠ y := fun h => hmem (h ▸ hx)
      rw [Finsupp.single_eq_of_ne hxy.symm, mul_zero]

private lemma part1_hurewicz_deg :
    s2Deg (evalLinChainMap (hurewiczSpectrumMap.levelMap 2) 2 s2FundCycle) = 1 := by
  change s2Deg (evalLinChainMap (hurewiczMap (sphereSSet 2)) 2 s2FundCycle) = 1
  rw [evalLinChainMap_hurewicz]
  change (Finsupp.single s2Upper (1 : ℤ) - Finsupp.single s2Lower (1 : ℤ)) s2Upper = 1
  rw [Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne s2Upper_ne_s2Lower, sub_zero]

/-! ### Part 2: Non-cofibrant $\Sigma_2$-equivariance obstruction -/

private lemma evalLinChainMap_comm_boundary {X Y : PointedSSet}
    (g : PointedSSetMap X (reducedLin ℤ Y)) (q : ℕ) (c : ReducedChain X (q + 1)) :
    reducedBoundary Y q (evalLinChainMap g (q + 1) c) =
      evalLinChainMap g q (reducedBoundary X q c) := by
  apply Subtype.ext
  ext y
  by_cases hy : y = Y.pt q
  · subst hy
    rw [(reducedBoundary Y q (evalLinChainMap g (q + 1) c)).2,
        (evalLinChainMap g q (reducedBoundary X q c)).2]
  · change (Finset.univ.sum (fun i : Fin (q + 2) =>
      scaleFinsupp ((-1 : ℤ) ^ i.val)
        ((Finsupp.mapDomain (Y.map (cofaceHom i))
          (c.1.sum (fun x a => scaleFinsupp a (g.toFun (q + 1) x).1))).erase (Y.pt q)))) y =
      ((Finset.univ.sum (fun i : Fin (q + 2) =>
        scaleFinsupp ((-1 : ℤ) ^ i.val)
          ((Finsupp.mapDomain (X.map (cofaceHom i)) c.1).erase (X.pt q)))).sum
        (fun x a => scaleFinsupp a (g.toFun q x).1)) y
    have hmap_scale : ∀ (i : Fin (q + 2)) (a : ℤ) (d : Y.simplex (q + 1) →₀ ℤ),
        Finsupp.mapDomain (Y.map (cofaceHom i)) (scaleFinsupp a d) =
          scaleFinsupp a (Finsupp.mapDomain (Y.map (cofaceHom i)) d) := by
      intro i a d
      induction d using Finsupp.induction_linear with
      | zero =>
          rw [scaleFinsupp_zero_right, Finsupp.mapDomain_zero, scaleFinsupp_zero_right]
      | add f₁ f₂ hf₁ hf₂ =>
          rw [scaleFinsupp_add_right, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
              hf₁, hf₂, scaleFinsupp_add_right]
      | single x b =>
          ext z
          simp only [scaleFinsupp, Finsupp.mapRange_single, Finsupp.mapDomain_single]
    have hmap_sum : ∀ (i : Fin (q + 2)) (d : X.simplex (q + 1) →₀ ℤ),
        (Finsupp.mapDomain (Y.map (cofaceHom i))
          (d.sum (fun x a => scaleFinsupp a (g.toFun (q + 1) x).1))) y =
        d.sum (fun x a => a * (g.toFun q (X.map (cofaceHom i) x)).1 y) := by
      intro i d
      induction d using Finsupp.induction_linear with
      | zero =>
          simp [Finsupp.mapDomain_zero]
      | add f₁ f₂ hf₁ hf₂ =>
          rw [Finsupp.sum_add_index'
            (fun x => scaleFinsupp_zero_left (g.toFun (q + 1) x).1)
            (fun x a b => scaleFinsupp_add_left a b (g.toFun (q + 1) x).1),
            Finsupp.mapDomain_add, Finsupp.add_apply, hf₁, hf₂,
            Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      | single x b =>
          rw [Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (g.toFun (q + 1) x).1)
                (scaleFinsupp_zero_left _),
              Finsupp.sum_single_index (zero_mul _),
              hmap_scale, scaleFinsupp_apply]
          have hsim := congrArg (fun d => d.1 y) (g.map_sim (cofaceHom i) x)
          dsimp only [reducedLin] at hsim
          rw [Finsupp.erase_ne hy] at hsim
          rw [hsim]
    rw [Finsupp.finsetSum_apply]
    have hlhs : ∀ i : Fin (q + 2),
        (scaleFinsupp ((-1 : ℤ) ^ i.val)
          ((Finsupp.mapDomain (Y.map (cofaceHom i))
            (c.1.sum (fun x a => scaleFinsupp a (g.toFun (q + 1) x).1))).erase (Y.pt q))) y =
        ((-1 : ℤ) ^ i.val) *
          c.1.sum (fun x a => a * (g.toFun q (X.map (cofaceHom i) x)).1 y) := by
      intro i
      rw [scaleFinsupp_apply, Finsupp.erase_ne hy, hmap_sum]
    simp_rw [hlhs]
    have hrhs_add : ∀ (f₁ f₂ : X.simplex q →₀ ℤ),
        ((f₁ + f₂).sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y =
        (f₁.sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y +
        (f₂.sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y := by
      intro f₁ f₂
      rw [Finsupp.sum_add_index'
        (fun x => scaleFinsupp_zero_left (g.toFun q x).1)
        (fun x a b => scaleFinsupp_add_left a b (g.toFun q x).1), Finsupp.add_apply]
    have hrhs_finset : ∀ (s : Finset (Fin (q + 2))) (F : Fin (q + 2) → (X.simplex q →₀ ℤ)),
        ((s.sum F).sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y =
        s.sum (fun i => ((F i).sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, hrhs_add, ih, Finset.sum_insert ha]
    rw [hrhs_finset]
    apply Finset.sum_congr rfl
    intro i _
    have hkill_pt : ∀ (d : X.simplex q →₀ ℤ),
        ((d.erase (X.pt q)).sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y =
        (d.sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y := by
      intro d
      have hsp : d = d.erase (X.pt q) + Finsupp.single (X.pt q) (d (X.pt q)) := by
        ext u
        by_cases hu : u = X.pt q
        · subst hu; simp
        · rw [Finsupp.add_apply, Finsupp.erase_ne hu, Finsupp.single_eq_of_ne hu, add_zero]
      conv_rhs => rw [hsp]
      rw [hrhs_add,
          Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (g.toFun q x).1)
            (scaleFinsupp_zero_left _),
          scaleFinsupp_apply]
      have hpt : (g.toFun q (X.pt q)).1 y = 0 := by
        rw [g.map_pt q]; rfl
      rw [hpt, mul_zero, add_zero]
    have hscale_sum : ∀ (k : ℤ) (d : X.simplex q →₀ ℤ),
        ((scaleFinsupp k d).sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y =
        k * (d.sum (fun x a => scaleFinsupp a (g.toFun q x).1)) y := by
      intro k d
      induction d using Finsupp.induction_linear with
      | zero => rw [scaleFinsupp_zero_right]; simp
      | add f₁ f₂ hf₁ hf₂ =>
          rw [scaleFinsupp_add_right, hrhs_add, hrhs_add, hf₁, hf₂, mul_add]
      | single x b =>
          have hms : scaleFinsupp k (Finsupp.single x b) = Finsupp.single x (k * b) := by
            simp [scaleFinsupp]
          rw [hms,
              Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (g.toFun q x).1)
                (scaleFinsupp_zero_left _),
              Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (g.toFun q x).1)
                (scaleFinsupp_zero_left _),
              scaleFinsupp_apply, scaleFinsupp_apply, mul_assoc]
    rw [hscale_sum, hkill_pt]
    have hmd_sum : ∀ (d : X.simplex (q + 1) →₀ ℤ),
        ((Finsupp.mapDomain (X.map (cofaceHom i)) d).sum
          (fun x a => scaleFinsupp a (g.toFun q x).1)) y =
        d.sum (fun x a => a * (g.toFun q (X.map (cofaceHom i) x)).1 y) := by
      intro d
      induction d using Finsupp.induction_linear with
      | zero => simp [Finsupp.mapDomain_zero]
      | add f₁ f₂ hf₁ hf₂ =>
          rw [Finsupp.mapDomain_add, hrhs_add, hf₁, hf₂,
              Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      | single x b =>
          rw [Finsupp.mapDomain_single,
              Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (g.toFun q x).1)
                (scaleFinsupp_zero_left _),
              Finsupp.sum_single_index (zero_mul _),
              scaleFinsupp_apply]
    rw [hmd_sum]

private def s1Diag : (sphereSSet 2).simplex 1 :=
  some (fun _ : Fin 2 => nc1)

private lemma s2_boundary1_at_s1Diag (c : ReducedChain (sphereSSet 2) 2) :
    (reducedBoundary (sphereSSet 2) 1 c).1 s1Diag = -(c.1 s2Upper + c.1 s2Lower) := by
  have hne : s1Diag ≠ (sphereSSet 2).pt 1 := Option.some_ne_none _
  have hsingle : ∀ (x : (sphereSSet 2).simplex 2),
      Finset.univ.sum (fun i : Fin 3 =>
        ((-1 : ℤ) ^ i.val) *
          (if (sphereSSet 2).map (cofaceHom i) x = s1Diag then (1 : ℤ) else 0)) =
      (if x = s2Upper ∨ x = s2Lower then (-1 : ℤ) else 0) := by
    intro x
    cases x with
    | none =>
        have h1 : ((sphereSSet 2).pt 2) ≠ s2Upper := (Option.some_ne_none _).symm
        have h2 : ((sphereSSet 2).pt 2) ≠ s2Lower := (Option.some_ne_none _).symm
        change Finset.univ.sum (fun i : Fin 3 =>
          ((-1 : ℤ) ^ i.val) *
            (if (sphereSSet 2).map (cofaceHom i) ((sphereSSet 2).pt 2) = s1Diag then (1 : ℤ) else 0)) =
          (if (sphereSSet 2).pt 2 = s2Upper ∨ (sphereSSet 2).pt 2 = s2Lower then (-1 : ℤ) else 0)
        simp only [h1, h2, or_self, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        rw [(sphereSSet 2).map_pt]
        have hm : (sphereSSet 2).pt 1 ≠ s1Diag := (Option.some_ne_none _).symm
        simp [hm]
    | some α =>
        have hα0 := nonConstTwo_2_cases (α 0)
        have hα1 := nonConstTwo_2_cases (α 1)
        have hfac : ∀ (β₀ β₁ : NonConstTwo 2),
            α = (fun j : Fin 2 => if j.val = 0 then β₀ else β₁) →
            (β₀ = ncA ∨ β₀ = ncB) → (β₁ = ncA ∨ β₁ = ncB) →
            Finset.univ.sum (fun i : Fin 3 =>
              ((-1 : ℤ) ^ i.val) *
                (if (sphereSSet 2).map (cofaceHom i) (some α) = s1Diag then (1 : ℤ) else 0)) =
            (if (some α : (sphereSSet 2).simplex 2) = s2Upper ∨
                (some α : (sphereSSet 2).simplex 2) = s2Lower then (-1 : ℤ) else 0) := by
          intro β₀ β₁ hα h0 h1
          subst hα
          have hcond : ∀ (i : Fin 3),
              ((sphereSSet 2).map (cofaceHom i)
                (some (fun j : Fin 2 => if j.val = 0 then β₀ else β₁)) = s1Diag) ↔
              (β₀.1 (cofaceHom i 0) = 0 ∧ β₀.1 (cofaceHom i 1) = 1 ∧
               β₁.1 (cofaceHom i 0) = 0 ∧ β₁.1 (cofaceHom i 1) = 1) := by
            intro i
            constructor
            · intro h
              change (if hc : ∀ j : Fin 2, _ then some _ else none) = s1Diag at h
              split_ifs at h with hc
              · exact ⟨(hc 0).1, (hc 0).2, (hc 1).1, (hc 1).2⟩
              · exact absurd h (Option.some_ne_none _).symm
            · rintro ⟨a0, a1, b0, b1⟩
              have hc : ∀ j : Fin 2,
                  (if j.val = 0 then β₀ else β₁).1 (cofaceHom i 0) = 0 ∧
                  (if j.val = 0 then β₀ else β₁).1 (cofaceHom i (Fin.last 1)) = 1 := by
                intro j
                rcases fin2_cases j with rfl | rfl
                · exact ⟨a0, a1⟩
                · exact ⟨b0, b1⟩
              change (if hc : ∀ j : Fin 2, _ then some _ else none) = s1Diag
              rw [dif_pos hc]
              congr 1; funext j; apply Subtype.ext; apply OrderHom.ext; funext k
              rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases k with rfl | rfl
              · exact a0
              · exact a1
              · exact b0
              · exact b1
          rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
          · have hneU : some (fun j : Fin 2 => if j.val = 0 then ncA else ncA) ≠ s2Upper := by
              intro h
              exact ncA_ne_ncB (congrArg (fun p => match p with | none => ncA | some γ => γ 1) h)
            have hneL : some (fun j : Fin 2 => if j.val = 0 then ncA else ncA) ≠ s2Lower := by
              intro h
              exact ncA_ne_ncB (congrArg (fun p => match p with | none => ncA | some γ => γ 0) h)
            rw [if_neg (not_or.mpr ⟨hneU, hneL⟩), fin_sum_3]
            simp only [hcond]
            have h0f : ¬ (ncA.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 0 1) = 1 ∧
                          ncA.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 0 1) = 1) := by decide
            have h1t : ncA.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 1 1) = 1 ∧
                       ncA.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 1 1) = 1 := by decide
            have h2t : ncA.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 2 1) = 1 ∧
                       ncA.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 2 1) = 1 := by decide
            simp [h0f, h1t, h2t]
          · have heqU : (some (fun j : Fin 2 => if j.val = 0 then ncA else ncB) : (sphereSSet 2).simplex 2) = s2Upper := rfl
            rw [if_pos (Or.inl heqU), fin_sum_3]
            simp only [hcond]
            have h0f : ¬ (ncA.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 0 1) = 1 ∧
                          ncB.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 0 1) = 1) := by decide
            have h1t : ncA.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 1 1) = 1 ∧
                       ncB.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 1 1) = 1 := by decide
            have h2f : ¬ (ncA.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 2 1) = 1 ∧
                          ncB.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 2 1) = 1) := by decide
            simp [h0f, h1t, h2f]
          · have heqL : (some (fun j : Fin 2 => if j.val = 0 then ncB else ncA) : (sphereSSet 2).simplex 2) = s2Lower := rfl
            rw [if_pos (Or.inr heqL), fin_sum_3]
            simp only [hcond]
            have h0f : ¬ (ncB.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 0 1) = 1 ∧
                          ncA.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 0 1) = 1) := by decide
            have h1t : ncB.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 1 1) = 1 ∧
                       ncA.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 1 1) = 1 := by decide
            have h2f : ¬ (ncB.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 2 1) = 1 ∧
                          ncA.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 2 1) = 1) := by decide
            simp [h0f, h1t, h2f]
          · have hneU : some (fun j : Fin 2 => if j.val = 0 then ncB else ncB) ≠ s2Upper := by
              intro h
              exact ncA_ne_ncB (congrArg (fun p => match p with | none => ncA | some γ => γ 0) h).symm
            have hneL : some (fun j : Fin 2 => if j.val = 0 then ncB else ncB) ≠ s2Lower := by
              intro h
              exact ncA_ne_ncB (congrArg (fun p => match p with | none => ncA | some γ => γ 1) h).symm
            rw [if_neg (not_or.mpr ⟨hneU, hneL⟩), fin_sum_3]
            simp only [hcond]
            have h0t : ncB.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 0 1) = 1 ∧
                       ncB.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 0 1) = 1 := by decide
            have h1t : ncB.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 1 1) = 1 ∧
                       ncB.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 1 1) = 1 := by decide
            have h2f : ¬ (ncB.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 2 1) = 1 ∧
                          ncB.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 2 1) = 1) := by decide
            simp [h0t, h1t, h2f]
        apply hfac (α 0) (α 1)
        · funext j; rcases fin2_cases j with rfl | rfl <;> rfl
        · exact hα0
        · exact hα1
  change (Finset.univ.sum (fun i : Fin 3 =>
    scaleFinsupp ((-1 : ℤ) ^ i.val)
      ((Finsupp.mapDomain ((sphereSSet 2).map (cofaceHom i)) c.1).erase
        ((sphereSSet 2).pt 1)))) s1Diag = -(c.1 s2Upper + c.1 s2Lower)
  rw [Finsupp.finsetSum_apply]
  have hstep : ∀ i : Fin 3,
      (scaleFinsupp ((-1 : ℤ) ^ i.val)
        ((Finsupp.mapDomain ((sphereSSet 2).map (cofaceHom i)) c.1).erase
          ((sphereSSet 2).pt 1))) s1Diag =
      c.1.support.sum (fun x =>
        c.1 x * (((-1 : ℤ) ^ i.val) *
          (if (sphereSSet 2).map (cofaceHom i) x = s1Diag then (1 : ℤ) else 0))) := by
    intro i
    rw [scaleFinsupp_apply, Finsupp.erase_ne hne, Finsupp.mapDomain, Finsupp.sum,
        Finsupp.finsetSum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : (sphereSSet 2).map (cofaceHom i) x = s1Diag
    · rw [h, Finsupp.single_eq_same, if_pos rfl, mul_one, mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), if_neg h, mul_zero, mul_zero]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hsum :
      c.1.support.sum (fun x =>
        Finset.univ.sum (fun i : Fin 3 =>
          c.1 x * (((-1 : ℤ) ^ i.val) *
            (if (sphereSSet 2).map (cofaceHom i) x = s1Diag then (1 : ℤ) else 0)))) =
      c.1.support.sum (fun x =>
        if x = s2Upper ∨ x = s2Lower then -c.1 x else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, hsingle x]
    split_ifs <;> omega
  rw [hsum]
  let S : Finset ((sphereSSet 2).simplex 2) := c.1.support ∪ {s2Upper, s2Lower}
  have heq1 :
      c.1.support.sum (fun x => if x = s2Upper ∨ x = s2Lower then -c.1 x else 0) =
      S.sum (fun x => if x = s2Upper ∨ x = s2Lower then -c.1 x else 0) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    have hc0 : c.1 x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [hc0]
  have heq2 :
      S.sum (fun x => if x = s2Upper ∨ x = s2Lower then -c.1 x else 0) =
      ({s2Upper, s2Lower} : Finset _).sum (fun x => if x = s2Upper ∨ x = s2Lower then -c.1 x else 0) := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hx
    have h1 : x ≠ s2Upper := fun h => hx (by simp [h])
    have h2 : x ≠ s2Lower := fun h => hx (by simp [h])
    simp [h1, h2]
  rw [heq1, heq2, Finset.sum_pair s2Upper_ne_s2Lower]
  simp only [true_or, or_true, ↓reduceIte]
  omega

private lemma sphereAct_swap2_s2Lower : (sphereAct 2 swap2).toFun 2 s2Lower = s2Upper := by
  change some (fun i : Fin 2 => (if (swap2⁻¹ i).val = 0 then ncB else ncA)) = s2Upper
  congr 1; funext i; rcases fin2_cases i with rfl | rfl <;> rfl

private lemma sphereAct_swap2_invol (x : (sphereSSet 2).simplex 2) :
    (sphereAct 2 swap2).toFun 2 ((sphereAct 2 swap2).toFun 2 x) = x := by
  cases x with
  | none => rfl
  | some α =>
      change some (fun i : Fin 2 => α (swap2⁻¹ (swap2⁻¹ i))) = some α
      congr 1; funext i; rcases fin2_cases i with rfl | rfl <;> rfl

private lemma swap2_fixed_upper_eq_lower (c : (reducedLin ℤ (sphereSSet 2)).simplex 2)
    (hfix : (reducedLinMap ℤ (sphereAct 2 swap2)).toFun 2 c = c) :
    c.1 s2Upper = c.1 s2Lower := by
  have hv := congrArg (fun d => d.1 s2Upper) hfix.symm
  dsimp only [reducedLinMap, reducedLin] at hv
  have hne : s2Upper ≠ (sphereSSet 2).pt 2 := Option.some_ne_none _
  rw [Finsupp.erase_ne hne] at hv
  have hinj : Function.Injective ((sphereAct 2 swap2).toFun 2) :=
    Function.Involutive.injective sphereAct_swap2_invol
  conv_rhs at hv => rw [← sphereAct_swap2_s2Lower]
  rw [Finsupp.mapDomain_apply hinj] at hv
  exact hv

private lemma castSSetMap_swap2_fixed {X : PointedSSet} (h : X = sphereSSet 2)
    (φ : PointedSSetMap X (reducedLin ℤ (sphereSSet 2)))
    (actX : PointedSSetMap X X)
    (htriv : ∀ x, actX.toFun 2 x = x)
    (hequiv : ∀ x, φ.toFun 2 (actX.toFun 2 x) =
      (reducedLinMap ℤ (sphereAct 2 swap2)).toFun 2 (φ.toFun 2 x)) :
    ∀ x, (reducedLinMap ℤ (sphereAct 2 swap2)).toFun 2 ((castSSetMap h φ).toFun 2 x) =
      (castSSetMap h φ).toFun 2 x := by
  subst h
  intro x
  change (reducedLinMap ℤ (sphereAct 2 swap2)).toFun 2 (φ.toFun 2 x) = φ.toFun 2 x
  rw [← hequiv x, htriv x]

private lemma part2_obstruction (E : SymSpectrum) (hE : IsTrivialSwap2 E)
    (f : SymSpectrumMap E (eilenbergMacLane ℤ)) :
    s2Deg (evalLinChainMap (castSSetMap hE.1 (f.levelMap 2)) 2 s2FundCycle) = 0 := by
  let g : PointedSSetMap (sphereSSet 2) (reducedLin ℤ (sphereSSet 2)) :=
    castSSetMap hE.1 (f.levelMap 2)
  have hfix : ∀ x, (reducedLinMap ℤ (sphereAct 2 swap2)).toFun 2 (g.toFun 2 x) = g.toFun 2 x :=
    castSSetMap_swap2_fixed hE.1 (f.levelMap 2) (E.act 2 swap2) (hE.2 2)
      (fun x => f.equivariant 2 swap2 2 x)
  let c : ReducedChain (sphereSSet 2) 2 := evalLinChainMap g 2 s2FundCycle
  have hcyc : reducedBoundary (sphereSSet 2) 1 c = 0 := by
    change reducedBoundary (sphereSSet 2) 1 (evalLinChainMap g 2 s2FundCycle) = 0
    rw [evalLinChainMap_comm_boundary g 1 s2FundCycle, part1_cycle, map_zero]
  have hsum0 : c.1 s2Upper + c.1 s2Lower = 0 := by
    have h1 := congrArg (fun d => d.1 s1Diag) hcyc
    rw [s2_boundary1_at_s1Diag] at h1
    change -(c.1 s2Upper + c.1 s2Lower) = 0 at h1
    omega
  have heq : c.1 s2Upper = c.1 s2Lower := by
    change (s2FundCycle.1.sum (fun x a => scaleFinsupp a (g.toFun 2 x).1)) s2Upper =
      (s2FundCycle.1.sum (fun x a => scaleFinsupp a (g.toFun 2 x).1)) s2Lower
    rw [Finsupp.sum_apply, Finsupp.sum_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp only [scaleFinsupp, Finsupp.mapRange_apply, swap2_fixed_upper_eq_lower (g.toFun 2 x) (hfix x)]
  change c.1 s2Upper = 0
  omega

/-! ### Part 3: Cofibrant naturality obstruction on $I, I^{\mathrm{op}} \hookrightarrow S^1_{(2)}$ -/

private lemma part3_cycle : reducedBoundary twoGon 0 twoGonFundCycle = 0 := by
  apply Subtype.ext
  ext y
  let e0s : twoGon.simplex (0 + 1) := TwoGonSimplex.e0 nc1
  let e1s : twoGon.simplex (0 + 1) := TwoGonSimplex.e1 nc1
  let z1 : twoGon.simplex (0 + 1) →₀ ℤ := Finsupp.single e0s (1 : ℤ) + Finsupp.single e1s (1 : ℤ)
  change (Finset.univ.sum (fun i : Fin 2 =>
    scaleFinsupp ((-1 : ℤ) ^ i.val)
      ((Finsupp.mapDomain (twoGon.map (cofaceHom i)) z1).erase (twoGon.pt 0)))) y = 0
  rw [Finsupp.finsetSum_apply, fin_sum_2]
  let v0s : twoGon.simplex 0 := TwoGonSimplex.v0
  let v1s : twoGon.simplex 0 := TwoGonSimplex.v1
  have hm00 : twoGon.map (cofaceHom (q := 0) 0) e0s = v1s := rfl
  have hm01 : twoGon.map (cofaceHom (q := 0) 0) e1s = v0s := rfl
  have hm10 : twoGon.map (cofaceHom (q := 0) 1) e0s = v0s := rfl
  have hm11 : twoGon.map (cofaceHom (q := 0) 1) e1s = v1s := rfl
  have hmd0 : Finsupp.mapDomain (twoGon.map (cofaceHom (q := 0) 0)) z1 =
      Finsupp.single v1s (1 : ℤ) + Finsupp.single v0s (1 : ℤ) := by
    simp only [z1, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hm00, hm01]
  have hmd1 : Finsupp.mapDomain (twoGon.map (cofaceHom (q := 0) 1)) z1 =
      Finsupp.single v0s (1 : ℤ) + Finsupp.single v1s (1 : ℤ) := by
    simp only [z1, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hm10, hm11]
  rw [scaleFinsupp_apply, scaleFinsupp_apply, hmd0, hmd1]
  by_cases hy : y = twoGon.pt 0
  · subst hy
    rw [Finsupp.erase_same, Finsupp.erase_same]
    simp
  · rw [Finsupp.erase_ne hy, Finsupp.erase_ne hy, Finsupp.add_apply, Finsupp.add_apply]
    have hne0 : y ≠ v0s := hy
    rw [Finsupp.single_eq_of_ne hne0]
    simp

private lemma twoGon_deg_boundary_simplex (x : twoGon.simplex 2) :
    Finset.univ.sum (fun i : Fin 3 =>
      ((-1 : ℤ) ^ i.val) *
        (if twoGon.map (cofaceHom i) x = TwoGonSimplex.e0 nc1 then (1 : ℤ) else 0)) = 0 := by
  cases x with
  | v0 =>
      apply Finset.sum_eq_zero; intro i _
      have h : TwoGonSimplex.v0 ≠ TwoGonSimplex.e0 nc1 := by intro h; cases h
      simp [twoGon, h]
  | v1 =>
      apply Finset.sum_eq_zero; intro i _
      have h : TwoGonSimplex.v1 ≠ TwoGonSimplex.e0 nc1 := by intro h; cases h
      simp [twoGon, h]
  | e1 α =>
      apply Finset.sum_eq_zero; intro i _
      have h : twoGon.map (cofaceHom i) (TwoGonSimplex.e1 α) ≠ TwoGonSimplex.e0 nc1 := by
        rcases α with ⟨α, hα⟩
        change (if h : _ then TwoGonSimplex.e1 _ else if _ then TwoGonSimplex.v1 else TwoGonSimplex.v0) ≠ _
        split_ifs <;> (intro hc; cases hc)
      simp [h]
  | e0 α =>
      have hcond : ∀ (i : Fin 3),
          (twoGon.map (cofaceHom i) (TwoGonSimplex.e0 α) = TwoGonSimplex.e0 nc1) ↔
          (α.1 (cofaceHom i 0) = 0 ∧ α.1 (cofaceHom i 1) = 1) := by
        intro i
        rcases α with ⟨α, hα⟩
        change (if h : α (cofaceHom i 0) = 0 ∧ α (cofaceHom i (Fin.last 1)) = 1
          then TwoGonSimplex.e0 ⟨α.comp (cofaceHom i), h⟩
          else if α (cofaceHom i 0) = 0 then TwoGonSimplex.v0 else TwoGonSimplex.v1) =
          TwoGonSimplex.e0 nc1 ↔ (α (cofaceHom i 0) = 0 ∧ α (cofaceHom i 1) = 1)
        constructor
        · intro h
          split_ifs at h with hc
          exact hc
        · intro hc
          have hc' : α (cofaceHom i 0) = 0 ∧ α (cofaceHom i (Fin.last 1)) = 1 := hc
          rw [dif_pos hc']
          congr 1; apply Subtype.ext; apply OrderHom.ext; funext k
          rcases fin2_cases k with rfl | rfl
          · exact hc.1
          · exact hc.2
      rw [fin_sum_3]
      simp only [hcond]
      rcases nonConstTwo_2_cases α with rfl | rfl
      · have h0 : ¬ (ncA.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 0 1) = 1) := by decide
        have h1 : ncA.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 1 1) = 1 := by decide
        have h2 : ncA.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncA.1 (cofaceHom (q := 1) 2 1) = 1 := by decide
        simp [h0, h1, h2]
      · have h0 : ncB.1 (cofaceHom (q := 1) 0 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 0 1) = 1 := by decide
        have h1 : ncB.1 (cofaceHom (q := 1) 1 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 1 1) = 1 := by decide
        have h2 : ¬ (ncB.1 (cofaceHom (q := 1) 2 0) = 0 ∧ ncB.1 (cofaceHom (q := 1) 2 1) = 1) := by decide
        simp [h0, h1, h2]

private lemma part3_deg_boundary (c : ReducedChain twoGon 2) :
    twoGonDeg (reducedBoundary twoGon 1 c) = 0 := by
  let e0 : twoGon.simplex 1 := TwoGonSimplex.e0 nc1
  change (Finset.univ.sum (fun i : Fin 3 =>
    scaleFinsupp ((-1 : ℤ) ^ i.val)
      ((Finsupp.mapDomain (twoGon.map (cofaceHom i)) c.1).erase (twoGon.pt 1)))) e0 = 0
  rw [Finsupp.finsetSum_apply]
  have hne : e0 ≠ twoGon.pt 1 := by intro h; dsimp only [e0, twoGon] at h; cases h
  have hstep : ∀ i : Fin 3,
      (scaleFinsupp ((-1 : ℤ) ^ i.val)
        ((Finsupp.mapDomain (twoGon.map (cofaceHom i)) c.1).erase (twoGon.pt 1))) e0 =
      c.1.support.sum (fun x =>
        c.1 x * (((-1 : ℤ) ^ i.val) *
          (if twoGon.map (cofaceHom i) x = e0 then (1 : ℤ) else 0))) := by
    intro i
    rw [scaleFinsupp_apply, Finsupp.erase_ne hne, Finsupp.mapDomain, Finsupp.sum,
        Finsupp.finsetSum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : twoGon.map (cofaceHom i) x = e0
    · rw [h, Finsupp.single_eq_same, if_pos rfl, mul_one, mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), if_neg h, mul_zero, mul_zero]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [← Finset.mul_sum, twoGon_deg_boundary_simplex x, mul_zero]

private lemma part3_deg_cycle : twoGonDeg twoGonFundCycle = 1 := by
  change (Finsupp.single (TwoGonSimplex.e0 nc1) (1 : ℤ) +
          Finsupp.single (TwoGonSimplex.e1 nc1) (1 : ℤ)) (TwoGonSimplex.e0 nc1) = 1
  have hne : TwoGonSimplex.e0 nc1 ≠ TwoGonSimplex.e1 nc1 := by intro h; cases h
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]

private lemma part3_naturality (T₀ Y : PointedSSet) (hT : IsTerminalSSet T₀)
    (η₀ : PointedSSetMap interval0 T₀) (η₁ : PointedSSetMap interval1 T₀)
    (η : PointedSSetMap twoGon (reducedLin ℤ Y))
    (g₀ g₁ : PointedSSetMap T₀ (reducedLin ℤ Y))
    (h0 : ∀ q x, η.toFun q (incl0.toFun q x) = g₀.toFun q (η₀.toFun q x))
    (h1 : ∀ q x, η.toFun q (incl1.toFun q x) = g₁.toFun q (η₁.toFun q x)) :
    evalLinChainMap η 1 twoGonFundCycle = 0 := by
  have he0 : η.toFun 1 (TwoGonSimplex.e0 nc1) = (reducedLin ℤ Y).pt 1 := by
    have hincl : incl0.toFun 1 (OrderHom.id : interval0.simplex 1) = TwoGonSimplex.e0 nc1 := by
      change (if h : (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then TwoGonSimplex.e0 ⟨OrderHom.id, h⟩
        else if (0 : Fin 2) = 0 then TwoGonSimplex.v0 else TwoGonSimplex.v1) = TwoGonSimplex.e0 nc1
      exact dif_pos ⟨rfl, rfl⟩
    rw [← hincl, h0 1 OrderHom.id, hT 1 (η₀.toFun 1 OrderHom.id), g₀.map_pt 1]
  have he1 : η.toFun 1 (TwoGonSimplex.e1 nc1) = (reducedLin ℤ Y).pt 1 := by
    have hincl : incl1.toFun 1 (OrderHom.id : interval1.simplex 1) = TwoGonSimplex.e1 nc1 := by
      change (if h : (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then TwoGonSimplex.e1 ⟨OrderHom.id, h⟩
        else if (0 : Fin 2) = 0 then TwoGonSimplex.v1 else TwoGonSimplex.v0) = TwoGonSimplex.e1 nc1
      exact dif_pos ⟨rfl, rfl⟩
    rw [← hincl, h1 1 OrderHom.id, hT 1 (η₁.toFun 1 OrderHom.id), g₁.map_pt 1]
  apply Subtype.ext
  let e0 : twoGon.simplex 1 := TwoGonSimplex.e0 nc1
  let e1 : twoGon.simplex 1 := TwoGonSimplex.e1 nc1
  change (Finsupp.single e0 (1 : ℤ) + Finsupp.single e1 (1 : ℤ)).sum
    (fun x a => scaleFinsupp a (η.toFun 1 x).1) = 0
  rw [Finsupp.sum_add_index'
    (fun x => scaleFinsupp_zero_left (η.toFun 1 x).1)
    (fun x a b => scaleFinsupp_add_left a b (η.toFun 1 x).1),
    Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (η.toFun 1 x).1)
      (scaleFinsupp_zero_left _),
    Finsupp.sum_single_index (h := fun x a => scaleFinsupp a (η.toFun 1 x).1)
      (scaleFinsupp_zero_left _),
    he0, he1]
  ext z
  simp [scaleFinsupp, reducedLin]

/-! ### Part 4: Positive functorial construction ($\tau_{\le 0}$ on $\mathbb{Z}$-graded chain complexes) -/

private lemma part4_naturality (C D : ChainComplexZ) (φ : ChainMap C D) (n : ℤ) (x : C.grp n) :
    ((postnikov0Functor φ).comp (postnikov0Map C)).f n x =
      ((postnikov0Map D).comp φ).f n x := by
  cases n with
  | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => rfl
  | negSucc k => rfl

private lemma part4_H0_bijective (C : ChainComplexZ) :
    Function.Bijective (inducedHomology (postnikov0Map C) 0) := by
  constructor
  · intro a b hab
    refine QuotientAddGroup.induction_on a (fun x => ?_) hab
    refine QuotientAddGroup.induction_on b (fun y => ?_)
    intro hxy
    have hxy' :
        (QuotientAddGroup.mk (⟨(postnikov0Map C).f 0 x.1, by
          rw [AddMonoidHom.mem_ker, ← (postnikov0Map C).comm 0 (0 - 1) x.1,
              AddMonoidHom.mem_ker.mp x.2, map_zero]⟩ :
          ((postnikov0 C).d 0 (0 - 1)).ker) :
          ((postnikov0 C).d 0 (0 - 1)).ker ⧸
            (((postnikov0 C).d (0 + 1) 0).range.comap ((postnikov0 C).d 0 (0 - 1)).ker.subtype)) =
        QuotientAddGroup.mk ⟨(postnikov0Map C).f 0 y.1, by
          rw [AddMonoidHom.mem_ker, ← (postnikov0Map C).comm 0 (0 - 1) y.1,
              AddMonoidHom.mem_ker.mp y.2, map_zero]⟩ := hxy
    have hmem1 := QuotientAddGroup.eq.mp hxy'
    rw [AddSubgroup.mem_comap] at hmem1
    rcases hmem1 with ⟨z, hz⟩
    change ((postnikov0 C).d 1 0) z = -(postnikov0Map C).f 0 x.1 + (postnikov0Map C).f 0 y.1 at hz
    have hz0 : ((postnikov0 C).d 1 0) z = 0 := rfl
    rw [hz0, ← map_neg, ← map_add] at hz
    change (0 : C.grp 0 ⧸ (C.d 1 0).range) = QuotientAddGroup.mk (-x.1 + y.1) at hz
    have hmem2 : -x.1 + y.1 ∈ (C.d 1 0).range :=
      (QuotientAddGroup.eq_zero_iff (-x.1 + y.1)).mp hz.symm
    exact QuotientAddGroup.eq.mpr hmem2
  · intro y
    refine QuotientAddGroup.induction_on y (fun z => ?_)
    rcases z with ⟨q, hq⟩
    refine QuotientAddGroup.induction_on q (fun c hc => ?_) hq
    have hc0 : C.d 0 (0 - 1) c = 0 := hc
    exact ⟨QuotientAddGroup.mk ⟨c, hc0⟩, rfl⟩

private lemma part4_Hpos_subsingleton (C : ChainComplexZ) (n : ℤ) (hn : n > 0) :
    Subsingleton (Homology (postnikov0 C) n) := by
  cases n with
  | ofNat k =>
      cases k with
      | zero => exact absurd hn (by decide)
      | succ k =>
          have hsub : Subsingleton (((postnikov0 C).d (Int.ofNat (k + 1)) (Int.ofNat (k + 1) - 1)).ker) :=
            ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) a.1 b.1)⟩
          exact ⟨fun x y =>
            QuotientAddGroup.induction_on x (fun a =>
              QuotientAddGroup.induction_on y (fun b =>
                congrArg QuotientAddGroup.mk (hsub.elim a b)))⟩
  | negSucc k =>
      exfalso
      have : ¬ (Int.negSucc k > 0) := by simp [Int.negSucc_eq]
      exact this hn

private lemma part4_Hneg_bijective (C : ChainComplexZ) (n : ℤ) (hn : n < 0) :
    Function.Bijective (inducedHomology (postnikov0Map C) n) := by
  cases n with
  | ofNat k =>
      exfalso
      have : ¬ ((k : ℤ) < 0) := by omega
      exact this hn
  | negSucc k =>
      have him_eq : ∀ y : C.grp (Int.negSucc k),
          y ∈ ((postnikov0 C).d (Int.negSucc k + 1) (Int.negSucc k)).range ↔
            y ∈ (C.d (Int.negSucc k + 1) (Int.negSucc k)).range := by
        intro y
        cases k with
        | zero =>
            constructor
            · rintro ⟨q, hq⟩
              refine QuotientAddGroup.induction_on q (fun c hc => ?_) hq
              exact ⟨c, hc⟩
            · rintro ⟨c, hc⟩
              exact ⟨QuotientAddGroup.mk c, hc⟩
        | succ m =>
            change y ∈ (C.d (Int.negSucc m) (Int.negSucc (m + 1))).range ↔
              y ∈ (C.d (Int.negSucc m) (Int.negSucc (m + 1))).range
            rfl
      constructor
      · intro a b hab
        refine QuotientAddGroup.induction_on a (fun x => ?_) hab
        refine QuotientAddGroup.induction_on b (fun y => ?_)
        intro hxy
        have hxy' :
            (QuotientAddGroup.mk (⟨(postnikov0Map C).f (Int.negSucc k) x.1, by
              rw [AddMonoidHom.mem_ker, ← (postnikov0Map C).comm (Int.negSucc k) (Int.negSucc k - 1) x.1,
                  AddMonoidHom.mem_ker.mp x.2, map_zero]⟩ :
              ((postnikov0 C).d (Int.negSucc k) (Int.negSucc k - 1)).ker) :
              ((postnikov0 C).d (Int.negSucc k) (Int.negSucc k - 1)).ker ⧸
                (((postnikov0 C).d (Int.negSucc k + 1) (Int.negSucc k)).range.comap
                  ((postnikov0 C).d (Int.negSucc k) (Int.negSucc k - 1)).ker.subtype)) =
            QuotientAddGroup.mk ⟨(postnikov0Map C).f (Int.negSucc k) y.1, by
              rw [AddMonoidHom.mem_ker, ← (postnikov0Map C).comm (Int.negSucc k) (Int.negSucc k - 1) y.1,
                  AddMonoidHom.mem_ker.mp y.2, map_zero]⟩ := hxy
        have hmem1 := QuotientAddGroup.eq.mp hxy'
        rw [AddSubgroup.mem_comap] at hmem1
        have hmem2 : -x.1 + y.1 ∈ (C.d (Int.negSucc k + 1) (Int.negSucc k)).range :=
          (him_eq (-x.1 + y.1)).mp hmem1
        exact QuotientAddGroup.eq.mpr hmem2
      · intro y
        refine QuotientAddGroup.induction_on y (fun z => ?_)
        rcases z with ⟨c, hc⟩
        exact ⟨QuotientAddGroup.mk ⟨c, hc⟩, rfl⟩

private lemma part4_interval_contractible (n : ℤ) :
    Subsingleton (Homology (postnikov0 shiftedIntervalChain) n) := by
  cases n with
  | ofNat k =>
      cases k with
      | zero =>
          refine ⟨fun a b => ?_⟩
          refine QuotientAddGroup.induction_on a (fun x => ?_)
          refine QuotientAddGroup.induction_on b (fun y => ?_)
          rcases x with ⟨qx, hqx⟩
          rcases y with ⟨qy, hqy⟩
          refine QuotientAddGroup.induction_on qx (fun cx hcx => ?_) hqx
          refine QuotientAddGroup.induction_on qy (fun cy hcy => ?_) hqy
          have hx0 : cx = 0 := hcx
          have hy0 : cy = 0 := hcy
          congr 1
          apply Subtype.ext
          change QuotientAddGroup.mk cx = QuotientAddGroup.mk cy
          rw [hx0, hy0]
      | succ k =>
          exact part4_Hpos_subsingleton shiftedIntervalChain (Int.ofNat (k + 1))
            (by change (k + 1 : ℤ) > 0; omega)
  | negSucc k =>
      cases k with
      | zero =>
          refine ⟨fun a b => ?_⟩
          refine QuotientAddGroup.induction_on a (fun x => ?_)
          refine QuotientAddGroup.induction_on b (fun y => ?_)
          have h0 : ∀ z : ((postnikov0 shiftedIntervalChain).d (Int.negSucc 0)
              (Int.negSucc 0 - 1)).ker,
              (QuotientAddGroup.mk z : Homology (postnikov0 shiftedIntervalChain) (Int.negSucc 0)) = 0 := by
            intro z
            rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap]
            let c : shiftedIntervalChain.grp 0 := z.1
            exact ⟨QuotientAddGroup.mk c, rfl⟩
          rw [h0 x, h0 y]
      | succ k =>
          refine ⟨fun a b => ?_⟩
          refine QuotientAddGroup.induction_on a (fun x => ?_)
          refine QuotientAddGroup.induction_on b (fun y => ?_)
          congr 1
          exact Subtype.ext (Subsingleton.elim (α := PUnit) x.1 y.1)

private lemma part4_interval_nonterminal :
    ∃ x : (postnikov0 shiftedIntervalChain).grp 0, x ≠ 0 := by
  let one : shiftedIntervalChain.grp 0 := (1 : ℤ)
  refine ⟨QuotientAddGroup.mk one, ?_⟩
  intro h0
  have hmem : one ∈ (shiftedIntervalChain.d 1 0).range :=
    (QuotientAddGroup.eq_zero_iff one).mp h0
  rcases hmem with ⟨u, hu⟩
  change (0 : ℤ) = 1 at hu
  exact zero_ne_one hu

private lemma part4_twoGon_H0 :
    ∃ e : Homology (postnikov0 shiftedTwoGonChain) 0 ≃+ ℤ,
      e (QuotientAddGroup.mk ⟨(postnikov0Map shiftedTwoGonChain).f 0
          ((1, 1) : shiftedTwoGonChain.grp 0), by
        let z : shiftedTwoGonChain.grp 0 := (1, 1)
        have h0 : postnikov0D0 shiftedTwoGonChain (QuotientAddGroup.mk z) = 0 := by
          change QuotientAddGroup.lift (shiftedTwoGonChain.d 1 0).range
            (shiftedTwoGonChain.d 0 (Int.negSucc 0)) _ (QuotientAddGroup.mk z) = 0
          exact rfl
        exact h0⟩) = 1 := by
  let proj1 : shiftedTwoGonChain.grp 0 →+ ℤ :=
    { toFun := fun p => p.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let qProj1 : (postnikov0 shiftedTwoGonChain).grp 0 →+ ℤ :=
    QuotientAddGroup.lift (shiftedTwoGonChain.d 1 0).range proj1 (by
      rintro p ⟨u, rfl⟩
      rfl)
  let toZ : Homology (postnikov0 shiftedTwoGonChain) 0 →+ ℤ :=
    QuotientAddGroup.lift _
      (qProj1.comp ((postnikov0 shiftedTwoGonChain).d 0 (0 - 1)).ker.subtype)
      (by
        rintro ⟨q, hq⟩ hmem
        rw [AddSubgroup.mem_comap] at hmem
        rcases hmem with ⟨u, hu⟩
        have hq0 : q = 0 := hu.symm
        change qProj1 q = 0
        rw [hq0, map_zero])
  let diag : ℤ → Homology (postnikov0 shiftedTwoGonChain) 0 := fun k =>
    let kk : shiftedTwoGonChain.grp 0 := (k, k)
    QuotientAddGroup.mk ⟨QuotientAddGroup.mk kk, by
      change k - k = 0
      exact sub_self k⟩
  let e : Homology (postnikov0 shiftedTwoGonChain) 0 ≃+ ℤ :=
    { toFun := toZ
      invFun := diag
      map_add' := toZ.map_add
      right_inv := fun _ => rfl
      left_inv := fun x => by
        refine QuotientAddGroup.induction_on x (fun z => ?_)
        rcases z with ⟨q, hq⟩
        refine QuotientAddGroup.induction_on q (fun p hp => ?_) hq
        have hpeq : p.1 = p.2 := sub_eq_zero.mp hp
        let pp : shiftedTwoGonChain.grp 0 := (p.1, p.1)
        change QuotientAddGroup.mk ⟨QuotientAddGroup.mk pp, _⟩ =
          (QuotientAddGroup.mk ⟨QuotientAddGroup.mk p, _⟩ :
            Homology (postnikov0 shiftedTwoGonChain) 0)
        congr 1
        apply Subtype.ext
        change QuotientAddGroup.mk pp = QuotientAddGroup.mk p
        congr 1
        exact Prod.ext rfl hpeq }
  exact ⟨e, rfl⟩

end OMA.S_mo_296519

theorem OMA.solution : type_of% @OMA.S_mo_296519.main := by
  refine ⟨⟨OMA.S_mo_296519.part1_cycle,
           OMA.S_mo_296519.part1_deg_boundary,
           OMA.S_mo_296519.part1_hurewicz_deg⟩,
          OMA.S_mo_296519.part2_obstruction,
          ⟨OMA.S_mo_296519.part3_cycle,
           OMA.S_mo_296519.part3_deg_boundary,
           OMA.S_mo_296519.part3_deg_cycle,
           OMA.S_mo_296519.part3_naturality⟩,
          ⟨OMA.S_mo_296519.part4_naturality,
           OMA.S_mo_296519.part4_H0_bijective,
           OMA.S_mo_296519.part4_Hpos_subsingleton,
           OMA.S_mo_296519.part4_Hneg_bijective,
           OMA.S_mo_296519.part4_interval_contractible,
           OMA.S_mo_296519.part4_interval_nonterminal,
           OMA.S_mo_296519.part4_twoGon_H0⟩⟩
