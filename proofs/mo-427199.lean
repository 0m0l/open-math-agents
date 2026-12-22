import OMAStatements.S_mo_427199

open Set TopologicalSpace OMA.S_mo_427199

private abbrev Cube := ℕ → unitInterval

private structure OpenPair where
  left : Opens Cube
  right : Opens Cube
  disjoint : Disjoint (left : Set Cube) right

private def OpenPair.covers (p : OpenPair) (S : Set Cube) : Prop :=
  S ⊆ (p.left : Set Cube) ∪ p.right

private def OpenPair.separates (p : OpenPair) (x y : Cube) : Prop :=
  x ∈ p.left ∧ y ∈ p.right

private def OpenPair.wall (p : OpenPair) : Set Cube :=
  ((p.left : Set Cube) ∪ p.right)ᶜ

private lemma OpenPair.closedWall (p : OpenPair) : IsClosed p.wall :=
  (p.left.isOpen.union p.right.isOpen).isClosed_compl

private def OpenPair.admits (p : OpenPair) (A B : Set Cube) : Prop :=
  A ⊆ (p.left : Set Cube) ∧ B ⊆ (p.right : Set Cube)

private lemma opensOfSeparation {A B : Set Cube} (h : SeparatedNhds A B) :
    ∃ p : OpenPair, p.admits A B := by
  obtain ⟨L, R, hL, hR, hLA, hRB, hd⟩ := h
  exact ⟨⟨⟨L, hL⟩, ⟨R, hR⟩, hd⟩, hLA, hRB⟩

private lemma separatesClosed {A B : Set Cube}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    SeparatedNhds A B :=
  separatedNhds_iff_disjoint.mpr
    (completely_normal (hA.closure_eq.symm ▸ hd) (hB.closure_eq.symm ▸ hd))

private lemma extendPair {A B K : Set Cube} (hA : IsClosed A) (hB : IsClosed B)
    (hK : IsClosed K) (hAB : Disjoint A B)
    (p : OpenPair) (hp : p.admits (K ∩ A) (K ∩ B)) :
    ∃ q : OpenPair, q.admits A B ∧ K ∩ q.wall ⊆ p.wall := by
  let L := K ∩ (p.left : Set Cube)
  let R := K ∩ (p.right : Set Cube)
  have side {E U V : Set Cube} (hE : IsClosed E) (hU : IsOpen U)
      (hUV : Disjoint U V) (hEU : K ∩ E ⊆ U) :
      SeparatedNhds E (K ∩ V) := by
    have hd : Disjoint E (closure (K ∩ V)) := by
      rw [disjoint_left]
      intro x hxE hxcl
      have hxK : x ∈ K := (closure_minimal inter_subset_left hK) hxcl
      have hxV : x ∈ closure V := closure_mono inter_subset_right hxcl
      exact disjoint_left.mp (hUV.closure_right hU) (hEU ⟨hxK, hxE⟩) hxV
    exact separatedNhds_iff_disjoint.mpr
      (completely_normal (hE.closure_eq.symm ▸ hd.mono_right subset_closure) hd)
  have hAR : SeparatedNhds A R := side hA p.left.isOpen p.disjoint hp.1
  have hBL : SeparatedNhds B L := side hB p.right.isOpen p.disjoint.symm hp.2
  have hLR : SeparatedNhds L R :=
    ⟨p.left, p.right, p.left.isOpen, p.right.isOpen, inter_subset_right,
      inter_subset_right, p.disjoint⟩
  obtain ⟨q, hq⟩ := opensOfSeparation
    (((separatesClosed hA hB hAB).union_right hAR).union_left (hBL.symm.union_right hLR))
  refine ⟨q, ⟨fun x hx => hq.1 (Or.inl hx), fun x hx => hq.2 (Or.inl hx)⟩, ?_⟩
  rintro x ⟨hxK, hxq⟩ (hxL | hxR)
  · exact hxq (Or.inl (hq.1 (Or.inr ⟨hxK, hxL⟩)))
  · exact hxq (Or.inr (hq.2 (Or.inr ⟨hxK, hxR⟩)))

private def Records (p : ℕ → OpenPair) (S : Set Cube) : Prop :=
  (∀ i, (p i).covers S) ∧ S.Pairwise (fun x y => ∃ i, (p i).separates x y)

private def Essential (K : Set Cube) (A B : ℕ → Set Cube) : Prop :=
  ∀ p : ℕ → OpenPair,
    (∀ i, (p i).admits (K ∩ A i) (K ∩ B i)) →
    (K ∩ ⋂ i, (p i).wall).Nonempty

private def Strong (K : Set Cube) : Prop :=
  ∃ A B : ℕ → Set Cube,
    (∀ i, IsClosed (A i)) ∧ (∀ i, IsClosed (B i)) ∧
    (∀ i, Disjoint (A i) (B i)) ∧ Essential K A B

-- Use disjoint blocks of the partition family for the closed sets to be
-- avoided. The block with first index zero stays essential on the remainder.
private lemma essentialAfterPartitions {K : Set Cube} {A B : ℕ → Set Cube}
    (hK : IsClosed K) (hA : ∀ i, IsClosed (A i)) (hB : ∀ i, IsClosed (B i))
    (hAB : ∀ i, Disjoint (A i) (B i)) (hE : Essential K A B)
    (p : ℕ → ℕ → OpenPair)
    (hp : ∀ n i, (p n i).admits (K ∩ A (Nat.pair (n + 1) i))
      (K ∩ B (Nat.pair (n + 1) i))) :
    Essential (K ∩ ⋂ n, ⋂ i, (p n i).wall)
      (fun i => A (Nat.pair 0 i)) (fun i => B (Nat.pair 0 i)) := by
  classical
  let K' := K ∩ ⋂ n, ⋂ i, (p n i).wall
  have hK' : IsClosed K' := hK.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    OpenPair.closedWall _)
  intro q hq
  have hQ (i : ℕ) :
      ∃ r : OpenPair, r.admits (K ∩ A (Nat.pair 0 i)) (K ∩ B (Nat.pair 0 i)) ∧
        K' ∩ r.wall ⊆ (q i).wall := by
    apply extendPair (hK.inter (hA _)) (hK.inter (hB _)) hK'
      ((hAB _).mono inter_subset_right inter_subset_right) (q i)
    exact ⟨fun _ hx => (hq i).1 ⟨hx.1, hx.2.2⟩,
      fun _ hx => (hq i).2 ⟨hx.1, hx.2.2⟩⟩
  choose r hr hrWall using hQ
  let combined (n : ℕ) : OpenPair :=
    match Nat.unpair n with
    | (0, i) => r i
    | (m + 1, i) => p m i
  have hCombined (n i : ℕ) :
      (combined (Nat.pair n i)).admits (K ∩ A (Nat.pair n i)) (K ∩ B (Nat.pair n i)) := by
    cases n with
    | zero => simpa [combined] using hr i
    | succ m => simpa [combined] using hp m i
  have hAll (i : ℕ) : (combined i).admits (K ∩ A i) (K ∩ B i) := by
    simpa using hCombined (Nat.unpair i).1 (Nat.unpair i).2
  obtain ⟨x, hxK, hx⟩ := hE combined hAll
  have hxK' : x ∈ K' := ⟨hxK, mem_iInter.mpr fun n => mem_iInter.mpr fun i => by
    simpa [combined] using (mem_iInter.mp hx) (Nat.pair (n + 1) i)⟩
  exact ⟨x, hxK', mem_iInter.mpr fun i =>
    hrWall i ⟨hxK', by simpa [combined] using (mem_iInter.mp hx) (Nat.pair 0 i)⟩⟩

private lemma strongAvoidClosed {K : Set Cube} (hK : IsClosed K) (hStrong : Strong K)
    (W : ℕ → Set Cube) (hW : ∀ n, IsClosed (W n))
    (hWeak : ∀ n, ¬ Strong (W n)) :
    ∃ K' : Set Cube, IsClosed K' ∧ Strong K' ∧ K' ⊆ K ∧ ∀ n, Disjoint K' (W n) := by
  classical
  obtain ⟨A, B, hA, hB, hAB, hE⟩ := hStrong
  have hFail (n : ℕ) :
      ∃ q : ℕ → OpenPair,
        (∀ i, (q i).admits (W n ∩ A (Nat.pair (n + 1) i))
          (W n ∩ B (Nat.pair (n + 1) i))) ∧
        ¬ (W n ∩ ⋂ i, (q i).wall).Nonempty := by
    by_contra hn
    apply hWeak n
    refine ⟨_, _, fun i => hA (Nat.pair (n + 1) i), fun i => hB (Nat.pair (n + 1) i),
      fun i => hAB (Nat.pair (n + 1) i), ?_⟩
    intro q hq
    by_contra hw
    exact hn ⟨q, hq, hw⟩
  choose q hq hw using hFail
  have hLift (n i : ℕ) :
      ∃ p : OpenPair, p.admits (K ∩ A (Nat.pair (n + 1) i))
        (K ∩ B (Nat.pair (n + 1) i)) ∧ W n ∩ p.wall ⊆ (q n i).wall := by
    apply extendPair (hK.inter (hA _)) (hK.inter (hB _)) (hW n)
      ((hAB _).mono inter_subset_right inter_subset_right) (q n i)
    exact ⟨fun _ hx => (hq n i).1 ⟨hx.1, hx.2.2⟩,
      fun _ hx => (hq n i).2 ⟨hx.1, hx.2.2⟩⟩
  choose p hp hpWall using hLift
  let K' := K ∩ ⋂ n, ⋂ i, (p n i).wall
  refine ⟨K', hK.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    OpenPair.closedWall _), ?_, inter_subset_left, ?_⟩
  · exact ⟨_, _, fun _ => hA _, fun _ => hB _, fun _ => hAB _,
      essentialAfterPartitions hK hA hB hAB hE p hp⟩
  · intro n
    rw [disjoint_left]
    intro x hx hxn
    apply hw n
    exact ⟨x, hxn, mem_iInter.mpr fun i =>
      hpWall n i ⟨hxn, (mem_iInter.mp ((mem_iInter.mp hx.2) n)) i⟩⟩

private lemma essentialOfClopenSplit {L R : Set Cube} {A B : ℕ → Set Cube}
    (hL : IsClosed L) (hR : IsClosed R) (hd : Disjoint L R)
    (hE : Essential (L ∪ R) A B) : Essential L A B ∨ Essential R A B := by
  classical
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := not_forall.mp h.1
  obtain ⟨q, hq⟩ := not_forall.mp h.2
  obtain ⟨hpAdmits, hpMiss⟩ := Classical.not_imp.mp hp
  obtain ⟨hqAdmits, hqMiss⟩ := Classical.not_imp.mp hq
  obtain ⟨c, hc⟩ := opensOfSeparation (separatesClosed hL hR hd)
  let combined (i : ℕ) : OpenPair :=
    ⟨(c.left ⊓ (p i).left) ⊔ (c.right ⊓ (q i).left),
      (c.left ⊓ (p i).right) ⊔ (c.right ⊓ (q i).right), by
        rw [disjoint_left]
        intro x hx hy
        change (x ∈ c.left ∧ x ∈ (p i).left) ∨ (x ∈ c.right ∧ x ∈ (q i).left) at hx
        change (x ∈ c.left ∧ x ∈ (p i).right) ∨ (x ∈ c.right ∧ x ∈ (q i).right) at hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact disjoint_left.mp (p i).disjoint hx.2 hy.2
        · exact disjoint_left.mp c.disjoint hx.1 hy.1
        · exact disjoint_left.mp c.disjoint hy.1 hx.1
        · exact disjoint_left.mp (q i).disjoint hx.2 hy.2⟩
  have hAdmits (i : ℕ) : (combined i).admits ((L ∪ R) ∩ A i) ((L ∪ R) ∩ B i) := by
    constructor
    · rintro x ⟨hx | hx, hA⟩
      · exact Or.inl ⟨hc.1 hx, (hpAdmits i).1 ⟨hx, hA⟩⟩
      · exact Or.inr ⟨hc.2 hx, (hqAdmits i).1 ⟨hx, hA⟩⟩
    · rintro x ⟨hx | hx, hB⟩
      · exact Or.inl ⟨hc.1 hx, (hpAdmits i).2 ⟨hx, hB⟩⟩
      · exact Or.inr ⟨hc.2 hx, (hqAdmits i).2 ⟨hx, hB⟩⟩
  obtain ⟨x, hx | hx, hw⟩ := hE combined hAdmits
  · apply hpMiss
    refine ⟨x, hx, mem_iInter.mpr fun i => ?_⟩
    rintro (hu | hv)
    · exact (mem_iInter.mp hw i) (Or.inl (Or.inl ⟨hc.1 hx, hu⟩))
    · exact (mem_iInter.mp hw i) (Or.inr (Or.inl ⟨hc.1 hx, hv⟩))
  · apply hqMiss
    refine ⟨x, hx, mem_iInter.mpr fun i => ?_⟩
    rintro (hu | hv)
    · exact (mem_iInter.mp hw i) (Or.inl (Or.inr ⟨hc.2 hx, hu⟩))
    · exact (mem_iInter.mp hw i) (Or.inr (Or.inr ⟨hc.2 hx, hv⟩))

private lemma essentialSide {K : Set Cube} {A B : ℕ → Set Cube} (hK : IsClosed K)
    (hE : Essential K A B) (p : OpenPair) (hp : p.covers K) :
    ∃ K' : Set Cube, IsClosed K' ∧ Essential K' A B ∧ K' ⊆ K ∧
      (K' ⊆ (p.left : Set Cube) ∨ K' ⊆ (p.right : Set Cube)) := by
  let L := K ∩ (p.left : Set Cube)
  let R := K ∩ (p.right : Set Cube)
  have hL : IsClosed L := by
    have heq : L = K ∩ (p.right : Set Cube)ᶜ := by
      ext x
      exact ⟨fun hx => ⟨hx.1, disjoint_left.mp p.disjoint hx.2⟩, fun hx =>
        ⟨hx.1, (hp hx.1).resolve_right hx.2⟩⟩
    exact heq.symm ▸ hK.inter p.right.isOpen.isClosed_compl
  have hR : IsClosed R := by
    have heq : R = K ∩ (p.left : Set Cube)ᶜ := by
      ext x
      exact ⟨fun hx => ⟨hx.1, disjoint_left.mp p.disjoint.symm hx.2⟩, fun hx =>
        ⟨hx.1, (hp hx.1).resolve_left hx.2⟩⟩
    exact heq.symm ▸ hK.inter p.left.isOpen.isClosed_compl
  have heq : L ∪ R = K := by
    ext x
    exact ⟨fun hx => hx.elim And.left And.left, fun hx =>
      (hp hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
  rcases essentialOfClopenSplit hL hR (p.disjoint.mono inter_subset_right inter_subset_right)
      (heq.symm ▸ hE) with h | h
  · exact ⟨L, hL, h, inter_subset_left, Or.inl inter_subset_right⟩
  · exact ⟨R, hR, h, inter_subset_left, Or.inr inter_subset_right⟩

private lemma essentialInter {K : ℕ → Set Cube} {A B : ℕ → Set Cube}
    (hK : ∀ i, IsClosed (K i)) (hAnti : Antitone K)
    (hA : ∀ i, IsClosed (A i)) (hB : ∀ i, IsClosed (B i))
    (hAB : ∀ i, Disjoint (A i) (B i)) (hE : ∀ i, Essential (K i) A B) :
    Essential (⋂ i, K i) A B := by
  classical
  intro p hp
  have eventuallySubset {C U : Set Cube} (hC : IsClosed C) (hU : IsOpen U)
      (hCU : (⋂ i, K i) ∩ C ⊆ U) : ∃ n, K n ∩ C ⊆ U := by
    by_contra hn
    push Not at hn
    let Z n := (K n ∩ C) ∩ Uᶜ
    have hZ (n : ℕ) : IsClosed (Z n) := ((hK n).inter hC).inter hU.isClosed_compl
    have hne (n : ℕ) : (Z n).Nonempty := by
      obtain ⟨x, hx, hxu⟩ := not_subset.mp (hn n)
      exact ⟨x, hx, hxu⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Z
      (fun n => fun _ h => ⟨⟨hAnti (Nat.le_succ n) h.1.1, h.1.2⟩, h.2⟩)
      hne (hZ 0).isCompact hZ
    have hxZ (n : ℕ) : x ∈ Z n := mem_iInter.mp hx n
    exact (hxZ 0).2 (hCU ⟨mem_iInter.mpr fun n => (hxZ n).1.1, (hxZ 0).1.2⟩)
  have hFinite (n : ℕ) :
      ∃ N, n ≤ N ∧ ∀ i < n, (p i).admits (K N ∩ A i) (K N ∩ B i) := by
    induction n with
    | zero => exact ⟨0, le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ n ih =>
      obtain ⟨N, hN, hP⟩ := ih
      obtain ⟨M₁, h₁⟩ := eventuallySubset (hA n) (p n).left.isOpen (hp n).1
      obtain ⟨M₂, h₂⟩ := eventuallySubset (hB n) (p n).right.isOpen (hp n).2
      let M := max (n + 1) (max N (max M₁ M₂))
      refine ⟨M, le_max_left _ _, ?_⟩
      intro i hi
      have hNM : N ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      by_cases hin : i < n
      · exact ⟨fun _ hx => (hP i hin).1 ⟨hAnti hNM hx.1, hx.2⟩,
          fun _ hx => (hP i hin).2 ⟨hAnti hNM hx.1, hx.2⟩⟩
      · have hie : i = n := by omega
        subst i
        have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))
        have hM₂ : M₂ ≤ M := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))
        exact ⟨fun _ hx => h₁ ⟨hAnti hM₁ hx.1, hx.2⟩,
          fun _ hx => h₂ ⟨hAnti hM₂ hx.1, hx.2⟩⟩
  choose default hDefault using
    fun i => opensOfSeparation (separatesClosed (hA i) (hB i) (hAB i))
  let Z n := K n ∩ ⋂ i < n, (p i).wall
  have hClosed (n : ℕ) : IsClosed (Z n) :=
    (hK n).inter (isClosed_iInter fun i => isClosed_iInter fun _ => (p i).closedWall)
  have hNe (n : ℕ) : (Z n).Nonempty := by
    obtain ⟨N, hN, hP⟩ := hFinite n
    let q (i : ℕ) := if i < n then p i else default i
    have hQ (i : ℕ) : (q i).admits (K N ∩ A i) (K N ∩ B i) := by
      by_cases hi : i < n
      · simpa [q, hi] using hP i hi
      · simpa [q, hi] using (show (default i).admits (K N ∩ A i) (K N ∩ B i) from
          ⟨fun _ hx => (hDefault i).1 hx.2, fun _ hx => (hDefault i).2 hx.2⟩)
    obtain ⟨x, hx, hw⟩ := hE N q hQ
    exact ⟨x, hAnti hN hx, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      by simpa [q, hi] using mem_iInter.mp hw i⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Z
    (fun n => fun _ h => ⟨hAnti (Nat.le_succ n) h.1, mem_iInter.mpr fun i =>
      mem_iInter.mpr fun hi => mem_iInter.mp (mem_iInter.mp h.2 i) (Nat.lt_succ_of_lt hi)⟩)
    hNe (hClosed 0).isCompact hClosed
  have hxZ (n : ℕ) : x ∈ Z n := mem_iInter.mp hx n
  exact ⟨x, mem_iInter.mpr fun n => (hxZ n).1, mem_iInter.mpr fun i =>
    mem_iInter.mp (mem_iInter.mp (hxZ (i + 1)).2 i) (Nat.lt_succ_self i)⟩

private lemma strongNonempty {K : Set Cube} (h : Strong K) : K.Nonempty := by
  classical
  obtain ⟨A, B, hA, hB, hd, hE⟩ := h
  choose p hp using fun i => opensOfSeparation (separatesClosed (hA i) (hB i) (hd i))
  exact (hE p fun i => ⟨fun _ hx => (hp i).1 hx.2, fun _ hx => (hp i).2 hx.2⟩).mono
    inter_subset_left

private lemma strongSplit {K : Set Cube} (hK : IsClosed K) (h : Strong K) :
    ∃ L R : Set Cube, IsClosed L ∧ IsClosed R ∧ Strong L ∧ Strong R ∧
      L ⊆ K ∧ R ⊆ K ∧ Disjoint L R := by
  classical
  obtain ⟨A, B, hA, hB, hd, hE⟩ := h
  let i₀ := Nat.pair 1 0
  obtain ⟨f, h0, h1, _⟩ :=
    exists_continuous_zero_one_of_isClosed (hA i₀) (hB i₀) (hd i₀)
  choose p hp using fun i => opensOfSeparation (separatesClosed (hA i) (hB i) (hd i))
  have cut (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      ∃ J : Set Cube, IsClosed J ∧ Strong J ∧ J ⊆ K ∧ J ⊆ {x | f x = a} := by
    let d : OpenPair := ⟨⟨f ⁻¹' Iio a, isOpen_Iio.preimage f.continuous⟩,
      ⟨f ⁻¹' Ioi a, isOpen_Ioi.preimage f.continuous⟩, by
        rw [disjoint_left]
        intro x hx hy
        exact (not_lt_of_ge (le_of_lt (show a < f x from hy))) (show f x < a from hx)⟩
    let q (n i : ℕ) := if n = 0 ∧ i = 0 then d else p (Nat.pair (n + 1) i)
    have hq (n i : ℕ) : (q n i).admits (K ∩ A (Nat.pair (n + 1) i))
        (K ∩ B (Nat.pair (n + 1) i)) := by
      by_cases hni : n = 0 ∧ i = 0
      · obtain ⟨rfl, rfl⟩ := hni
        simp only [q, and_self, ↓reduceIte]
        constructor
        · intro x hx
          change f x < a
          simpa only [h0 hx.2, Pi.zero_apply] using ha
        · intro x hx
          change a < f x
          simpa only [h1 hx.2, Pi.one_apply] using ha'
      · simp only [q, hni, ↓reduceIte]
        exact ⟨fun _ hx => (hp _).1 hx.2, fun _ hx => (hp _).2 hx.2⟩
    refine ⟨K ∩ ⋂ n, ⋂ i, (q n i).wall, hK.inter (isClosed_iInter fun _ =>
      isClosed_iInter fun _ => OpenPair.closedWall _), ?_, inter_subset_left, ?_⟩
    · exact ⟨_, _, fun _ => hA _, fun _ => hB _, fun _ => hd _,
        essentialAfterPartitions hK hA hB hd hE q hq⟩
    · intro x hx
      have hxd : x ∈ d.wall := by
        simpa only [q, and_self, ↓reduceIte] using mem_iInter.mp (mem_iInter.mp hx.2 0) 0
      exact le_antisymm (le_of_not_gt fun hn => hxd (Or.inr hn))
        (le_of_not_gt fun hn => hxd (Or.inl hn))
  obtain ⟨L, hL, hLs, hLK, hLf⟩ := cut (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨R, hR, hRs, hRK, hRf⟩ := cut (2 / 3) (by norm_num) (by norm_num)
  refine ⟨L, R, hL, hR, hLs, hRs, hLK, hRK, disjoint_left.mpr ?_⟩
  intro x hx hy
  have hEq : (1 / 3 : ℝ) = 2 / 3 := (hLf hx).symm.trans (hRf hy)
  norm_num at hEq

private def Incompatible (p : ℕ → OpenPair) (K : Set Cube) : Prop :=
  ∀ T, Records p T → (K ∩ T).Subsingleton

private lemma strongAgainstRecords {K : Set Cube} (hK : IsClosed K) (hS : Strong K)
    (p : ℕ → OpenPair) :
    ∃ L : Set Cube, IsClosed L ∧ Strong L ∧ L ⊆ K ∧ Incompatible p L := by
  classical
  by_cases hWall : ∃ i, Strong (K ∩ (p i).wall)
  · obtain ⟨i, hi⟩ := hWall
    refine ⟨K ∩ (p i).wall, hK.inter (p i).closedWall, hi, inter_subset_left, ?_⟩
    intro T hT x hx y hy
    exact (hx.1.2 (hT.1 i hx.2)).elim
  · obtain ⟨J, hJ, hJs, hJK, hJW⟩ :=
      strongAvoidClosed hK hS (fun i => K ∩ (p i).wall)
        (fun i => hK.inter (p i).closedWall) (not_exists.mp hWall)
    have hCov (i : ℕ) : (p i).covers J := by
      intro x hx
      by_contra h
      exact disjoint_left.mp (hJW i) hx ⟨hJK hx, h⟩
    obtain ⟨A, B, hA, hB, hAB, hE⟩ := hJs
    let State := {Q : Set Cube // IsClosed Q ∧ Essential Q A B ∧ Q ⊆ J}
    have advance (n : ℕ) (Q : State) :
        ∃ R : State, R.1 ⊆ Q.1 ∧ (R.1 ⊆ (p n).left ∨ R.1 ⊆ (p n).right) := by
      obtain ⟨R, hR, hRe, hRq, hSide⟩ := essentialSide Q.2.1 Q.2.2.1 (p n)
        (Q.2.2.2.trans (hCov n))
      exact ⟨⟨R, hR, hRe, hRq.trans Q.2.2.2⟩, hRq, hSide⟩
    let C : ℕ → State := fun n => Nat.rec ⟨J, hJ, hE, Subset.rfl⟩
      (fun i Q => (advance i Q).choose) n
    have hAnti : Antitone (fun n => (C n).1) :=
      antitone_nat_of_succ_le fun n => (advance n (C n)).choose_spec.1
    let R := ⋂ n, (C n).1
    refine ⟨R, isClosed_iInter fun n => (C n).2.1, ?_, ?_, ?_⟩
    · exact ⟨A, B, hA, hB, hAB,
        essentialInter (fun n => (C n).2.1) hAnti hA hB hAB (fun n => (C n).2.2.1)⟩
    · exact (iInter_subset _ 0).trans ((C 0).2.2.2.trans hJK)
    · intro T hT x hx y hy
      by_contra hxy
      obtain ⟨i, hxi, hyi⟩ := hT.2 hx.2 hy.2 hxy
      rcases (advance i (C i)).choose_spec.2 with h | h
      · exact disjoint_left.mp (p i).disjoint (h (mem_iInter.mp hy.1 (i + 1))) hyi
      · exact disjoint_left.mp (p i).disjoint hxi (h (mem_iInter.mp hx.1 (i + 1)))

private def CanOmit (K : Set Cube) (i : ℕ) (a : unitInterval) : Prop :=
  ∃ L : Set Cube, IsClosed L ∧ Strong L ∧ L ⊆ K ∧ ∀ x ∈ L, x i ≠ a

private lemma badValuesSubsingleton {K : Set Cube} (hK : IsClosed K) (hS : Strong K)
    (i : ℕ) : {a | ¬ CanOmit K i a}.Subsingleton := by
  have impossible {a b : unitInterval} (hab : a < b)
      (ha : ¬ CanOmit K i a) (hb : ¬ CanOmit K i b) : False := by
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    let L := K ∩ (fun x : Cube => x i) ⁻¹' Iic c
    let R := K ∩ (fun x : Cube => x i) ⁻¹' Ici c
    have hL : IsClosed L := hK.inter (isClosed_Iic.preimage (continuous_apply i))
    have hR : IsClosed R := hK.inter (isClosed_Ici.preimage (continuous_apply i))
    have hwL : ¬ Strong L := fun hs =>
      hb ⟨L, hL, hs, inter_subset_left, fun x hx hxb =>
        not_le_of_gt hcb (hxb ▸ hx.2 : b ≤ c)⟩
    have hwR : ¬ Strong R := fun hs =>
      ha ⟨R, hR, hs, inter_subset_left, fun x hx hxa =>
        not_le_of_gt hac (hxa ▸ hx.2 : c ≤ a)⟩
    let W : ℕ → Set Cube := fun n => if n = 0 then L else R
    obtain ⟨J, _, hJs, hJ, hw⟩ := strongAvoidClosed hK hS W
      (fun n => by by_cases h : n = 0 <;> simp [W, h, hL, hR])
      (fun n => by by_cases h : n = 0 <;> simp [W, h, hwL, hwR])
    obtain ⟨x, hx⟩ := strongNonempty hJs
    rcases le_total (x i) c with h | h
    · exact disjoint_left.mp (hw 0) hx (by simpa only [W, ↓reduceIte] using
        (show x ∈ L from ⟨hJ hx, h⟩))
    · exact disjoint_left.mp (hw 1) hx (by simpa only [W, Nat.one_ne_zero, ↓reduceIte] using
        (show x ∈ R from ⟨hJ hx, h⟩))
  intro a ha b hb
  rcases lt_trichotomy a b with h | h | h
  · exact (impossible h ha hb).elim
  · exact h
  · exact (impossible h hb ha).elim

private lemma chooseOmission {ι : Type} [Finite ι] (K : ι → Set Cube)
    (hK : ∀ s, IsClosed (K s)) (hS : ∀ s, Strong (K s)) (i : ℕ)
    {U : Set unitInterval} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a ∈ U, ∀ s, CanOmit (K s) i a := by
  classical
  let Bad : Set unitInterval := ⋃ s, {a | ¬ CanOmit (K s) i a}
  have hBad : Bad.Finite :=
    finite_iUnion fun s => (badValuesSubsingleton (hK s) (hS s) i).finite
  have hOutside : (U \ Bad).Nonempty := by
    by_contra hNo
    have hUB : U ⊆ Bad := by
      intro x hx
      by_contra hxb
      exact hNo ⟨x, hx, hxb⟩
    obtain ⟨x, hx⟩ := hUne
    let V := U \ (Bad \ {x})
    have hV : IsOpen V := hU.sdiff (hBad.sdiff.isClosed)
    have hxV : x ∈ V := ⟨hx, fun hx => hx.2 (mem_singleton x)⟩
    obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp hU.preperfect x hx V (hV.mem_nhds hxV)
    exact hy.1.2 ⟨hUB hy.2, hne⟩
  obtain ⟨a, haU, ha⟩ := hOutside
  exact ⟨a, haU, fun s => by
    by_contra h
    exact ha (mem_iUnion.mpr ⟨s, h⟩)⟩

private abbrev Prefix (n : ℕ) := Fin n → Bool

private structure Level (n : ℕ) where
  region : Prefix n → Set Cube
  closedRegion : ∀ s, IsClosed (region s)
  strongRegion : ∀ s, Strong (region s)

private structure NextLevel {n : ℕ} (C : Level n)
    (p : ℕ → OpenPair) (i : ℕ) (U : Set unitInterval) where
  next : Level (n + 1)
  subsetParent : ∀ s, next.region s ⊆ C.region (Fin.init s)
  disjointChildren : ∀ s, Disjoint (next.region (Fin.snoc s false)) (next.region (Fin.snoc s true))
  incompatible : ∀ s, Incompatible p
    (next.region (Fin.snoc s false) ∪ next.region (Fin.snoc s true))
  omitted : unitInterval
  omittedMem : omitted ∈ U
  omits : ∀ s x, x ∈ next.region s → x i ≠ omitted

private lemma nextLevel {n : ℕ} (C : Level n) (p : ℕ → OpenPair) (i : ℕ)
    {U : Set unitInterval} (hU : IsOpen U) (hUne : U.Nonempty) :
    Nonempty (NextLevel C p i U) := by
  classical
  choose J hJ hJs hJC hInc using
    fun s => strongAgainstRecords (C.closedRegion s) (C.strongRegion s) p
  obtain ⟨a, ha, hCan⟩ := chooseOmission J hJ hJs i hU hUne
  choose M hM hMs hMJ hOmit using hCan
  choose L R hL hR hLs hRs hLM hRM hd using fun s => strongSplit (hM s) (hMs s)
  let F (s : Prefix (n + 1)) := if s (Fin.last n) then R (Fin.init s) else L (Fin.init s)
  have hF (s : Prefix (n + 1)) : IsClosed (F s) ∧ Strong (F s) ∧ F s ⊆ M (Fin.init s) := by
    cases hs : s (Fin.last n)
    · simp only [F, hs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hL _, hLs _, hLM _⟩
    · simp only [F, hs, ↓reduceIte]
      exact ⟨hR _, hRs _, hRM _⟩
  refine ⟨⟨⟨F, fun s => (hF s).1, fun s => (hF s).2.1⟩,
    fun s => (hF s).2.2.trans ((hMJ _).trans (hJC _)), ?_, ?_, a, ha,
    fun s x hx => hOmit _ x ((hF s).2.2 hx)⟩⟩
  · intro s
    simpa [F] using hd s
  · intro s T hT
    have hSub : F (Fin.snoc s false) ∪ F (Fin.snoc s true) ⊆ J s := by
      simpa [F] using union_subset (hLM s |>.trans (hMJ s)) (hRM s |>.trans (hMJ s))
    intro x hx y hy
    exact hInc s T hT ⟨hSub hx.1, hx.2⟩ ⟨hSub hy.1, hy.2⟩

private def binaryPrefix (r : ℕ → Bool) (n : ℕ) : Prefix n := fun i => r i

private lemma binaryPrefix_succ (r : ℕ → Bool) (n : ℕ) :
    binaryPrefix r (n + 1) = Fin.snoc (binaryPrefix r n) (r n) := by
  exact (Fin.snoc_init_self (fun i : Fin (n + 1) => r i)).symm

private lemma witnessInCube (hCube : Strong (univ : Set Cube)) (p : ℕ → ℕ → OpenPair) :
    ∃ P : Set Cube,
      (∀ i : ℕ, Dense ((fun x : Cube => x i) '' P)ᶜ) ∧
      ∀ T : ℕ → Set Cube, (∀ n, Records (p n) (T n)) → ¬ P ⊆ ⋃ n, T n := by
  classical
  obtain ⟨B, hB, hB₀, hBasis⟩ := exists_countable_basis unitInterval
  have hBne : B.Nonempty := by
    obtain ⟨s, hs, _, _⟩ := hBasis.exists_subset_of_mem_open
      (mem_univ (0 : unitInterval)) isOpen_univ
    exact ⟨s, hs⟩
  obtain ⟨U, hU⟩ := hB.exists_surjective hBne
  let pick (n : ℕ) (C : Level n) : NextLevel C (p n) (Nat.unpair n).1 (U (Nat.unpair n).2).1 :=
    (nextLevel C (p n) (Nat.unpair n).1 (hBasis.isOpen (U _).2)
      (nonempty_iff_ne_empty.mpr fun h => hB₀ (h ▸ (U _).2))).some
  let tree : (n : ℕ) → Level n := fun n =>
    Nat.rec ⟨fun _ => univ, fun _ => isClosed_univ, fun _ => hCube⟩
      (fun i C => (pick i C).next) n
  let reg (r : ℕ → Bool) (n : ℕ) := (tree n).region (binaryPrefix r n)
  have hParent (r : ℕ → Bool) (n : ℕ) : reg r (n + 1) ⊆ reg r n := by
    simpa only [reg, binaryPrefix_succ r n, Fin.init_snoc] using
      (pick n (tree n)).subsetParent (Fin.snoc (binaryPrefix r n) (r n))
  have branch (r : ℕ → Bool) : ∃ x : Cube, ∀ n, x ∈ reg r n := by
    have hc (n : ℕ) : IsClosed (reg r n) := (tree n).closedRegion _
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (reg r) (hParent r) (fun n => strongNonempty ((tree n).strongRegion _))
      (hc 0).isCompact hc
    exact ⟨x, mem_iInter.mp hx⟩
  choose g hg using branch
  have hDistinct (r t : ℕ → Bool) (n : ℕ) (hprefix : binaryPrefix r n = binaryPrefix t n)
      (hne : r n ≠ t n) : g r ≠ g t := by
    have hr := hg r (n + 1)
    have ht := hg t (n + 1)
    change g r ∈ (pick n (tree n)).next.region (binaryPrefix r (n + 1)) at hr
    change g t ∈ (pick n (tree n)).next.region (binaryPrefix t (n + 1)) at ht
    rw [binaryPrefix_succ] at hr
    rw [binaryPrefix_succ, ← hprefix] at ht
    intro heq
    have hd := (pick n (tree n)).disjointChildren (binaryPrefix r n)
    cases hrv : r n <;> cases htv : t n
    · exact hne (hrv.trans htv.symm)
    · rw [hrv] at hr
      rw [htv] at ht
      exact disjoint_left.mp hd (heq ▸ hr) ht
    · rw [hrv] at hr
      rw [htv] at ht
      exact disjoint_left.mp hd ht (heq ▸ hr)
    · exact hne (hrv.trans htv.symm)
  have hInj : Function.Injective g := by
    intro r t heq
    by_contra hrt
    have hex : ∃ n, r n ≠ t n := by
      by_contra! h
      exact hrt (funext h)
    let n := Nat.find hex
    have hs : binaryPrefix r n = binaryPrefix t n := by
      funext i
      exact not_not.mp (Nat.find_min hex i.isLt)
    exact hDistinct r t n hs (Nat.find_spec hex) heq
  refine ⟨range g, ?_, ?_⟩
  · intro i
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨x, hx⟩ := hOne
    obtain ⟨u, huB, _, huO⟩ := hBasis.exists_subset_of_mem_open hx hO
    obtain ⟨k, hk⟩ := hU ⟨u, huB⟩
    let n := Nat.pair i k
    let d := pick n (tree n)
    have hIndex : Nat.unpair n = (i, k) := Nat.unpair_pair i k
    have hIn : d.omitted ∈ O := huO (by simpa only [hk, hIndex] using d.omittedMem)
    refine ⟨d.omitted, hIn, ?_⟩
    rintro ⟨z, ⟨r, rfl⟩, hr⟩
    have hOmit := d.omits (binaryPrefix r (n + 1)) (g r) (hg r (n + 1))
    exact (by simpa only [hIndex] using hOmit : g r i ≠ d.omitted) hr
  · intro T hT hCov
    have hCount (n : ℕ) : (range g ∩ T n).Countable := by
      let Pn (s : Prefix n) := {x | ∃ r, binaryPrefix r n = s ∧ g r = x ∧ x ∈ T n}
      have hPn (s : Prefix n) : (Pn s).Subsingleton := by
        rintro x ⟨r, hr, rfl, hrT⟩ y ⟨t, ht, rfl, htT⟩
        let d := pick n (tree n)
        have hmem (a : ℕ → Bool) (ha : binaryPrefix a n = s) :
            g a ∈ d.next.region (Fin.snoc s false) ∪ d.next.region (Fin.snoc s true) := by
          have hGa : g a ∈ d.next.region (Fin.snoc s (a n)) := by
            have hGa := hg a (n + 1)
            change g a ∈ d.next.region (binaryPrefix a (n + 1)) at hGa
            rwa [binaryPrefix_succ, ha] at hGa
          cases hb : a n
          · exact Or.inl (by simpa only [hb] using hGa)
          · exact Or.inr (by simpa only [hb] using hGa)
        exact d.incompatible s (T n) (hT n) ⟨hmem r hr, hrT⟩ ⟨hmem t ht, htT⟩
      refine (countable_iUnion fun s => (hPn s).countable).mono ?_
      rintro x ⟨⟨r, rfl⟩, hx⟩
      exact mem_iUnion.mpr ⟨binaryPrefix r n, r, rfl, rfl, hx⟩
    have hAll : (range g).Countable := (countable_iUnion hCount).mono (by
      intro x hx
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hCov hx)
      exact mem_iUnion.mpr ⟨n, ⟨hx, hxn⟩⟩)
    obtain ⟨f, hf⟩ := hAll.exists_surjective (range_nonempty g)
    choose r hr using fun n => (f n).2
    let t (n : ℕ) : Bool := !(r n n)
    obtain ⟨n, hn⟩ := hf ⟨g t, mem_range_self t⟩
    have ht : r n = t := hInj ((hr n).trans (congrArg Subtype.val hn))
    have hb := congrFun ht n
    cases h : r n n <;> simp [t, h] at hb

private def prepend (a : unitInterval) (x : Cube) : Cube
  | 0 => a
  | n + 1 => x n

private lemma continuous_prepend (a : unitInterval) : Continuous (prepend a) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

private def pullbackPair (a : unitInterval) (p : OpenPair) : OpenPair :=
  ⟨⟨prepend a ⁻¹' p.left, p.left.isOpen.preimage (continuous_prepend a)⟩,
    ⟨prepend a ⁻¹' p.right, p.right.isOpen.preimage (continuous_prepend a)⟩,
    p.disjoint.preimage _⟩

private lemma pullbackRecords (a : unitInterval) (p : ℕ → OpenPair) {S : Set Cube}
    (h : Records p S) : Records (fun i => pullbackPair a (p i)) (prepend a ⁻¹' S) := by
  refine ⟨fun i => fun _ hx => h.1 i hx, ?_⟩
  intro x hx y hy hxy
  exact h.2 hx hy (fun heq => hxy (funext fun n => congrFun heq (n + 1)))

private abbrev CoverCode := ℕ → ℕ → OpenPair

private lemma encodesOpens : ∃ encode : Opens Cube → ℕ → Bool, Function.Injective encode := by
  classical
  obtain ⟨B, hB, _, hBasis⟩ := exists_countable_basis Cube
  obtain ⟨u, hu⟩ := countable_iff_exists_subset_range.mp hB
  let encode (U : Opens Cube) (n : ℕ) := decide (u n ⊆ (U : Set Cube))
  refine ⟨encode, ?_⟩
  intro U V hUV
  have sub (U V : Opens Cube) (he : encode U = encode V) : (U : Set Cube) ⊆ V := by
    intro x hx
    obtain ⟨b, hb, hxb, hbU⟩ := hBasis.exists_subset_of_mem_open hx U.isOpen
    obtain ⟨n, hn⟩ := hu hb
    have hnU : u n ⊆ (U : Set Cube) := hn.symm ▸ hbU
    have hnV : u n ⊆ (V : Set Cube) := by
      have hnEq := congrFun he n
      simpa [encode, hnU] using hnEq.symm
    exact hnV (hn.symm ▸ hxb)
  exact le_antisymm (sub U V hUV) (sub V U hUV.symm)

private lemma encodesCoverCodes : ∃ encode : CoverCode → ℕ → Bool, Function.Injective encode := by
  classical
  obtain ⟨encodeOpen, hOpen⟩ := encodesOpens
  let branch (p : CoverCode) (i j b : ℕ) : Opens Cube :=
    if b = 0 then (p i j).left else (p i j).right
  let encode (p : CoverCode) (m : ℕ) :=
    let (i, r) := Nat.unpair m
    let (j, s) := Nat.unpair r
    let (b, k) := Nat.unpair s
    encodeOpen (branch p i j b) k
  refine ⟨encode, ?_⟩
  intro p q hpq
  have he (i j b : ℕ) : branch p i j b = branch q i j b := by
    apply hOpen
    funext k
    simpa only [encode, Nat.unpair_pair] using
      congrFun hpq (Nat.pair i (Nat.pair j (Nat.pair b k)))
  have hx (i j : ℕ) : (p i j).left = (q i j).left :=
    by simpa only [branch, ↓reduceIte] using he i j 0
  have hy (i j : ℕ) : (p i j).right = (q i j).right :=
    by simpa only [branch, Nat.one_ne_zero, ↓reduceIte] using he i j 1
  funext i j
  have extPair (a b : OpenPair) (h₁ : a.left = b.left) (h₂ : a.right = b.right) : a = b := by
    cases a
    cases b
    congr
  exact extPair _ _ (hx i j) (hy i j)

private lemma codePoints :
    ∃ key : CoverCode → unitInterval, Function.Injective key ∧ Dense (range key)ᶜ := by
  classical
  obtain ⟨encode, he⟩ := encodesCoverCodes
  let f (p : CoverCode) : cantorSet := cantorSetHomeomorphNatToBool.symm (encode p)
  let key (p : CoverCode) : unitInterval := ⟨f p, cantorSet_subset_unitInterval (f p).2⟩
  refine ⟨key, ?_, ?_⟩
  · intro p q h
    exact he (cantorSetHomeomorphNatToBool.symm.injective
      (Subtype.ext (congrArg (fun x : unitInterval => (x : ℝ)) h)))
  · rw [dense_iff_inter_open]
    intro U hU hUe
    by_contra hNo
    have hUsub : U ⊆ range key := by
      intro x hx
      by_contra h
      exact hNo ⟨x, hx, h⟩
    obtain ⟨x, hx⟩ := hUe
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV (x : ℝ) hx
    let L := Metric.ball (x : ℝ) ε ∩ (Icc 0 1 : Set ℝ)
    have hPre : IsPreconnected L :=
      ((convex_ball (x : ℝ) ε).inter (convex_Icc (0 : ℝ) 1)).isPreconnected
    have hSub : L ⊆ cantorSet := by
      intro y hy
      obtain ⟨p, hp⟩ := hUsub (show (⟨y, hy.2⟩ : unitInterval) ∈
        Subtype.val ⁻¹' V from hb hy.1)
      rw [← show (key p : ℝ) = y from congrArg Subtype.val hp]
      exact (f p).2
    let W : Set unitInterval := Subtype.val ⁻¹' Metric.ball (x : ℝ) ε
    have hW : IsOpen W := Metric.isOpen_ball.preimage continuous_subtype_val
    have hxW : x ∈ W := Metric.mem_ball_self hε
    obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp hW.preperfect x hxW W (hW.mem_nhds hxW)
    let Z : Set cantorSet := Subtype.val ⁻¹' L
    have hZ : IsPreconnected Z := Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by
      simpa only [Z, Subtype.image_preimage_coe, inter_eq_right.mpr hSub] using hPre)
    have hSingle : (cantorSetHomeomorphNatToBool '' Z).Subsingleton :=
      (hZ.image _ cantorSetHomeomorphNatToBool.continuous.continuousOn).subsingleton
    let cx : cantorSet := ⟨x, hSub ⟨hxW, x.2⟩⟩
    let cy : cantorSet := ⟨y, hSub ⟨hy.2, y.2⟩⟩
    exact hne (Subtype.ext (congrArg (fun x : cantorSet => (x : ℝ)) (cantorSetHomeomorphNatToBool.injective
      (hSingle ⟨cy, ⟨hy.2, y.2⟩, rfl⟩ ⟨cx, ⟨hxW, x.2⟩, rfl⟩))))

private def sectionValues (S : Set Cube) (s : List unitInterval) : Set unitInterval :=
  {a | ∃ x ∈ S, List.ofFn (fun i : Fin s.length => x i) = s ∧ x s.length = a}

private lemma hasDenseSections_of_coordinateRanges (S : Set Cube)
    (h : ∀ n : ℕ, Dense ((fun x : Cube => x n) '' S)ᶜ) :
    ∀ s, Dense (sectionValues S s)ᶜ := by
  intro s
  apply (h s.length).mono
  intro a ha hmem
  obtain ⟨x, hx, _, hxa⟩ := hmem
  exact ha ⟨x, hx, hxa⟩

private lemma subset_HD_sections (S : Set Cube) : S ⊆ HD (fun s => (sectionValues S s)ᶜ) := by
  classical
  intro x hx n
  simp only [mem_compl_iff, not_not]
  have hlen : (List.ofFn (fun i : Fin n => x i)).length = n := List.length_ofFn
  refine ⟨x, hx, ?_, ?_⟩
  · apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  · simp

private lemma existsRecords (S : Set Cube) (hS : TotallySeparatedSpace S) :
    ∃ p : ℕ → OpenPair, Records p S := by
  classical
  have hpair : S.Pairwise (fun x y => ∃ p : OpenPair, p.covers S ∧ p.separates x y) := by
    intro x hx y hy hxy
    have hne : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨u, v, hu, hv, hxu, hyv, hcov, hd⟩ :=
      hS.isTotallySeparated_univ (mem_univ (⟨x, hx⟩ : S)) (mem_univ (⟨y, hy⟩ : S)) hne
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hv
    have hdU : Disjoint U (S ∩ V) := by
      rw [disjoint_left]
      intro z hzU hz
      exact (disjoint_left.mp hd) (a := (⟨z, hz.1⟩ : S)) hzU hz.2
    have hdV : Disjoint (S ∩ U) V := by
      rw [disjoint_left]
      intro z hz hzV
      exact (disjoint_left.mp hd) (a := (⟨z, hz.1⟩ : S)) hz.2 hzV
    obtain ⟨L, R, hL, hR, hSL, hSR, hLR⟩ :=
      separatedNhds_iff_disjoint.mpr
        (completely_normal ((hdV.closure_left hV).mono_right inter_subset_right)
          ((hdU.closure_right hU).mono_left inter_subset_right))
    refine ⟨⟨⟨L, hL⟩, ⟨R, hR⟩, hLR⟩, ?_, hSL ⟨hx, hxu⟩, hSR ⟨hy, hyv⟩⟩
    intro z hz
    rcases hcov (mem_univ (⟨z, hz⟩ : S)) with h | h
    · exact Or.inl (hSL ⟨hz, h⟩)
    · exact Or.inr (hSR ⟨hz, h⟩)
  let I := {p : OpenPair // p.covers S}
  let rectangle (p : I) : Set (Cube × Cube) := (p.1.left : Set Cube) ×ˢ (p.1.right : Set Cube)
  obtain ⟨J, hJ, hEq⟩ := isOpen_iUnion_countable rectangle
    (fun p => p.1.left.isOpen.prod p.1.right.isOpen)
  have : Nonempty I := ⟨⟨⟨⟨univ, isOpen_univ⟩, ⟨∅, isOpen_empty⟩, disjoint_empty _⟩,
    by intro z _; exact Or.inl (mem_univ z)⟩⟩
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.mp hJ
  refine ⟨fun i => (f i).1, fun i => (f i).2, ?_⟩
  intro x hx y hy hxy
  obtain ⟨q, hq, hxyq⟩ := hpair hx hy hxy
  have hxyUnion : (x, y) ∈ ⋃ p, rectangle p := mem_iUnion.mpr ⟨⟨q, hq⟩, hxyq⟩
  rw [← hEq] at hxyUnion
  obtain ⟨p, hp⟩ := mem_iUnion.mp hxyUnion
  obtain ⟨hpJ, hp⟩ := mem_iUnion.mp hp
  obtain ⟨i, rfl⟩ := hf hpJ
  exact ⟨i, hp⟩

open scoped BigOperators

-- The cubical calculation uses parity, so each interior face cancels with
-- its second occurrence. This gives the finite cube partition lemma.
namespace CubeGrid

variable {ι : Type} [DecidableEq ι]

abbrev Vertex (ι : Type) := ι → ℕ
abbrev Form (ι : Type) := Finset ι → Vertex ι → ZMod 2

def advance (x : Vertex ι) (i : ι) : Vertex ι := x + Pi.single i 1

theorem add_self_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, (show (2 : ZMod 2) = 0 by decide), zero_mul]

theorem symmetric_pairs_zero [LinearOrder ι] (s : Finset ι) (f : ι → ι → ZMod 2)
    (h : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = 0 := by
  classical
  have hErase (i : ι) : s.erase i = s.filter (· ≠ i) := by
    ext j
    simp [and_comm]
  have hTerm (i : ι) :
      (∑ j ∈ s.erase i, f i j) =
        ∑ j ∈ s, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    rw [hErase, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne', not_lt_of_ge hij.le]
    · simp
    · simp [hji, hji.ne, not_lt_of_ge hji.le]
  simp_rw [hTerm, Finset.sum_add_distrib]
  have hSwap :
      (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    simp_rw [h]
  rw [hSwap, add_self_zero]

def differential (F : Form ι) (s : Finset ι) (x : Vertex ι) : ZMod 2 :=
  ∑ i ∈ s, (F (s.erase i) (advance x i) + F (s.erase i) x)

theorem differential_squared [LinearOrder ι] (F : Form ι) :
    differential (differential F) = 0 := by
  funext s x
  let f (i j : ι) :=
    (F ((s.erase i).erase j) (advance (advance x i) j) +
      F ((s.erase i).erase j) (advance x i)) +
    (F ((s.erase i).erase j) (advance x j) +
      F ((s.erase i).erase j) x)
  change differential (differential F) s x = 0
  have hEq : differential (differential F) s x = ∑ i ∈ s, ∑ j ∈ s.erase i, f i j := by
    unfold differential
    simp_rw [f, Finset.sum_add_distrib]
  rw [hEq]
  apply symmetric_pairs_zero
  intro i j
  have hShift : advance (advance x i) j = advance (advance x j) i := by
    exact add_right_comm x (Pi.single i 1) (Pi.single j 1)
  dsimp only [f]
  have he : (s.erase i).erase j = (s.erase j).erase i := by
    ext k
    simp [Finset.mem_erase, and_left_comm]
  rw [he, hShift]
  abel

def volume : List (Vertex ι → ZMod 2) → Form ι
  | [] => fun s _ => if s = ∅ then 1 else 0
  | f :: fs => differential (fun s x => f x * volume fs s x)

theorem differential_volume [LinearOrder ι] (fs : List (Vertex ι → ZMod 2)) :
    differential (volume fs) = 0 := by
  funext s x
  cases fs with
  | nil =>
    change (∑ i ∈ s, ((if s.erase i = ∅ then (1 : ZMod 2) else 0) +
      (if s.erase i = ∅ then 1 else 0))) = 0
    simp only [add_self_zero, Finset.sum_const_zero]
  | cons f fs =>
    exact congrFun (congrFun (differential_squared _) s) x

def inCell (s : Finset ι) (x y : Vertex ι) : Prop :=
  ∀ i, y i = x i ∨ i ∈ s ∧ y i = x i + 1

theorem inFace {s : Finset ι} {x y : Vertex ι} {i : ι} (hi : i ∈ s)
    (hy : inCell (s.erase i) (advance x i) y) : inCell s x y := by
  intro j
  by_cases hji : j = i
  · subst j
    rcases hy i with h | ⟨h, _⟩
    · exact Or.inr ⟨hi, by simpa [advance] using h⟩
    · exact (Finset.notMem_erase i s h).elim
  · rcases hy j with h | ⟨hj, h⟩
    · exact Or.inl (by simpa [advance, Pi.single_eq_of_ne hji] using h)
    · exact Or.inr ⟨Finset.mem_of_mem_erase hj, by
        simpa [advance, Pi.single_eq_of_ne hji] using h⟩

theorem inLowerFace {s : Finset ι} {x y : Vertex ι} {i : ι}
    (hy : inCell (s.erase i) x y) : inCell s x y := by
  intro j
  rcases hy j with h | ⟨hj, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨Finset.mem_of_mem_erase hj, h⟩

theorem volume_zero_of_constant [LinearOrder ι] (fs : List (Vertex ι → ZMod 2))
    (s : Finset ι) (x : Vertex ι) (f : Vertex ι → ZMod 2) (hf : f ∈ fs)
    (c : ZMod 2) (hc : ∀ y, inCell s x y → f y = c) : volume fs s x = 0 := by
  induction fs generalizing s x with
  | nil => simp at hf
  | cons g gs ih =>
    change (∑ i ∈ s, (g (advance x i) * volume gs (s.erase i) (advance x i) +
      g x * volume gs (s.erase i) x)) = 0
    rcases List.mem_cons.mp hf with rfl | h
    · have hBase : f x = c := hc x (fun i => Or.inl rfl)
      have hUp (i : ι) (hi : i ∈ s) : f (advance x i) = c :=
        hc _ (inFace hi (fun j => Or.inl rfl))
      calc
        _ = c * differential (volume gs) s x := by
          unfold differential
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hUp i hi, hBase, mul_add]
        _ = 0 := by rw [differential_volume]; rfl
    · apply Finset.sum_eq_zero
      intro i hi
      rw [ih (s.erase i) (advance x i) h (fun y hy => hc y (inFace hi hy)),
        ih (s.erase i) x h (fun y hy => hc y (inLowerFace hy)), mul_zero, mul_zero, add_zero]

end CubeGrid

namespace CubeGrid
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shift (x : Vertex ι) (i : ι) (k : ℕ) : Vertex ι := x + Pi.single i k

def node {m : ℕ} (s : Finset ι) (x : Vertex ι) (z : ι → Fin m) : Vertex ι :=
  fun j => if j ∈ s then x j + z j else x j

def gridSum (m : ℕ) (F : Form ι) (s : Finset ι) (x : Vertex ι) : ZMod 2 :=
  ∑ z : ι → Fin m, F s (node s x z)

def splitArray {m : ℕ} (i : ι) :
    (({j : ι // j ≠ i} → Fin m) × Fin m) ≃ (ι → Fin m) where
  toFun := fun z j => if h : j = i then z.2 else z.1 ⟨j, h⟩
  invFun := fun z => (fun j => z j, z i)
  left_inv := by
    rintro ⟨r, k⟩
    apply Prod.ext
    · funext j
      exact dif_neg j.2
    · exact dif_pos rfl
  right_inv := by
    intro z
    funext j
    by_cases h : j = i
    · subst j
      exact dif_pos rfl
    · exact dif_neg h

theorem split_sum {m : ℕ} (i : ι) (f : (ι → Fin m) → ZMod 2) :
    (∑ z : ι → Fin m, f z) = ∑ r : {j : ι // j ≠ i} → Fin m, ∑ k : Fin m,
      f (splitArray i (r, k)) := by
  calc
    _ = ∑ z : ({j : ι // j ≠ i} → Fin m) × Fin m, f (splitArray i z) :=
      ((splitArray i).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem telescope (f : ℕ → ZMod 2) (m : ℕ) :
    (∑ k : Fin m, (f (k.val + 1) + f k.val)) = f m + f 0 := by
  induction m with
  | zero => simp [add_self_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ k : Fin m, (f (k.val + 1) + f k.val)) +
      (f (m + 1) + f m) = f (m + 1) + f 0
    rw [ih]
    calc
      _ = (f (m + 1) + f 0) + (f m + f m) := by abel
      _ = _ := by rw [add_self_zero, add_zero]

theorem grid_face_sum {m : ℕ} (hm : (m : ZMod 2) = 1) (F : Form ι)
    (s : Finset ι) (x : Vertex ι) (i : ι) (hi : i ∈ s) :
    (∑ z : ι → Fin m, (F (s.erase i) (advance (node s x z) i) +
      F (s.erase i) (node s x z))) =
    gridSum m F (s.erase i) (shift x i m) + gridSum m F (s.erase i) x := by
  unfold gridSum
  rw [← Finset.sum_add_distrib, split_sum i, split_sum i]
  apply Finset.sum_congr rfl
  intro r _
  let line (k : ℕ) (j : ι) : ℕ :=
    if hj : j = i then x j + k else
      if j ∈ s then x j + (r ⟨j, hj⟩).val else x j
  have hNode (k : Fin m) : node s x (splitArray i (r, k)) = line k := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [node, splitArray, line, hi]
    · simp [node, splitArray, line, hj]
  have hAdvance (k : ℕ) : advance (line k) i = line (k + 1) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [advance, line, Nat.add_assoc]
    · simp [advance, line, hj]
  have hLow (k : Fin m) : node (s.erase i) x (splitArray i (r, k)) = line 0 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [node, line]
    · simp [node, splitArray, line, hj, Finset.mem_erase]
  have hHigh (k : Fin m) :
      node (s.erase i) (shift x i m) (splitArray i (r, k)) = line m := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [node, line, shift]
    · simp [node, splitArray, line, hj, Finset.mem_erase, shift]
  simp_rw [hNode, hAdvance, hLow, hHigh]
  rw [telescope (fun k => F (s.erase i) (line k)), Finset.sum_const]
  simp [nsmul_eq_mul, hm]

theorem gridStokes {m : ℕ} (hm : (m : ZMod 2) = 1) (F : Form ι)
    (s : Finset ι) (x : Vertex ι) :
    gridSum m (differential F) s x =
      ∑ i ∈ s, (gridSum m F (s.erase i) (shift x i m) + gridSum m F (s.erase i) x) := by
  unfold gridSum at ⊢
  unfold differential
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  exact grid_face_sum hm F s x i hi

end CubeGrid

namespace CubeGrid
variable {ι : Type} [DecidableEq ι]

def ValidBase (m : ℕ) (s : Finset ι) (x : Vertex ι) : Prop :=
  (∀ i ∈ s, x i = 0) ∧ (∀ i, x i ≤ m)

omit [DecidableEq ι] in
theorem ValidBase.mono {m : ℕ} {s t : Finset ι} {x : Vertex ι} (h : ValidBase m s x) (hst : t ⊆ s) :
    ValidBase m t x := ⟨fun i hi => h.1 i (hst hi), h.2⟩

theorem ValidBase.shift {m : ℕ} {s : Finset ι} {x : Vertex ι} (h : ValidBase m s x) {i : ι} (hi : i ∈ s) :
    ValidBase m (s.erase i) (shift x i m) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    simpa [CubeGrid.shift, hn] using h.1 j (Finset.mem_of_mem_erase hj)
  · intro j
    by_cases hn : j = i
    · subst j
      simp [CubeGrid.shift, h.1 i hi]
    · simpa [CubeGrid.shift, hn] using h.2 j

theorem atNode {m : ℕ} {s : Finset ι} {x : Vertex ι} (h : ValidBase m s x) (z : ι → Fin m) {y : Vertex ι}
    (hy : inCell s (node s x z) y) : ∀ j, y j ≤ m := by
  intro j
  by_cases hs : j ∈ s
  · have hxj := h.1 j hs
    rcases hy j with he | ⟨_, he⟩ <;> rw [he] <;> simp [node, hs, hxj]
  · rcases hy j with he | ⟨he, _⟩
    · rw [he]
      simpa [node, hs] using h.2 j
    · exact (hs he).elim

theorem outsideNode {m : ℕ} {s : Finset ι} {x : Vertex ι} {z : ι → Fin m} {y : Vertex ι}
    (hy : inCell s (node s x z) y) {i : ι} (hi : i ∉ s) : y i = x i := by
  rcases hy i with h | ⟨h, _⟩
  · simpa [node, hi] using h
  · exact (hi h).elim

theorem gridVolume [Fintype ι] [LinearOrder ι] (m : ℕ) (hm : (m : ZMod 2) = 1)
    (f : ι → Vertex ι → ZMod 2)
    (hBoundary : ∀ i x, (∀ j, x j ≤ m) →
      (x i = 0 → f i x = 0) ∧ (x i = m → f i x = 1))
    (axes : List ι) (hAxes : axes.Nodup) (x : Vertex ι)
    (hx : ValidBase m axes.toFinset x) :
    gridSum m (volume (axes.map f)) axes.toFinset x = 1 := by
  classical
  induction axes generalizing x with
  | nil => simp [gridSum, volume, nsmul_eq_mul, hm]
  | cons a axes ih =>
    let S := (a :: axes).toFinset
    let tail := volume (axes.map f)
    let F : Form ι := fun s y => f a y * tail s y
    have ha : a ∈ S := by simp [S]
    have ha' : a ∉ axes.toFinset := by simpa using (List.nodup_cons.mp hAxes).1
    have hErase : S.erase a = axes.toFinset := by
      simp [S, ha']
    have hX (i : ι) (hi : i ∈ S) : ValidBase m (S.erase i) x :=
      ValidBase.mono hx (Finset.erase_subset _ _)
    have hShift (i : ι) (hi : i ∈ S) : ValidBase m (S.erase i) (shift x i m) :=
      ValidBase.shift hx hi
    have hShiftAt (i : ι) (hi : i ∈ S) : shift x i m i = m := by
      simp [shift, hx.1 i hi]
    have hSide {i : ι} (hi : i ∈ S) (hn : i ≠ a) {v : Vertex ι}
        (hv : ValidBase m (S.erase i) v) (c : ZMod 2)
        (hc : ∀ y, (∀ j, y j ≤ m) → y i = v i → f i y = c) :
        gridSum m F (S.erase i) v = 0 := by
      have hiTail : i ∈ axes := by
        have hiList : i ∈ a :: axes := List.mem_toFinset.mp hi
        exact (List.mem_cons.mp hiList).resolve_left hn
      unfold gridSum
      apply Finset.sum_eq_zero
      intro z _
      have hZ := volume_zero_of_constant (axes.map f) (S.erase i) (node (S.erase i) v z)
        (f i) (List.mem_map_of_mem hiTail) c
        (fun y hy => hc y (atNode hv z hy) (outsideNode hy (Finset.notMem_erase _ _)))
      simp [F, tail, hZ]
    have hFace {v : Vertex ι} (hv : ValidBase m (S.erase a) v) (c : ZMod 2)
        (hc : ∀ y, (∀ j, y j ≤ m) → y a = v a → f a y = c) :
        gridSum m F (S.erase a) v = c * gridSum m tail (S.erase a) v := by
      unfold gridSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hy : inCell (S.erase a) (node (S.erase a) v z) (node (S.erase a) v z) :=
        fun i => Or.inl rfl
      simp only [F, hc _ (atNode hv z hy) (outsideNode hy (Finset.notMem_erase _ _))]
    change gridSum m (differential F) S x = 1
    rw [gridStokes hm, Finset.sum_eq_single a]
    · rw [hFace (hShift a ha) 1 (fun y hy hc => (hBoundary a y hy).2 (hc.trans (hShiftAt a ha))),
        hFace (hX a ha) 0 (fun y hy hc => (hBoundary a y hy).1 (hc.trans (hx.1 a ha))),
        one_mul, zero_mul, add_zero]
      simpa only [hErase, tail] using ih (List.nodup_cons.mp hAxes).2 _ (hErase ▸ hShift a ha)
    · intro i hi hn
      rw [hSide hi hn (hShift i hi) 1 (fun y hy hc => (hBoundary i y hy).2 (hc.trans (hShiftAt i hi))),
        hSide hi hn (hX i hi) 0 (fun y hy hc => (hBoundary i y hy).1 (hc.trans (hx.1 i hi))), add_zero]
    · exact fun h => (h ha).elim

end CubeGrid

open CubeGrid in
private lemma finiteCubeWalls (n : ℕ)
    (U V : Fin n → Set (Fin n → unitInterval))
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hDisj : ∀ i, Disjoint (U i) (V i))
    (h0 : ∀ i, {x | x i = 0} ⊆ U i) (h1 : ∀ i, {x | x i = 1} ⊆ V i) :
    (⋂ i, (U i ∪ V i)ᶜ).Nonempty := by
  classical
  by_contra hNo
  let cover (ib : Fin n × Bool) := if ib.2 then V ib.1 else U ib.1
  have hOpen (ib : Fin n × Bool) : IsOpen (cover ib) := by
    rcases ib with ⟨i, b⟩
    cases b <;> simp [cover, hU, hV]
  have hCov : (univ : Set (Fin n → unitInterval)) ⊆ ⋃ ib, cover ib := by
    intro x _
    by_contra hx
    apply hNo
    refine ⟨x, mem_iInter.mpr fun i => ?_⟩
    rintro (hu | hv)
    · exact hx (mem_iUnion.mpr ⟨(i, false), by simpa [cover] using hu⟩)
    · exact hx (mem_iUnion.mpr ⟨(i, true), by simpa [cover] using hv⟩)
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen hCov
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  let m := 2 * k + 1
  have hm : (m : ZMod 2) = 1 := by
    simp [m, (show (2 : ZMod 2) = 0 by decide)]
  have hmR : (0 : ℝ) < m := by
    exact_mod_cast (show 0 < m by omega)
  have hmδ : 1 / (m : ℝ) < δ := by
    apply (div_lt_iff₀ hmR).mpr
    have hk' := (div_lt_iff₀ hδ).mp hk
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
    nlinarith
  let point (x : Vertex (Fin n)) (i : Fin n) : unitInterval :=
    ⟨(min (x i) m : ℕ) / (m : ℝ),
      div_nonneg (Nat.cast_nonneg _) hmR.le,
      (div_le_iff₀ hmR).mpr (by
        simpa only [one_mul, Nat.cast_le] using (min_le_right (x i) m))⟩
  have hPoint (x : Vertex (Fin n)) (i : Fin n) (hx : x i ≤ m) :
      (point x i : ℝ) = (x i : ℝ) / m := by
    change (min (x i) m : ℕ) / (m : ℝ) = _
    rw [min_eq_left hx]
  let label (i : Fin n) (x : Vertex (Fin n)) : ZMod 2 :=
    if point x ∈ V i then 1 else 0
  have hBoundary (i : Fin n) (x : Vertex (Fin n)) (hx : ∀ j, x j ≤ m) :
      (x i = 0 → label i x = 0) ∧ (x i = m → label i x = 1) := by
    constructor
    · intro h
      have hp : point x i = 0 := Subtype.ext (by rw [hPoint x i (hx i), h]; simp)
      exact if_neg (disjoint_left.mp (hDisj i) (h0 i hp))
    · intro h
      have hp : point x i = 1 := Subtype.ext (by rw [hPoint x i (hx i), h]; simp [ne_of_gt hmR])
      exact if_pos (h1 i hp)
  let axes := (Finset.univ : Finset (Fin n)).toList
  have hAxes : axes.Nodup := Finset.nodup_toList _
  have hS : axes.toFinset = Finset.univ := Finset.toList_toFinset _
  have hBase : ValidBase m axes.toFinset (0 : Vertex (Fin n)) :=
    ⟨fun _ _ => rfl, fun _ => Nat.zero_le m⟩
  have hDist (z : Fin n → Fin m) (y : Vertex (Fin n))
      (hy : inCell axes.toFinset (node axes.toFinset 0 z) y) :
      dist (point y) (point (node axes.toFinset 0 z)) < δ := by
    let x := node axes.toFinset 0 z
    have hxSelf : inCell axes.toFinset x x := fun _ => Or.inl rfl
    have hxB := atNode hBase z hxSelf
    have hyB := atNode hBase z hy
    apply lt_of_le_of_lt _ hmδ
    apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))).mpr
    intro i
    change dist (point y i : ℝ) (point x i : ℝ) ≤ 1 / (m : ℝ)
    rw [hPoint y i (hyB i), hPoint x i (hxB i)]
    rcases hy i with hi | ⟨_, hi⟩
    · rw [hi, dist_self]
      positivity
    · change y i = x i + 1 at hi
      rw [hi, Nat.cast_add, Nat.cast_one, Real.dist_eq, add_div, add_sub_cancel_left,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
  have hZero : gridSum m (volume (axes.map label)) axes.toFinset 0 = 0 := by
    unfold gridSum
    apply Finset.sum_eq_zero
    intro z _
    let x := node axes.toFinset 0 z
    obtain ⟨⟨i,b⟩, hb⟩ := hLeb (point x) (mem_univ _)
    have hi : label i ∈ axes.map label := List.mem_map_of_mem (List.mem_toFinset.mp
      (hS.symm ▸ Finset.mem_univ i))
    cases b
    · apply volume_zero_of_constant _ _ _ _ hi 0
      intro y hy
      have hby : point y ∈ U i := by
        simpa [cover] using hb (hDist z y hy)
      exact if_neg (disjoint_left.mp (hDisj i) hby)
    · apply volume_zero_of_constant _ _ _ _ hi 1
      intro y hy
      have hby : point y ∈ V i := by
        simpa [cover] using hb (hDist z y hy)
      exact if_pos hby
  rw [gridVolume m hm label hBoundary axes hAxes 0 hBase] at hZero
  exact one_ne_zero hZero

private lemma cubeStrong : Strong (Set.univ : Set Cube) := by
  classical
  let A (i : ℕ) : Set Cube := (fun x => x i) ⁻¹' {0}
  let B (i : ℕ) : Set Cube := (fun x => x i) ⁻¹' {1}
  refine ⟨A, B, fun i => isClosed_singleton.preimage (continuous_apply i),
    fun i => isClosed_singleton.preimage (continuous_apply i), ?_, ?_⟩
  · intro i
    exact (disjoint_singleton.mpr (show (0 : unitInterval) ≠ 1 from zero_ne_one)).preimage _
  · intro p hp
    let C (n : ℕ) := ⋂ i : Fin n, (p i).wall
    have hC (n : ℕ) : IsClosed (C n) := isClosed_iInter fun _ => OpenPair.closedWall _
    have hFin (n : ℕ) : (C n).Nonempty := by
      let pad (x : Fin n → unitInterval) (i : ℕ) := if hi : i < n then x ⟨i, hi⟩ else 0
      have hPad : Continuous pad := by
        apply continuous_pi
        intro i
        by_cases hi : i < n
        · simpa only [pad, dif_pos hi] using continuous_apply (⟨i, hi⟩ : Fin n)
        · simpa only [pad, dif_neg hi] using
            (continuous_const : Continuous (fun _ : Fin n → unitInterval => (0 : unitInterval)))
      let U (i : Fin n) := pad ⁻¹' (p i).left
      let V (i : Fin n) := pad ⁻¹' (p i).right
      obtain ⟨x, hx⟩ :=
        finiteCubeWalls n U V (fun i => (p i).left.isOpen.preimage hPad)
          (fun i => (p i).right.isOpen.preimage hPad) (fun i => (p i).disjoint.preimage pad)
          (fun i y hy => (hp i).1 ⟨mem_univ _, by change pad y i = 0; simpa [pad, i.isLt] using hy⟩)
          (fun i y hy => (hp i).2 ⟨mem_univ _, by change pad y i = 1; simpa [pad, i.isLt] using hy⟩)
      exact ⟨pad x, mem_iInter.mpr fun i => mem_iInter.mp hx i⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n x hx => mem_iInter.mpr fun i => mem_iInter.mp hx i.castSucc)
      hFin (hC 0).isCompact hC
    exact ⟨x, mem_univ _, mem_iInter.mpr fun i =>
      mem_iInter.mp (mem_iInter.mp hx (i + 1)) (Fin.last i)⟩

-- Each countable array of open pairs has a sparse uncountable set in a
-- dedicated first-coordinate slice. No countable cover can realize the
-- same array of separations on that set.
private lemma sparseWitness :
    ∃ S : Set Cube,
      (∀ s, Dense (sectionValues S s)ᶜ) ∧
      ∀ p : ℕ → ℕ → OpenPair,
        ¬ ∃ T : ℕ → Set Cube, S ⊆ ⋃ n, T n ∧ ∀ n, Records (p n) (T n) := by
  classical
  obtain ⟨key, hKey, hDense⟩ := codePoints
  let q (p : CoverCode) (n i : ℕ) := pullbackPair (key p) (p n i)
  choose P hP hAgainst using fun p : CoverCode => witnessInCube cubeStrong (q p)
  let S : Set Cube := ⋃ p, prepend (key p) '' P p
  refine ⟨S, ?_, ?_⟩
  · intro s
    cases s with
    | nil =>
      apply hDense.mono
      rintro a ha ⟨z, hz, _, hza⟩
      obtain ⟨p, y, _, rfl⟩ := mem_iUnion.mp hz
      exact ha ⟨p, hza⟩
    | cons b s =>
      have locate {a : unitInterval} (ha : a ∈ sectionValues S (b :: s)) :
          ∃ p : CoverCode, key p = b ∧ a ∈ (fun x : Cube => x s.length) '' P p := by
        obtain ⟨z, hz, hzs, hza⟩ := ha
        obtain ⟨p, y, hy, rfl⟩ := mem_iUnion.mp hz
        have hk : key p = b := by
          have hh := congrArg List.head? hzs
          simpa [prepend] using hh
        exact ⟨p, hk, y, hy, hza⟩
      by_cases hb : ∃ p : CoverCode, key p = b
      · obtain ⟨p, hp⟩ := hb
        apply (hP p s.length).mono
        intro a ha hSection
        obtain ⟨r, hr, h⟩ := locate hSection
        have heq := hKey (hr.trans hp.symm)
        exact ha (heq ▸ h)
      · have hEmpty : sectionValues S (b :: s) = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr fun a ha =>
            let ⟨p, hp, _⟩ := locate ha
            hb ⟨p, hp⟩
        simp [hEmpty]
  · rintro p ⟨T, hT, hRec⟩
    let R (n : ℕ) := prepend (key p) ⁻¹' T n
    apply hAgainst p R (fun n => pullbackRecords (key p) (p n) (hRec n))
    intro y hy
    have hz : prepend (key p) y ∈ S := mem_iUnion.mpr ⟨p, y, hy, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hT hz)
    exact mem_iUnion.mpr ⟨n, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_427199.main := by
  classical
  obtain ⟨S, hDense, hS⟩ := sparseWitness
  refine ⟨fun s => (sectionValues S s)ᶜ, hDense, ?_⟩
  rintro ⟨T, hUnion, hTotal⟩
  choose p hp using fun n => existsRecords (T n) (hTotal n)
  exact hS p ⟨T, hUnion.symm ▸ subset_HD_sections S, hp⟩
