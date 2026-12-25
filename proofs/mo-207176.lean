import OMAStatements.S_mo_207176

open OMA.S_mo_207176

private lemma proMor_ext_rfl {C : SmallCat} {X Y : ProObj C}
    {phi : Y.idx.I → X.idx.I}
    {m1 m2 : ∀ j, C.Hom (X.obj (phi j)) (Y.obj j)}
    {c1 c2} (hm : ∀ j, m1 j = m2 j) :
    (ProMor.mk phi m1 c1 : ProMor X Y) = ProMor.mk phi m2 c2 := by
  have : m1 = m2 := funext hm
  subst this; rfl

/-! ### Section 1: Basic `ProRel` and `proComp` lemmas -/

private lemma proRel_refl {C : SmallCat} {X Y : ProObj C} (f : ProMor X Y) : ProRel f f :=
  fun j => ⟨f.phi j, X.idx.le_refl _, X.idx.le_refl _, rfl⟩

private lemma proRel_symm {C : SmallCat} {X Y : ProObj C} {f g : ProMor X Y}
    (h : ProRel f g) : ProRel g f := by
  intro j
  rcases h j with ⟨i, hf, hg, heq⟩
  exact ⟨i, hg, hf, heq.symm⟩

private lemma proRel_trans {C : SmallCat} {X Y : ProObj C} {f g h : ProMor X Y}
    (h1 : ProRel f g) (h2 : ProRel g h) : ProRel f h := by
  intro j
  rcases h1 j with ⟨i₁, hf₁, hg₁, heq₁⟩
  rcases h2 j with ⟨i₂, hg₂, hh₂, heq₂⟩
  rcases X.idx.directed i₁ i₂ with ⟨i, hmi₁, hmi₂⟩
  refine ⟨i, X.idx.le_trans hf₁ hmi₁, X.idx.le_trans hh₂ hmi₂, ?_⟩
  rw [← X.bond_trans hf₁ hmi₁, ← X.bond_trans hh₂ hmi₂, C.assoc, C.assoc, heq₁, ← heq₂]
  rw [← C.assoc, ← C.assoc, X.bond_trans hg₁ hmi₁, X.bond_trans hg₂ hmi₂]

private lemma proHom_exact {C : SmallCat} {X Y : ProObj C} {f g : ProMor X Y}
    (h : Quot.mk (@ProRel C X Y) f = Quot.mk (@ProRel C X Y) g) : ProRel f g := by
  have hP : Quot.lift (fun x => ProRel f x)
      (fun _ _ hr => propext ⟨fun h1 => proRel_trans h1 hr, fun h1 => proRel_trans h1 (proRel_symm hr)⟩)
      (Quot.mk (@ProRel C X Y) f) := proRel_refl f
  rw [h] at hP
  exact hP

private lemma proComp_mk {C : SmallCat} {X Y Z : ProObj C} (f : ProMor X Y) (g : ProMor Y Z) :
    proComp (Quot.mk (@ProRel C X Y) f) (Quot.mk (@ProRel C Y Z) g) =
      Quot.mk (@ProRel C X Z) (compProMor f g) := rfl

private lemma proComp_id_left {C : SmallCat} {X Y : ProObj C} (f : ProHom X Y) :
    proComp (Quot.mk (@ProRel C X X) (idProMor X)) f = f := by
  induction f using Quot.ind with
  | _ f =>
    apply Quot.sound
    intro j
    refine ⟨f.phi j, X.idx.le_refl _, X.idx.le_refl _, ?_⟩
    show C.comp (X.bond (X.idx.le_refl (f.phi j))) (C.comp (C.id (X.obj (f.phi j))) (f.mor j)) =
      C.comp (X.bond (X.idx.le_refl (f.phi j))) (f.mor j)
    rw [C.id_comp]

private lemma proComp_id_right {C : SmallCat} {X Y : ProObj C} (f : ProHom X Y) :
    proComp f (Quot.mk (@ProRel C Y Y) (idProMor Y)) = f := by
  induction f using Quot.ind with
  | _ f =>
    apply Quot.sound
    intro j
    refine ⟨f.phi j, X.idx.le_refl _, X.idx.le_refl _, ?_⟩
    show C.comp (X.bond (X.idx.le_refl (f.phi j))) (C.comp (f.mor j) (C.id (Y.obj j))) =
      C.comp (X.bond (X.idx.le_refl (f.phi j))) (f.mor j)
    rw [C.comp_id]

private lemma proComp_assoc {C : SmallCat} {W X Y Z : ProObj C}
    (f : ProHom W X) (g : ProHom X Y) (h : ProHom Y Z) :
    proComp (proComp f g) h = proComp f (proComp g h) := by
  induction f using Quot.ind with
  | _ f =>
    induction g using Quot.ind with
    | _ g =>
      induction h using Quot.ind with
      | _ h =>
        apply Quot.sound
        intro k
        refine ⟨f.phi (g.phi (h.phi k)), W.idx.le_refl _, W.idx.le_refl _, ?_⟩
        show C.comp (W.bond (W.idx.le_refl _))
            (C.comp (C.comp (f.mor (g.phi (h.phi k))) (g.mor (h.phi k))) (h.mor k)) =
          C.comp (W.bond (W.idx.le_refl _))
            (C.comp (f.mor (g.phi (h.phi k))) (C.comp (g.mor (h.phi k)) (h.mor k)))
        rw [C.assoc]

/-! ### Section 2: Part 1 — Continuity of Constant Expansions in `pro-C` -/

private lemma part1 (C : SmallCat) (X : ProObj C) :
    IsProLimit X.idx (fun i => constPro (X.obj i))
      (fun hij => constProHom (X.bond hij)) X (proCanonProj X) := by
  constructor
  · intro i j hij
    apply Quot.sound
    intro _
    refine ⟨j, X.idx.le_refl j, hij, ?_⟩
    show C.comp (X.bond (X.idx.le_refl j)) (C.comp (C.id (X.obj j)) (X.bond hij)) =
      C.comp (X.bond hij) (C.id (X.obj i))
    rw [X.bond_refl, C.id_comp, C.id_comp, C.comp_id]
  · intro Z cone hcone
    have hrep : ∀ i : X.idx.I, ∃ r : ProMor Z (constPro (X.obj i)),
        Quot.mk (@ProRel C Z (constPro (X.obj i))) r = cone i :=
      fun i => Quot.exists_rep (cone i)
    let r : ∀ i : X.idx.I, ProMor Z (constPro (X.obj i)) := fun i => Classical.choose (hrep i)
    have hr : ∀ i : X.idx.I, Quot.mk (@ProRel C Z (constPro (X.obj i))) (r i) = cone i :=
      fun i => Classical.choose_spec (hrep i)
    let uMor : ProMor Z X :=
      { phi := fun i => (r i).phi PUnit.unit
        mor := fun i => (r i).mor PUnit.unit
        coh := fun {i₁ i₂} hij => by
          have hcomp : proComp (cone i₂) (constProHom (X.bond hij)) = cone i₁ := hcone hij
          rw [← hr i₂, ← hr i₁] at hcomp
          have hrel := proHom_exact hcomp PUnit.unit
          rcases hrel with ⟨k, h₂, h₁, heq⟩
          exact ⟨k, h₁, h₂, heq⟩ }
    let u : ProHom Z X := Quot.mk (@ProRel C Z X) uMor
    refine ⟨u, ?_, ?_⟩
    · intro i
      rw [← hr i]
      apply Quot.sound
      intro _
      refine ⟨(r i).phi PUnit.unit, Z.idx.le_refl _, Z.idx.le_refl _, ?_⟩
      exact congrArg (C.comp _) (C.comp_id ((r i).mor PUnit.unit))
    · intro v hv
      induction v using Quot.ind with
      | _ vMor =>
        apply Quot.sound
        intro i
        have hvi := hv i
        rw [← hr i] at hvi
        rcases proHom_exact hvi PUnit.unit with ⟨k, hv1, hr1, heq⟩
        refine ⟨k, hv1, hr1, ?_⟩
        exact (congrArg (C.comp (Z.bond hv1)) (C.comp_id (vMor.mor i))).symm.trans heq

/-! ### Section 3: Part 2 — Countable Inverse Sequences of Towers in `pro-C` -/

private lemma towerBond_refl {C : SmallCat} (T : TowerObj C) (k : Nat) :
    towerBond T (Nat.le_refl k) = C.id (T.obj k) :=
  (towerToPro T).bond_refl k

private lemma towerBond_trans {C : SmallCat} (T : TowerObj C) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    C.comp (towerBond T hbc) (towerBond T hab) = towerBond T (Nat.le_trans hab hbc) :=
  (towerToPro T).bond_trans hab hbc

private lemma towerBond_step {C : SmallCat} (T : TowerObj C) {a b : Nat} (hab : a ≤ b) :
    towerBond T (Nat.le_succ_of_le hab) = C.comp (T.step b) (towerBond T hab) := by
  have hne : a ≠ b + 1 := by omega
  change (if heq : a = b + 1 then _ else
    C.comp (T.step b) (towerBond T (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ_of_le hab) heq)))) = _
  rw [dif_neg hne]

private def compRep {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) :
    ∀ {n m : Nat}, n ≤ m → ProMor (towerToPro (X m)) (towerToPro (X n))
  | _, 0, h =>
    (Nat.eq_zero_of_le_zero h).symm ▸ idProMor (towerToPro (X 0))
  | n, m + 1, h =>
    if heq : n = m + 1 then
      heq.symm ▸ idProMor (towerToPro (X (m + 1)))
    else
      compProMor (fRep m) (compRep X fRep (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

private lemma compRep_eq_seqProBond {C : SmallCat} (X : Nat → TowerObj C)
    (f : ∀ n : Nat, ProHom (towerToPro (X (n + 1))) (towerToPro (X n)))
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    (hfRep : ∀ n : Nat, Quot.mk (@ProRel C _ _) (fRep n) = f n) :
    ∀ {n m : Nat} (h : n ≤ m),
      Quot.mk (@ProRel C _ _) (compRep X fRep h) =
        seqProBond (fun k => towerToPro (X k)) f h := by
  intro n m h
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    rfl
  | succ m ih =>
    by_cases heq : n = m + 1
    · subst heq
      unfold compRep seqProBond
      rw [dif_pos rfl, dif_pos rfl]
    · unfold compRep seqProBond
      rw [dif_neg heq, dif_neg heq]
      have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [← proComp_mk, hfRep m, ih h']

private lemma compRep_refl {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (n : Nat) :
    compRep X fRep (Nat.le_refl n) = idProMor (towerToPro (X n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold compRep
    rw [dif_pos rfl]

private lemma compRep_succ {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m : Nat} (h : n ≤ m) :
    compRep X fRep (Nat.le_succ_of_le h) = compProMor (fRep m) (compRep X fRep h) := by
  have hne : n ≠ m + 1 := by omega
  change (if heq : n = m + 1 then _ else
    compProMor (fRep m) (compRep X fRep (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ_of_le h) heq)))) = _
  rw [dif_neg hne]

private lemma seqProBond_refl {C : SmallCat} (X : Nat → ProObj C)
    (f : ∀ n : Nat, ProHom (X (n + 1)) (X n)) (n : Nat) :
    seqProBond X f (Nat.le_refl n) = Quot.mk (@ProRel C (X n) (X n)) (idProMor (X n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold seqProBond
    rw [dif_pos rfl]

private lemma seqProBond_succ {C : SmallCat} (X : Nat → ProObj C)
    (f : ∀ n : Nat, ProHom (X (n + 1)) (X n)) {n m : Nat} (h : n ≤ m) :
    seqProBond X f (Nat.le_succ_of_le h) = proComp (f m) (seqProBond X f h) := by
  have hne : n ≠ m + 1 := by omega
  change (if heq : n = m + 1 then _ else
    proComp (f m) (seqProBond X f (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ_of_le h) heq)))) = _
  rw [dif_neg hne]

private lemma seqProBond_trans {C : SmallCat} (X : Nat → ProObj C)
    (f : ∀ n : Nat, ProHom (X (n + 1)) (X n)) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    proComp (seqProBond X f hbc) (seqProBond X f hab) =
      seqProBond X f (Nat.le_trans hab hbc) := by
  induction c with
  | zero =>
    have hb : b = 0 := Nat.eq_zero_of_le_zero hbc
    subst hb
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact proComp_id_left _
  | succ c ih =>
    by_cases hbcEq : b = c + 1
    · subst hbcEq
      rw [seqProBond_refl, proComp_id_left]
    · have hbc' : b ≤ c := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hbc hbcEq)
      rw [seqProBond_succ X f hbc', seqProBond_succ X f (Nat.le_trans hab hbc'),
        proComp_assoc, ih hbc']

/-- Finite maximum over `0, ..., n`. -/
private def natMaxUpTo (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | n + 1 => Nat.max (natMaxUpTo g n) (g (n + 1))

private lemma le_natMaxUpTo (g : Nat → Nat) : ∀ {n i : Nat}, i ≤ n → g i ≤ natMaxUpTo g n
  | 0, i, hi => by
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst this
    exact Nat.le_refl _
  | n + 1, i, hi => by
    by_cases heq : i = n + 1
    · subst heq
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_natMaxUpTo g (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi heq)))
        (Nat.le_max_left _ _)

private lemma part2 (C : SmallCat) (X : Nat → TowerObj C)
    (f : ∀ n : Nat, ProHom (towerToPro (X (n + 1))) (towerToPro (X n))) :
    ∃ (L : TowerObj C) (proj : ∀ n : Nat, ProHom (towerToPro L) (towerToPro (X n))),
      IsProLimit natDir (fun n => towerToPro (X n))
        (seqProBond (fun n => towerToPro (X n)) f) (towerToPro L) proj := by
  have hfEx : ∀ n : Nat, ∃ r : ProMor (towerToPro (X (n + 1))) (towerToPro (X n)),
      Quot.mk (@ProRel C _ _) r = f n := fun n => Quot.exists_rep (f n)
  let fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)) :=
    fun n => Classical.choose (hfEx n)
  have hfRep : ∀ n : Nat, Quot.mk (@ProRel C _ _) (fRep n) = f n :=
    fun n => Classical.choose_spec (hfEx n)
  -- Coherence witness for fRep m on a ≤ b
  let fCohIdx (m a b : Nat) : Nat :=
    if hab : a ≤ b then
      Classical.choose ((fRep m).coh hab)
    else 0
  -- Coherence witness for compRep (n ≤ m) on j₁ ≤ j₂
  let cCohIdx (n m j₁ j₂ : Nat) : Nat :=
    if hnm : n ≤ m then
      if hj : j₁ ≤ j₂ then
        Classical.choose ((compRep X fRep hnm).coh hj)
      else 0
    else 0
  -- Recursive diagonal index k : Nat → Nat
  let k : Nat → Nat := Nat.rec 0 (fun m prev =>
    let b1 := Nat.max (m + 1) ((fRep m).phi prev : Nat)
    let b2 := natMaxUpTo (fun a => fCohIdx m a prev) prev
    let b3 := natMaxUpTo (fun n =>
      natMaxUpTo (fun j =>
        if hnm : n ≤ m + 1 then ((compRep X fRep hnm).phi j : Nat) else 0) (m + 1)) (m + 1)
    let b4 := natMaxUpTo (fun n =>
      natMaxUpTo (fun j₁ =>
        natMaxUpTo (fun j₂ => cCohIdx n (m + 1) j₁ j₂) (m + 1)) (m + 1)) (m + 1)
    Nat.max (Nat.max b1 b2) (Nat.max b3 b4))
  have hk_ge_self : ∀ m : Nat, m ≤ k m := by
    intro m
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m =>
      exact Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hk_ge_phi : ∀ m : Nat, Nat.le ((fRep m).phi (k m)) (k (m + 1)) := by
    intro m
    exact Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hk_ge_fCoh : ∀ m a : Nat, a ≤ k m → fCohIdx m a (k m) ≤ k (m + 1) := by
    intro m a ha
    have hle := le_natMaxUpTo (fun a => fCohIdx m a (k m)) ha
    exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hk_ge_compPhi : ∀ {n m : Nat} (hnm : n ≤ m) (j : Nat), j ≤ m →
      Nat.le ((compRep X fRep hnm).phi j) (k m) := by
    intro n m hnm j hj
    cases m with
    | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hn; subst hj0
      exact Nat.le_refl 0
    | succ m =>
      let g : Nat → Nat := fun j =>
        if h : n ≤ m + 1 then (compRep X fRep h).phi j else (0 : Nat)
      have h1 : g j ≤ natMaxUpTo g (m + 1) := le_natMaxUpTo g hj
      have hd : g j = (compRep X fRep hnm).phi j := dif_pos hnm
      have h1' : Nat.le ((compRep X fRep hnm).phi j) (natMaxUpTo g (m + 1)) := hd ▸ h1
      have h2 := le_natMaxUpTo (fun n =>
        natMaxUpTo (fun j =>
          if h : n ≤ m + 1 then ((compRep X fRep h).phi j : Nat) else (0 : Nat)) (m + 1)) hnm
      exact Nat.le_trans (Nat.le_trans h1' h2)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hk_ge_cCoh : ∀ {n m : Nat} (hnm : n ≤ m + 1) {j₁ j₂ : Nat} (hj : j₁ ≤ j₂),
      j₂ ≤ m + 1 → cCohIdx n (m + 1) j₁ j₂ ≤ k (m + 1) := by
    intro n m hnm j₁ j₂ hj hj₂
    have hj₁ : j₁ ≤ m + 1 := Nat.le_trans hj hj₂
    have h1 := le_natMaxUpTo (fun j₂ => cCohIdx n (m + 1) j₁ j₂) hj₂
    have h2 := le_natMaxUpTo (fun j₁ => natMaxUpTo (fun j₂ => cCohIdx n (m + 1) j₁ j₂) (m + 1)) hj₁
    have h3 := le_natMaxUpTo (fun n => natMaxUpTo (fun j₁ =>
      natMaxUpTo (fun j₂ => cCohIdx n (m + 1) j₁ j₂) (m + 1)) (m + 1)) hnm
    exact Nat.le_trans (Nat.le_trans h1 (Nat.le_trans h2 h3))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  -- Wait: for m = 0 we don't need hk_ge_cCoh, so let's only state it for m + 1!
  -- Define the limit tower L
  let L : TowerObj C :=
    { obj := fun m => (X m).obj (k m)
      step := fun m => C.comp (towerBond (X (m + 1)) (hk_ge_phi m)) ((fRep m).mor (k m)) }
  -- Key one-step compatibility lemma
  have hstep_compat : ∀ {m : Nat} {a : Nat} (ha : a ≤ k m),
      C.comp (L.step m) (towerBond (X m) ha) =
        C.comp (towerBond (X (m + 1)) (Nat.le_trans (by
          have hspec := Classical.choose_spec ((fRep m).coh ha)
          rcases hspec with ⟨h1, _, _⟩
          exact h1) (by
          have hle := hk_ge_fCoh m a ha
          unfold fCohIdx at hle
          rw [dif_pos ha] at hle
          exact hle))) ((fRep m).mor a) := by
    intro m a ha
    have hspec := Classical.choose_spec ((fRep m).coh ha)
    rcases hspec with ⟨h1, h2, heq⟩
    have hle : Nat.le (Classical.choose ((fRep m).coh ha)) (k (m + 1)) := by
      have h := hk_ge_fCoh m a ha
      unfold fCohIdx at h
      rw [dif_pos ha] at h
      exact h
    have hbond2 : towerBond (X (m + 1)) (hk_ge_phi m) =
        C.comp (towerBond (X (m + 1)) hle) (towerBond (X (m + 1)) h2) :=
      (towerBond_trans (X (m + 1)) h2 hle).symm
    have s1 : C.comp (L.step m) (towerBond (X m) ha) =
        C.comp (towerBond (X (m + 1)) (hk_ge_phi m))
          (C.comp ((fRep m).mor (k m)) (towerBond (X m) ha)) := C.assoc _ _ _
    have s2 : C.comp (towerBond (X (m + 1)) (hk_ge_phi m))
          (C.comp ((fRep m).mor (k m)) (towerBond (X m) ha)) =
        C.comp (towerBond (X (m + 1)) hle)
          (C.comp (towerBond (X (m + 1)) h2)
            (C.comp ((fRep m).mor (k m)) (towerBond (X m) ha))) :=
      (congrArg (fun u => C.comp u _) hbond2).trans (C.assoc _ _ _)
    have s3 : C.comp (towerBond (X (m + 1)) hle)
          (C.comp (towerBond (X (m + 1)) h2)
            (C.comp ((fRep m).mor (k m)) (towerBond (X m) ha))) =
        C.comp (towerBond (X (m + 1)) (Nat.le_trans h1 hle)) ((fRep m).mor a) :=
      ((congrArg (C.comp (towerBond (X (m + 1)) hle)) heq).trans (C.assoc _ _ _).symm).trans
        (congrArg (fun u => C.comp u _) (towerBond_trans (X (m + 1)) h1 hle))
    exact s1.trans (s2.trans s3)
  -- Iterated compatibility for compRep
  have hL_compRep : ∀ {n m₁ m₂ : Nat} (hnm : n ≤ m₁) (hm : m₁ ≤ m₂) (j : Nat)
      (hphi₁ : Nat.le ((compRep X fRep hnm).phi j) (k m₁)),
      ∃ hphi₂ : Nat.le ((compRep X fRep (Nat.le_trans hnm hm)).phi j) (k m₂),
        C.comp (towerBond L hm)
          (C.comp (towerBond (X m₁) hphi₁) ((compRep X fRep hnm).mor j)) =
        C.comp (towerBond (X m₂) hphi₂)
          ((compRep X fRep (Nat.le_trans hnm hm)).mor j) := by
    intro n m₁ m₂ hnm hm j hphi₁
    induction m₂ with
    | zero =>
      have hm1 : m₁ = 0 := Nat.eq_zero_of_le_zero hm
      subst hm1
      refine ⟨hphi₁, ?_⟩
      rw [towerBond_refl, C.id_comp]
    | succ m₂ ih =>
      by_cases heq : m₁ = m₂ + 1
      · subst heq
        refine ⟨hphi₁, ?_⟩
        rw [towerBond_refl, C.id_comp]
      · have hm' : m₁ ≤ m₂ := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm heq)
        rcases ih hm' with ⟨hphi', heq'⟩
        have hstep := hstep_compat hphi'
        have hphi2 : Nat.le ((compRep X fRep (Nat.le_trans hnm hm)).phi j) (k (m₂ + 1)) := by
          rw [compRep_succ X fRep (Nat.le_trans hnm hm')]
          change Nat.le ((fRep m₂).phi ((compRep X fRep (Nat.le_trans hnm hm')).phi j)) (k (m₂ + 1))
          have hspec := Classical.choose_spec ((fRep m₂).coh hphi')
          rcases hspec with ⟨h1, _, _⟩
          have haux : ∀ (a : Nat) (ha : a ≤ k m₂),
              Nat.le (Classical.choose ((fRep m₂).coh ha)) (k (m₂ + 1)) := by
            intro a ha
            have h := hk_ge_fCoh m₂ a ha
            unfold fCohIdx at h
            rw [dif_pos ha] at h
            exact h
          exact Nat.le_trans h1 (haux _ hphi')
        refine ⟨hphi2, ?_⟩
        have hcr := compRep_succ X fRep (Nat.le_trans hnm hm')
        revert hphi2
        rw [hcr]
        intro hphi2
        let rhs1 := C.comp (towerBond (X m₁) hphi₁) ((compRep X fRep hnm).mor j)
        have s1 := (congrArg (fun u => C.comp u rhs1) (towerBond_step L hm')).trans (C.assoc _ _ _)
        have s2 := (congrArg (C.comp (L.step m₂)) heq').trans (C.assoc _ _ _).symm
        have s3 := (congrArg (fun u => C.comp u ((compRep X fRep (Nat.le_trans hnm hm')).mor j)) hstep).trans (C.assoc _ _ _)
        exact s1.trans (s2.trans s3)
  -- Define projections projRep n : ProMor (towerToPro L) (towerToPro (X n))
  let projPhi (n j : Nat) : Nat :=
    @ite Nat (j ≤ k n) (Nat.decLe j (k n)) n (Nat.max n j)
  have hproj_ge_n : ∀ n j : Nat, n ≤ projPhi n j := by
    intro n j
    dsimp only [projPhi]
    cases Nat.decLe j (k n) with
    | isTrue hjk => rw [if_pos hjk]; exact Nat.le_refl n
    | isFalse hjk => rw [if_neg hjk]; exact Nat.le_max_left n j
  have hproj_phi_le : ∀ n j : Nat,
      Nat.le ((compRep X fRep (hproj_ge_n n j)).phi j) (k (projPhi n j)) := by
    intro n j
    cases Nat.decLe j (k n) with
    | isTrue hjk =>
      have hpm : projPhi n j = n := by dsimp only [projPhi]; rw [if_pos hjk]
      have hge := hproj_ge_n n j
      have haux : ∀ (m' : Nat) (h : m' = n) (hge' : n ≤ m'),
          Nat.le ((compRep X fRep hge').phi j) (k m') := by
        intro m' h hge'
        subst h
        rw [compRep_refl]
        exact hjk
      exact haux (projPhi n j) hpm hge
    | isFalse hjk =>
      have hpm : projPhi n j = Nat.max n j := by dsimp only [projPhi]; rw [if_neg hjk]
      exact hk_ge_compPhi (hproj_ge_n n j) j (by rw [hpm]; exact Nat.le_max_right n j)
  let projRep (n : Nat) : ProMor (towerToPro L) (towerToPro (X n)) :=
    { phi := projPhi n
      mor := fun j =>
        C.comp (towerBond (X (projPhi n j)) (hproj_phi_le n j))
          ((compRep X fRep (hproj_ge_n n j)).mor j)
      coh := fun {j₁ j₂} hj => by
        have hcoh : ∀ (j₁ j₂ : Nat) (hj : j₁ ≤ j₂),
            ∃ (m : Nat) (hm₁ : projPhi n j₁ ≤ m) (hm₂ : projPhi n j₂ ≤ m),
              C.comp (towerBond L hm₂)
                (C.comp (C.comp (towerBond (X (projPhi n j₂)) (hproj_phi_le n j₂))
                  ((compRep X fRep (hproj_ge_n n j₂)).mor j₂)) (towerBond (X n) hj)) =
              C.comp (towerBond L hm₁)
                (C.comp (towerBond (X (projPhi n j₁)) (hproj_phi_le n j₁))
                  ((compRep X fRep (hproj_ge_n n j₁)).mor j₁)) := by
          intro j₁ j₂ hj
          let m₁ := projPhi n j₁
          let m₂ := projPhi n j₂
          let m' := Nat.max (Nat.max m₁ m₂) j₂
          let m := m' + 1
          have hm₁ : m₁ ≤ m := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
          have hm₂ : m₂ ≤ m := Nat.le_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
          have hj₂m : j₂ ≤ m := Nat.le_succ_of_le (Nat.le_max_right _ _)
          refine ⟨m, hm₁, hm₂, ?_⟩
          rcases hL_compRep (hproj_ge_n n j₁) hm₁ j₁ (hproj_phi_le n j₁) with ⟨hphi₁', heq₁⟩
          rcases hL_compRep (hproj_ge_n n j₂) hm₂ j₂ (hproj_phi_le n j₂) with ⟨hphi₂', heq₂⟩
          have hnm : n ≤ m := Nat.le_trans (hproj_ge_n n j₁) hm₁
          have hspec := Classical.choose_spec ((compRep X fRep hnm).coh hj)
          rcases hspec with ⟨hc1, hc2, hceq⟩
          have hcle : Nat.le (Classical.choose ((compRep X fRep hnm).coh hj)) (k m) := by
            have h := hk_ge_cCoh hnm hj hj₂m
            unfold cCohIdx at h
            rw [dif_pos hnm, dif_pos hj] at h
            exact h
          have hb2 : towerBond (X m) hphi₂' =
              C.comp (towerBond (X m) hcle) (towerBond (X m) hc2) :=
            (towerBond_trans (X m) hc2 hcle).symm
          have hb1 : towerBond (X m) hphi₁' =
              C.comp (towerBond (X m) hcle) (towerBond (X m) hc1) :=
            (towerBond_trans (X m) hc1 hcle).symm
          have s1 := ((C.assoc (towerBond L hm₂) _ (towerBond (X n) hj)).symm.trans
            (congrArg (fun u => C.comp u (towerBond (X n) hj)) heq₂)).trans (C.assoc _ _ _)
          have s2 := (congrArg (fun u => C.comp u (C.comp ((compRep X fRep hnm).mor j₂) (towerBond (X n) hj))) hb2).trans (C.assoc _ _ _)
          have s3 := congrArg (C.comp (towerBond (X m) hcle)) hceq
          have s4 := (C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u ((compRep X fRep hnm).mor j₁)) hb1.symm)
          exact s1.trans (s2.trans (s3.trans (s4.trans heq₁.symm)))
        exact hcoh j₁ j₂ hj }
  let proj (n : Nat) : ProHom (towerToPro L) (towerToPro (X n)) :=
    Quot.mk (@ProRel C _ _) (projRep n)
  refine ⟨L, proj, ?_, ?_⟩
  · -- Cone compatibility: proComp (proj n₂) (seqProBond h) = proj n₁
    intro n₁ n₂ h
    have hstep : ∀ n : Nat, proComp (proj (n + 1)) (f n) = proj n := by
      intro n
      rw [← hfRep n]
      apply Quot.sound
      intro j
      let m₁ := projPhi (n + 1) ((fRep n).phi j)
      let m₂ := projPhi n j
      let m := Nat.max m₁ m₂
      have hm₁ : m₁ ≤ m := Nat.le_max_left _ _
      have hm₂ : m₂ ≤ m := Nat.le_max_right _ _
      refine ⟨m, hm₁, hm₂, ?_⟩
      rcases hL_compRep (hproj_ge_n (n + 1) ((fRep n).phi j)) hm₁ ((fRep n).phi j)
        (hproj_phi_le (n + 1) ((fRep n).phi j)) with ⟨hphi₁', heq₁⟩
      rcases hL_compRep (hproj_ge_n n j) hm₂ j (hproj_phi_le n j) with ⟨hphi₂', heq₂⟩
      change C.comp (towerBond L hm₁)
          (C.comp (C.comp (towerBond (X m₁) (hproj_phi_le (n + 1) ((fRep n).phi j)))
            ((compRep X fRep (hproj_ge_n (n + 1) ((fRep n).phi j))).mor ((fRep n).phi j)))
            ((fRep n).mor j)) =
        C.comp (towerBond L hm₂)
          (C.comp (towerBond (X m₂) (hproj_phi_le n j))
            ((compRep X fRep (hproj_ge_n n j)).mor j))
      rw [← C.assoc, heq₁, heq₂]
      refine (C.assoc _ _ _).trans ?_
      -- Now both sides are compRep (n ≤ m) at j!
      -- Wait: compRep (n ≤ m) is left-nested fRep (m-1) ∘ ... ∘ fRep n,
      -- and compProMor (compRep (n+1 ≤ m)) (fRep n) has the EXACT SAME phi and mor!
      have hassoc : ∀ {a b : Nat} (hab : a + 1 ≤ b) (x : Nat)
          (h1 : Nat.le ((compRep X fRep hab).phi ((fRep a).phi x)) (k b))
          (h2 : Nat.le ((compRep X fRep (Nat.le_of_succ_le hab)).phi x) (k b)),
          C.comp (towerBond (X b) h1)
            (C.comp ((compRep X fRep hab).mor ((fRep a).phi x)) ((fRep a).mor x)) =
          C.comp (towerBond (X b) h2)
            ((compRep X fRep (Nat.le_of_succ_le hab)).mor x) := by
        intro a b hab x
        induction b with
        | zero => omega
        | succ b ih =>
          by_cases heq : a + 1 = b + 1
          · have hab0 : a = b := by omega
            subst hab0
            intro h1 h2
            have hc1 : compRep X fRep hab = idProMor (towerToPro (X (a + 1))) :=
              compRep_refl X fRep (a + 1)
            have hc2 : compRep X fRep (Nat.le_of_succ_le hab) =
                compProMor (fRep a) (idProMor (towerToPro (X a))) := by
              rw [compRep_succ X fRep (Nat.le_refl a), compRep_refl]
            revert h1 h2
            rw [hc1, hc2]
            intro h1 h2
            exact congrArg (C.comp (towerBond (X (a + 1)) h1)) ((C.id_comp _).trans (C.comp_id _).symm)
          · have hab' : a + 1 ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab heq)
            intro h1 h2
            have hc1 : compRep X fRep hab = compProMor (fRep b) (compRep X fRep hab') :=
              compRep_succ X fRep hab'
            have hc2 : compRep X fRep (Nat.le_of_succ_le hab) =
                compProMor (fRep b) (compRep X fRep (Nat.le_of_succ_le hab')) :=
              compRep_succ X fRep (Nat.le_of_succ_le hab')
            revert h1 h2
            rw [hc1, hc2]
            intro h1 h2
            -- Both sides are compProMor (fRep b) (...)
            -- Wait: we only need phi equality + mor equality via compProMor_assoc!
            have hcomp_eq : ∀ {c : Nat} (hab : a + 1 ≤ c),
                compRep X fRep (Nat.le_of_succ_le hab) =
                  compProMor (compRep X fRep hab) (fRep a) := by
              intro c hab
              induction c with
              | zero => omega
              | succ c ihc =>
                by_cases hcc : a + 1 = c + 1
                · have hca : a = c := by omega
                  subst hca
                  rw [compRep_refl, compRep_succ X fRep (Nat.le_refl a), compRep_refl]
                  exact proMor_ext_rfl fun y => (C.comp_id _).trans (C.id_comp _).symm
                · have hcc' : a + 1 ≤ c := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab hcc)
                  rw [compRep_succ X fRep (Nat.le_of_succ_le hcc'), compRep_succ X fRep hcc', ihc hcc']
                  exact proMor_ext_rfl fun y => (C.assoc _ _ _).symm
            have hce := hcomp_eq hab'
            revert h1 h2
            rw [hce]
            intro h1 h2
            exact congrArg (C.comp (towerBond (X (b + 1)) h1)) (C.assoc _ _ _)
      exact hassoc (Nat.le_trans (hproj_ge_n (n + 1) ((fRep n).phi j)) hm₁) j hphi₁' hphi₂'
    have hcone_all : ∀ {a b : Nat} (hab : a ≤ b),
        proComp (proj b) (seqProBond (fun n => towerToPro (X n)) f hab) = proj a := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha
        exact proComp_id_right _
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq
          rw [seqProBond_refl, proComp_id_right]
        · have hab' : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab heq)
          rw [seqProBond_succ (fun n => towerToPro (X n)) f hab', ← proComp_assoc, hstep b, ih hab']
    exact hcone_all h
  · -- Universal property of L
    intro Z cone hcone
    have hcEx : ∀ n : Nat, ∃ r : ProMor Z (towerToPro (X n)),
        Quot.mk (@ProRel C _ _) r = cone n := fun n => Quot.exists_rep (cone n)
    let cRep : ∀ n : Nat, ProMor Z (towerToPro (X n)) := fun n => Classical.choose (hcEx n)
    have hcRep : ∀ n : Nat, Quot.mk (@ProRel C _ _) (cRep n) = cone n :=
      fun n => Classical.choose_spec (hcEx n)
    have hcone_step : ∀ n : Nat,
        ProRel (compProMor (cRep (n + 1)) (fRep n)) (cRep n) := by
      intro n
      have h1 := hcone (Nat.le_succ n)
      dsimp only at h1
      rw [seqProBond_succ (fun k => towerToPro (X k)) f (Nat.le_refl n),
        seqProBond_refl, proComp_id_right] at h1
      rw [← hcRep (n + 1), ← hcRep n, ← hfRep n, proComp_mk] at h1
      exact proHom_exact h1
    have hu_step : ∀ m : Nat,
        ∃ (i : Z.idx.I) (h₁ : Z.idx.le ((cRep m).phi (k m)) i)
          (h₂ : Z.idx.le ((cRep (m + 1)).phi (k (m + 1))) i),
          C.comp (Z.bond h₂) (C.comp ((cRep (m + 1)).mor (k (m + 1))) (L.step m)) =
            C.comp (Z.bond h₁) ((cRep m).mor (k m)) := by
      intro m
      rcases (cRep (m + 1)).coh (hk_ge_phi m) with ⟨i₁, h1a, h1b, heq1⟩
      rcases hcone_step m (k m) with ⟨i₂, h2a, h2b, heq2⟩
      rcases Z.idx.directed i₁ i₂ with ⟨i, hmi₁, hmi₂⟩
      refine ⟨i, Z.idx.le_trans h2b hmi₂, Z.idx.le_trans h1b hmi₁, ?_⟩
      have s1 : C.comp (Z.bond (Z.idx.le_trans h1b hmi₁))
            (C.comp ((cRep (m + 1)).mor (k (m + 1))) (L.step m)) =
          C.comp (C.comp (Z.bond hmi₁) (Z.bond h1b))
            (C.comp ((cRep (m + 1)).mor (k (m + 1)))
              (C.comp (towerBond (X (m + 1)) (hk_ge_phi m)) ((fRep m).mor (k m)))) :=
        congrArg (fun u => C.comp u _) (Z.bond_trans h1b hmi₁).symm
      have s2 : C.comp (C.comp (Z.bond hmi₁) (Z.bond h1b))
            (C.comp ((cRep (m + 1)).mor (k (m + 1)))
              (C.comp (towerBond (X (m + 1)) (hk_ge_phi m)) ((fRep m).mor (k m)))) =
          C.comp (Z.bond hmi₁)
            (C.comp (C.comp (Z.bond h1b)
              (C.comp ((cRep (m + 1)).mor (k (m + 1))) (towerBond (X (m + 1)) (hk_ge_phi m))))
              ((fRep m).mor (k m))) :=
        (C.assoc _ _ _).trans (congrArg (C.comp _)
          ((congrArg (C.comp _) (C.assoc _ _ _).symm).trans (C.assoc _ _ _).symm))
      have s3 : C.comp (Z.bond hmi₁)
            (C.comp (C.comp (Z.bond h1b)
              (C.comp ((cRep (m + 1)).mor (k (m + 1))) (towerBond (X (m + 1)) (hk_ge_phi m))))
              ((fRep m).mor (k m))) =
          C.comp (Z.bond hmi₁)
            (C.comp (C.comp (Z.bond h1a) ((cRep (m + 1)).mor ((fRep m).phi (k m))))
              ((fRep m).mor (k m))) :=
        congrArg (fun u => C.comp (Z.bond hmi₁) (C.comp u _)) heq1
      have s4 : C.comp (Z.bond hmi₁)
            (C.comp (C.comp (Z.bond h1a) ((cRep (m + 1)).mor ((fRep m).phi (k m))))
              ((fRep m).mor (k m))) =
          C.comp (Z.bond (Z.idx.le_trans h1a hmi₁))
            ((compProMor (cRep (m + 1)) (fRep m)).mor (k m)) :=
        ((congrArg (C.comp _) (C.assoc _ _ _)).trans (C.assoc _ _ _).symm).trans
          (congrArg (fun u => C.comp u _) (Z.bond_trans h1a hmi₁))
      have s5 : C.comp (Z.bond (Z.idx.le_trans h2a hmi₂))
            ((compProMor (cRep (m + 1)) (fRep m)).mor (k m)) =
          C.comp (Z.bond (Z.idx.le_trans h2b hmi₂)) ((cRep m).mor (k m)) :=
        ((congrArg (fun u => C.comp u _) (Z.bond_trans h2a hmi₂).symm).trans (C.assoc _ _ _)).trans
          ((congrArg (C.comp _) heq2).trans
            ((C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u _) (Z.bond_trans h2b hmi₂))))
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    have hu_coh : ∀ {m₁ m₂ : Nat} (hm : m₁ ≤ m₂),
        ∃ (i : Z.idx.I) (h₁ : Z.idx.le ((cRep m₁).phi (k m₁)) i)
          (h₂ : Z.idx.le ((cRep m₂).phi (k m₂)) i),
          C.comp (Z.bond h₂) (C.comp ((cRep m₂).mor (k m₂)) (towerBond L hm)) =
            C.comp (Z.bond h₁) ((cRep m₁).mor (k m₁)) := by
      intro m₁ m₂ hm
      induction m₂ with
      | zero =>
        have hm1 : m₁ = 0 := Nat.eq_zero_of_le_zero hm
        subst hm1
        refine ⟨(cRep 0).phi (k 0), Z.idx.le_refl _, Z.idx.le_refl _, ?_⟩
        exact congrArg (C.comp _) ((congrArg (C.comp _) (towerBond_refl L 0)).trans (C.comp_id _))
      | succ m₂ ih =>
        by_cases heq : m₁ = m₂ + 1
        · subst heq
          refine ⟨(cRep (m₂ + 1)).phi (k (m₂ + 1)), Z.idx.le_refl _, Z.idx.le_refl _, ?_⟩
          exact congrArg (C.comp _) ((congrArg (C.comp _) (towerBond_refl L (m₂ + 1))).trans (C.comp_id _))
        · have hm' : m₁ ≤ m₂ := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm heq)
          rcases ih hm' with ⟨i₁, h1a, h1b, heq1⟩
          rcases hu_step m₂ with ⟨i₂, h2a, h2b, heq2⟩
          rcases Z.idx.directed i₁ i₂ with ⟨i, hmi₁, hmi₂⟩
          refine ⟨i, Z.idx.le_trans h1a hmi₁, Z.idx.le_trans h2b hmi₂, ?_⟩
          have s1 : C.comp (Z.bond (Z.idx.le_trans h2b hmi₂))
                (C.comp ((cRep (m₂ + 1)).mor (k (m₂ + 1))) (towerBond L hm)) =
              C.comp (Z.bond (Z.idx.le_trans h2b hmi₂))
                (C.comp ((cRep (m₂ + 1)).mor (k (m₂ + 1))) (C.comp (L.step m₂) (towerBond L hm'))) :=
            congrArg (fun u => C.comp _ (C.comp _ u)) (towerBond_step L hm')
          have s2 : C.comp (Z.bond (Z.idx.le_trans h2b hmi₂))
                (C.comp ((cRep (m₂ + 1)).mor (k (m₂ + 1))) (C.comp (L.step m₂) (towerBond L hm'))) =
              C.comp (Z.bond hmi₂)
                (C.comp (C.comp (Z.bond h2b)
                  (C.comp ((cRep (m₂ + 1)).mor (k (m₂ + 1))) (L.step m₂))) (towerBond L hm')) :=
            ((congrArg (fun u => C.comp u _) (Z.bond_trans h2b hmi₂).symm).trans (C.assoc _ _ _)).trans
              (congrArg (C.comp _) ((congrArg (C.comp _) (C.assoc _ _ _).symm).trans (C.assoc _ _ _).symm))
          have s3 : C.comp (Z.bond hmi₂)
                (C.comp (C.comp (Z.bond h2b)
                  (C.comp ((cRep (m₂ + 1)).mor (k (m₂ + 1))) (L.step m₂))) (towerBond L hm')) =
              C.comp (Z.bond (Z.idx.le_trans h2a hmi₂))
                (C.comp ((cRep m₂).mor (k m₂)) (towerBond L hm')) :=
            ((congrArg (fun u => C.comp (Z.bond hmi₂) (C.comp u _)) heq2).trans
              ((congrArg (C.comp _) (C.assoc _ _ _)).trans (C.assoc _ _ _).symm)).trans
              (congrArg (fun u => C.comp u _) (Z.bond_trans h2a hmi₂))
          have s4 : C.comp (Z.bond (Z.idx.le_trans h1b hmi₁))
                (C.comp ((cRep m₂).mor (k m₂)) (towerBond L hm')) =
              C.comp (Z.bond (Z.idx.le_trans h1a hmi₁)) ((cRep m₁).mor (k m₁)) :=
            ((congrArg (fun u => C.comp u _) (Z.bond_trans h1b hmi₁).symm).trans (C.assoc _ _ _)).trans
              ((congrArg (C.comp (Z.bond hmi₁)) heq1).trans
                ((C.assoc _ _ _).symm.trans (congrArg (fun u => C.comp u _) (Z.bond_trans h1a hmi₁))))
          exact s1.trans (s2.trans (s3.trans s4))
    let uMor : ProMor Z (towerToPro L) :=
      { phi := fun m => (cRep m).phi (k m)
        mor := fun m => (cRep m).mor (k m)
        coh := fun hm => hu_coh hm }
    let u : ProHom Z (towerToPro L) := Quot.mk (@ProRel C _ _) uMor
    refine ⟨u, ?_, ?_⟩
    · intro n
      have hu_proj : ∀ n : Nat, proComp u (proj n) = cone n := by
        intro n
        rw [← hcRep n]
        apply Quot.sound
        intro j
        let m := projPhi n j
        have hnm : Nat.le n m := hproj_ge_n n j
        have hphi : Nat.le ((compRep X fRep hnm).phi j) (k m) := hproj_phi_le n j
        rcases (cRep m).coh hphi with ⟨i₁, h1a, h1b, heq1⟩
        have hcm : ProRel (compProMor (cRep m) (compRep X fRep hnm)) (cRep n) := by
          have h1 := hcone hnm
          dsimp only at h1
          rw [← hcRep m, ← hcRep n, ← compRep_eq_seqProBond X f fRep hfRep hnm, proComp_mk] at h1
          exact proHom_exact h1
        rcases hcm j with ⟨i₂, h2a, h2b, heq2⟩
        rcases Z.idx.directed i₁ i₂ with ⟨i, hmi₁, hmi₂⟩
        refine ⟨i, Z.idx.le_trans h1b hmi₁, Z.idx.le_trans h2b hmi₂, ?_⟩
        calc C.comp (Z.bond (Z.idx.le_trans h1b hmi₁))
              (C.comp ((cRep m).mor (k m))
                (C.comp (towerBond (X m) hphi) ((compRep X fRep hnm).mor j)))
            = C.comp (C.comp (Z.bond hmi₁) (Z.bond h1b))
                (C.comp ((cRep m).mor (k m))
                  (C.comp (towerBond (X m) hphi) ((compRep X fRep hnm).mor j))) :=
              congrArg (fun u => C.comp u _) (Z.bond_trans h1b hmi₁).symm
          _ = C.comp (Z.bond hmi₁)
                (C.comp (Z.bond h1b)
                  (C.comp ((cRep m).mor (k m))
                    (C.comp (towerBond (X m) hphi) ((compRep X fRep hnm).mor j)))) :=
              C.assoc _ _ _
          _ = C.comp (Z.bond hmi₁)
                (C.comp (C.comp (Z.bond h1b)
                  (C.comp ((cRep m).mor (k m)) (towerBond (X m) hphi)))
                  ((compRep X fRep hnm).mor j)) :=
              congrArg (C.comp _) ((congrArg (C.comp _) (C.assoc _ _ _).symm).trans (C.assoc _ _ _).symm)
          _ = C.comp (Z.bond hmi₁)
                (C.comp (C.comp (Z.bond h1a) ((cRep m).mor ((compRep X fRep hnm).phi j)))
                  ((compRep X fRep hnm).mor j)) :=
              congrArg (fun u => C.comp (Z.bond hmi₁) (C.comp u _)) heq1
          _ = C.comp (Z.bond hmi₁)
                (C.comp (Z.bond h1a)
                  (C.comp ((cRep m).mor ((compRep X fRep hnm).phi j)) ((compRep X fRep hnm).mor j))) :=
              congrArg (C.comp _) (C.assoc _ _ _)
          _ = C.comp (C.comp (Z.bond hmi₁) (Z.bond h1a))
                ((compProMor (cRep m) (compRep X fRep hnm)).mor j) :=
              (C.assoc _ _ _).symm
          _ = C.comp (Z.bond (Z.idx.le_trans h1a hmi₁))
                ((compProMor (cRep m) (compRep X fRep hnm)).mor j) :=
              congrArg (fun u => C.comp u _) (Z.bond_trans h1a hmi₁)
          _ = C.comp (C.comp (Z.bond hmi₂) (Z.bond h2a))
                ((compProMor (cRep m) (compRep X fRep hnm)).mor j) :=
              congrArg (fun u => C.comp u _) (Z.bond_trans h2a hmi₂).symm
          _ = C.comp (Z.bond hmi₂)
                (C.comp (Z.bond h2a) ((compProMor (cRep m) (compRep X fRep hnm)).mor j)) :=
              C.assoc _ _ _
          _ = C.comp (Z.bond hmi₂) (C.comp (Z.bond h2b) ((cRep n).mor j)) :=
              congrArg (C.comp _) heq2
          _ = C.comp (C.comp (Z.bond hmi₂) (Z.bond h2b)) ((cRep n).mor j) :=
              (C.assoc _ _ _).symm
          _ = C.comp (Z.bond (Z.idx.le_trans h2b hmi₂)) ((cRep n).mor j) :=
              congrArg (fun u => C.comp u _) (Z.bond_trans h2b hmi₂)
      exact hu_proj n
    · intro v hv
      induction v using Quot.ind with
      | _ vMor =>
        apply Quot.sound
        intro m
        have huniq_m : ∀ m : Nat,
            ∃ (i : Z.idx.I) (hv1 : Z.idx.le (vMor.phi m) i) (hu1 : Z.idx.le (uMor.phi m) i),
              C.comp (Z.bond hv1) (vMor.mor m) = C.comp (Z.bond hu1) (uMor.mor m) := by
          intro m
          have hvm := hv m
          rw [← hcRep m] at hvm
          rcases proHom_exact hvm (k m) with ⟨i, hv1, hc1, heq⟩
          have hpm : projPhi m (k m) = m := if_pos (Nat.le_refl (k m))
          have haux : ∀ (m' : Nat) (hpm : m' = m) (hge : m ≤ m')
              (hle : Nat.le ((compRep X fRep hge).phi (k m)) (k m'))
              (hv1 : Z.idx.le (vMor.phi m') i),
              C.comp (Z.bond hv1)
                  (C.comp (vMor.mor m')
                    (C.comp (towerBond (X m') hle) ((compRep X fRep hge).mor (k m)))) =
                C.comp (Z.bond hc1) ((cRep m).mor (k m)) →
              ∃ (i : Z.idx.I) (hv1 : Z.idx.le (vMor.phi m) i) (hu1 : Z.idx.le (uMor.phi m) i),
                C.comp (Z.bond hv1) (vMor.mor m) = C.comp (Z.bond hu1) (uMor.mor m) := by
            intro m' hpm hge hle hv1' heq'
            subst hpm
            have hcr : compRep X fRep hge = idProMor (towerToPro (X m')) := compRep_refl X fRep m'
            revert hle heq'
            rw [hcr]
            intro hle heq'
            have hid : C.comp (towerBond (X m') hle) ((idProMor (towerToPro (X m'))).mor (k m')) =
                C.id ((X m').obj (k m')) := by
              change C.comp (towerBond (X m') (Nat.le_refl (k m'))) (C.id ((X m').obj (k m'))) = _
              rw [towerBond_refl, C.id_comp]
            have heq'' : C.comp (Z.bond hv1') (vMor.mor m') =
                C.comp (Z.bond hc1) ((cRep m').mor (k m')) :=
              (congrArg (C.comp (Z.bond hv1'))
                ((C.comp_id (vMor.mor m')).symm.trans (congrArg (C.comp (vMor.mor m')) hid.symm))).trans heq'
            exact ⟨i, hv1', hc1, heq''⟩
          exact haux (projPhi m (k m)) hpm (hproj_ge_n m (k m)) (hproj_phi_le m (k m)) hv1 heq
        exact huniq_m m

/-! ### Section 4: Part 3 — Continuity vs. Completeness Separation -/

private def unitCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def boolAndCat : SmallCat where
  Obj := PUnit
  Hom _ _ := Bool
  id _ := true
  comp a b := a && b
  id_comp a := Bool.true_and a
  comp_id a := Bool.and_true a
  assoc a b c := Bool.and_assoc a b c

private def unitToBoolFunctor : Functor unitCat boolAndCat where
  obj x := x
  map _ := true
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma part3 :
    ((∀ (K S : SmallCat) (F : Functor K S),
        IsInvLimitComplete K → IsContinuousFunctor F →
        ∀ D : ProObj K, ∃ (L : S.Obj) (proj : ∀ i : D.idx.I, S.Hom L ((mapProObj F D).obj i)),
          IsCatInvLimit (mapProObj F D) L proj) ∧
      (∃ (K S : SmallCat) (F : Functor K S),
        (∀ x₁ x₂ : K.Obj, F.obj x₁ = F.obj x₂ → x₁ = x₂) ∧
        (∀ y : S.Obj, ∃ x : K.Obj, F.obj x = y) ∧
        IsInvLimitComplete K ∧
        IsContinuousFunctor F ∧
        ¬ IsInvLimitComplete S)) := by
  constructor
  · intro K S F hK hF D
    rcases hK D with ⟨L, proj, hL⟩
    exact ⟨F.obj L, fun i => F.map (proj i), hF D L proj hL⟩
  · refine ⟨unitCat, boolAndCat, unitToBoolFunctor, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; exact h
    · intro y; exact ⟨y, rfl⟩
    · intro D
      exact ⟨PUnit.unit, fun _ => PUnit.unit,
        fun _ => rfl, fun _ _ _ => ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩⟩
    · intro D L proj _
      refine ⟨fun _ => rfl, fun Z cone hcone => ?_⟩
      rcases D.idx.nonempty with ⟨i₀⟩
      refine ⟨cone i₀, ?_, ?_⟩
      · intro i
        rcases D.idx.directed i₀ i with ⟨k, h0, hi⟩
        have h1 : (cone k && true) = cone i₀ := hcone h0
        have h2 : (cone k && true) = cone i := hcone hi
        have e1 : cone k = cone i₀ := (Bool.and_true (cone k)).symm.trans h1
        have e2 : cone k = cone i := (Bool.and_true (cone k)).symm.trans h2
        exact (Bool.and_true (cone i₀)).trans (e1.symm.trans e2)
      · intro v hv
        have h0 : (v && true) = cone i₀ := hv i₀
        exact (Bool.and_true v).symm.trans h0
    · intro hcomp
      let T : TowerObj boolAndCat :=
        { obj := fun _ => PUnit.unit
          step := fun _ => false }
      rcases hcomp (towerToPro T) with ⟨_, proj, hproj_cone, hproj_univ⟩
      have hproj_false : ∀ n : Nat, proj n = false := by
        intro n
        have h := hproj_cone (show (towerToPro T).idx.le n (n + 1) from Nat.le_succ n)
        have hstep : (towerToPro T).bond (show (towerToPro T).idx.le n (n + 1) from Nat.le_succ n) = false := by
          change towerBond T (Nat.le_succ n) = false
          rw [towerBond_step T (Nat.le_refl n), towerBond_refl]
          rfl
        rw [hstep] at h
        exact ((Bool.and_false (proj (n + 1))).symm.trans h).symm
      rcases hproj_univ PUnit.unit (fun _ => false)
        (fun {_ _} hij => Bool.false_and ((towerToPro T).bond hij)) with ⟨u, _, huniq⟩
      have ht : true = u := huniq true (fun n => by
        change (true && proj n) = false
        rw [hproj_false n]; rfl)
      have hf : false = u := huniq false (fun n => by
        change (false && proj n) = false
        rw [hproj_false n]; rfl)
      have htf : true = false := ht.trans hf.symm
      exact Bool.noConfusion htf

/-! ### Section 5: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_207176.main :=
  ⟨part1, part2, part3⟩
