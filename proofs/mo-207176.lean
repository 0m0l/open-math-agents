import OMAStatements.S_mo_207176
import Mathlib.Init

/-!
# Proof of `mo-207176`: Inverse Limits in Shape Theory

We prove the three pillars of `mo-207176` in three self-contained parts:
1. **Continuity of Constant Expansions in `pro-C`**: Every pro-object `X` is the inverse
   limit of `i ↦ constPro (X.obj i)` in `pro-C`.
2. **Countable Completeness (Mardešić-Segal Diagonalization)**: Every `Nat`-indexed inverse
   sequence of `Nat`-towers in `pro-C` with arbitrary pro-morphisms admits an inverse limit
   tower in `pro-C`.
3. **Continuity vs. Completeness Separation**: Continuous functors preserve liftable limits,
   yet we exhibit an explicit 2-object category `K` (complete for all directed inverse systems)
   and a bijective-on-objects continuous functor `F : K → S` into a 2-object category `S`
   whose idempotent `Nat`-sequence has no inverse limit.
-/

namespace OMA.P_mo_207176

open OMA.S_mo_207176

/-! ### Part 0: Equivalence Relation & Algebraic Laws in `pro-C` -/

private theorem proRel_refl {C : SmallCat} {X Y : ProObj C} (f : ProMor X Y) :
    ProRel f f :=
  fun j => ⟨f.phi j, X.idx.le_refl (f.phi j), X.idx.le_refl (f.phi j), rfl⟩

private theorem proRel_symm {C : SmallCat} {X Y : ProObj C} {f g : ProMor X Y}
    (h : ProRel f g) : ProRel g f := by
  intro j
  rcases h j with ⟨i, hf, hg, heq⟩
  exact ⟨i, hg, hf, heq.symm⟩

private theorem proRel_trans {C : SmallCat} {X Y : ProObj C} {f g h : ProMor X Y}
    (hfg : ProRel f g) (hgh : ProRel g h) : ProRel f h := by
  intro j
  rcases hfg j with ⟨i₁, hf₁, hg₁, heq₁⟩
  rcases hgh j with ⟨i₂, hg₂, hh₂, heq₂⟩
  rcases X.idx.directed i₁ i₂ with ⟨i, hi₁, hi₂⟩
  refine ⟨i, X.idx.le_trans hf₁ hi₁, X.idx.le_trans hh₂ hi₂, ?_⟩
  calc
    C.comp (X.bond (X.idx.le_trans hf₁ hi₁)) (f.mor j)
        = C.comp (X.bond hi₁) (C.comp (X.bond hf₁) (f.mor j)) := by
          rw [← X.bond_trans hf₁ hi₁, C.assoc]
    _ = C.comp (X.bond hi₁) (C.comp (X.bond hg₁) (g.mor j)) := by rw [heq₁]
    _ = C.comp (X.bond (X.idx.le_trans hg₁ hi₁)) (g.mor j) := by
          rw [← C.assoc, X.bond_trans hg₁ hi₁]
    _ = C.comp (X.bond (X.idx.le_trans hg₂ hi₂)) (g.mor j) := rfl
    _ = C.comp (X.bond hi₂) (C.comp (X.bond hg₂) (g.mor j)) := by
          rw [← X.bond_trans hg₂ hi₂, C.assoc]
    _ = C.comp (X.bond hi₂) (C.comp (X.bond hh₂) (h.mor j)) := by rw [heq₂]
    _ = C.comp (X.bond (X.idx.le_trans hh₂ hi₂)) (h.mor j) := by
          rw [← C.assoc, X.bond_trans hh₂ hi₂]

private theorem proHom_eq_iff {C : SmallCat} {X Y : ProObj C} {f g : ProMor X Y} :
    Quot.mk (@ProRel C X Y) f = Quot.mk (@ProRel C X Y) g ↔ ProRel f g := by
  constructor
  · intro h
    let P : ProHom X Y → Prop :=
      Quot.lift (fun x => ProRel f x) (fun _ _ hab =>
        propext ⟨fun hfa => proRel_trans hfa hab, fun hfb => proRel_trans hfb (proRel_symm hab)⟩)
    have hPf : P (Quot.mk (@ProRel C X Y) f) := proRel_refl f
    rw [h] at hPf
    exact hPf
  · exact Quot.sound

private theorem proMor_eq {C : SmallCat} {X Y : ProObj C} {f g : ProMor X Y}
    (hphi : f.phi = g.phi)
    (hmor : ∀ j, hphi ▸ f.mor j = g.mor j) : f = g := by
  cases f
  cases g
  simp only at hphi
  subst hphi
  congr
  funext j
  exact hmor j

private theorem compProMor_id_left {C : SmallCat} {X Y : ProObj C} (f : ProMor X Y) :
    compProMor (idProMor X) f = f :=
  @proMor_eq C X Y (compProMor (idProMor X) f) f rfl (fun j => C.id_comp (f.mor j))

private theorem compProMor_id_right {C : SmallCat} {X Y : ProObj C} (f : ProMor X Y) :
    compProMor f (idProMor Y) = f :=
  @proMor_eq C X Y (compProMor f (idProMor Y)) f rfl (fun j => C.comp_id (f.mor j))

private theorem compProMor_assoc {C : SmallCat} {W X Y Z : ProObj C}
    (f : ProMor W X) (g : ProMor X Y) (h : ProMor Y Z) :
    compProMor (compProMor f g) h = compProMor f (compProMor g h) :=
  @proMor_eq C W Z (compProMor (compProMor f g) h) (compProMor f (compProMor g h)) rfl
    (fun k => C.assoc (f.mor (g.phi (h.phi k))) (g.mor (h.phi k)) (h.mor k))

private theorem proComp_id_right {C : SmallCat} {X Y : ProObj C} (f : ProHom X Y) :
    proComp f (Quot.mk (@ProRel C Y Y) (idProMor Y)) = f := by
  induction f using Quot.ind with
  | _ f =>
    change Quot.mk (@ProRel C X Y) (compProMor f (idProMor Y)) = Quot.mk _ f
    rw [compProMor_id_right]

private theorem proComp_assoc {C : SmallCat} {W X Y Z : ProObj C}
    (f : ProHom W X) (g : ProHom X Y) (h : ProHom Y Z) :
    proComp (proComp f g) h = proComp f (proComp g h) := by
  induction f using Quot.ind with
  | _ f =>
    induction g using Quot.ind with
    | _ g =>
      induction h using Quot.ind with
      | _ h =>
        change Quot.mk (@ProRel C W Z) (compProMor (compProMor f g) h) =
          Quot.mk (@ProRel C W Z) (compProMor f (compProMor g h))
        rw [compProMor_assoc]

/-! ### Part 1: Continuity of Constant Expansions in `pro-C` -/

private def constProMor {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) :
    ProMor (constPro x) (constPro y) where
  phi _ := PUnit.unit
  mor _ := f
  coh _ := ⟨PUnit.unit, trivial, trivial, by
    show C.comp (C.id x) (C.comp f (C.id y)) = C.comp (C.id x) f
    rw [C.comp_id]⟩

private def proCanonProjMor {C : SmallCat} (X : ProObj C) (i : X.idx.I) :
    ProMor X (constPro (X.obj i)) where
  phi _ := i
  mor _ := C.id (X.obj i)
  coh _ := ⟨i, X.idx.le_refl i, X.idx.le_refl i, by
    show C.comp (X.bond (X.idx.le_refl i)) (C.comp (C.id (X.obj i)) (C.id (X.obj i))) =
      C.comp (X.bond (X.idx.le_refl i)) (C.id (X.obj i))
    rw [C.comp_id]⟩

private theorem pillar1_const_expansion (C : SmallCat) (X : ProObj C) :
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
    let c : ∀ i : X.idx.I, ProMor Z (constPro (X.obj i)) :=
      fun i => Classical.choose (Quot.exists_rep (cone i))
    have hc : ∀ i : X.idx.I, Quot.mk (@ProRel C Z (constPro (X.obj i))) (c i) = cone i :=
      fun i => Classical.choose_spec (Quot.exists_rep (cone i))
    let uMor : ProMor Z X :=
      { phi := fun i => (c i).phi PUnit.unit
        mor := fun i => (c i).mor PUnit.unit
        coh := by
          intro i₁ i₂ hij
          have hrel : ProRel (compProMor (c i₂) (constProMor (X.bond hij))) (c i₁) := by
            rw [← proHom_eq_iff]
            change proComp (Quot.mk _ (c i₂)) (constProHom (X.bond hij)) = Quot.mk _ (c i₁)
            rw [hc i₂, hc i₁, hcone hij]
          rcases hrel PUnit.unit with ⟨k, h₂, h₁, heq⟩
          exact ⟨k, h₁, h₂, heq⟩ }
    refine ⟨Quot.mk (@ProRel C Z X) uMor, ?_, ?_⟩
    · intro i
      rw [← hc i]
      apply Quot.sound
      intro u
      cases u
      refine ⟨uMor.phi i, Z.idx.le_refl (uMor.phi i), Z.idx.le_refl (uMor.phi i), ?_⟩
      exact congrArg (C.comp (Z.bond (Z.idx.le_refl (uMor.phi i))))
        (C.comp_id ((c i).mor PUnit.unit))
    · intro v hv
      induction v using Quot.ind with
      | _ vMor =>
        apply Quot.sound
        intro i
        have hvi : ProRel (compProMor vMor (proCanonProjMor X i)) (c i) := by
          rw [← proHom_eq_iff]
          change proComp (Quot.mk _ vMor) (proCanonProj X i) = Quot.mk _ (c i)
          rw [hc i, hv i]
        rcases hvi PUnit.unit with ⟨k, h₁, h₂, heq⟩
        have h₁' : Z.idx.le (vMor.phi i) k := h₁
        have h₂' : Z.idx.le (uMor.phi i) k := h₂
        refine ⟨k, h₁', h₂', ?_⟩
        have heq' : C.comp (Z.bond h₁') (C.comp (vMor.mor i) (C.id (X.obj i))) =
            C.comp (Z.bond h₂') (uMor.mor i) := heq
        rw [C.comp_id (vMor.mor i)] at heq'
        exact heq'

/-! ### Part 2: Countable Completeness of `Nat`-Towers in `pro-C` -/

/-- Index map of a tower pro-morphism typed explicitly as `Nat → Nat`. -/
private def phiNat {C : SmallCat} {T₁ T₂ : TowerObj C}
    (g : ProMor (towerToPro T₁) (towerToPro T₂)) (k : Nat) : Nat :=
  g.phi k

/-- Morphism component of a tower pro-morphism typed explicitly in `T₁.obj`/`T₂.obj`. -/
private def morNat {C : SmallCat} {T₁ T₂ : TowerObj C}
    (g : ProMor (towerToPro T₁) (towerToPro T₂)) (k : Nat) :
    C.Hom (T₁.obj (phiNat g k)) (T₂.obj k) :=
  g.mor k

/-- Index map of `ProMor Z (towerToPro T)` typed explicitly on `Nat`. -/
private def phiFromPro {C : SmallCat} {Z : ProObj C} {T : TowerObj C}
    (g : ProMor Z (towerToPro T)) (k : Nat) : Z.idx.I :=
  g.phi k

/-- Morphism component of `ProMor Z (towerToPro T)` typed explicitly in `T.obj`. -/
private def morFromPro {C : SmallCat} {Z : ProObj C} {T : TowerObj C}
    (g : ProMor Z (towerToPro T)) (k : Nat) : C.Hom (Z.obj (phiFromPro g k)) (T.obj k) :=
  g.mor k

/-- Chosen coherence witness of a tower pro-morphism typed explicitly as `Nat`. -/
private noncomputable def cohNat {C : SmallCat} {T₁ T₂ : TowerObj C}
    (g : ProMor (towerToPro T₁) (towerToPro T₂)) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) : Nat :=
  Classical.choose (g.coh hk)

private theorem towerBond_refl_eq {C : SmallCat} (T : TowerObj C) (k : Nat) :
    towerBond T (Nat.le_refl k) = C.id (T.obj k) :=
  (towerToPro T).bond_refl k

private theorem towerBond_trans_eq {C : SmallCat} (T : TowerObj C)
    {k₁ k₂ k₃ : Nat} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃) :
    C.comp (towerBond T h₂) (towerBond T h₁) = towerBond T (Nat.le_trans h₁ h₂) :=
  (towerToPro T).bond_trans h₁ h₂

private theorem towerBond_step_eq {C : SmallCat} (T : TowerObj C) (k : Nat) :
    towerBond T (Nat.le_succ k) = T.step k := by
  have hne : k ≠ k + 1 := by omega
  change (if heq : k = k + 1 then _ else
    C.comp (T.step k) (towerBond T (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ k) heq)))) = _
  rw [dif_neg hne, towerBond_refl_eq, C.comp_id]

private theorem towerBond_le_step {C : SmallCat} (T : TowerObj C)
    {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    towerBond T (Nat.le_succ_of_le h) = C.comp (T.step k₂) (towerBond T h) := by
  rw [← towerBond_step_eq T k₂, towerBond_trans_eq]

private theorem towerBond_comp_proMor_eq {C : SmallCat} {T₁ T₂ : TowerObj C}
    {g₁ g₂ : ProMor (towerToPro T₁) (towerToPro T₂)} (hg : g₁ = g₂)
    {k R : Nat} (h₁ : phiNat g₁ k ≤ R) (h₂ : phiNat g₂ k ≤ R) :
    C.comp (towerBond T₁ h₁) (morNat g₁ k) = C.comp (towerBond T₁ h₂) (morNat g₂ k) := by
  subst hg
  rfl

private theorem proMor_tower_coh_of_le {C : SmallCat} {T₁ T₂ : TowerObj C}
    (g : ProMor (towerToPro T₁) (towerToPro T₂))
    {k₁ k₂ R : Nat} (hk : k₁ ≤ k₂)
    (hR : cohNat g hk ≤ R)
    (h₁ : phiNat g k₁ ≤ R) (h₂ : phiNat g k₂ ≤ R) :
    C.comp (towerBond T₁ h₂) (C.comp (morNat g k₂) (towerBond T₂ hk)) =
      C.comp (towerBond T₁ h₁) (morNat g k₁) := by
  rcases Classical.choose_spec (g.coh hk) with ⟨hr₁, hr₂, heq⟩
  have hr₁' : phiNat g k₁ ≤ cohNat g hk := hr₁
  have hr₂' : phiNat g k₂ ≤ cohNat g hk := hr₂
  have heq' : C.comp (towerBond T₁ hr₂') (C.comp (morNat g k₂) (towerBond T₂ hk)) =
      C.comp (towerBond T₁ hr₁') (morNat g k₁) := heq
  have hL : C.comp (towerBond T₁ h₂) (C.comp (morNat g k₂) (towerBond T₂ hk)) =
      C.comp (towerBond T₁ hR) (C.comp (towerBond T₁ hr₂') (C.comp (morNat g k₂) (towerBond T₂ hk))) := by
    rw [← C.assoc (towerBond T₁ hR), towerBond_trans_eq T₁ hr₂' hR]
  have hR' : C.comp (towerBond T₁ hR) (C.comp (towerBond T₁ hr₁') (morNat g k₁)) =
      C.comp (towerBond T₁ h₁) (morNat g k₁) := by
    rw [← C.assoc, towerBond_trans_eq T₁ hr₁' hR]
  rw [hL, heq', hR']

private theorem seqProBond_refl {C : SmallCat} (X : Nat → ProObj C)
    (f : ∀ n : Nat, ProHom (X (n + 1)) (X n)) (n : Nat) :
    seqProBond X f (Nat.le_refl n) = Quot.mk (@ProRel C (X n) (X n)) (idProMor (X n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold seqProBond
    rw [dif_pos rfl]

private theorem seqProBond_le_step {C : SmallCat} (X : Nat → ProObj C)
    (f : ∀ n : Nat, ProHom (X (n + 1)) (X n)) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    seqProBond X f (Nat.le_succ_of_le h) = proComp (f n₂) (seqProBond X f h) := by
  have hne : n₁ ≠ n₂ + 1 := by omega
  change (if heq : n₁ = n₂ + 1 then _ else
    proComp (f n₂) (seqProBond X f (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ_of_le h) heq)))) = _
  rw [dif_neg hne]

/-- Iterated representative of `seqProBond` along a sequence of tower pro-morphisms. -/
private def seqMor {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) :
    ∀ {n₁ n₂ : Nat}, n₁ ≤ n₂ → ProMor (towerToPro (X n₂)) (towerToPro (X n₁))
  | _, 0, h =>
    (Nat.eq_zero_of_le_zero h).symm ▸ idProMor (towerToPro (X 0))
  | n₁, n₂ + 1, h =>
    if heq : n₁ = n₂ + 1 then
      heq.symm ▸ idProMor (towerToPro (X (n₂ + 1)))
    else
      compProMor (fRep n₂) (seqMor X fRep (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

private theorem seqMor_refl {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (n : Nat) :
    seqMor X fRep (Nat.le_refl n) = idProMor (towerToPro (X n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold seqMor
    rw [dif_pos rfl]

private theorem seqMor_step {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    seqMor X fRep (Nat.le_succ_of_le h) = compProMor (fRep n₂) (seqMor X fRep h) := by
  have hne : n₁ ≠ n₂ + 1 := by omega
  change (if heq : n₁ = n₂ + 1 then _ else
    compProMor (fRep n₂) (seqMor X fRep (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_succ_of_le h) heq)))) = _
  rw [dif_neg hne]

private theorem seqMor_comp_fRep {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m : Nat} (h : n + 1 ≤ m) :
    compProMor (seqMor X fRep h) (fRep n) = seqMor X fRep (Nat.le_of_succ_le h) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hEq : n + 1 = m + 1
    · have hnm : n = m := by omega
      subst hnm
      rw [seqMor_refl, compProMor_id_left, seqMor_step X fRep (Nat.le_refl n),
        seqMor_refl, compProMor_id_right]
    · have h' : n + 1 ≤ m := by omega
      rw [seqMor_step X fRep h', compProMor_assoc, ih h', seqMor_step X fRep (Nat.le_of_succ_le h')]

private theorem seqMor_mk {C : SmallCat} (X : Nat → TowerObj C)
    (f : ∀ n : Nat, ProHom (towerToPro (X (n + 1))) (towerToPro (X n)))
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    (hfRep : ∀ n, Quot.mk (@ProRel C (towerToPro (X (n + 1))) (towerToPro (X n))) (fRep n) = f n)
    {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    Quot.mk (@ProRel C (towerToPro (X n₂)) (towerToPro (X n₁))) (seqMor X fRep h) =
      seqProBond (fun n => towerToPro (X n)) f h := by
  induction n₂ with
  | zero =>
    have hn₁ : n₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hn₁
    rfl
  | succ n₂ ih =>
    by_cases heq : n₁ = n₂ + 1
    · subst heq
      rw [seqMor_refl, seqProBond_refl]
    · have h' : n₁ ≤ n₂ := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      rw [seqMor_step X fRep h', seqProBond_le_step (fun n => towerToPro (X n)) f h']
      change proComp (Quot.mk _ (fRep n₂)) (Quot.mk _ (seqMor X fRep h')) = _
      rw [hfRep n₂, ih h']

/-- Finite maximum `max_{i ≤ n} f i`. -/
private def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => Nat.max (maxBelow f n) (f (n + 1))

private theorem le_maxBelow (f : Nat → Nat) : ∀ {n i : Nat}, i ≤ n → f i ≤ maxBelow f n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    exact Nat.le_refl (f 0)
  | succ n ih =>
    intro i hi
    by_cases heq : i = n + 1
    · subst heq
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Base index bound at level `m` (independent of `α`). -/
private noncomputable def diagBaseBound {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (m : Nat) : Nat :=
  Nat.max m
    (Nat.max
      (maxBelow (fun n =>
        if hnm : n ≤ m then
          maxBelow (fun k => phiNat (seqMor X fRep hnm) k) m
        else 0) m)
      (maxBelow (fun n =>
        if hnm : n ≤ m then
          maxBelow (fun k₁ =>
            maxBelow (fun k₂ =>
              if hk : k₁ ≤ k₂ then cohNat (seqMor X fRep hnm) hk else 0) m) m
        else 0) m))

/-- Step index bound at level `m + 1` given the prefix `prev : Nat → Nat` of `α`. -/
private noncomputable def diagNextBound {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    (m : Nat) (prev : Nat → Nat) : Nat :=
  Nat.max (diagBaseBound X fRep (m + 1))
    (Nat.max (phiNat (fRep m) (prev m))
      (Nat.max
        (maxBelow (fun n =>
          if hnm : n ≤ m then
            maxBelow (fun k =>
              if hphi : phiNat (seqMor X fRep hnm) k ≤ prev m then
                cohNat (fRep m) hphi
              else 0) m
          else 0) m)
        (Nat.max
          (maxBelow (fun n =>
            if hnm : n ≤ m then
              phiNat (seqMor X fRep (Nat.le_succ_of_le hnm)) (prev n)
            else 0) m)
          (maxBelow (fun n =>
            if hnm : n ≤ m then
              if hphi : phiNat (seqMor X fRep hnm) (prev n) ≤ prev m then
                cohNat (fRep m) hphi
              else 0
            else 0) m))))

/-- Prefix-stable recursive table for the diagonal index sequence `α`. -/
private noncomputable def diagAlphaFn {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) :
    Nat → Nat → Nat
  | 0, _ => diagBaseBound X fRep 0
  | m + 1, i => if i ≤ m then diagAlphaFn X fRep m i else diagNextBound X fRep m (diagAlphaFn X fRep m)

/-- Diagonal index sequence `α : Nat → Nat`. -/
private noncomputable def diagAlpha {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (m : Nat) : Nat :=
  diagAlphaFn X fRep m m

private theorem diagAlphaFn_eq {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) :
    ∀ {m i : Nat}, i ≤ m → diagAlphaFn X fRep m i = diagAlpha X fRep i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    rfl
  | succ m ih =>
    intro i hi
    by_cases hEq : i = m + 1
    · subst hEq
      rfl
    · have hi' : i ≤ m := by omega
      change (if i ≤ m then diagAlphaFn X fRep m i else _) = _
      rw [if_pos hi', ih hi']

private theorem diagAlpha_succ {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (m : Nat) :
    diagAlpha X fRep (m + 1) = diagNextBound X fRep m (diagAlphaFn X fRep m) := by
  change (if m + 1 ≤ m then _ else diagNextBound X fRep m (diagAlphaFn X fRep m)) = _
  rw [if_neg (by omega)]

private theorem diagBaseBound_le_alpha {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (m : Nat) :
    diagBaseBound X fRep m ≤ diagAlpha X fRep m := by
  cases m with
  | zero => exact Nat.le_refl _
  | succ m =>
    rw [diagAlpha_succ]
    exact Nat.le_max_left _ _

private theorem diagAlpha_step_phi {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (m : Nat) :
    phiNat (fRep m) (diagAlpha X fRep m) ≤ diagAlpha X fRep (m + 1) := by
  rw [diagAlpha_succ]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

private theorem diagAlpha_seq_phi {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m k : Nat} (hnm : n ≤ m) (hkm : k ≤ m) :
    phiNat (seqMor X fRep hnm) k ≤ diagAlpha X fRep m := by
  have h1 : phiNat (seqMor X fRep hnm) k ≤
      maxBelow (fun k' => phiNat (seqMor X fRep hnm) k') m :=
    le_maxBelow (fun k' => phiNat (seqMor X fRep hnm) k') hkm
  have h2 : maxBelow (fun k' => phiNat (seqMor X fRep hnm) k') m ≤
      maxBelow (fun n' =>
        if h : n' ≤ m then maxBelow (fun k' => phiNat (seqMor X fRep h) k') m else 0) m := by
    have hle := le_maxBelow (fun n' =>
      if h : n' ≤ m then maxBelow (fun k' => phiNat (seqMor X fRep h) k') m else 0) hnm
    rw [dif_pos hnm] at hle
    exact hle
  have h3 : maxBelow (fun n' =>
        if h : n' ≤ m then maxBelow (fun k' => phiNat (seqMor X fRep h) k') m else 0) m ≤
      diagBaseBound X fRep m :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_trans h3 (diagBaseBound_le_alpha X fRep m))

private theorem diagAlpha_seq_coh {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m k₁ k₂ : Nat} (hnm : n ≤ m) (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m) (hk : k₁ ≤ k₂) :
    cohNat (seqMor X fRep hnm) hk ≤ diagAlpha X fRep m := by
  have h1 : cohNat (seqMor X fRep hnm) hk ≤
      maxBelow (fun k₂' => if h : k₁ ≤ k₂' then cohNat (seqMor X fRep hnm) h else 0) m := by
    have hle := le_maxBelow (fun k₂' =>
      if h : k₁ ≤ k₂' then cohNat (seqMor X fRep hnm) h else 0) hk₂
    rw [dif_pos hk] at hle
    exact hle
  have h2 : maxBelow (fun k₂' => if h : k₁ ≤ k₂' then cohNat (seqMor X fRep hnm) h else 0) m ≤
      maxBelow (fun k₁' =>
        maxBelow (fun k₂' => if h : k₁' ≤ k₂' then cohNat (seqMor X fRep hnm) h else 0) m) m :=
    le_maxBelow (fun k₁' =>
      maxBelow (fun k₂' => if h : k₁' ≤ k₂' then cohNat (seqMor X fRep hnm) h else 0) m) hk₁
  have h3 : maxBelow (fun k₁' =>
        maxBelow (fun k₂' => if h : k₁' ≤ k₂' then cohNat (seqMor X fRep hnm) h else 0) m) m ≤
      maxBelow (fun n' =>
        if h : n' ≤ m then
          maxBelow (fun k₁' =>
            maxBelow (fun k₂' => if hk' : k₁' ≤ k₂' then cohNat (seqMor X fRep h) hk' else 0) m) m
        else 0) m := by
    have hle := le_maxBelow (fun n' =>
      if h : n' ≤ m then
        maxBelow (fun k₁' =>
          maxBelow (fun k₂' => if hk' : k₁' ≤ k₂' then cohNat (seqMor X fRep h) hk' else 0) m) m
      else 0) hnm
    rw [dif_pos hnm] at hle
    exact hle
  have h4 : maxBelow (fun n' =>
        if h : n' ≤ m then
          maxBelow (fun k₁' =>
            maxBelow (fun k₂' => if hk' : k₁' ≤ k₂' then cohNat (seqMor X fRep h) hk' else 0) m) m
        else 0) m ≤ diagBaseBound X fRep m :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3) (Nat.le_trans h4 (diagBaseBound_le_alpha X fRep m))

private theorem diagAlpha_step_coh {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m k : Nat} (hnm : n ≤ m) (hkm : k ≤ m)
    (hphi : phiNat (seqMor X fRep hnm) k ≤ diagAlpha X fRep m) :
    cohNat (fRep m) hphi ≤ diagAlpha X fRep (m + 1) := by
  rw [diagAlpha_succ]
  have hphi' : phiNat (seqMor X fRep hnm) k ≤ diagAlphaFn X fRep m m := hphi
  have h1 : cohNat (fRep m) hphi' ≤
      maxBelow (fun k' =>
        if h : phiNat (seqMor X fRep hnm) k' ≤ diagAlphaFn X fRep m m then
          cohNat (fRep m) h
        else 0) m := by
    have hle := le_maxBelow (fun k' =>
      if h : phiNat (seqMor X fRep hnm) k' ≤ diagAlphaFn X fRep m m then
        cohNat (fRep m) h
      else 0) hkm
    rw [dif_pos hphi'] at hle
    exact hle
  have h2 : maxBelow (fun k' =>
        if h : phiNat (seqMor X fRep hnm) k' ≤ diagAlphaFn X fRep m m then
          cohNat (fRep m) h
        else 0) m ≤
      maxBelow (fun n' =>
        if h : n' ≤ m then
          maxBelow (fun k' =>
            if hp : phiNat (seqMor X fRep h) k' ≤ diagAlphaFn X fRep m m then
              cohNat (fRep m) hp
            else 0) m
        else 0) m := by
    have hle := le_maxBelow (fun n' =>
      if h : n' ≤ m then
        maxBelow (fun k' =>
          if hp : phiNat (seqMor X fRep h) k' ≤ diagAlphaFn X fRep m m then
            cohNat (fRep m) hp
          else 0) m
      else 0) hnm
    rw [dif_pos hnm] at hle
    exact hle
  exact Nat.le_trans (Nat.le_trans h1 h2)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem diagAlpha_self_phi {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m : Nat} (hnm : n ≤ m) :
    phiNat (seqMor X fRep hnm) (diagAlpha X fRep n) ≤ diagAlpha X fRep m := by
  cases m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn
    rw [seqMor_refl]
    exact Nat.le_refl _
  | succ m =>
    by_cases hEq : n = m + 1
    · subst hEq
      rw [seqMor_refl]
      exact Nat.le_refl _
    · have hnm' : n ≤ m := by omega
      rw [diagAlpha_succ]
      have h1 : phiNat (seqMor X fRep (Nat.le_succ_of_le hnm')) (diagAlphaFn X fRep m n) ≤
          maxBelow (fun n' =>
            if h : n' ≤ m then phiNat (seqMor X fRep (Nat.le_succ_of_le h)) (diagAlphaFn X fRep m n') else 0) m := by
        have hle := le_maxBelow (fun n' =>
          if h : n' ≤ m then phiNat (seqMor X fRep (Nat.le_succ_of_le h)) (diagAlphaFn X fRep m n') else 0) hnm'
        rw [dif_pos hnm'] at hle
        exact hle
      rw [diagAlphaFn_eq X fRep hnm'] at h1
      exact Nat.le_trans h1
        (Nat.le_trans (Nat.le_max_left _ _)
          (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

private theorem diagAlpha_self_coh {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m : Nat} (hnm : n ≤ m)
    (hphi : phiNat (seqMor X fRep hnm) (diagAlpha X fRep n) ≤ diagAlpha X fRep m) :
    cohNat (fRep m) hphi ≤ diagAlpha X fRep (m + 1) := by
  rw [diagAlpha_succ]
  have hfn : diagAlphaFn X fRep m n = diagAlpha X fRep n := diagAlphaFn_eq X fRep hnm
  have hle := le_maxBelow (fun n' =>
    if h : n' ≤ m then
      if hp : phiNat (seqMor X fRep h) (diagAlphaFn X fRep m n') ≤ diagAlphaFn X fRep m m then
        cohNat (fRep m) hp
      else 0
    else 0) hnm
  rw [dif_pos hnm] at hle
  have hphi' : phiNat (seqMor X fRep hnm) (diagAlphaFn X fRep m n) ≤ diagAlphaFn X fRep m m := by
    rw [hfn]
    exact hphi
  rw [dif_pos hphi'] at hle
  have hcohEq : cohNat (fRep m) hphi' = cohNat (fRep m) hphi := by
    clear hle
    revert hphi'
    rw [hfn]
    intro _
    rfl
  rw [hcohEq] at hle
  exact Nat.le_trans hle
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

/-- The diagonal limit tower `L` constructed from `(X, fRep)`. -/
private noncomputable def diagTower {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) : TowerObj C where
  obj m := (X m).obj (diagAlpha X fRep m)
  step m := C.comp (towerBond (X (m + 1)) (diagAlpha_step_phi X fRep m))
    (morNat (fRep m) (diagAlpha X fRep m))

/-- Levelwise projection morphism `ψ(m, n, k) : L.obj m → (X n).obj k`. -/
private noncomputable def diagPsi {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m k : Nat} (hnm : n ≤ m) (hkm : k ≤ m) :
    C.Hom ((diagTower X fRep).obj m) ((X n).obj k) :=
  C.comp (towerBond (X m) (diagAlpha_seq_phi X fRep hnm hkm)) (morNat (seqMor X fRep hnm) k)

private theorem diagStep_comp_psi {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m k : Nat} (hnm : n ≤ m) (hkm : k ≤ m) :
    C.comp ((diagTower X fRep).step m) (diagPsi X fRep hnm hkm) =
      diagPsi X fRep (Nat.le_succ_of_le hnm) (Nat.le_succ_of_le hkm) := by
  have hphi := diagAlpha_seq_phi X fRep hnm hkm
  have hphiNext : phiNat (compProMor (fRep m) (seqMor X fRep hnm)) k ≤ diagAlpha X fRep (m + 1) := by
    have h := diagAlpha_seq_phi X fRep (Nat.le_succ_of_le hnm) (Nat.le_succ_of_le hkm)
    rw [seqMor_step X fRep hnm] at h
    exact h
  have hcoh := proMor_tower_coh_of_le (fRep m) hphi
    (diagAlpha_step_coh X fRep hnm hkm hphi) hphiNext (diagAlpha_step_phi X fRep m)
  have h1 : C.comp ((diagTower X fRep).step m) (diagPsi X fRep hnm hkm) =
      C.comp (C.comp (towerBond (X (m + 1)) (diagAlpha_step_phi X fRep m))
        (C.comp (morNat (fRep m) (diagAlpha X fRep m)) (towerBond (X m) hphi)))
        (morNat (seqMor X fRep hnm) k) := by
    show C.comp
        (C.comp (towerBond (X (m + 1)) (diagAlpha_step_phi X fRep m)) (morNat (fRep m) (diagAlpha X fRep m)))
        (C.comp (towerBond (X m) hphi) (morNat (seqMor X fRep hnm) k)) = _
    rw [C.assoc, ← C.assoc (morNat (fRep m) (diagAlpha X fRep m)), ← C.assoc]
  have h2 : C.comp (towerBond (X (m + 1)) hphiNext)
        (morNat (compProMor (fRep m) (seqMor X fRep hnm)) k) =
      diagPsi X fRep (Nat.le_succ_of_le hnm) (Nat.le_succ_of_le hkm) :=
    towerBond_comp_proMor_eq (seqMor_step X fRep hnm).symm hphiNext
      (diagAlpha_seq_phi X fRep (Nat.le_succ_of_le hnm) (Nat.le_succ_of_le hkm))
  rw [h1, hcoh, C.assoc]
  exact h2

private theorem diagBond_comp_psi {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {n m₁ m₂ k : Nat} (hnm₁ : n ≤ m₁) (hkm₁ : k ≤ m₁) (hm : m₁ ≤ m₂) :
    C.comp (towerBond (diagTower X fRep) hm) (diagPsi X fRep hnm₁ hkm₁) =
      diagPsi X fRep (Nat.le_trans hnm₁ hm) (Nat.le_trans hkm₁ hm) := by
  induction m₂ with
  | zero =>
    have hm₁ : m₁ = 0 := Nat.eq_zero_of_le_zero hm
    subst hm₁
    rw [towerBond_refl_eq, C.id_comp]
  | succ m₂ ih =>
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq
      rw [towerBond_refl_eq, C.id_comp]
    · have hm' : m₁ ≤ m₂ := by omega
      rw [towerBond_le_step (diagTower X fRep) hm', C.assoc, ih hm',
        diagStep_comp_psi X fRep (Nat.le_trans hnm₁ hm') (Nat.le_trans hkm₁ hm')]

private theorem diagBond_eq_self_seq {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    {m M : Nat} (hmM : m ≤ M) :
    towerBond (diagTower X fRep) hmM =
      C.comp (towerBond (X M) (diagAlpha_self_phi X fRep hmM))
        (morNat (seqMor X fRep hmM) (diagAlpha X fRep m)) := by
  induction M with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmM
    subst hm0
    rw [towerBond_refl_eq]
    have h1 : C.comp (towerBond (X 0) (Nat.le_refl (diagAlpha X fRep 0)))
        (morNat (idProMor (towerToPro (X 0))) (diagAlpha X fRep 0)) =
        C.id ((X 0).obj (diagAlpha X fRep 0)) := by
      change C.comp (towerBond (X 0) (Nat.le_refl _)) (C.id _) = C.id _
      rw [towerBond_refl_eq, C.id_comp]
    exact h1.symm.trans (towerBond_comp_proMor_eq (seqMor_refl X fRep 0).symm
      (Nat.le_refl (diagAlpha X fRep 0)) (diagAlpha_self_phi X fRep (Nat.le_refl 0)))
  | succ M ih =>
    by_cases hEq : m = M + 1
    · subst hEq
      rw [towerBond_refl_eq]
      have h1 : C.comp (towerBond (X (M + 1)) (Nat.le_refl (diagAlpha X fRep (M + 1))))
          (morNat (idProMor (towerToPro (X (M + 1)))) (diagAlpha X fRep (M + 1))) =
          C.id ((X (M + 1)).obj (diagAlpha X fRep (M + 1))) := by
        change C.comp (towerBond (X (M + 1)) (Nat.le_refl _)) (C.id _) = C.id _
        rw [towerBond_refl_eq, C.id_comp]
      exact h1.symm.trans (towerBond_comp_proMor_eq (seqMor_refl X fRep (M + 1)).symm
        (Nat.le_refl (diagAlpha X fRep (M + 1))) (diagAlpha_self_phi X fRep (Nat.le_refl (M + 1))))
    · have hmM' : m ≤ M := by omega
      have hphi := diagAlpha_self_phi X fRep hmM'
      have hphiNext : phiNat (compProMor (fRep M) (seqMor X fRep hmM')) (diagAlpha X fRep m) ≤
          diagAlpha X fRep (M + 1) := by
        have h := diagAlpha_self_phi X fRep (Nat.le_succ_of_le hmM')
        rw [seqMor_step X fRep hmM'] at h
        exact h
      have hcoh := proMor_tower_coh_of_le (fRep M) hphi
        (diagAlpha_self_coh X fRep hmM' hphi) hphiNext (diagAlpha_step_phi X fRep M)
      rw [towerBond_le_step (diagTower X fRep) hmM', ih hmM']
      have h1 : C.comp ((diagTower X fRep).step M)
            (C.comp (towerBond (X M) hphi) (morNat (seqMor X fRep hmM') (diagAlpha X fRep m))) =
          C.comp (C.comp (towerBond (X (M + 1)) (diagAlpha_step_phi X fRep M))
            (C.comp (morNat (fRep M) (diagAlpha X fRep M)) (towerBond (X M) hphi)))
            (morNat (seqMor X fRep hmM') (diagAlpha X fRep m)) := by
        show C.comp
            (C.comp (towerBond (X (M + 1)) (diagAlpha_step_phi X fRep M)) (morNat (fRep M) (diagAlpha X fRep M)))
            (C.comp (towerBond (X M) hphi) (morNat (seqMor X fRep hmM') (diagAlpha X fRep m))) = _
        rw [C.assoc, ← C.assoc (morNat (fRep M) (diagAlpha X fRep M)), ← C.assoc]
      have h2 : C.comp (towerBond (X (M + 1)) hphiNext)
            (morNat (compProMor (fRep M) (seqMor X fRep hmM')) (diagAlpha X fRep m)) =
          C.comp (towerBond (X (M + 1)) (diagAlpha_self_phi X fRep (Nat.le_succ_of_le hmM')))
            (morNat (seqMor X fRep (Nat.le_succ_of_le hmM')) (diagAlpha X fRep m)) :=
        towerBond_comp_proMor_eq (seqMor_step X fRep hmM').symm hphiNext
          (diagAlpha_self_phi X fRep (Nat.le_succ_of_le hmM'))
      dsimp only [diagTower] at h1 ⊢
      rw [h1, hcoh, C.assoc]
      exact h2

private theorem diagProjMor_coh {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)))
    (n k₁ k₂ : Nat) (hk : k₁ ≤ k₂) :
    ∃ (m : Nat) (h₁ : Nat.max n k₁ ≤ m) (h₂ : Nat.max n k₂ ≤ m),
      C.comp (towerBond (diagTower X fRep) h₂)
        (C.comp (diagPsi X fRep (Nat.le_max_left n k₂) (Nat.le_max_right n k₂)) (towerBond (X n) hk)) =
      C.comp (towerBond (diagTower X fRep) h₁)
        (diagPsi X fRep (Nat.le_max_left n k₁) (Nat.le_max_right n k₁)) := by
  let m₁ := Nat.max n k₁
  let m₂ := Nat.max n k₂
  have hm₁₂ : m₁ ≤ m₂ := Nat.max_le.mpr ⟨Nat.le_max_left n k₂, Nat.le_trans hk (Nat.le_max_right n k₂)⟩
  refine ⟨m₂, hm₁₂, Nat.le_refl m₂, ?_⟩
  rw [towerBond_refl_eq, C.id_comp, diagBond_comp_psi X fRep]
  simp only [diagPsi, diagTower]
  rw [C.assoc]
  exact proMor_tower_coh_of_le (seqMor X fRep (Nat.le_max_left n k₂)) hk
    (diagAlpha_seq_coh X fRep (Nat.le_max_left n k₂)
      (Nat.le_trans hk (Nat.le_max_right n k₂)) (Nat.le_max_right n k₂) hk)
    (diagAlpha_seq_phi X fRep (Nat.le_max_left n k₂) (Nat.le_trans hk (Nat.le_max_right n k₂)))
    (diagAlpha_seq_phi X fRep (Nat.le_max_left n k₂) (Nat.le_max_right n k₂))

/-- Canonical projection representative `L → X_n` in `pro-C`. -/
private noncomputable def diagProjMor {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (n : Nat) :
    ProMor (towerToPro (diagTower X fRep)) (towerToPro (X n)) where
  phi k := Nat.max n k
  mor k := diagPsi X fRep (Nat.le_max_left n k) (Nat.le_max_right n k)
  coh {k₁ k₂} hk := diagProjMor_coh X fRep n k₁ k₂ hk

private theorem diagProj_step_compat_at {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (n k : Nat) :
    ∃ (M : Nat) (h₁ : Nat.max (n + 1) (phiNat (fRep n) k) ≤ M) (h₂ : Nat.max n k ≤ M),
      C.comp (towerBond (diagTower X fRep) h₁)
        (C.comp (diagPsi X fRep (Nat.le_max_left (n + 1) (phiNat (fRep n) k))
          (Nat.le_max_right (n + 1) (phiNat (fRep n) k))) (morNat (fRep n) k)) =
      C.comp (towerBond (diagTower X fRep) h₂)
        (diagPsi X fRep (Nat.le_max_left n k) (Nat.le_max_right n k)) := by
  let m₁ := Nat.max (n + 1) (phiNat (fRep n) k)
  let m₂ := Nat.max n k
  let M := Nat.max m₁ m₂
  have hm₁M : m₁ ≤ M := Nat.le_max_left m₁ m₂
  have hm₂M : m₂ ≤ M := Nat.le_max_right m₁ m₂
  refine ⟨M, hm₁M, hm₂M, ?_⟩
  rw [← C.assoc, diagBond_comp_psi X fRep, diagBond_comp_psi X fRep]
  simp only [diagPsi, diagTower]
  rw [C.assoc]
  have hstep := seqMor_comp_fRep X fRep
    (Nat.le_trans (Nat.le_max_left (n + 1) (phiNat (fRep n) k)) hm₁M)
  exact towerBond_comp_proMor_eq hstep
    (diagAlpha_seq_phi X fRep
      (Nat.le_trans (Nat.le_max_left (n + 1) (phiNat (fRep n) k)) hm₁M)
      (Nat.le_trans (Nat.le_max_right (n + 1) (phiNat (fRep n) k)) hm₁M))
    (diagAlpha_seq_phi X fRep
      (Nat.le_trans (Nat.le_max_left n k) hm₂M)
      (Nat.le_trans (Nat.le_max_right n k) hm₂M))

private theorem diagProj_step_compat {C : SmallCat} (X : Nat → TowerObj C)
    (fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n))) (n : Nat) :
    ProRel (compProMor (diagProjMor X fRep (n + 1)) (fRep n)) (diagProjMor X fRep n) :=
  fun k => diagProj_step_compat_at X fRep n k

/-- Helper to build `ProMor Z (towerToPro T)` from one-step coherence. -/
private theorem proMor_to_tower_coh_of_step {C : SmallCat} {Z : ProObj C} {T : TowerObj C}
    (phi : Nat → Z.idx.I) (mor : ∀ m : Nat, C.Hom (Z.obj (phi m)) (T.obj m))
    (hstep : ∀ m : Nat,
      ∃ (z : Z.idx.I) (h₁ : Z.idx.le (phi m) z) (h₂ : Z.idx.le (phi (m + 1)) z),
        C.comp (Z.bond h₂) (C.comp (mor (m + 1)) (T.step m)) = C.comp (Z.bond h₁) (mor m)) :
    ∀ {m₁ m₂ : Nat} (hm : m₁ ≤ m₂),
      ∃ (z : Z.idx.I) (h₁ : Z.idx.le (phi m₁) z) (h₂ : Z.idx.le (phi m₂) z),
        C.comp (Z.bond h₂) (C.comp (mor m₂) (towerBond T hm)) = C.comp (Z.bond h₁) (mor m₁) := by
  intro m₁ m₂
  induction m₂ with
  | zero =>
    intro hm
    have hm₁ : m₁ = 0 := Nat.eq_zero_of_le_zero hm
    subst hm₁
    refine ⟨phi 0, Z.idx.le_refl _, Z.idx.le_refl _, ?_⟩
    rw [towerBond_refl_eq, C.comp_id]
  | succ m₂ ih =>
    intro hm
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq
      refine ⟨phi (m₂ + 1), Z.idx.le_refl _, Z.idx.le_refl _, ?_⟩
      rw [towerBond_refl_eq, C.comp_id]
    · have hm' : m₁ ≤ m₂ := by omega
      rcases ih hm' with ⟨z₁, hz₁a, hz₁b, heq₁⟩
      rcases hstep m₂ with ⟨z₂, hz₂a, hz₂b, heq₂⟩
      rcases Z.idx.directed z₁ z₂ with ⟨z, hzz₁, hzz₂⟩
      refine ⟨z, Z.idx.le_trans hz₁a hzz₁, Z.idx.le_trans hz₂b hzz₂, ?_⟩
      rw [towerBond_le_step T hm']
      calc
        C.comp (Z.bond (Z.idx.le_trans hz₂b hzz₂))
            (C.comp (mor (m₂ + 1)) (C.comp (T.step m₂) (towerBond T hm')))
            = C.comp (Z.bond hzz₂)
                (C.comp (C.comp (Z.bond hz₂b) (C.comp (mor (m₂ + 1)) (T.step m₂))) (towerBond T hm')) := by
              rw [← Z.bond_trans hz₂b hzz₂, C.assoc, ← C.assoc (mor (m₂ + 1)), ← C.assoc (Z.bond hz₂b)]
        _ = C.comp (Z.bond hzz₂) (C.comp (C.comp (Z.bond hz₂a) (mor m₂)) (towerBond T hm')) := by
              rw [heq₂]
        _ = C.comp (Z.bond (Z.idx.le_trans hz₂a hzz₂)) (C.comp (mor m₂) (towerBond T hm')) := by
              rw [C.assoc (Z.bond hz₂a), ← C.assoc (Z.bond hzz₂), Z.bond_trans hz₂a hzz₂]
        _ = C.comp (Z.bond (Z.idx.le_trans hz₁b hzz₁)) (C.comp (mor m₂) (towerBond T hm')) := rfl
        _ = C.comp (Z.bond hzz₁) (C.comp (Z.bond hz₁b) (C.comp (mor m₂) (towerBond T hm'))) := by
              rw [← Z.bond_trans hz₁b hzz₁, C.assoc]
        _ = C.comp (Z.bond hzz₁) (C.comp (Z.bond hz₁a) (mor m₁)) := by rw [heq₁]
        _ = C.comp (Z.bond (Z.idx.le_trans hz₁a hzz₁)) (mor m₁) := by
              rw [← C.assoc, Z.bond_trans hz₁a hzz₁]

private theorem pro_bridge_comp {C : SmallCat} {Z : ProObj C}
    {a b c : C.Obj} {ia ib ic z₁ z₂ z : Z.idx.I}
    (hz₁a : Z.idx.le ib z₁) (hz₁b : Z.idx.le ia z₁)
    (hz₂a : Z.idx.le ib z₂) (hz₂b : Z.idx.le ic z₂)
    (hzz₁ : Z.idx.le z₁ z) (hzz₂ : Z.idx.le z₂ z)
    (f : C.Hom (Z.obj ia) a) (g : C.Hom (Z.obj ib) b) (h : C.Hom (Z.obj ic) c)
    (p : C.Hom a b) (q : C.Hom b c)
    (heq₁ : C.comp (Z.bond hz₁b) (C.comp f p) = C.comp (Z.bond hz₁a) g)
    (heq₂ : C.comp (Z.bond hz₂a) (C.comp g q) = C.comp (Z.bond hz₂b) h) :
    C.comp (Z.bond (Z.idx.le_trans hz₁b hzz₁)) (C.comp f (C.comp p q)) =
      C.comp (Z.bond (Z.idx.le_trans hz₂b hzz₂)) h := by
  calc
    C.comp (Z.bond (Z.idx.le_trans hz₁b hzz₁)) (C.comp f (C.comp p q))
        = C.comp (Z.bond hzz₁) (C.comp (C.comp (Z.bond hz₁b) (C.comp f p)) q) := by
          rw [← Z.bond_trans hz₁b hzz₁, C.assoc (Z.bond hzz₁), ← C.assoc f p q, ← C.assoc (Z.bond hz₁b)]
    _ = C.comp (Z.bond hzz₁) (C.comp (C.comp (Z.bond hz₁a) g) q) := by rw [heq₁]
    _ = C.comp (Z.bond (Z.idx.le_trans hz₁a hzz₁)) (C.comp g q) := by
          rw [C.assoc (Z.bond hz₁a), ← C.assoc (Z.bond hzz₁), Z.bond_trans hz₁a hzz₁]
    _ = C.comp (Z.bond (Z.idx.le_trans hz₂a hzz₂)) (C.comp g q) := rfl
    _ = C.comp (Z.bond hzz₂) (C.comp (Z.bond hz₂a) (C.comp g q)) := by
          rw [← Z.bond_trans hz₂a hzz₂, C.assoc]
    _ = C.comp (Z.bond hzz₂) (C.comp (Z.bond hz₂b) h) := by rw [heq₂]
    _ = C.comp (Z.bond (Z.idx.le_trans hz₂b hzz₂)) h := by
          rw [← C.assoc, Z.bond_trans hz₂b hzz₂]

private theorem pro_bridge_eq {C : SmallCat} {Z : ProObj C}
    {a b : C.Obj} {ia ib ic z₁ z₂ z : Z.idx.I}
    (hz₁a : Z.idx.le ib z₁) (hz₁b : Z.idx.le ic z₁)
    (hz₂a : Z.idx.le ia z₂) (hz₂b : Z.idx.le ib z₂)
    (hzz₁ : Z.idx.le z₁ z) (hzz₂ : Z.idx.le z₂ z)
    (f : C.Hom (Z.obj ia) b) (g : C.Hom (Z.obj ib) a) (h : C.Hom (Z.obj ic) b)
    (p : C.Hom a b)
    (heq₁ : C.comp (Z.bond hz₁a) (C.comp g p) = C.comp (Z.bond hz₁b) h)
    (heq₂ : C.comp (Z.bond hz₂b) (C.comp g p) = C.comp (Z.bond hz₂a) f) :
    C.comp (Z.bond (Z.idx.le_trans hz₂a hzz₂)) f =
      C.comp (Z.bond (Z.idx.le_trans hz₁b hzz₁)) h := by
  calc
    C.comp (Z.bond (Z.idx.le_trans hz₂a hzz₂)) f
        = C.comp (Z.bond hzz₂) (C.comp (Z.bond hz₂a) f) := by
          rw [← Z.bond_trans hz₂a hzz₂, C.assoc]
    _ = C.comp (Z.bond hzz₂) (C.comp (Z.bond hz₂b) (C.comp g p)) := by rw [← heq₂]
    _ = C.comp (Z.bond (Z.idx.le_trans hz₂b hzz₂)) (C.comp g p) := by
          rw [← C.assoc, Z.bond_trans hz₂b hzz₂]
    _ = C.comp (Z.bond (Z.idx.le_trans hz₁a hzz₁)) (C.comp g p) := rfl
    _ = C.comp (Z.bond hzz₁) (C.comp (Z.bond hz₁a) (C.comp g p)) := by
          rw [← Z.bond_trans hz₁a hzz₁, C.assoc]
    _ = C.comp (Z.bond hzz₁) (C.comp (Z.bond hz₁b) h) := by rw [heq₁]
    _ = C.comp (Z.bond (Z.idx.le_trans hz₁b hzz₁)) h := by
          rw [← C.assoc, Z.bond_trans hz₁b hzz₁]

private theorem pillar2_countable_completeness (C : SmallCat) (X : Nat → TowerObj C)
    (f : ∀ n : Nat, ProHom (towerToPro (X (n + 1))) (towerToPro (X n))) :
    ∃ (L : TowerObj C) (proj : ∀ n : Nat, ProHom (towerToPro L) (towerToPro (X n))),
      IsProLimit natDir (fun n => towerToPro (X n))
        (seqProBond (fun n => towerToPro (X n)) f) (towerToPro L) proj := by
  let fRep : ∀ n : Nat, ProMor (towerToPro (X (n + 1))) (towerToPro (X n)) :=
    fun n => Classical.choose (Quot.exists_rep (f n))
  have hfRep : ∀ n : Nat,
      Quot.mk (@ProRel C (towerToPro (X (n + 1))) (towerToPro (X n))) (fRep n) = f n :=
    fun n => Classical.choose_spec (Quot.exists_rep (f n))
  let L : TowerObj C := diagTower X fRep
  let proj : ∀ n : Nat, ProHom (towerToPro L) (towerToPro (X n)) :=
    fun n => Quot.mk (@ProRel C (towerToPro L) (towerToPro (X n))) (diagProjMor X fRep n)
  refine ⟨L, proj, ?_, ?_⟩
  · have hcompat : ∀ {n₁ n₂ : Nat} (hn : n₁ ≤ n₂),
        proComp (proj n₂) (seqProBond (fun n => towerToPro (X n)) f hn) = proj n₁ := by
      intro n₁ n₂ hn
      induction n₂ with
      | zero =>
        have hn₁ : n₁ = 0 := Nat.eq_zero_of_le_zero hn
        subst hn₁
        exact proComp_id_right (proj 0)
      | succ n₂ ih =>
        by_cases hEq : n₁ = n₂ + 1
        · subst hEq
          rw [seqProBond_refl, proComp_id_right]
        · have hn' : n₁ ≤ n₂ := by omega
          rw [seqProBond_le_step (fun n => towerToPro (X n)) f hn', ← proComp_assoc]
          have hstep : proComp (proj (n₂ + 1)) (f n₂) = proj n₂ := by
            rw [← hfRep n₂]
            exact Quot.sound (diagProj_step_compat X fRep n₂)
          rw [hstep, ih hn']
    intro n₁ n₂ hn
    exact hcompat hn
  · intro Z cone hcone
    let c : ∀ n : Nat, ProMor Z (towerToPro (X n)) :=
      fun n => Classical.choose (Quot.exists_rep (cone n))
    have hc : ∀ n : Nat, Quot.mk (@ProRel C Z (towerToPro (X n))) (c n) = cone n :=
      fun n => Classical.choose_spec (Quot.exists_rep (cone n))
    have hc_seq : ∀ {n₁ n₂ : Nat} (hn : n₁ ≤ n₂),
        ProRel (compProMor (c n₂) (seqMor X fRep hn)) (c n₁) := by
      intro n₁ n₂ hn
      rw [← proHom_eq_iff]
      change proComp (Quot.mk _ (c n₂)) (Quot.mk _ (seqMor X fRep hn)) = Quot.mk _ (c n₁)
      rw [hc n₂, hc n₁, seqMor_mk X f fRep hfRep hn, hcone hn]
    let uPhi : Nat → Z.idx.I := fun m => phiFromPro (c m) (diagAlpha X fRep m)
    let uMorFn : ∀ m : Nat, C.Hom (Z.obj (uPhi m)) (L.obj m) :=
      fun m => morFromPro (c m) (diagAlpha X fRep m)
    have huStep : ∀ m : Nat,
        ∃ (z : Z.idx.I) (h₁ : Z.idx.le (uPhi m) z) (h₂ : Z.idx.le (uPhi (m + 1)) z),
          C.comp (Z.bond h₂) (C.comp (uMorFn (m + 1)) (L.step m)) = C.comp (Z.bond h₁) (uMorFn m) := by
      intro m
      rcases (c (m + 1)).coh (diagAlpha_step_phi X fRep m) with ⟨z₁, hz₁a, hz₁b, heq₁⟩
      have hstepRel : ProRel (compProMor (c (m + 1)) (fRep m)) (c m) := by
        have h := hc_seq (Nat.le_succ m)
        rw [seqMor_step X fRep (Nat.le_refl m), seqMor_refl, compProMor_id_right] at h
        exact h
      rcases hstepRel (diagAlpha X fRep m) with ⟨z₂, hz₂a, hz₂b, heq₂⟩
      rcases Z.idx.directed z₁ z₂ with ⟨z, hzz₁, hzz₂⟩
      refine ⟨z, Z.idx.le_trans hz₂b hzz₂, Z.idx.le_trans hz₁b hzz₁, ?_⟩
      exact pro_bridge_comp hz₁a hz₁b hz₂a hz₂b hzz₁ hzz₂
        (uMorFn (m + 1)) (morFromPro (c (m + 1)) (phiNat (fRep m) (diagAlpha X fRep m))) (uMorFn m)
        (towerBond (X (m + 1)) (diagAlpha_step_phi X fRep m)) (morNat (fRep m) (diagAlpha X fRep m))
        heq₁ heq₂
    let uMor : ProMor Z (towerToPro L) :=
      { phi := uPhi
        mor := uMorFn
        coh := proMor_to_tower_coh_of_step uPhi uMorFn huStep }
    refine ⟨Quot.mk (@ProRel C Z (towerToPro L)) uMor, ?_, ?_⟩
    · intro n
      let n : Nat := n
      rw [← hc n]
      apply Quot.sound
      intro k
      let k : Nat := k
      let m : Nat := Nat.max n k
      have hnm : n ≤ m := Nat.le_max_left n k
      have hkm : k ≤ m := Nat.le_max_right n k
      rcases (c m).coh (diagAlpha_seq_phi X fRep hnm hkm) with ⟨z₁, hz₁a, hz₁b, heq₁⟩
      rcases hc_seq hnm k with ⟨z₂, hz₂a, hz₂b, heq₂⟩
      rcases Z.idx.directed z₁ z₂ with ⟨z, hzz₁, hzz₂⟩
      refine ⟨z, Z.idx.le_trans hz₁b hzz₁, Z.idx.le_trans hz₂b hzz₂, ?_⟩
      exact pro_bridge_comp hz₁a hz₁b hz₂a hz₂b hzz₁ hzz₂
        (morFromPro (c m) (diagAlpha X fRep m)) (morFromPro (c m) (phiNat (seqMor X fRep hnm) k))
        (morFromPro (c n) k)
        (towerBond (X m) (diagAlpha_seq_phi X fRep hnm hkm)) (morNat (seqMor X fRep hnm) k)
        heq₁ heq₂
    · intro v hv
      induction v using Quot.ind with
      | _ vMor =>
        apply Quot.sound
        intro m
        let m : Nat := m
        have hvm : ProRel (compProMor vMor (diagProjMor X fRep m)) (c m) := by
          rw [← proHom_eq_iff]
          change proComp (Quot.mk _ vMor) (proj m) = Quot.mk _ (c m)
          rw [hc m, hv m]
        let M : Nat := Nat.max m (diagAlpha X fRep m)
        have hmM : m ≤ M := Nat.le_max_left m (diagAlpha X fRep m)
        have haM : diagAlpha X fRep m ≤ M := Nat.le_max_right m (diagAlpha X fRep m)
        rcases hvm (diagAlpha X fRep m) with ⟨z₁, hz₁a, hz₁b, heq₁⟩
        rcases vMor.coh hmM with ⟨z₂, hz₂a, hz₂b, heq₂⟩
        rcases Z.idx.directed z₁ z₂ with ⟨z, hzz₁, hzz₂⟩
        refine ⟨z, Z.idx.le_trans hz₂a hzz₂, Z.idx.le_trans hz₁b hzz₁, ?_⟩
        have hpsiEq : diagPsi X fRep hmM haM = towerBond L hmM :=
          (diagBond_eq_self_seq X fRep hmM).symm
        have heq₁' : C.comp (Z.bond hz₁a) (C.comp (morFromPro vMor M) (towerBond L hmM)) =
            C.comp (Z.bond hz₁b) (uMorFn m) := by
          have h1 : C.comp (Z.bond hz₁a) (C.comp (morFromPro vMor M) (diagPsi X fRep hmM haM)) =
              C.comp (Z.bond hz₁b) (uMorFn m) := heq₁
          exact (congrArg (fun t => C.comp (Z.bond hz₁a) (C.comp (morFromPro vMor M) t)) hpsiEq.symm).trans h1
        exact pro_bridge_eq hz₁a hz₁b hz₂a hz₂b hzz₁ hzz₂
          (morFromPro vMor m) (morFromPro vMor M) (uMorFn m) (towerBond L hmM)
          heq₁' heq₂

/-! ### Part 3: Continuity vs. Completeness Separation -/

/-- Two-element poset category `K = {false ≤ true}`. -/
private def poset2Cat : SmallCat where
  Obj := Bool
  Hom a b := match a, b with
    | true, false => PEmpty
    | _, _ => PUnit
  id a := match a with
    | false => PUnit.unit
    | true => PUnit.unit
  comp {a b c} f g := match a, b, c, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
    | true, false, _, h, _ => nomatch h
    | _, true, false, _, h => nomatch h
  id_comp {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  comp_id {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

/-- Two-object category `S` extending `K` with a non-identity idempotent `true : Hom false false`. -/
private def idem2Cat : SmallCat where
  Obj := Bool
  Hom a b := match a, b with
    | false, false => Bool
    | false, true => PUnit
    | true, true => PUnit
    | true, false => PEmpty
  id a := match a with
    | false => false
    | true => PUnit.unit
  comp {a b c} f g := match a, b, c, f, g with
    | false, false, false, x, y => x || y
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
    | true, false, _, h, _ => nomatch h
    | _, true, false, _, h => nomatch h
  id_comp {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  comp_id {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

/-- Bijective-on-objects inclusion functor `F : poset2Cat → idem2Cat`. -/
private def inclFunctor : Functor poset2Cat idem2Cat where
  obj x := x
  map {a b} f := match a, b, f with
    | false, false, _ => false
    | false, true, _ => PUnit.unit
    | true, true, _ => PUnit.unit
    | true, false, h => nomatch h
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by cases a <;> cases b <;> cases c <;> cases f <;> cases g <;> rfl

private theorem poset2Cat_hom_subsingleton {a b : poset2Cat.Obj}
    (f g : poset2Cat.Hom a b) : f = g := by
  cases a <;> cases b <;> cases f <;> cases g <;> rfl

private theorem idem2Cat_hom_eq_of_true {a b : idem2Cat.Obj} (hb : b = true)
    (f g : idem2Cat.Hom a b) : f = g := by
  subst hb
  cases a <;> cases f <;> cases g <;> rfl

private theorem idem2Cat_comp_incl_false_eq {a b : poset2Cat.Obj}
    (ha : a = false) (hb : b = false)
    (f : poset2Cat.Hom a b)
    (x : idem2Cat.Hom false (inclFunctor.obj a))
    (y : idem2Cat.Hom false (inclFunctor.obj b))
    (h : idem2Cat.comp x (inclFunctor.map f) = y) :
    (show idem2Cat.Hom false false from ha ▸ x) =
      (show idem2Cat.Hom false false from hb ▸ y) := by
  subst ha
  subst hb
  cases x <;> exact h

private theorem idem2Cat_comp_incl_false_factor {b : poset2Cat.Obj}
    (hb : b = false)
    (f : poset2Cat.Hom false b)
    (u : idem2Cat.Hom false false)
    (y : idem2Cat.Hom false (inclFunctor.obj b))
    (hy : (show idem2Cat.Hom false false from hb ▸ y) = u) :
    idem2Cat.comp u (inclFunctor.map f) = y := by
  subst hb
  subst hy
  cases y <;> rfl

private theorem idem2Cat_comp_incl_false_uniq {b : poset2Cat.Obj}
    (hb : b = false)
    (f : poset2Cat.Hom false b)
    (v : idem2Cat.Hom false false)
    (y : idem2Cat.Hom false (inclFunctor.obj b))
    (h : idem2Cat.comp v (inclFunctor.map f) = y) :
    v = (show idem2Cat.Hom false false from hb ▸ y) := by
  subst hb
  cases v <;> exact h

private theorem poset2Cat_complete : IsInvLimitComplete poset2Cat := by
  intro D
  by_cases hex : ∃ i : D.idx.I, D.obj i = false
  · rcases hex with ⟨i₀, hi₀⟩
    let proj : ∀ i : D.idx.I, poset2Cat.Hom false (D.obj i) := fun i =>
      match h : D.obj i with
      | false => PUnit.unit
      | true => PUnit.unit
    refine ⟨false, proj, fun _ => poset2Cat_hom_subsingleton _ _, ?_⟩
    intro Z cone _
    cases Z with
    | true =>
      have hbad : poset2Cat.Hom true false := hi₀ ▸ cone i₀
      exact nomatch hbad
    | false =>
      exact ⟨PUnit.unit, fun _ => poset2Cat_hom_subsingleton _ _, fun _ _ => poset2Cat_hom_subsingleton _ _⟩
  · have hall : ∀ i : D.idx.I, D.obj i = true := by
      intro i
      cases h : D.obj i with
      | false => exact False.elim (hex ⟨i, h⟩)
      | true => rfl
    let proj : ∀ i : D.idx.I, poset2Cat.Hom true (D.obj i) := fun i =>
      (hall i).symm ▸ PUnit.unit
    refine ⟨true, proj, fun _ => poset2Cat_hom_subsingleton _ _, ?_⟩
    intro Z cone _
    let u : poset2Cat.Hom Z true := match Z with | false => PUnit.unit | true => PUnit.unit
    exact ⟨u, fun _ => poset2Cat_hom_subsingleton _ _, fun _ _ => poset2Cat_hom_subsingleton _ _⟩

private theorem inclFunctor_continuous : IsContinuousFunctor inclFunctor := by
  intro D L proj hL
  constructor
  · intro i j hij
    change idem2Cat.comp (inclFunctor.map (proj j)) (inclFunctor.map (D.bond hij)) =
      inclFunctor.map (proj i)
    rw [← inclFunctor.map_comp, hL.1 hij]
  · intro Z cone hcone
    by_cases hex : ∃ i : D.idx.I, D.obj i = false
    · rcases hex with ⟨i₀, hi₀⟩
      have hLfalse : L = false := by
        cases hLv : L with
        | false => rfl
        | true =>
          have hbad : poset2Cat.Hom true false := hLv ▸ hi₀ ▸ proj i₀
          exact nomatch hbad
      subst hLfalse
      have hZfalse : Z = false := by
        cases hZv : Z with
        | false => rfl
        | true =>
          have hbad : idem2Cat.Hom true false := hZv ▸ hi₀ ▸ cone i₀
          exact nomatch hbad
      subst hZfalse
      let u : idem2Cat.Hom false false := hi₀ ▸ cone i₀
      have hcone_const : ∀ (i : D.idx.I) (hi : D.obj i = false),
          (show idem2Cat.Hom false false from hi ▸ cone i) = u := by
        intro i hi
        rcases D.idx.directed i i₀ with ⟨k, hik, hi₀k⟩
        have hk : D.obj k = false := by
          cases hdk : D.obj k with
          | false => rfl
          | true =>
            have hbad : poset2Cat.Hom true false := hdk ▸ hi₀ ▸ D.bond hi₀k
            exact nomatch hbad
        have hstep1 := idem2Cat_comp_incl_false_eq hk hi (D.bond hik) (cone k) (cone i) (hcone hik)
        have hstep2 := idem2Cat_comp_incl_false_eq hk hi₀ (D.bond hi₀k) (cone k) (cone i₀) (hcone hi₀k)
        exact hstep1.symm.trans hstep2
      refine ⟨u, ?_, ?_⟩
      · intro i
        cases hi : D.obj i with
        | false =>
          exact idem2Cat_comp_incl_false_factor hi (proj i) u (cone i) (hcone_const i hi)
        | true =>
          exact idem2Cat_hom_eq_of_true hi _ _
      · intro v hv
        exact idem2Cat_comp_incl_false_uniq hi₀ (proj i₀) v (cone i₀) (hv i₀)
    · have hall : ∀ i : D.idx.I, D.obj i = true := by
        intro i
        cases h : D.obj i with
        | false => exact False.elim (hex ⟨i, h⟩)
        | true => rfl
      have hLtrue : L = true := by
        let trueCone : ∀ i : D.idx.I, poset2Cat.Hom true (D.obj i) := fun i =>
          (hall i).symm ▸ PUnit.unit
        rcases hL.2 true trueCone (fun _ => poset2Cat_hom_subsingleton _ _) with ⟨w, _, _⟩
        cases hLv : L with
        | true => rfl
        | false =>
          have hbad : poset2Cat.Hom true false := hLv ▸ w
          exact nomatch hbad
      subst hLtrue
      let u : idem2Cat.Hom Z true := match Z with | false => PUnit.unit | true => PUnit.unit
      exact ⟨u, fun i => idem2Cat_hom_eq_of_true (hall i) _ _,
        fun _ _ => idem2Cat_hom_eq_of_true rfl _ _⟩

/-- Boolean indicator `i ≠ j` on `Nat`. -/
private def natNeBool (i j : Nat) : Bool :=
  decide (i ≠ j)

private theorem natNeBool_refl (i : Nat) : natNeBool i i = false := by
  simp [natNeBool]

private theorem natNeBool_trans {i j k : Nat} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (natNeBool j k || natNeBool i j) = natNeBool i k := by
  simp only [natNeBool]
  by_cases hjk : j = k
  · subst hjk
    simp
  · by_cases hij : i = j
    · subst hij
      simp
    · have hik : i ≠ k := by omega
      rw [decide_eq_true hjk, decide_eq_true hij, decide_eq_true hik]
      rfl

/-- Non-liftable `Nat`-indexed inverse sequence of idempotents in `idem2Cat`. -/
private def badIdemSeq : ProObj idem2Cat where
  idx := natDir
  obj _ := false
  bond {i j} _ := natNeBool i j
  bond_refl i := natNeBool_refl i
  bond_trans h₁ h₂ := natNeBool_trans h₁ h₂

private theorem idem2Cat_not_complete : ¬ IsInvLimitComplete idem2Cat := by
  intro hcomp
  rcases hcomp badIdemSeq with ⟨L, proj, hproj_compat, hproj_univ⟩
  have hLfalse : L = false := by
    cases hLv : L with
    | false => rfl
    | true =>
      have hbad : idem2Cat.Hom true false := hLv ▸ proj (0 : Nat)
      exact nomatch hbad
  subst hLfalse
  let p : Nat → Bool := fun n => proj n
  have hproj_true : ∀ n : Nat, p n = true := by
    intro n
    have h := hproj_compat (Nat.le_succ n)
    have hne : n ≠ n + 1 := by omega
    have h' : (p (n + 1) || natNeBool n (n + 1)) = p n := h
    rw [natNeBool, decide_eq_true hne, Bool.or_true] at h'
    exact h'.symm
  let cone : ∀ n : badIdemSeq.idx.I, idem2Cat.Hom false (badIdemSeq.obj n) := fun _ => true
  have hcone_compat : ∀ {i j : badIdemSeq.idx.I} (hij : badIdemSeq.idx.le i j),
      idem2Cat.comp (cone j) (badIdemSeq.bond hij) = cone i := by
    intro i j _
    change (true || natNeBool i j) = true
    rfl
  rcases hproj_univ false cone hcone_compat with ⟨u, _, huniq⟩
  have hfalse : (false : idem2Cat.Hom false false) = u :=
    huniq false (fun n => by
      change (false || p n) = true
      rw [hproj_true n]
      rfl)
  have htrue : (true : idem2Cat.Hom false false) = u :=
    huniq true (fun n => by
      change (true || p n) = true
      rfl)
  have hcontra : false = true := hfalse.trans htrue.symm
  exact Bool.noConfusion hcontra

private theorem pillar3_separation :
    (∀ (K S : SmallCat) (F : Functor K S),
      IsInvLimitComplete K → IsContinuousFunctor F →
      ∀ D : ProObj K, ∃ (L : S.Obj) (proj : ∀ i : D.idx.I, S.Hom L ((mapProObj F D).obj i)),
        IsCatInvLimit (mapProObj F D) L proj) ∧
    (∃ (K S : SmallCat) (F : Functor K S),
      (∀ x₁ x₂ : K.Obj, F.obj x₁ = F.obj x₂ → x₁ = x₂) ∧
      (∀ y : S.Obj, ∃ x : K.Obj, F.obj x = y) ∧
      IsInvLimitComplete K ∧
      IsContinuousFunctor F ∧
      ¬ IsInvLimitComplete S) := by
  refine ⟨?_, ⟨poset2Cat, idem2Cat, inclFunctor, ?_, ?_, poset2Cat_complete, inclFunctor_continuous, idem2Cat_not_complete⟩⟩
  · intro K S F hK hF D
    rcases hK D with ⟨L, proj, hL⟩
    exact ⟨F.obj L, fun i => F.map (proj i), hF D L proj hL⟩
  · intro x₁ x₂ h
    exact h
  · intro y
    exact ⟨y, rfl⟩

end OMA.P_mo_207176

theorem OMA.solution : type_of% @OMA.S_mo_207176.main :=
  ⟨OMA.P_mo_207176.pillar1_const_expansion,
   OMA.P_mo_207176.pillar2_countable_completeness,
   OMA.P_mo_207176.pillar3_separation⟩
