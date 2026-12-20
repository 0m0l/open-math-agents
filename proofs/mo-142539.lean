import OMAStatements.S_mo_142539
import Mathlib

-- Problem: mo-142539
-- Upstream: https://mathoverflow.net/questions/142539
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_142539
open OMA.S_mo_142539
instance (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
instance (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
instance (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩
instance grp (G : AbGroup) : AddCommGroup G.Carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero a := (G.add_comm a G.zero).trans (G.zero_add a)
  neg_add_cancel := G.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma fs (G : AbGroup) (n) (f : Fin n → G.Carrier) :
    finSum G n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma alt (G : AbGroup) (n) (f : Fin n → G.Carrier) :
    altSum G n f = ∑ i, if i.val % 2 = 0 then f i else -f i :=
  fs G n _

def am (A : CosimplicialAb) {m n} (a : DeltaHom m n) :
    (A.obj m).Carrier →+ (A.obj n).Carrier :=
  AddMonoidHom.mk' (A.map a) (A.map_add a)

lemma dext {m n} {a b : DeltaHom m n}
    (h : ∀ i, (a.fn i).val = (b.fn i).val) : a = b := by
  cases a; cases b
  congr
  exact funext fun i => Fin.ext (h i)

lemma ff {k} (i : Fin (k+3)) (j : Fin (k+2)) (h : j.val < i.val) :
    DeltaHom.comp (coface (k+1) i) (coface k j) =
    DeltaHom.comp (coface (k+1) j.castSucc) (coface k ⟨i.val-1, by omega⟩) := by
  apply dext
  intro t
  simp only [DeltaHom.comp, coface, Fin.val_castSucc]
  repeat' first | omega | simp only at * | split

def flipPair {k} (x : Fin (k+3) × Fin (k+2)) : Fin (k+3) × Fin (k+2) :=
  if h : x.2.val < x.1.val then (x.2.castSucc, ⟨x.1.val-1, by omega⟩)
  else (x.2.succ, ⟨x.1.val, by omega⟩)

lemma square (A : CosimplicialAb) (k) (a : (A.obj k).Carrier) :
    cochainDiff A (k+1) (cochainDiff A k a) = (A.obj (k+2)).zero := by
  let F := fun x : Fin (k+3) × Fin (k+2) =>
    A.map (DeltaHom.comp (coface (k+1) x.1) (coface k x.2)) a
  let T := fun x : Fin (k+3) × Fin (k+2) =>
    if x.1.val % 2 = 0 then (if x.2.val % 2 = 0 then F x else -F x)
    else -(if x.2.val % 2 = 0 then F x else -F x)
  have he : cochainDiff A (k+1) (cochainDiff A k a) = ∑ x, T x := by
    rw [cochainDiff, alt, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change (if i.val % 2 = 0 then am A (coface (k+1) i) (cochainDiff A k a)
      else -am A (coface (k+1) i) (cochainDiff A k a)) = _
    rw [cochainDiff, alt, map_sum]
    split <;> simp only [← Finset.sum_neg_distrib, T, F, *, if_true, if_false,
      apply_ite (am A _), map_neg, A.map_comp] <;> rfl
  rw [he]
  change ∑ x, T x = 0
  apply Finset.sum_ninvolution flipPair
  · rintro ⟨i,j⟩
    have eq : F (i,j) = F (flipPair (i,j)) := by
      unfold F flipPair
      dsimp only
      split
      · rw [ff i j (by assumption)]
      · rw [ff j.succ ⟨i.val, by omega⟩ (by simp; omega)]
        rfl
    unfold T
    rw [eq]
    unfold flipPair
    dsimp only
    by_cases h : j.val < i.val
    · rw [dif_pos h]
      simp only [Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    · rw [dif_neg h]
      simp only [Fin.val_succ]
      split_ifs <;> first | omega | simp
  · rintro ⟨i,j⟩ _ h
    simp [flipPair] at h
    split at h <;> simp [Fin.ext_iff] at h <;> omega
  · intro; exact Finset.mem_univ _
  · rintro ⟨i,j⟩
    unfold flipPair
    dsimp only
    split <;> dsimp only [Fin.val_castSucc, Fin.val_succ] <;> split <;> simp [Fin.ext_iff] <;> omega

lemma vanish (A : CosimplicialAb) {k m} {a : (A.obj k).Carrier}
    (ha : IsNormalisedCochain A k a) (α : DeltaHom k m) (h : IsDegenerate α) :
    A.map α a = (A.obj m).zero := by
  obtain ⟨i,hi⟩ := h
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have e : α = DeltaHom.comp (DeltaHom.comp α (coface k i.castSucc)) (codegen k i) := by
      apply dext
      intro t
      by_cases ht : t.val = i.val
      · have et : t = i.castSucc := Fin.ext ht
        subst t
        simp [DeltaHom.comp, coface, codegen]
        exact congrArg Fin.val hi
      · apply congrArg Fin.val
        apply congrArg α.fn
        apply Fin.ext
        simp only [coface, codegen, Fin.val_castSucc]
        repeat' first | omega | simp only at * | split
    rw [IsNormalisedCochain] at ha
    rw [e, A.map_comp, ha i, A.map_zero]

lemma norm (A : CosimplicialAb) (k) (a : (A.obj k).Carrier)
    (ha : IsNormalisedCochain A k a) :
    IsNormalisedCochain A (k+1) (cochainDiff A k a) := by
  rw [IsNormalisedCochain]
  intro j
  let f := am A (codegen k j)
  change f (cochainDiff A k a) = 0
  rw [cochainDiff, alt, map_sum]
  have e (i : Fin (k+2)) (h : i.val = j.val ∨ i.val = j.val+1) :
      f (A.map (coface k i) a) = a := by
    change A.map (codegen k j) _ = _
    rw [← A.map_comp]
    have E : DeltaHom.comp (codegen k j) (coface k i) = DeltaHom.id k := by
      apply dext
      intro t
      simp only [DeltaHom.comp, DeltaHom.id, coface, codegen]
      repeat' first | omega | simp only at * | split
    rw [E, A.map_id]
  rw [← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ})]
  · rw [Finset.sum_pair (by simp [Fin.ext_iff] : j.castSucc ≠ j.succ)]
    simp only [apply_ite f, map_neg, e j.castSucc (Or.inl rfl), e j.succ (Or.inr rfl),
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp
  · intro i _ hi
    simp [Fin.ext_iff] at hi
    have d : IsDegenerate (DeltaHom.comp (codegen k j) (coface k i)) := by
      by_cases h : i.val < j.val
      · refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
        simp only [DeltaHom.comp, codegen, coface]
        repeat' first | omega | simp only at * | split
      · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
        simp only [DeltaHom.comp, codegen, coface]
        repeat' first | omega | simp only at * | split
    have z : f (A.map (coface k i) a) = 0 :=
      (A.map_comp _ _ a).symm.trans (vanish A ha _ d)
    split <;> simp [z]

def toN (A : CosimplicialAb) {k} (Φ : TotCochain A k) : NormCochain A k := by
  refine ⟨Φ.eval k (DeltaHom.id k), ?_⟩
  cases k with
  | zero => simp [IsNormalisedCochain]
  | succ k =>
    rw [IsNormalisedCochain]
    intro j
    rw [← Φ.natural]
    apply Φ.vanish_degen
    refine ⟨j, Fin.ext ?_⟩
    simp [DeltaHom.comp, DeltaHom.id, codegen]

def ofN (A : CosimplicialAb) {k} (a : NormCochain A k) : TotCochain A k where
  eval _ α := A.map α a.val
  vanish_degen _ α := vanish A a.property α
  natural γ α := A.map_comp γ α _

lemma td (A : CosimplicialAb) {k} (Φ : TotCochain A k) (m) (α : DeltaHom (k+1) m) :
    totDiffEval A Φ m α = A.map α (cochainDiff A k (toN A Φ).val) := by
  change _ = am A α _
  rw [totDiffEval, cochainDiff, alt, alt, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : Φ.eval m (DeltaHom.comp α (coface k i)) =
      am A α (A.map (coface k i) (toN A Φ).val) :=
    (Φ.natural α _).trans (congrArg (A.map α) (Φ.natural (coface k i) (DeltaHom.id k)))
  split <;> simp [e]

def row (M : CosimpSimpAb) (q : Nat) : CosimplicialAb where
  obj p := M.obj p q
  map α := M.cmap α
  map_zero α := M.cmap_zero α
  map_add α := M.cmap_add α
  map_id p := M.cmap_id p q
  map_comp γ α := M.cmap_comp γ α

lemma commute (M : CosimpSimpAb) {q r} (β : DeltaHom r q) (p)
    (x : (M.obj p q).Carrier) :
    hDiff M p r (M.smap β x) = M.smap β (hDiff M p q x) := by
  let f : (M.obj (p+1) q).Carrier →+ (M.obj (p+1) r).Carrier :=
    AddMonoidHom.mk' (M.smap β) (M.smap_add β)
  change _ = f _
  rw [hDiff, hDiff, alt, alt, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact M.cmap_smap _ _ _
  · rw [map_neg]; exact congrArg Neg.neg (M.cmap_smap _ _ _)

def pointed : CosimplicialSet where
  obj n := Option (Fin (n+1))
  map α := Option.map α.fn
  map_id _ x := by cases x <;> rfl
  map_comp _ _ x := by cases x <;> rfl

noncomputable def free (S : Type) : AbGroup where
  Carrier := FreeAbelianGroup S
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel

noncomputable def linear (X : CosimplicialSet) : CosimplicialAb where
  obj n := free (X.obj n)
  map α := FreeAbelianGroup.map (X.map α)
  map_zero α := map_zero (FreeAbelianGroup.map (X.map α))
  map_add α := map_add (FreeAbelianGroup.map (X.map α))
  map_id n x := by
    change FreeAbelianGroup.map (X.map (DeltaHom.id n)) x = x
    rw [show X.map (DeltaHom.id n) = id from funext (X.map_id n)]
    exact FreeAbelianGroup.map_id_apply _
  map_comp γ α x := by
    change FreeAbelianGroup.map (X.map (DeltaHom.comp γ α)) x = _
    rw [show X.map (DeltaHom.comp γ α) = X.map γ ∘ X.map α from funext (X.map_comp γ α)]
    exact FreeAbelianGroup.map_comp_apply _

lemma universal (S : Type) : IsFreeAbOn S (free S) FreeAbelianGroup.of := by
  intro H f
  refine ⟨FreeAbelianGroup.lift f, map_add (FreeAbelianGroup.lift f),
    FreeAbelianGroup.lift_apply_of f, ?_⟩
  intro ψ h e x
  let g : FreeAbelianGroup S →+ H.Carrier := AddMonoidHom.mk' ψ h
  exact FreeAbelianGroup.lift_unique f g e

lemma singleton : ∃ t0 : TotSet pointed, ∀ t : TotSet pointed, t = t0 := by
  refine ⟨⟨fun _ => none, fun _ => rfl⟩, ?_⟩
  intro t
  have z : t.val 0 = (none : Option (Fin 1)) := by
    have e := (t.natural (coface 0 0)).trans (t.natural (coface 0 1)).symm
    change Option.map (coface 0 0).fn (t.val 0) = Option.map (coface 0 1).fn (t.val 0) at e
    generalize t.val 0 = b at *
    change Option (Fin 1) at b
    cases b with
    | none => rfl
    | some i => fin_cases i; contradiction
  have hv : t.val = fun _ => none := by
    funext n
    rw [← t.natural (show DeltaHom 0 n from ⟨fun _ => 0, fun _ _ _ => le_rfl⟩), z]
    rfl
  cases t
  congr

lemma nonzero : ∃ c : NormCochain (linear pointed) 1, c.val ≠ ((linear pointed).obj 1).zero := by
  let u := FreeAbelianGroup.of (some (0 : Fin 2))
  let v := FreeAbelianGroup.of (some (1 : Fin 2))
  refine ⟨⟨u - v, ?_⟩, ?_⟩
  · change ∀ j : Fin 1, FreeAbelianGroup.map (Option.map (codegen 0 j).fn) (u - v) = 0
    intro j
    rw [map_sub]
    unfold u v
    rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply, sub_eq_zero]
    exact congrArg FreeAbelianGroup.of (congrArg some (Subsingleton.elim (α := Fin 1)
      ((codegen 0 j).fn 0) ((codegen 0 j).fn 1)))
  · change u - v ≠ 0
    exact sub_ne_zero.mpr (fun h => (by decide : some (0 : Fin 2) ≠ some 1)
      (FreeAbelianGroup.of_injective h))

lemma vertical (M : CosimpSimpAb) (p q) (x : (M.obj p (q+2)).Carrier)
    (hx : IsVertNorm M p (q+2) x) (i : Fin (q+2)) :
    M.smap (coface q i) (vDiff M p (q+1) x) = (M.obj p q).zero := by
  rw [IsVertNorm] at hx
  have e := ff i.succ (0 : Fin (q+2)) (by simp)
  have e' : DeltaHom.comp (coface (q+1) i.succ) (coface q 0) =
      DeltaHom.comp (coface (q+1) 0) (coface q i) := e
  unfold vDiff
  change M.smap (coface q i) (M.smap (coface (q+1) 0) x) = _
  rw [← M.smap_comp, ← e', M.smap_comp]
  exact (congrArg (M.smap (coface q 0)) (hx i)).trans (M.smap_zero _)

lemma te {A : CosimplicialAb} {k} (x y : TotCochain A k) (h : x.eval = y.eval) : x = y := by
  cases x; cases y; congr

end OMA.Aux_mo_142539

open OMA.S_mo_142539 OMA.Aux_mo_142539

theorem OMA.solution : type_of% @OMA.S_mo_142539.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    refine ⟨norm A, square A, ?_, ?_⟩
    · intro k Φ
      constructor
      · intro m α h
        rw [td]
        exact vanish A (norm A k _ (toN A Φ).property) α h
      · intro m n γ α
        rw [td, td, A.map_comp]
    · intro k
      refine ⟨toN A, ofN A, ?_, ?_, fun _ => rfl, ?_, ?_⟩
      · intro Φ
        have h : (ofN A (toN A Φ)).eval = Φ.eval := by
          funext m α
          exact (Φ.natural α (DeltaHom.id k)).symm
        exact te _ _ h
      · intro a
        exact Subtype.ext (A.map_id k a.val)
      · intro a b c h m α
        exact (congrArg (A.map α) h).trans (A.map_add α _ _)
      · intro Φ
        rw [td, A.map_id]
  · intro M
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q
      exact ⟨fun u => ⟨u.val, u.property.symm⟩, fun v => ⟨v.val, v.property.symm⟩,
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · intro p q x h v
      constructor
      · rw [IsHorizNorm]
        have hn : IsNormalisedCochain (row M q) p x := by
          cases p with
          | zero => simp [IsNormalisedCochain]
          | succ p => exact h
        have hh := norm (row M q) p x hn
        rw [IsNormalisedCochain] at hh
        exact hh
      · cases q with
        | zero => simp [IsVertNorm]
        | succ q =>
          rw [IsVertNorm] at v ⊢
          intro i
          rw [← commute, v i]
          unfold hDiff
          rw [alt]
          change _ = 0
          apply Finset.sum_eq_zero
          intro j _
          split
          · exact M.cmap_zero _
          · rw [M.cmap_zero]; exact neg_zero
    · intro p q x h v
      constructor
      · cases p with
        | zero => simp [IsHorizNorm]
        | succ p =>
          rw [IsHorizNorm] at h ⊢
          intro j
          rw [vDiff, M.cmap_smap, h j, M.smap_zero]
      · cases q with
        | zero => simp [IsVertNorm]
        | succ q =>
          rw [IsVertNorm]
          intro i
          exact vertical M p q x v i.succ
    · exact fun p q x => square (row M q) p x
    · exact fun p q x h => vertical M p q x h 0
    · exact fun p q x => commute M (coface q 0) p x
  · intro X A ι h t
    have e (i : Fin 2) : A.map (coface 0 i) (ι 0 (t.val 0)) = ι 1 (t.val 1) := by
      rw [← h, t.natural]
    rw [cochainDiff, alt, Fin.sum_univ_two]
    simp only [e]
    change ι 1 (t.val 1) + -ι 1 (t.val 1) = 0
    exact add_neg_cancel _
  · exact ⟨pointed, linear pointed, fun _ => FreeAbelianGroup.of,
      fun _ _ _ _ => (FreeAbelianGroup.map_of_apply _).symm,
      fun _ => universal _, singleton, nonzero⟩
