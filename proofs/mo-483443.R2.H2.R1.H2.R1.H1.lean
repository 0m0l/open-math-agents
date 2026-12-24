import OMAReductions.R_mo_483443_R2_H2_R1_H2_R1

/-!
# Proof of `mo-483443.R2.H2.R1.H2.R1.H1`

By compactness of first-order logic (`FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`),
expanding `L` by three constants `c_a, c_b, c_o : Fin 3` and taking
- the image of `L.completeTheory ℕ`,
- `c_o + c_o ≠ c_o` and `∀ v, v + v ≠ v → ∃ w, c_o + w = v`,
- `S(c_a)`, `S(c_b)`, `dp (r + 1) c_a`, `dp (r + 1) c_b`, `sp (r + 1) c_a`, `¬ sp (r + 1) c_b`,
- for every `m : ℕ`, `∃ z, z + z ≠ z ∧ ((m + 1) • c_o) + z = c_a` and likewise for `c_b`,

every finite subset is satisfied in `ℕ` with `c_o = 1` and arbitrarily large `a, b` drawn from
the padding hypothesis `hpad` applied to a node of depth `r + 2` from `hrt (r + 2)`.
Taking the `L`-reduct of a model yields `(X, N, a, b)` witnessing `H1`.
-/

namespace OMA.P_mo_483443_R2_H2_R1_H2_R1_H1

open FirstOrder FirstOrder.Language

private abbrev L : FirstOrder.Language.{0, 0} :=
  ⟨fun | 2 => Unit | _ => Empty, fun | 1 => Bool | 2 => Unit | _ => Empty⟩

private abbrev Lab : FirstOrder.Language.{0, 0} :=
  ⟨fun | 0 => Fin 3 | 2 => Unit | _ => Empty, fun | 1 => Bool | 2 => Unit | _ => Empty⟩

private def toLab : L →ᴸ Lab where
  onFunction
    | 2, _ => ()
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  onRelation
    | 1, b => b
    | 2, () => ()
    | 0, r => r.elim
    | _ + 3, r => r.elim

private abbrev tAdd {α : Type} (t₁ t₂ : Lab.Term α) : Lab.Term α :=
  Term.func (l := 2) () ![t₁, t₂]

private abbrev cA {α : Type} : Lab.Term α := Term.func (l := 0) (0 : Fin 3) Fin.elim0
private abbrev cB {α : Type} : Lab.Term α := Term.func (l := 0) (1 : Fin 3) Fin.elim0
private abbrev cO {α : Type} : Lab.Term α := Term.func (l := 0) (2 : Fin 3) Fin.elim0

private def nO {α : Type} : ℕ → Lab.Term α
  | 0 => cO
  | m + 1 => tAdd (nO m) cO

private abbrev fAnd {L' : FirstOrder.Language} {α : Type} {k : ℕ}
    (φ ψ : L'.BoundedFormula α k) : L'.BoundedFormula α k :=
  φ.imp ψ.not |>.not

private abbrev fEx {L' : FirstOrder.Language} {α : Type} {k : ℕ}
    (φ : L'.BoundedFormula α (k + 1)) : L'.BoundedFormula α k :=
  (BoundedFormula.all φ.not).not

private abbrev bv {L' : FirstOrder.Language} {α : Type} {k : ℕ} (i : Fin k) : L'.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr i)

private abbrev fS {k : ℕ} (t : Lab.Term (Empty ⊕ Fin k)) : Lab.BoundedFormula Empty k :=
  BoundedFormula.rel (l := 1) false ![t]

private abbrev fP {k : ℕ} (t : Lab.Term (Empty ⊕ Fin k)) : Lab.BoundedFormula Empty k :=
  BoundedFormula.rel (l := 1) true ![t]

private abbrev fE {k : ℕ} (t₁ t₂ : Lab.Term (Empty ⊕ Fin k)) : Lab.BoundedFormula Empty k :=
  BoundedFormula.rel (l := 2) () ![t₁, t₂]

private abbrev wk {k : ℕ} (t : Lab.Term (Empty ⊕ Fin k)) : Lab.Term (Empty ⊕ Fin (k + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

private def fSep : ∀ (d : ℕ) {k : ℕ}, Lab.Term (Empty ⊕ Fin k) → Lab.BoundedFormula Empty k
  | 0, _, t => fP t
  | d + 1, k, t =>
      BoundedFormula.all ((fE (wk t) (bv ⟨k, Nat.lt_succ_self k⟩)).imp
        (fSep d (bv ⟨k, Nat.lt_succ_self k⟩)).not)

private def fDep : ∀ (d : ℕ) {k : ℕ}, Lab.Term (Empty ⊕ Fin k) → Lab.BoundedFormula Empty k
  | 0, k, t =>
      BoundedFormula.all (fE (wk t) (bv ⟨k, Nat.lt_succ_self k⟩)).not
  | d + 1, k, t =>
      fAnd
        (BoundedFormula.all ((fE (wk t) (bv ⟨k, Nat.lt_succ_self k⟩)).imp
          (fDep d (bv ⟨k, Nat.lt_succ_self k⟩))))
        (fEx (fE (wk t) (bv ⟨k, Nat.lt_succ_self k⟩)))

private def fNeDouble : Lab.Sentence :=
  (BoundedFormula.equal (tAdd cO cO) cO).not

private def fMinOne : Lab.Sentence :=
  BoundedFormula.all
    ((BoundedFormula.equal (tAdd (bv 0) (bv 0)) (bv 0)).not.imp
      (fEx (BoundedFormula.equal (tAdd cO (bv 1)) (bv 0))))

private def fGtO (m : ℕ) (c : Lab.Term (Empty ⊕ Fin 0)) : Lab.Sentence :=
  fEx (fAnd
    (BoundedFormula.equal (tAdd (bv 0) (bv 0)) (bv 0)).not
    (BoundedFormula.equal (tAdd (nO m) (bv 0)) (wk c)))

private def termDepth {α : Type} : Lab.Term α → ℕ
  | .var _ => 0
  | .func (l := 0) _ _ => 0
  | .func (l := n + 1) _ args => 1 + termDepth (args ⟨0, Nat.zero_lt_succ n⟩)

private def bfDepth : ∀ {k : ℕ}, Lab.BoundedFormula Empty k → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (termDepth t₁) (termDepth t₂)
  | _, .rel _ ts => (List.ofFn (fun i => termDepth (ts i))).foldl max 0
  | _, .imp φ ψ => max (bfDepth φ) (bfDepth ψ)
  | _, .all φ => bfDepth φ

private lemma termDepth_nO {α : Type} (m : ℕ) : termDepth (nO (α := α) m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show 1 + termDepth (nO m) = m + 1
      rw [ih]; omega

private lemma bfDepth_fGtO_ge (m : ℕ) (c : Lab.Term (Empty ⊕ Fin 0)) :
    m ≤ bfDepth (fGtO m c) := by
  have h1 : m ≤ termDepth (tAdd (nO (α := Empty ⊕ Fin 1) m) (bv 0)) := by
    show m ≤ 1 + termDepth (nO m)
    rw [termDepth_nO]; omega
  dsimp only [fGtO, fEx, fAnd, bfDepth]
  omega

private lemma rm_wk {X : Type} (N : Lab.Structure X) {k : ℕ}
    (v : Empty → X) (xs : Fin k → X) (y : X) (t : Lab.Term (Empty ⊕ Fin k)) :
    letI := N
    (wk t).realize (Sum.elim v (Fin.snoc xs y)) = t.realize (Sum.elim v xs) := by
  letI := N
  unfold wk
  rw [Term.realize_relabel]
  congr 1; funext s
  cases s with
  | inl e => exact e.elim
  | inr i => exact Fin.snoc_castSucc (α := fun _ => X) y xs i

private lemma rm_tAdd {X : Type} (N : Lab.Structure X) {α : Type}
    (v : α → X) (t₁ t₂ : Lab.Term α) :
    letI := N
    (tAdd t₁ t₂).realize v = N.funMap (n := 2) () ![t₁.realize v, t₂.realize v] := by
  letI := N
  show N.funMap (n := 2) () (fun i => (![t₁, t₂] i).realize v) = _
  congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private lemma rm_nO {X : Type} (N : Lab.Structure X) {α : Type} (v : α → X) (m : ℕ) :
    letI := N
    (nO m).realize v =
      Nat.rec (N.funMap (n := 0) (2 : Fin 3) Fin.elim0)
        (fun _ t => N.funMap (n := 2) () ![t, N.funMap (n := 0) (2 : Fin 3) Fin.elim0]) m := by
  letI := N
  induction m with
  | zero =>
      show N.funMap (n := 0) (2 : Fin 3) _ = N.funMap (n := 0) (2 : Fin 3) Fin.elim0
      congr 1; funext i; exact Fin.elim0 i
  | succ m ih =>
      rw [nO, rm_tAdd N, ih]
      congr 1; funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
          show N.funMap (n := 0) (2 : Fin 3) _ = N.funMap (n := 0) (2 : Fin 3) Fin.elim0
          congr 1; funext j; exact Fin.elim0 j

private lemma rm_eq {X : Type} (N : Lab.Structure X) {k : ℕ}
    (v : Empty → X) (xs : Fin k → X) (t₁ t₂ : Lab.Term (Empty ⊕ Fin k)) :
    letI := N
    (BoundedFormula.equal t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  Iff.rfl

private lemma rm_and {X : Type} (N : Lab.Structure X) {k : ℕ}
    (v : Empty → X) (xs : Fin k → X) (φ ψ : Lab.BoundedFormula Empty k) :
    letI := N
    (fAnd φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  letI := N
  show ((φ.Realize v xs → (ψ.Realize v xs → False)) → False) ↔ _
  tauto

private lemma rm_ex {X : Type} (N : Lab.Structure X) {k : ℕ}
    (v : Empty → X) (xs : Fin k → X) (φ : Lab.BoundedFormula Empty (k + 1)) :
    letI := N
    (fEx φ).Realize v xs ↔ ∃ z : X, φ.Realize v (Fin.snoc xs z) := by
  letI := N
  show ((∀ z : X, φ.Realize v (Fin.snoc xs z) → False) → False) ↔ _
  exact ⟨fun h => by by_contra hne; exact h (fun z hz => hne ⟨z, hz⟩),
    fun ⟨z, hz⟩ h => h z hz⟩

private lemma rm_fE {X : Type} (N : Lab.Structure X) {k : ℕ}
    (v : Empty → X) (xs : Fin k → X) (t₁ t₂ : Lab.Term (Empty ⊕ Fin k)) :
    letI := N
    (fE t₁ t₂).Realize v xs ↔ N.RelMap (n := 2) () ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  letI := N
  show N.RelMap (n := 2) () (fun i => (![t₁, t₂] i).realize _) ↔ _
  have hfun : (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim v xs)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun]

private lemma rm_fSep {X : Type} (N : Lab.Structure X) :
    letI := N
    let sp : ℕ → X → Prop := Nat.rec (fun x => N.RelMap (n := 1) true ![x])
      (fun _ h x => ∀ y, N.RelMap (n := 2) () ![x, y] → ¬ h y)
    ∀ (d : ℕ) {k : ℕ} (v : Empty → X) (xs : Fin k → X) (t : Lab.Term (Empty ⊕ Fin k)),
      (fSep d t).Realize v xs ↔ sp d (t.realize (Sum.elim v xs)) := by
  letI := N
  intro sp d
  induction d with
  | zero =>
      intro k v xs t
      show N.RelMap (n := 1) true (fun i => (![t] i).realize _) ↔ N.RelMap (n := 1) true ![t.realize _]
      have hfun : (fun i : Fin 1 => (![t] i).realize (Sum.elim v xs)) = ![t.realize (Sum.elim v xs)] := by
        funext i; match i with | ⟨0, _⟩ => rfl
      rw [hfun]
  | succ d ih =>
      intro k v xs t
      unfold fSep
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not]
      refine forall_congr' (fun y => ?_)
      have hlast : (bv ⟨k, Nat.lt_succ_self k⟩ : Lab.Term (Empty ⊕ Fin (k + 1))).realize
          (Sum.elim v (Fin.snoc xs y)) = y := Fin.snoc_last (α := fun _ => X) y xs
      rw [rm_fE N, rm_wk N, hlast, ih, hlast]

private lemma rm_fDep {X : Type} (N : Lab.Structure X) :
    letI := N
    let dp : ℕ → X → Prop := Nat.rec (fun x => ∀ y, ¬ N.RelMap (n := 2) () ![x, y])
      (fun _ h x => (∀ y, N.RelMap (n := 2) () ![x, y] → h y) ∧ ∃ y, N.RelMap (n := 2) () ![x, y])
    ∀ (d : ℕ) {k : ℕ} (v : Empty → X) (xs : Fin k → X) (t : Lab.Term (Empty ⊕ Fin k)),
      (fDep d t).Realize v xs ↔ dp d (t.realize (Sum.elim v xs)) := by
  letI := N
  intro dp d
  induction d with
  | zero =>
      intro k v xs t
      unfold fDep
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_not]
      refine forall_congr' (fun y => not_congr ?_)
      have hlast : (bv ⟨k, Nat.lt_succ_self k⟩ : Lab.Term (Empty ⊕ Fin (k + 1))).realize
          (Sum.elim v (Fin.snoc xs y)) = y := Fin.snoc_last (α := fun _ => X) y xs
      rw [rm_fE N, rm_wk N, hlast]
  | succ d ih =>
      intro k v xs t
      unfold fDep
      rw [rm_and N, BoundedFormula.realize_all, rm_ex N]
      have hE : ∀ y : X, (fE (wk t) (bv ⟨k, Nat.lt_succ_self k⟩)).Realize v (Fin.snoc xs y) ↔
          N.RelMap (n := 2) () ![t.realize (Sum.elim v xs), y] := fun y => by
        have hlast : (bv ⟨k, Nat.lt_succ_self k⟩ : Lab.Term (Empty ⊕ Fin (k + 1))).realize
            (Sum.elim v (Fin.snoc xs y)) = y := Fin.snoc_last (α := fun _ => X) y xs
        rw [rm_fE N, rm_wk N, hlast]
      constructor
      · rintro ⟨h1, y, hy⟩
        refine ⟨fun z hz => ?_, y, (hE y).mp hy⟩
        have hz' := (ih v (Fin.snoc xs z) (bv ⟨k, Nat.lt_succ_self k⟩)).mp (h1 z ((hE z).mpr hz))
        have hlast : (bv ⟨k, Nat.lt_succ_self k⟩ : Lab.Term (Empty ⊕ Fin (k + 1))).realize
            (Sum.elim v (Fin.snoc xs z)) = z := Fin.snoc_last (α := fun _ => X) z xs
        rwa [hlast] at hz'
      · rintro ⟨h1, y, hy⟩
        refine ⟨fun z hz => ?_, y, (hE y).mpr hy⟩
        have hrec := ih v (Fin.snoc xs z) (bv ⟨k, Nat.lt_succ_self k⟩)
        have hlast : (bv ⟨k, Nat.lt_succ_self k⟩ : Lab.Term (Empty ⊕ Fin (k + 1))).realize
            (Sum.elim v (Fin.snoc xs z)) = z := Fin.snoc_last (α := fun _ => X) z xs
        rw [hlast] at hrec
        exact hrec.mpr (h1 z ((hE z).mp hz))

private def expandLab (M : L.Structure ℕ) (a b : ℕ) : Lab.Structure ℕ where
  funMap {n} f x := match n, f with
    | 0, c => ![a, b, 1] c
    | 2, () => M.funMap (n := 2) () x
    | 1, e => e.elim
    | _ + 3, e => e.elim
  RelMap {n} r x := match n, r with
    | 1, bl => M.RelMap (n := 1) bl x
    | 2, () => M.RelMap (n := 2) () x
    | 0, e => e.elim
    | _ + 3, e => e.elim

private lemma expandLab_isExp (M : L.Structure ℕ) (a b : ℕ) :
    letI : L.Structure ℕ := M
    letI : Lab.Structure ℕ := expandLab M a b
    toLab.IsExpansionOn ℕ := by
  letI : L.Structure ℕ := M
  letI : Lab.Structure ℕ := expandLab M a b
  refine ⟨fun {n} f x => ?_, fun {n} r x => ?_⟩
  · match n, f with
    | 2, () => rfl
    | 0, e => exact e.elim
    | 1, e => exact e.elim
    | _ + 3, e => exact e.elim
  · match n, r with
    | 1, false => rfl
    | 1, true => rfl
    | 2, () => rfl
    | 0, e => exact e.elim
    | _ + 3, e => exact e.elim

private def sepTh (T : L.Theory) (d : ℕ) : Lab.Theory :=
  (toLab.onBoundedFormula '' T) ∪
    {fNeDouble, fMinOne, fS cA, fS cB, fDep d cA, fDep d cB, fSep d cA, (fSep d cB).not} ∪
    (Set.range (fun m : ℕ => fGtO m cA)) ∪
    (Set.range (fun m : ℕ => fGtO m cB))

private lemma reduct_models_image {X : Type} (NX : Lab.Structure X) (T : L.Theory)
    (h : @Theory.Model Lab X NX (toLab.onBoundedFormula '' T)) :
    @Theory.Model L X (@LHom.reduct L Lab toLab X NX) T := by
  letI : L.Structure X := @LHom.reduct L Lab toLab X NX
  letI : Lab.Structure X := NX
  haveI : toLab.IsExpansionOn X := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨fun ψ hψT => (toLab.realize_onBoundedFormula ψ).mp
    (h.realize_of_mem (toLab.onBoundedFormula ψ) ⟨ψ, hψT, rfl⟩)⟩

theorem main : OMA.R_mo_483443_R2_H2_R1_H2_R1.H1 := by
  classical
  intro M
  letI : L.Structure ℕ := M
  intro S P E sep dep hadd hES _ _ _ hrt hpad r
  let T : L.Theory := L.completeTheory ℕ
  let d : ℕ := r + 1
  have hlarge : ∀ K : ℕ, ∃ a b : ℕ,
      K < a ∧ K < b ∧ S a ∧ S b ∧ dep d a ∧ dep d b ∧ sep d a ∧ ¬ sep d b := by
    intro K
    obtain ⟨p, hpS, hpD, hpF⟩ := (hrt (d + 1)).2
    have ⟨⟨fF, hfF_inj, hfF⟩, hfT_ex, _⟩ := hpad d (K + 2) p hpS hpD
    obtain ⟨fT, hfT_inj, hfT⟩ := hfT_ex hpF
    have hex_gt : ∀ f : Fin (K + 2) → ℕ, f.Injective → ∃ i : Fin (K + 2), K < f i := by
      intro f hf
      by_contra hall
      push_neg at hall
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin (K + 2) => (⟨f i, by have := hall i; omega⟩ : Fin (K + 1)))
        (fun i j h => hf (congrArg Fin.val h))
      simp at hcard
    obtain ⟨iT, hiT⟩ := hex_gt fT hfT_inj
    obtain ⟨iF, hiF⟩ := hex_gt fF hfF_inj
    exact ⟨fT iT, fF iF, hiT, hiF,
      (hES p (fT iT) (hfT iT).1).2, (hES p (fF iF) (hfF iF).1).2,
      hpD.1 (fT iT) (hfT iT).1, hpD.1 (fF iF) (hfF iF).1,
      (hfT iT).2, (hfF iF).2⟩
  have hfin : (sepTh T d).IsFinitelySatisfiable := by
    intro F hF
    let K : ℕ := F.sup (fun φ => bfDepth φ + 2)
    obtain ⟨a, b, haK, hbK, hSa, hSb, hDa, hDb, hTa, hFb⟩ := hlarge K
    letI : Lab.Structure ℕ := expandLab M a b
    haveI : toLab.IsExpansionOn ℕ := expandLab_isExp M a b
    have hnat_nO : ∀ (v : Empty ⊕ Fin 1 → ℕ) (m : ℕ),
        (nO m).realize v = m + 1 := by
      intro v m
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [nO, rm_tAdd (expandLab M a b), ih]
          show M.funMap (n := 2) () ![m + 1, 1] = m + 2
          rw [hadd]; simp
    have hmod : ℕ ⊨ (F : Lab.Theory) := by
      rw [Theory.model_iff]
      intro φ hφF
      have hφT := hF hφF
      rcases hφT with ((⟨ψ, hψT, rfl⟩ | hmid) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · exact (toLab.realize_onBoundedFormula ψ).mpr (mem_completeTheory.mp hψT)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
        rcases hmid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro heq
          have : (tAdd cO cO).realize (Sum.elim (@default (Empty → ℕ) Unique.instInhabited) Fin.elim0) =
              cO.realize (Sum.elim (@default (Empty → ℕ) Unique.instInhabited) Fin.elim0) := heq
          rw [rm_tAdd (expandLab M a b)] at this
          have h' : M.funMap (n := 2) () ![1, 1] = 1 := this
          rw [hadd] at h'; simp at h'
        · intro x hx
          rw [rm_ex (expandLab M a b)]
          have hx_ne : x ≠ 0 := fun h0 => hx (by
            rw [rm_eq (expandLab M a b), rm_tAdd (expandLab M a b)]
            show M.funMap (n := 2) () ![x, x] = x
            rw [hadd, h0]; simp)
          refine ⟨x - 1, ?_⟩
          rw [rm_eq (expandLab M a b), rm_tAdd (expandLab M a b)]
          show M.funMap (n := 2) () ![1, x - 1] = x
          rw [hadd]; simp; omega
        · show M.RelMap (n := 1) false (fun i => (![cA] i).realize _)
          convert hSa using 1; congr 1; funext i; match i with | ⟨0, _⟩ => rfl
        · show M.RelMap (n := 1) false (fun i => (![cB] i).realize _)
          convert hSb using 1; congr 1; funext i; match i with | ⟨0, _⟩ => rfl
        · exact (rm_fDep (expandLab M a b) d _ _ cA).mpr hDa
        · exact (rm_fDep (expandLab M a b) d _ _ cB).mpr hDb
        · exact (rm_fSep (expandLab M a b) d _ _ cA).mpr hTa
        · exact fun h => hFb ((rm_fSep (expandLab M a b) d _ _ cB).mp h)
      · have hm_le : m + 2 ≤ K :=
          le_trans (Nat.add_le_add_right (bfDepth_fGtO_ge m cA) 2)
            (Finset.le_sup (f := fun φ : Lab.Sentence => bfDepth φ + 2) hφF)
        rw [Sentence.Realize, Formula.Realize]; dsimp only [fGtO]; rw [rm_ex (expandLab M a b)]
        refine ⟨a - (m + 1), (rm_and (expandLab M a b) _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · intro heq
          have h' : M.funMap (n := 2) () ![a - (m + 1), a - (m + 1)] = a - (m + 1) := by
            rw [rm_eq (expandLab M a b), rm_tAdd (expandLab M a b)] at heq; exact heq
          rw [hadd] at h'; simp at h'; omega
        · rw [rm_eq (expandLab M a b), rm_tAdd (expandLab M a b), hnat_nO, rm_wk (expandLab M a b)]
          show M.funMap (n := 2) () ![m + 1, a - (m + 1)] = a
          rw [hadd]; simp; omega
      · have hm_le : m + 2 ≤ K :=
          le_trans (Nat.add_le_add_right (bfDepth_fGtO_ge m cB) 2)
            (Finset.le_sup (f := fun φ : Lab.Sentence => bfDepth φ + 2) hφF)
        rw [Sentence.Realize, Formula.Realize]; dsimp only [fGtO]; rw [rm_ex (expandLab M a b)]
        refine ⟨b - (m + 1), (rm_and (expandLab M a b) _ _ _ _).mpr ⟨?_, ?_⟩⟩
        · intro heq
          have h' : M.funMap (n := 2) () ![b - (m + 1), b - (m + 1)] = b - (m + 1) := by
            rw [rm_eq (expandLab M a b), rm_tAdd (expandLab M a b)] at heq; exact heq
          rw [hadd] at h'; simp at h'; omega
        · rw [rm_eq (expandLab M a b), rm_tAdd (expandLab M a b), hnat_nO, rm_wk (expandLab M a b)]
          show M.funMap (n := 2) () ![m + 1, b - (m + 1)] = b
          rw [hadd]; simp; omega
    exact ⟨Theory.ModelType.of (F : Lab.Theory) ℕ⟩
  obtain ⟨X⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  let N : L.Structure X := toLab.reduct X
  let a : X := X.struc.funMap (n := 0) (0 : Fin 3) Fin.elim0
  let b : X := X.struc.funMap (n := 0) (1 : Fin 3) Fin.elim0
  let o : X := X.struc.funMap (n := 0) (2 : Fin 3) Fin.elim0
  have hred : letI : L.Structure X := N; letI : Lab.Structure X := X.struc; toLab.IsExpansionOn X :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  letI : L.Structure X := N
  refine ⟨X, N, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact reduct_models_image X.struc (L.completeTheory ℕ)
      ⟨fun φ hφ => X.is_model.realize_of_mem φ (Or.inl (Or.inl (Or.inl hφ)))⟩
  · have h := X.is_model.realize_of_mem (fS cA) (Or.inl (Or.inl (Or.inr (by simp))))
    show X.struc.RelMap (n := 1) false ![a]
    have hfun : (fun i : Fin 1 => (![cA] i).realize
        (Sum.elim (@default (Empty → X) Unique.instInhabited) Fin.elim0)) = ![a] := by
      funext i
      match i with
      | ⟨0, _⟩ =>
          show X.struc.funMap (n := 0) (0 : Fin 3) _ = X.struc.funMap (n := 0) (0 : Fin 3) Fin.elim0
          congr 1; funext j; exact Fin.elim0 j
    rwa [← hfun]
  · have h := X.is_model.realize_of_mem (fS cB) (Or.inl (Or.inl (Or.inr (by simp))))
    show X.struc.RelMap (n := 1) false ![b]
    have hfun : (fun i : Fin 1 => (![cB] i).realize
        (Sum.elim (@default (Empty → X) Unique.instInhabited) Fin.elim0)) = ![b] := by
      funext i
      match i with
      | ⟨0, _⟩ =>
          show X.struc.funMap (n := 0) (1 : Fin 3) _ = X.struc.funMap (n := 0) (1 : Fin 3) Fin.elim0
          congr 1; funext j; exact Fin.elim0 j
    rwa [← hfun]
  · have h := (rm_fDep X.struc d _ _ cA).mp
      (X.is_model.realize_of_mem (fDep d cA) (Or.inl (Or.inl (Or.inr (by simp)))))
    have hca : ∀ v : Empty ⊕ Fin 0 → X, cA.realize v = a := fun _ => by
      show X.struc.funMap (n := 0) (0 : Fin 3) _ = X.struc.funMap (n := 0) (0 : Fin 3) Fin.elim0
      congr 1; funext j; exact Fin.elim0 j
    rwa [hca] at h
  · have h := (rm_fDep X.struc d _ _ cB).mp
      (X.is_model.realize_of_mem (fDep d cB) (Or.inl (Or.inl (Or.inr (by simp)))))
    have hcb : ∀ v : Empty ⊕ Fin 0 → X, cB.realize v = b := fun _ => by
      show X.struc.funMap (n := 0) (1 : Fin 3) _ = X.struc.funMap (n := 0) (1 : Fin 3) Fin.elim0
      congr 1; funext j; exact Fin.elim0 j
    rwa [hcb] at h
  · have h := (rm_fSep X.struc d _ _ cA).mp
      (X.is_model.realize_of_mem (fSep d cA) (Or.inl (Or.inl (Or.inr (by simp)))))
    have hca : ∀ v : Empty ⊕ Fin 0 → X, cA.realize v = a := fun _ => by
      show X.struc.funMap (n := 0) (0 : Fin 3) _ = X.struc.funMap (n := 0) (0 : Fin 3) Fin.elim0
      congr 1; funext j; exact Fin.elim0 j
    rwa [hca] at h
  · intro hsp
    have h := X.is_model.realize_of_mem (fSep d cB).not (Or.inl (Or.inl (Or.inr (by simp))))
    apply h
    apply (rm_fSep X.struc d _ _ cB).mpr
    have hcb : ∀ v : Empty ⊕ Fin 0 → X, cB.realize v = b := fun _ => by
      show X.struc.funMap (n := 0) (1 : Fin 3) _ = X.struc.funMap (n := 0) (1 : Fin 3) Fin.elim0
      congr 1; funext j; exact Fin.elim0 j
    rwa [hcb]
  · refine ⟨o, ?_, ?_, ?_⟩
    · have h := X.is_model.realize_of_mem fNeDouble (Or.inl (Or.inl (Or.inr (by simp))))
      intro heq; apply h
      rw [rm_eq X.struc, rm_tAdd X.struc]
      have hco : ∀ v : Empty ⊕ Fin 0 → X, cO.realize v = o := fun _ => by
        show X.struc.funMap (n := 0) (2 : Fin 3) _ = X.struc.funMap (n := 0) (2 : Fin 3) Fin.elim0
        congr 1; funext j; exact Fin.elim0 j
      rwa [hco]
    · intro x hx
      have h := X.is_model.realize_of_mem fMinOne (Or.inl (Or.inl (Or.inr (by simp)))) x
      have hx' : (BoundedFormula.equal (tAdd (bv 0) (bv 0)) (bv 0)).not.Realize
          (@default (Empty → X) Unique.instInhabited) (Fin.snoc (default : Fin 0 → X) x) := by
        intro heq; apply hx
        rw [rm_eq X.struc, rm_tAdd X.struc] at heq; exact heq
      obtain ⟨w, hw⟩ := (rm_ex X.struc _ _ _).mp (h hx')
      refine ⟨w, ?_⟩
      rw [rm_eq X.struc, rm_tAdd X.struc] at hw
      have hco : ∀ v : Empty ⊕ Fin 2 → X, cO.realize v = o := fun _ => by
        show X.struc.funMap (n := 0) (2 : Fin 3) _ = X.struc.funMap (n := 0) (2 : Fin 3) Fin.elim0
        congr 1; funext j; exact Fin.elim0 j
      rwa [hco] at hw
    · intro m
      have h := X.is_model.realize_of_mem (fGtO m cA) (Or.inl (Or.inr ⟨m, rfl⟩))
      obtain ⟨z, hz⟩ := (rm_ex X.struc _ _ _).mp h
      obtain ⟨hz_ne, hz_eq⟩ := (rm_and X.struc _ _ _ _).mp hz
      refine ⟨z, ?_, ?_⟩
      · intro heq; apply hz_ne
        rw [rm_eq X.struc, rm_tAdd X.struc]; exact heq
      · rw [rm_eq X.struc, rm_tAdd X.struc, rm_nO X.struc, rm_wk X.struc] at hz_eq
        have hca : ∀ v : Empty ⊕ Fin 0 → X, cA.realize v = a := fun _ => by
          show X.struc.funMap (n := 0) (0 : Fin 3) _ = X.struc.funMap (n := 0) (0 : Fin 3) Fin.elim0
          congr 1; funext j; exact Fin.elim0 j
        rwa [hca] at hz_eq
  · refine ⟨o, ?_, ?_, ?_⟩
    · have h := X.is_model.realize_of_mem fNeDouble (Or.inl (Or.inl (Or.inr (by simp))))
      intro heq; apply h
      rw [rm_eq X.struc, rm_tAdd X.struc]
      have hco : ∀ v : Empty ⊕ Fin 0 → X, cO.realize v = o := fun _ => by
        show X.struc.funMap (n := 0) (2 : Fin 3) _ = X.struc.funMap (n := 0) (2 : Fin 3) Fin.elim0
        congr 1; funext j; exact Fin.elim0 j
      rwa [hco]
    · intro x hx
      have h := X.is_model.realize_of_mem fMinOne (Or.inl (Or.inl (Or.inr (by simp)))) x
      have hx' : (BoundedFormula.equal (tAdd (bv 0) (bv 0)) (bv 0)).not.Realize
          (@default (Empty → X) Unique.instInhabited) (Fin.snoc (default : Fin 0 → X) x) := by
        intro heq; apply hx
        rw [rm_eq X.struc, rm_tAdd X.struc] at heq; exact heq
      obtain ⟨w, hw⟩ := (rm_ex X.struc _ _ _).mp (h hx')
      refine ⟨w, ?_⟩
      rw [rm_eq X.struc, rm_tAdd X.struc] at hw
      have hco : ∀ v : Empty ⊕ Fin 2 → X, cO.realize v = o := fun _ => by
        show X.struc.funMap (n := 0) (2 : Fin 3) _ = X.struc.funMap (n := 0) (2 : Fin 3) Fin.elim0
        congr 1; funext j; exact Fin.elim0 j
      rwa [hco] at hw
    · intro m
      have h := X.is_model.realize_of_mem (fGtO m cB) (Or.inr ⟨m, rfl⟩)
      obtain ⟨z, hz⟩ := (rm_ex X.struc _ _ _).mp h
      obtain ⟨hz_ne, hz_eq⟩ := (rm_and X.struc _ _ _ _).mp hz
      refine ⟨z, ?_, ?_⟩
      · intro heq; apply hz_ne
        rw [rm_eq X.struc, rm_tAdd X.struc]; exact heq
      · rw [rm_eq X.struc, rm_tAdd X.struc, rm_nO X.struc, rm_wk X.struc] at hz_eq
        have hcb : ∀ v : Empty ⊕ Fin 0 → X, cB.realize v = b := fun _ => by
          show X.struc.funMap (n := 0) (1 : Fin 3) _ = X.struc.funMap (n := 0) (1 : Fin 3) Fin.elim0
          congr 1; funext j; exact Fin.elim0 j
        rwa [hcb] at hz_eq

end OMA.P_mo_483443_R2_H2_R1_H2_R1_H1
