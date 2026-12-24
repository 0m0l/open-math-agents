import OMAStatements.S_mo_254994

/-!
# Undecidability of the First-Order Theory of the Covering-Family Order

We refute `OMA.S_mo_254994.main` by proving that for *every* membership structure `(M, mem)`
satisfying the five elementary set-theoretic axioms `IsSetModel M mem` (extensionality, empty set,
unordered pairing, union, and irreflexivity of membership — satisfied by `ZFSet.{0}` and by every
model of ZFC, standard or non-standard), the first-order theory of the covering-family preorder
`(M, coveringLe mem)` is undecidable.

Proof outline:
1. **Graph interpretation in `(M, ≤)`**: In any `IsSetModel`, `∅`, `{∅}`, singleton-of-singleton
   atoms `{{u}}`, and pair-of-atoms edges `{{u, v}}` are first-order definable purely from `≤`,
   and `sUnion A` provides arbitrarily many fresh atoms outside any element `A ∈ M`.
2. **Bounded recursive-evaluation system**: An explicit 10-rule inductive derivation system
   `Derives k c x y` is proved sound and complete for `Nat.Partrec.Code.eval`, yielding recursive
   inseparability of `{c | 0 ∈ c.eval c.encodeCode}` and `{c | 1 ∈ c.eval c.encodeCode}`.
3. **Comparison-of-witnesses separator sentence**: For each `c : Nat.Partrec.Code`, a computable
   sentence `sepSentence c` asserts that there exists a finite-arithmetic witness `W₁` certifying
   `0 ∈ c.eval c.encodeCode` at step `k₁` such that every witness `W₂` certifying
   `1 ∈ c.eval c.encodeCode` at step `k₂` receives a backward-closed initial-segment embedding
   from `W₁` up to `k₁ ≤ k₂`. This forces `sepSentence c` to hold in every `IsSetModel` when
   `0 ∈ c.eval c.encodeCode` and to fail in every `IsSetModel` when `1 ∈ c.eval c.encodeCode`,
   even in non-standard models.
4. **Computable reduction**: `fun c => (sepSentence c).code` is proved computable via primitive
   recursion (`Primrec.nat_rec` and `Primrec.nat_strong_rec`), reducing recursive inseparability
   to `HasDecidableCoveringTheory M mem`.
-/

namespace OMA.P_mo_254994

open OMA.S_mo_254994

/-! ### Part 1: Set-Model Primitives and Covering-Family Interpretation -/

lemma zfset_isSetModel : IsSetModel ZFSet.{0} (· ∈ ·) := by
  refine ⟨fun _ _ h => ZFSet.ext h, ⟨∅, ZFSet.notMem_empty⟩,
    fun a b => ⟨{a, b}, fun _ => ZFSet.mem_pair⟩,
    fun A => ⟨A.sUnion, fun _ => ZFSet.mem_sUnion⟩, ZFSet.mem_irrefl⟩

lemma formula_code_injective : Function.Injective Formula.code := by
  intro φ ψ h
  induction φ generalizing ψ with
  | le x y =>
    cases ψ with
    | le x' y' =>
      have h1 := congrArg (fun n => (Nat.unpair n).2) h
      simp only [Formula.code, Nat.unpair_pair] at h1
      have hx := congrArg (fun n => (Nat.unpair n).1) h1
      have hy := congrArg (fun n => (Nat.unpair n).2) h1
      simp only [Nat.unpair_pair] at hx hy
      rw [hx, hy]
    | _ =>
      have h0 := congrArg (fun n => (Nat.unpair n).1) h
      simp only [Formula.code, Nat.unpair_pair] at h0
      omega
  | eq x y =>
    cases ψ with
    | eq x' y' =>
      have h1 := congrArg (fun n => (Nat.unpair n).2) h
      simp only [Formula.code, Nat.unpair_pair] at h1
      have hx := congrArg (fun n => (Nat.unpair n).1) h1
      have hy := congrArg (fun n => (Nat.unpair n).2) h1
      simp only [Nat.unpair_pair] at hx hy
      rw [hx, hy]
    | _ =>
      have h0 := congrArg (fun n => (Nat.unpair n).1) h
      simp only [Formula.code, Nat.unpair_pair] at h0
      omega
  | neg φ ih =>
    cases ψ with
    | neg ψ' =>
      have h1 := congrArg (fun n => (Nat.unpair n).2) h
      simp only [Formula.code, Nat.unpair_pair] at h1
      exact congrArg Formula.neg (ih h1)
    | _ =>
      have h0 := congrArg (fun n => (Nat.unpair n).1) h
      simp only [Formula.code, Nat.unpair_pair] at h0
      omega
  | conj φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | conj ψ₁ ψ₂ =>
      have h1 := congrArg (fun n => (Nat.unpair n).2) h
      simp only [Formula.code, Nat.unpair_pair] at h1
      have hc1 := congrArg (fun n => (Nat.unpair n).1) h1
      have hc2 := congrArg (fun n => (Nat.unpair n).2) h1
      simp only [Nat.unpair_pair] at hc1 hc2
      rw [ih₁ hc1, ih₂ hc2]
    | _ =>
      have h0 := congrArg (fun n => (Nat.unpair n).1) h
      simp only [Formula.code, Nat.unpair_pair] at h0
      omega
  | ex x φ ih =>
    cases ψ with
    | ex x' ψ' =>
      have h1 := congrArg (fun n => (Nat.unpair n).2) h
      simp only [Formula.code, Nat.unpair_pair] at h1
      have hx := congrArg (fun n => (Nat.unpair n).1) h1
      have hc := congrArg (fun n => (Nat.unpair n).2) h1
      simp only [Nat.unpair_pair] at hx hc
      rw [hx, ih hc]
    | _ =>
      have h0 := congrArg (fun n => (Nat.unpair n).1) h
      simp only [Formula.code, Nat.unpair_pair] at h0
      omega

section SetModelOps

variable {M : Type*} {mem : M → M → Prop}

def covEquiv (mem : M → M → Prop) (X Y : M) : Prop :=
  coveringLe mem X Y ∧ coveringLe mem Y X

lemma coveringLe_refl (X : M) : coveringLe mem X X :=
  fun x hx => ⟨x, hx, fun _ hz => hz⟩

lemma coveringLe_trans {X Y Z : M} (h1 : coveringLe mem X Y) (h2 : coveringLe mem Y Z) :
    coveringLe mem X Z := by
  intro x hx
  rcases h1 x hx with ⟨y, hy, hxy⟩
  rcases h2 y hy with ⟨z, hz, hyz⟩
  exact ⟨z, hz, fun w hw => hyz w (hxy w hw)⟩

lemma covEquiv_refl (X : M) : covEquiv mem X X :=
  ⟨coveringLe_refl X, coveringLe_refl X⟩

lemma covEquiv_symm {X Y : M} (h : covEquiv mem X Y) : covEquiv mem Y X :=
  ⟨h.2, h.1⟩

lemma covEquiv_trans {X Y Z : M} (h1 : covEquiv mem X Y) (h2 : covEquiv mem Y Z) :
    covEquiv mem X Z :=
  ⟨coveringLe_trans h1.1 h2.1, coveringLe_trans h2.2 h1.2⟩

noncomputable def emptyOf (hM : IsSetModel M mem) : M :=
  Classical.choose hM.2.1

lemma mem_emptyOf (hM : IsSetModel M mem) (z : M) : ¬ mem z (emptyOf hM) :=
  Classical.choose_spec hM.2.1 z

noncomputable def pairOf (hM : IsSetModel M mem) (a b : M) : M :=
  Classical.choose (hM.2.2.1 a b)

lemma mem_pairOf (hM : IsSetModel M mem) (a b z : M) :
    mem z (pairOf hM a b) ↔ z = a ∨ z = b :=
  Classical.choose_spec (hM.2.2.1 a b) z

noncomputable def singOf (hM : IsSetModel M mem) (a : M) : M :=
  pairOf hM a a

lemma mem_singOf (hM : IsSetModel M mem) (a z : M) :
    mem z (singOf hM a) ↔ z = a := by
  rw [singOf, mem_pairOf hM, or_self]

noncomputable def sUnionOf (hM : IsSetModel M mem) (A : M) : M :=
  Classical.choose (hM.2.2.2.1 A)

lemma mem_sUnionOf (hM : IsSetModel M mem) (A z : M) :
    mem z (sUnionOf hM A) ↔ ∃ s : M, mem s A ∧ mem z s :=
  Classical.choose_spec (hM.2.2.2.1 A) z

noncomputable def binUnionOf (hM : IsSetModel M mem) (a b : M) : M :=
  sUnionOf hM (pairOf hM a b)

lemma mem_binUnionOf (hM : IsSetModel M mem) (a b z : M) :
    mem z (binUnionOf hM a b) ↔ mem z a ∨ mem z b := by
  rw [binUnionOf, mem_sUnionOf hM]
  constructor
  · rintro ⟨s, hs, hzs⟩
    rw [mem_pairOf hM] at hs
    rcases hs with rfl | rfl
    · exact Or.inl hzs
    · exact Or.inr hzs
  · rintro (hza | hzb)
    · exact ⟨a, (mem_pairOf hM a b a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (mem_pairOf hM a b b).mpr (Or.inr rfl), hzb⟩

noncomputable def atomOf (hM : IsSetModel M mem) (u : M) : M :=
  singOf hM (singOf hM u)

noncomputable def edgeOf (hM : IsSetModel M mem) (u v : M) : M :=
  singOf hM (pairOf hM u v)

noncomputable def oneOf (hM : IsSetModel M mem) : M :=
  singOf hM (emptyOf hM)

lemma atomOf_le_iff (hM : IsSetModel M mem) (u X : M) :
    coveringLe mem (atomOf hM u) X ↔ ∃ y : M, mem y X ∧ mem u y := by
  constructor
  · intro h
    rcases h (singOf hM u) ((mem_singOf hM _ _).mpr rfl) with ⟨y, hy, hsub⟩
    exact ⟨y, hy, hsub u ((mem_singOf hM u u).mpr rfl)⟩
  · rintro ⟨y, hy, huy⟩ x hx
    rw [atomOf, mem_singOf hM] at hx
    subst hx
    refine ⟨y, hy, fun z hz => ?_⟩
    rw [mem_singOf hM] at hz
    subst hz
    exact huy

lemma edgeOf_le_iff (hM : IsSetModel M mem) (u v X : M) :
    coveringLe mem (edgeOf hM u v) X ↔ ∃ y : M, mem y X ∧ mem u y ∧ mem v y := by
  constructor
  · intro h
    rcases h (pairOf hM u v) ((mem_singOf hM _ _).mpr rfl) with ⟨y, hy, hsub⟩
    exact ⟨y, hy, hsub u ((mem_pairOf hM u v u).mpr (Or.inl rfl)),
      hsub v ((mem_pairOf hM u v v).mpr (Or.inr rfl))⟩
  · rintro ⟨y, hy, huy, hvy⟩ x hx
    rw [edgeOf, mem_singOf hM] at hx
    subst hx
    refine ⟨y, hy, fun z hz => ?_⟩
    rw [mem_pairOf hM] at hz
    rcases hz with rfl | rfl
    · exact huy
    · exact hvy

lemma atomOf_le_atomOf_iff (hM : IsSetModel M mem) (u v : M) :
    coveringLe mem (atomOf hM u) (atomOf hM v) ↔ u = v := by
  rw [atomOf_le_iff hM]
  constructor
  · rintro ⟨y, hy, huy⟩
    rw [atomOf, mem_singOf hM] at hy
    subst hy
    exact (mem_singOf hM v u).mp huy
  · rintro rfl
    exact ⟨singOf hM u, (mem_singOf hM _ _).mpr rfl, (mem_singOf hM u u).mpr rfl⟩

lemma atomOf_equiv_iff (hM : IsSetModel M mem) (u v : M) :
    covEquiv mem (atomOf hM u) (atomOf hM v) ↔ u = v := by
  constructor
  · intro h
    exact (atomOf_le_atomOf_iff hM u v).mp h.1
  · rintro rfl
    exact covEquiv_refl _

noncomputable def listUnionOf (hM : IsSetModel M mem) : List M → M
  | [] => emptyOf hM
  | a :: l => binUnionOf hM a (listUnionOf hM l)

lemma mem_listUnionOf (hM : IsSetModel M mem) (l : List M) (z : M) :
    mem z (listUnionOf hM l) ↔ ∃ a ∈ l, mem z a := by
  induction l with
  | nil =>
    simp only [listUnionOf, List.not_mem_nil, false_and, exists_false, iff_false]
    exact mem_emptyOf hM z
  | cons a l ih =>
    rw [listUnionOf, mem_binUnionOf hM, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

noncomputable def freshOutside (hM : IsSetModel M mem) (A : M) : M :=
  sUnionOf hM A

lemma not_atomOf_le_freshOutside (hM : IsSetModel M mem) (A : M) :
    ¬ coveringLe mem (atomOf hM (freshOutside hM A)) A := by
  rw [atomOf_le_iff hM]
  rintro ⟨s, hs, hmem⟩
  have hself : mem (freshOutside hM A) (freshOutside hM A) :=
    (mem_sUnionOf hM A _).mpr ⟨s, hs, hmem⟩
  exact hM.2.2.2.2 _ hself

noncomputable def freshList (hM : IsSetModel M mem) : M → ℕ → List M
  | _, 0 => []
  | A, n + 1 =>
    let u := freshOutside hM A
    u :: freshList hM (binUnionOf hM A (atomOf hM u)) n

lemma freshList_length (hM : IsSetModel M mem) (A : M) (n : ℕ) :
    (freshList hM A n).length = n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [freshList, List.length_cons, ih]

lemma freshList_not_in_and_nodup (hM : IsSetModel M mem) (A : M) (n : ℕ) :
    (∀ u ∈ freshList hM A n, ¬ coveringLe mem (atomOf hM u) A) ∧
    (freshList hM A n).Nodup := by
  induction n generalizing A with
  | zero => simp [freshList]
  | succ n ih =>
    dsimp only [freshList]
    set u := freshOutside hM A
    set A' := binUnionOf hM A (atomOf hM u)
    rcases ih A' with ⟨hnot, hnodup⟩
    have hu : ¬ coveringLe mem (atomOf hM u) A := not_atomOf_le_freshOutside hM A
    have hnot_A : ∀ v ∈ freshList hM A' n, ¬ coveringLe mem (atomOf hM v) A := by
      intro v hv hle
      apply hnot v hv
      rw [atomOf_le_iff hM] at hle ⊢
      rcases hle with ⟨y, hy, hvy⟩
      exact ⟨y, (mem_binUnionOf hM A (atomOf hM u) y).mpr (Or.inl hy), hvy⟩
    have hu_not_mem : u ∉ freshList hM A' n := by
      intro hmem
      apply hnot u hmem
      rw [atomOf_le_iff hM]
      exact ⟨singOf hM u,
        (mem_binUnionOf hM A (atomOf hM u) _).mpr (Or.inr ((mem_singOf hM _ _).mpr rfl)),
        (mem_singOf hM u u).mpr rfl⟩
    refine ⟨?_, List.nodup_cons.mpr ⟨hu_not_mem, hnodup⟩⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hu
    · exact hnot_A v hv'

noncomputable def mkAtomSet (hM : IsSetModel M mem) (l : List M) : M :=
  listUnionOf hM (l.map (atomOf hM))

lemma atomOf_le_mkAtomSet_iff (hM : IsSetModel M mem) (l : List M) (u : M) :
    coveringLe mem (atomOf hM u) (mkAtomSet hM l) ↔ u ∈ l := by
  rw [atomOf_le_iff hM, mkAtomSet]
  constructor
  · rintro ⟨y, hy, huy⟩
    rw [mem_listUnionOf hM] at hy
    rcases hy with ⟨a, ha, hya⟩
    rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
    rw [atomOf, mem_singOf hM] at hya
    subst hya
    rw [mem_singOf hM] at huy
    subst huy
    exact hv
  · intro hu
    refine ⟨singOf hM u, ?_, (mem_singOf hM u u).mpr rfl⟩
    rw [mem_listUnionOf hM]
    exact ⟨atomOf hM u, List.mem_map.mpr ⟨u, hu, rfl⟩, (mem_singOf hM _ _).mpr rfl⟩

noncomputable def mkEdgeSet (hM : IsSetModel M mem) (l : List (M × M)) : M :=
  listUnionOf hM (l.map fun p => edgeOf hM p.1 p.2)

lemma edgeOf_le_mkEdgeSet_iff (hM : IsSetModel M mem) (l : List (M × M)) (a b : M)
    (hab : a ≠ b) :
    coveringLe mem (edgeOf hM a b) (mkEdgeSet hM l) ↔ (a, b) ∈ l ∨ (b, a) ∈ l := by
  rw [edgeOf_le_iff hM, mkEdgeSet]
  constructor
  · rintro ⟨y, hy, hay, hby⟩
    rw [mem_listUnionOf hM] at hy
    rcases hy with ⟨e, he, hye⟩
    rcases List.mem_map.mp he with ⟨⟨w, v⟩, hwv, rfl⟩
    rw [edgeOf, mem_singOf hM] at hye
    subst hye
    rw [mem_pairOf hM] at hay hby
    rcases hay with rfl | rfl <;> rcases hby with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl hwv
    · exact Or.inr hwv
    · exact absurd rfl hab
  · rintro (h | h)
    · refine ⟨pairOf hM a b, ?_,
        (mem_pairOf hM a b a).mpr (Or.inl rfl),
        (mem_pairOf hM a b b).mpr (Or.inr rfl)⟩
      rw [mem_listUnionOf hM]
      exact ⟨edgeOf hM a b, List.mem_map.mpr ⟨(a, b), h, rfl⟩, (mem_singOf hM _ _).mpr rfl⟩
    · refine ⟨pairOf hM b a, ?_,
        (mem_pairOf hM b a a).mpr (Or.inr rfl),
        (mem_pairOf hM b a b).mpr (Or.inl rfl)⟩
      rw [mem_listUnionOf hM]
      exact ⟨edgeOf hM b a, List.mem_map.mpr ⟨(b, a), h, rfl⟩, (mem_singOf hM _ _).mpr rfl⟩

/-! #### Formula Combinators and Covering-Family Primitives -/

def fOr (φ ψ : Formula) : Formula :=
  .neg (.conj (.neg φ) (.neg ψ))

def fImp (φ ψ : Formula) : Formula :=
  .neg (.conj φ (.neg ψ))

def fAll (x : ℕ) (φ : Formula) : Formula :=
  .neg (.ex x (.neg φ))

def fEquiv (x y : ℕ) : Formula :=
  .conj (.le x y) (.le y x)

@[simp] lemma holds_fOr {rel : M → M → Prop} (φ ψ : Formula) (v : ℕ → M) :
    (fOr φ ψ).Holds rel v ↔ φ.Holds rel v ∨ ψ.Holds rel v := by
  simp only [fOr, Formula.Holds]
  tauto

@[simp] lemma holds_fImp {rel : M → M → Prop} (φ ψ : Formula) (v : ℕ → M) :
    (fImp φ ψ).Holds rel v ↔ (φ.Holds rel v → ψ.Holds rel v) := by
  simp only [fImp, Formula.Holds]
  tauto

@[simp] lemma holds_fAll {rel : M → M → Prop} (x : ℕ) (φ : Formula) (v : ℕ → M) :
    (fAll x φ).Holds rel v ↔ ∀ a : M, φ.Holds rel (Function.update v x a) := by
  simp [fAll, Formula.Holds]

@[simp] lemma holds_fEquiv {rel : M → M → Prop} (x y : ℕ) (v : ℕ → M) :
    (fEquiv x y).Holds rel v ↔ rel (v x) (v y) ∧ rel (v y) (v x) := by
  simp [fEquiv, Formula.Holds]

def fIsBot (x : ℕ) : Formula :=
  fAll 99 (.le x 99)

def fIsOne (x : ℕ) : Formula :=
  .conj (.neg (fIsBot x))
    (fAll 98 (fImp (.le 98 x) (fOr (fIsBot 98) (.le x 98))))

def fIsAtom (p : ℕ) : Formula :=
  .conj (.neg (fIsBot p))
    (.conj (.neg (fIsOne p))
      (fAll 97 (fImp (.le 97 p) (fOr (fIsBot 97) (fOr (fIsOne 97) (.le p 97))))))

def fHasEdge (g p q : ℕ) : Formula :=
  .ex 95
    (.conj (.le 95 g)
      (.conj (.le p 95)
        (.conj (.le q 95)
          (.conj
            (fAll 96 (fImp (fIsAtom 96) (fImp (.le 96 95) (fOr (fEquiv 96 p) (fEquiv 96 q)))))
            (.neg (fAll 96 (fImp (.le p 96) (fImp (.le q 96) (.le 95 96)))))))))

lemma holds_fIsBot (hM : IsSetModel M mem) {x : ℕ} (hx : x < 99) (v : ℕ → M) :
    (fIsBot x).Holds (coveringLe mem) v ↔ v x = emptyOf hM := by
  have hne : x ≠ 99 := by omega
  simp only [fIsBot, holds_fAll, Formula.Holds, Function.update_self, Function.update_of_ne hne]
  constructor
  · intro h
    apply hM.1
    intro z
    refine ⟨fun hz => ?_, fun hz => absurd hz (mem_emptyOf hM z)⟩
    rcases h (emptyOf hM) z hz with ⟨y, hy, _⟩
    exact absurd hy (mem_emptyOf hM y)
  · intro h Y z hz
    rw [h] at hz
    exact absurd hz (mem_emptyOf hM z)

lemma holds_fIsOne (hM : IsSetModel M mem) {x : ℕ} (hx : x < 98) (v : ℕ → M) :
    (fIsOne x).Holds (coveringLe mem) v ↔ covEquiv mem (v x) (oneOf hM) := by
  have hx98 : x ≠ 98 := by omega
  have hx99 : x < 99 := by omega
  simp only [fIsOne, Formula.Holds, holds_fIsBot hM hx99, holds_fAll, holds_fImp, holds_fOr,
    holds_fIsBot hM (show (98 : ℕ) < 99 by omega), Function.update_self,
    Function.update_of_ne hx98]
  constructor
  · rintro ⟨hne, hcov⟩
    have hex : ∃ y : M, mem y (v x) := by
      by_contra h
      push Not at h
      apply hne
      apply hM.1
      intro z
      exact ⟨fun hz => absurd hz (h z), fun hz => absurd hz (mem_emptyOf hM z)⟩
    rcases hex with ⟨y, hy⟩
    have hone_le : coveringLe mem (oneOf hM) (v x) := by
      intro t ht
      rw [oneOf, mem_singOf hM] at ht
      subst ht
      exact ⟨y, hy, fun z hz => absurd hz (mem_emptyOf hM z)⟩
    have hone_ne : oneOf hM ≠ emptyOf hM := by
      intro heq
      have h1 : mem (emptyOf hM) (oneOf hM) := (mem_singOf hM _ _).mpr rfl
      rw [heq] at h1
      exact mem_emptyOf hM _ h1
    rcases hcov (oneOf hM) hone_le with h0 | hle
    · exact absurd h0 hone_ne
    · exact ⟨hle, hone_le⟩
  · rintro ⟨hle1, hle2⟩
    refine ⟨?_, ?_⟩
    · intro heq
      rcases hle2 _ ((mem_singOf hM _ _).mpr rfl) with ⟨y, hy, _⟩
      rw [heq] at hy
      exact mem_emptyOf hM y hy
    · intro a ha
      by_cases ha0 : a = emptyOf hM
      · exact Or.inl ha0
      · right
        have hex : ∃ y : M, mem y a := by
          by_contra h
          push Not at h
          apply ha0
          apply hM.1
          intro z
          exact ⟨fun hz => absurd hz (h z), fun hz => absurd hz (mem_emptyOf hM z)⟩
        rcases hex with ⟨y, hy⟩
        have hone_le_a : coveringLe mem (oneOf hM) a := by
          intro t ht
          rw [oneOf, mem_singOf hM] at ht
          subst ht
          exact ⟨y, hy, fun z hz => absurd hz (mem_emptyOf hM z)⟩
        exact coveringLe_trans hle1 hone_le_a

lemma holds_fIsAtom (hM : IsSetModel M mem) {p : ℕ} (hp : p < 97) (v : ℕ → M) :
    (fIsAtom p).Holds (coveringLe mem) v ↔ ∃ u : M, covEquiv mem (v p) (atomOf hM u) := by
  have hp97 : p ≠ 97 := by omega
  have hp98 : p < 98 := by omega
  have hp99 : p < 99 := by omega
  simp only [fIsAtom, Formula.Holds, holds_fIsBot hM hp99, holds_fIsOne hM hp98,
    holds_fAll, holds_fImp, holds_fOr,
    holds_fIsBot hM (show (97 : ℕ) < 99 by omega),
    holds_fIsOne hM (show (97 : ℕ) < 98 by omega),
    Function.update_self, Function.update_of_ne hp97]
  constructor
  · rintro ⟨hnbot, hnone, hcov⟩
    have hnotle1 : ¬ coveringLe mem (v p) (oneOf hM) := by
      intro hle
      apply hnone
      refine ⟨hle, ?_⟩
      have hex : ∃ y : M, mem y (v p) := by
        by_contra h
        push Not at h
        apply hnbot
        apply hM.1
        intro z
        exact ⟨fun hz => absurd hz (h z), fun hz => absurd hz (mem_emptyOf hM z)⟩
      rcases hex with ⟨y, hy⟩
      intro t ht
      rw [oneOf, mem_singOf hM] at ht
      subst ht
      exact ⟨y, hy, fun z hz => absurd hz (mem_emptyOf hM z)⟩
    have hex : ∃ y : M, mem y (v p) ∧ ∃ u : M, mem u y := by
      by_contra h
      push Not at h
      apply hnotle1
      intro y hy
      exact ⟨emptyOf hM, (mem_singOf hM _ _).mpr rfl, fun z hz => absurd hz (h y hy z)⟩
    rcases hex with ⟨y, hy, u, huy⟩
    have hatom_le : coveringLe mem (atomOf hM u) (v p) :=
      (atomOf_le_iff hM u (v p)).mpr ⟨y, hy, huy⟩
    have hatom_nbot : atomOf hM u ≠ emptyOf hM := by
      intro heq
      have h1 : mem (singOf hM u) (atomOf hM u) := (mem_singOf hM _ _).mpr rfl
      rw [heq] at h1
      exact mem_emptyOf hM _ h1
    have hatom_none : ¬ covEquiv mem (atomOf hM u) (oneOf hM) := by
      rintro ⟨hle, _⟩
      rcases hle (singOf hM u) ((mem_singOf hM _ _).mpr rfl) with ⟨t, ht, hsub⟩
      rw [oneOf, mem_singOf hM] at ht
      subst ht
      exact mem_emptyOf hM u (hsub u ((mem_singOf hM u u).mpr rfl))
    rcases hcov (atomOf hM u) hatom_le with h0 | h1 | hle
    · exact absurd h0 hatom_nbot
    · exact absurd h1 hatom_none
    · exact ⟨u, hle, hatom_le⟩
  · rintro ⟨u, hle1, hle2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      rcases hle2 (singOf hM u) ((mem_singOf hM _ _).mpr rfl) with ⟨y, hy, _⟩
      rw [heq] at hy
      exact mem_emptyOf hM y hy
    · rintro ⟨h1, _⟩
      have h2 := coveringLe_trans hle2 h1
      rcases h2 (singOf hM u) ((mem_singOf hM _ _).mpr rfl) with ⟨t, ht, hsub⟩
      rw [oneOf, mem_singOf hM] at ht
      subst ht
      exact mem_emptyOf hM u (hsub u ((mem_singOf hM u u).mpr rfl))
    · intro a ha
      by_cases ha0 : a = emptyOf hM
      · exact Or.inl ha0
      · by_cases ha1 : coveringLe mem a (oneOf hM)
        · right; left
          refine ⟨ha1, ?_⟩
          have hex : ∃ y : M, mem y a := by
            by_contra h
            push Not at h
            apply ha0
            apply hM.1
            intro z
            exact ⟨fun hz => absurd hz (h z), fun hz => absurd hz (mem_emptyOf hM z)⟩
          rcases hex with ⟨y, hy⟩
          intro t ht
          rw [oneOf, mem_singOf hM] at ht
          subst ht
          exact ⟨y, hy, fun z hz => absurd hz (mem_emptyOf hM z)⟩
        · right; right
          have hex : ∃ y : M, mem y a ∧ ∃ w : M, mem w y := by
            by_contra h
            push Not at h
            apply ha1
            intro y hy
            exact ⟨emptyOf hM, (mem_singOf hM _ _).mpr rfl, fun z hz => absurd hz (h y hy z)⟩
          rcases hex with ⟨y, hy, w, hwy⟩
          have hwa := coveringLe_trans ((atomOf_le_iff hM w a).mpr ⟨y, hy, hwy⟩)
            (coveringLe_trans ha hle1)
          have hwu := (atomOf_le_atomOf_iff hM w u).mp hwa
          subst hwu
          exact coveringLe_trans hle1 ((atomOf_le_iff hM w a).mpr ⟨y, hy, hwy⟩)

lemma holds_fHasEdge (hM : IsSetModel M mem) {g p q : ℕ}
    (hg : g < 95) (hp : p < 95) (hq : q < 95) (v : ℕ → M)
    {u w : M} (hu : covEquiv mem (v p) (atomOf hM u))
    (hw : covEquiv mem (v q) (atomOf hM w)) (huw : u ≠ w) :
    (fHasEdge g p q).Holds (coveringLe mem) v ↔ coveringLe mem (edgeOf hM u w) (v g) := by
  have hg95 : g ≠ 95 := by omega
  have hp95 : p ≠ 95 := by omega
  have hq95 : q ≠ 95 := by omega
  have hp96 : p ≠ 96 := by omega
  have hq96 : q ≠ 96 := by omega
  have h95_96 : (95 : ℕ) ≠ 96 := by omega
  simp only [fHasEdge, Formula.Holds, holds_fAll, holds_fImp, holds_fOr, holds_fEquiv,
    holds_fIsAtom hM (show (96 : ℕ) < 97 by omega), Function.update_self,
    Function.update_of_ne hg95, Function.update_of_ne hp95, Function.update_of_ne hq95,
    Function.update_of_ne hp96, Function.update_of_ne hq96, Function.update_of_ne h95_96]
  constructor
  · rintro ⟨e, heg, hpe, hqe, hatoms, hnotjoin⟩
    push Not at hnotjoin
    rcases hnotjoin with ⟨z, hpz, hqz, hnez⟩
    have hnotle : ∃ x : M, mem x e ∧ ∀ y : M, mem y z → ¬ (∀ t : M, mem t x → mem t y) := by
      by_contra h
      push Not at h
      apply hnez
      intro x hx
      exact h x hx
    rcases hnotle with ⟨x, hxe, hxz⟩
    have hx_sub : ∀ t : M, mem t x → t = u ∨ t = w := by
      intro t htx
      have hte : coveringLe mem (atomOf hM t) e := (atomOf_le_iff hM t e).mpr ⟨x, hxe, htx⟩
      rcases hatoms (atomOf hM t) ⟨t, covEquiv_refl _⟩ hte with htu | htw
      · left
        exact (atomOf_equiv_iff hM t u).mp (covEquiv_trans htu hu)
      · right
        exact (atomOf_equiv_iff hM t w).mp (covEquiv_trans htw hw)
    have hux : mem u x := by
      by_contra hnu
      have hqz' := coveringLe_trans hw.2 hqz
      rcases (atomOf_le_iff hM w z).mp hqz' with ⟨y, hy, hwy⟩
      apply hxz y hy
      intro t htx
      rcases hx_sub t htx with rfl | rfl
      · exact absurd htx hnu
      · exact hwy
    have hwx : mem w x := by
      by_contra hnw
      have hpz' := coveringLe_trans hu.2 hpz
      rcases (atomOf_le_iff hM u z).mp hpz' with ⟨y, hy, huy⟩
      apply hxz y hy
      intro t htx
      rcases hx_sub t htx with rfl | rfl
      · exact huy
      · exact absurd htx hnw
    have hpair_le : coveringLe mem (edgeOf hM u w) e :=
      (edgeOf_le_iff hM u w e).mpr ⟨x, hxe, hux, hwx⟩
    exact coveringLe_trans hpair_le heg
  · intro hle
    refine ⟨edgeOf hM u w, hle, ?_, ?_, ?_, ?_⟩
    · exact coveringLe_trans hu.1
        ((atomOf_le_iff hM u _).mpr ⟨pairOf hM u w, (mem_singOf hM _ _).mpr rfl,
          (mem_pairOf hM u w u).mpr (Or.inl rfl)⟩)
    · exact coveringLe_trans hw.1
        ((atomOf_le_iff hM w _).mpr ⟨pairOf hM u w, (mem_singOf hM _ _).mpr rfl,
          (mem_pairOf hM u w w).mpr (Or.inr rfl)⟩)
    · rintro r ⟨t, hrt⟩ hrle
      have htle := coveringLe_trans hrt.2 hrle
      rcases (atomOf_le_iff hM t _).mp htle with ⟨y, hy, hty⟩
      rw [edgeOf, mem_singOf hM] at hy
      subst hy
      rw [mem_pairOf hM] at hty
      rcases hty with rfl | rfl
      · exact Or.inl (covEquiv_trans hrt (covEquiv_symm hu))
      · exact Or.inr (covEquiv_trans hrt (covEquiv_symm hw))
    · push Not
      refine ⟨binUnionOf hM (atomOf hM u) (atomOf hM w), ?_, ?_, ?_⟩
      · exact coveringLe_trans hu.1 ((atomOf_le_iff hM u _).mpr
          ⟨singOf hM u, (mem_binUnionOf hM _ _ _).mpr (Or.inl ((mem_singOf hM _ _).mpr rfl)),
            (mem_singOf hM u u).mpr rfl⟩)
      · exact coveringLe_trans hw.1 ((atomOf_le_iff hM w _).mpr
          ⟨singOf hM w, (mem_binUnionOf hM _ _ _).mpr (Or.inr ((mem_singOf hM _ _).mpr rfl)),
            (mem_singOf hM w w).mpr rfl⟩)
      · rw [edgeOf_le_iff hM]
        rintro ⟨y, hy, huy, hwy⟩
        rw [mem_binUnionOf hM] at hy
        rcases hy with hyu | hyw
        · rw [atomOf, mem_singOf hM] at hyu; subst hyu
          exact huw ((mem_singOf hM u w).mp hwy).symm
        · rw [atomOf, mem_singOf hM] at hyw; subst hyw
          exact huw ((mem_singOf hM w u).mp huy)

def fRel2 (W P0 P1 x y : ℕ) : Formula :=
  .ex 94 (.conj (fIsAtom 94) (.conj (.le 94 W) (.conj (fHasEdge P0 94 x) (fHasEdge P1 94 y))))

def fRel3 (W P0 P1 P2 x y z : ℕ) : Formula :=
  .ex 94 (.conj (fIsAtom 94) (.conj (.le 94 W)
    (.conj (fHasEdge P0 94 x) (.conj (fHasEdge P1 94 y) (fHasEdge P2 94 z)))))

def fRel4 (W P0 P1 P2 P3 x y z u : ℕ) : Formula :=
  .ex 94 (.conj (fIsAtom 94) (.conj (.le 94 W)
    (.conj (fHasEdge P0 94 x) (.conj (fHasEdge P1 94 y)
      (.conj (fHasEdge P2 94 z) (fHasEdge P3 94 u))))))

lemma holds_fRel2 (hM : IsSetModel M mem) {W P0 P1 x y : ℕ}
    (hW : W < 94) (hP0 : P0 < 94) (hP1 : P1 < 94) (hx : x < 94) (hy : y < 94) (v : ℕ → M)
    {ux uy : M} (hux : covEquiv mem (v x) (atomOf hM ux))
    (huy : covEquiv mem (v y) (atomOf hM uy))
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (v W) → w ≠ ux ∧ w ≠ uy) :
    (fRel2 W P0 P1 x y).Holds (coveringLe mem) v ↔
      ∃ w : M, coveringLe mem (atomOf hM w) (v W) ∧
        coveringLe mem (edgeOf hM w ux) (v P0) ∧
        coveringLe mem (edgeOf hM w uy) (v P1) := by
  have hWn : W ≠ 94 := by omega
  have hP0n : P0 ≠ 94 := by omega
  have hP1n : P1 ≠ 94 := by omega
  have hxn : x ≠ 94 := by omega
  have hyn : y ≠ 94 := by omega
  simp only [fRel2, Formula.Holds, holds_fIsAtom hM (show (94 : ℕ) < 97 by omega),
    Function.update_self, Function.update_of_ne hWn]
  constructor
  · rintro ⟨a, ⟨w, haw⟩, haW, he0, he1⟩
    have hwW : coveringLe mem (atomOf hM w) (v W) := coveringLe_trans haw.2 haW
    rcases hdisj w hwW with ⟨hne0, hne1⟩
    have h0 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hxn] using hux) hne0).mp he0
    have h1 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hyn] using huy) hne1).mp he1
    simp only [Function.update_of_ne hP0n, Function.update_of_ne hP1n] at h0 h1
    exact ⟨w, hwW, h0, h1⟩
  · rintro ⟨w, hwW, h0, h1⟩
    rcases hdisj w hwW with ⟨hne0, hne1⟩
    refine ⟨atomOf hM w, ⟨w, covEquiv_refl _⟩, hwW, ?_, ?_⟩
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hxn] using hux) hne0).mpr ?_
      simpa [Function.update_of_ne hP0n] using h0
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hyn] using huy) hne1).mpr ?_
      simpa [Function.update_of_ne hP1n] using h1

lemma holds_fRel3 (hM : IsSetModel M mem) {W P0 P1 P2 x y z : ℕ}
    (hW : W < 94) (hP0 : P0 < 94) (hP1 : P1 < 94) (hP2 : P2 < 94)
    (hx : x < 94) (hy : y < 94) (hz : z < 94) (v : ℕ → M)
    {ux uy uz : M} (hux : covEquiv mem (v x) (atomOf hM ux))
    (huy : covEquiv mem (v y) (atomOf hM uy))
    (huz : covEquiv mem (v z) (atomOf hM uz))
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (v W) → w ≠ ux ∧ w ≠ uy ∧ w ≠ uz) :
    (fRel3 W P0 P1 P2 x y z).Holds (coveringLe mem) v ↔
      ∃ w : M, coveringLe mem (atomOf hM w) (v W) ∧
        coveringLe mem (edgeOf hM w ux) (v P0) ∧
        coveringLe mem (edgeOf hM w uy) (v P1) ∧
        coveringLe mem (edgeOf hM w uz) (v P2) := by
  have hWn : W ≠ 94 := by omega
  have hP0n : P0 ≠ 94 := by omega
  have hP1n : P1 ≠ 94 := by omega
  have hP2n : P2 ≠ 94 := by omega
  have hxn : x ≠ 94 := by omega
  have hyn : y ≠ 94 := by omega
  have hzn : z ≠ 94 := by omega
  simp only [fRel3, Formula.Holds, holds_fIsAtom hM (show (94 : ℕ) < 97 by omega),
    Function.update_self, Function.update_of_ne hWn]
  constructor
  · rintro ⟨a, ⟨w, haw⟩, haW, he0, he1, he2⟩
    have hwW : coveringLe mem (atomOf hM w) (v W) := coveringLe_trans haw.2 haW
    rcases hdisj w hwW with ⟨hne0, hne1, hne2⟩
    have h0 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hxn] using hux) hne0).mp he0
    have h1 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hyn] using huy) hne1).mp he1
    have h2 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hzn] using huz) hne2).mp he2
    simp only [Function.update_of_ne hP0n, Function.update_of_ne hP1n,
      Function.update_of_ne hP2n] at h0 h1 h2
    exact ⟨w, hwW, h0, h1, h2⟩
  · rintro ⟨w, hwW, h0, h1, h2⟩
    rcases hdisj w hwW with ⟨hne0, hne1, hne2⟩
    refine ⟨atomOf hM w, ⟨w, covEquiv_refl _⟩, hwW, ?_, ?_, ?_⟩
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hxn] using hux) hne0).mpr ?_
      simpa [Function.update_of_ne hP0n] using h0
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hyn] using huy) hne1).mpr ?_
      simpa [Function.update_of_ne hP1n] using h1
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hzn] using huz) hne2).mpr ?_
      simpa [Function.update_of_ne hP2n] using h2

lemma holds_fRel4 (hM : IsSetModel M mem) {W P0 P1 P2 P3 x y z u : ℕ}
    (hW : W < 94) (hP0 : P0 < 94) (hP1 : P1 < 94) (hP2 : P2 < 94) (hP3 : P3 < 94)
    (hx : x < 94) (hy : y < 94) (hz : z < 94) (hu : u < 94) (v : ℕ → M)
    {ux uy uz uu : M} (hux : covEquiv mem (v x) (atomOf hM ux))
    (huy : covEquiv mem (v y) (atomOf hM uy))
    (huz : covEquiv mem (v z) (atomOf hM uz))
    (huu : covEquiv mem (v u) (atomOf hM uu))
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (v W) →
      w ≠ ux ∧ w ≠ uy ∧ w ≠ uz ∧ w ≠ uu) :
    (fRel4 W P0 P1 P2 P3 x y z u).Holds (coveringLe mem) v ↔
      ∃ w : M, coveringLe mem (atomOf hM w) (v W) ∧
        coveringLe mem (edgeOf hM w ux) (v P0) ∧
        coveringLe mem (edgeOf hM w uy) (v P1) ∧
        coveringLe mem (edgeOf hM w uz) (v P2) ∧
        coveringLe mem (edgeOf hM w uu) (v P3) := by
  have hWn : W ≠ 94 := by omega
  have hP0n : P0 ≠ 94 := by omega
  have hP1n : P1 ≠ 94 := by omega
  have hP2n : P2 ≠ 94 := by omega
  have hP3n : P3 ≠ 94 := by omega
  have hxn : x ≠ 94 := by omega
  have hyn : y ≠ 94 := by omega
  have hzn : z ≠ 94 := by omega
  have hun : u ≠ 94 := by omega
  simp only [fRel4, Formula.Holds, holds_fIsAtom hM (show (94 : ℕ) < 97 by omega),
    Function.update_self, Function.update_of_ne hWn]
  constructor
  · rintro ⟨a, ⟨w, haw⟩, haW, he0, he1, he2, he3⟩
    have hwW : coveringLe mem (atomOf hM w) (v W) := coveringLe_trans haw.2 haW
    rcases hdisj w hwW with ⟨hne0, hne1, hne2, hne3⟩
    have h0 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hxn] using hux) hne0).mp he0
    have h1 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hyn] using huy) hne1).mp he1
    have h2 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hzn] using huz) hne2).mp he2
    have h3 := (holds_fHasEdge hM (by omega) (by omega) (by omega) (Function.update v 94 a)
      (by simpa using haw) (by simpa [Function.update_of_ne hun] using huu) hne3).mp he3
    simp only [Function.update_of_ne hP0n, Function.update_of_ne hP1n,
      Function.update_of_ne hP2n, Function.update_of_ne hP3n] at h0 h1 h2 h3
    exact ⟨w, hwW, h0, h1, h2, h3⟩
  · rintro ⟨w, hwW, h0, h1, h2, h3⟩
    rcases hdisj w hwW with ⟨hne0, hne1, hne2, hne3⟩
    refine ⟨atomOf hM w, ⟨w, covEquiv_refl _⟩, hwW, ?_, ?_, ?_, ?_⟩
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hxn] using hux) hne0).mpr ?_
      simpa [Function.update_of_ne hP0n] using h0
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hyn] using huy) hne1).mpr ?_
      simpa [Function.update_of_ne hP1n] using h1
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hzn] using huz) hne2).mpr ?_
      simpa [Function.update_of_ne hP2n] using h2
    · refine (holds_fHasEdge hM (by omega) (by omega) (by omega)
        (Function.update v 94 (atomOf hM w))
        (by simp [covEquiv_refl]) (by simpa [Function.update_of_ne hun] using huu) hne3).mpr ?_
      simpa [Function.update_of_ne hP3n] using h3

end SetModelOps

/-! ### Part 2: `Derives`, `DerivesBound`, and Recursive Inseparability -/

private lemma eval_zero_eq (n : ℕ) : Nat.Partrec.Code.zero.eval n = Part.some 0 := rfl
private lemma eval_succ_eq (n : ℕ) : Nat.Partrec.Code.succ.eval n = Part.some (n + 1) := rfl
private lemma eval_left_eq (n : ℕ) :
    Nat.Partrec.Code.left.eval n = Part.some (Nat.unpair n).1 := rfl
private lemma eval_right_eq (n : ℕ) :
    Nat.Partrec.Code.right.eval n = Part.some (Nat.unpair n).2 := rfl
private lemma eval_pair_eq (f g : Nat.Partrec.Code) (n : ℕ) :
    (Nat.Partrec.Code.pair f g).eval n =
      (f.eval n).bind (fun a => (g.eval n).map (Nat.pair a)) := rfl
private lemma eval_comp_eq (f g : Nat.Partrec.Code) (n : ℕ) :
    (Nat.Partrec.Code.comp f g).eval n = Part.bind (g.eval n) (fun u => f.eval u) := rfl
private lemma eval_prec_eq (f g : Nat.Partrec.Code) (a b : ℕ) :
    (Nat.Partrec.Code.prec f g).eval (Nat.pair a b) =
      b.rec (f.eval a) (fun y ih => Part.bind ih fun i => g.eval (Nat.pair a (Nat.pair y i))) := by
  dsimp only [Nat.Partrec.Code.eval, Nat.unpaired]
  rw [Nat.unpair_pair]
  rfl
private lemma eval_rfind'_eq (f : Nat.Partrec.Code) (a m : ℕ) :
    (Nat.Partrec.Code.rfind' f).eval (Nat.pair a m) =
      Part.map (fun k => k + m)
        (Nat.rfind fun k =>
          Part.map (fun r => decide (r = 0)) (f.eval (Nat.pair a (k + m)))) := by
  dsimp only [Nat.Partrec.Code.eval, Nat.unpaired]
  rw [Nat.unpair_pair]
  rfl

inductive Derives : ℕ → Nat.Partrec.Code → ℕ → ℕ → Prop
  | zero (k x : ℕ) : Derives (k + 1) .zero x 0
  | succ (k x : ℕ) : Derives (k + 1) .succ x (x + 1)
  | left (k a b : ℕ) : Derives (k + 1) .left (Nat.pair a b) a
  | right (k a b : ℕ) : Derives (k + 1) .right (Nat.pair a b) b
  | pair {k : ℕ} {f g : Nat.Partrec.Code} {x a b : ℕ} :
      Derives k f x a → Derives k g x b → Derives (k + 1) (.pair f g) x (Nat.pair a b)
  | comp {k : ℕ} {f g : Nat.Partrec.Code} {x u y : ℕ} :
      Derives k g x u → Derives k f u y → Derives (k + 1) (.comp f g) x y
  | prec_zero {k : ℕ} {f g : Nat.Partrec.Code} {a y : ℕ} :
      Derives k f a y → Derives (k + 1) (.prec f g) (Nat.pair a 0) y
  | prec_succ {k : ℕ} {f g : Nat.Partrec.Code} {a b r y : ℕ} :
      Derives k (.prec f g) (Nat.pair a b) r →
      Derives k g (Nat.pair a (Nat.pair b r)) y →
      Derives (k + 1) (.prec f g) (Nat.pair a (b + 1)) y
  | rfind_zero {k : ℕ} {f : Nat.Partrec.Code} {a m : ℕ} :
      Derives k f (Nat.pair a m) 0 → Derives (k + 1) (.rfind' f) (Nat.pair a m) m
  | rfind_succ {k : ℕ} {f : Nat.Partrec.Code} {a m r y : ℕ} :
      Derives k f (Nat.pair a m) (r + 1) →
      Derives k (.rfind' f) (Nat.pair a (m + 1)) y →
      Derives (k + 1) (.rfind' f) (Nat.pair a m) y

lemma derives_mono {k₁ k₂ : ℕ} {c : Nat.Partrec.Code} {x y : ℕ}
    (h : Derives k₁ c x y) (hle : k₁ ≤ k₂) : Derives k₂ c x y := by
  induction h generalizing k₂ with
  | zero k x =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_right_comm, Nat.add_assoc] using Derives.zero (k + k') x
  | succ k x =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_right_comm, Nat.add_assoc] using Derives.succ (k + k') x
  | left k a b =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_right_comm, Nat.add_assoc] using Derives.left (k + k') a b
  | right k a b =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_right_comm, Nat.add_assoc] using Derives.right (k + k') a b
  | pair _ _ ih1 ih2 =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact Derives.pair (ih1 (by omega)) (ih2 (by omega))
  | comp _ _ ih1 ih2 =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact Derives.comp (ih1 (by omega)) (ih2 (by omega))
  | prec_zero _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact Derives.prec_zero (ih (by omega))
  | prec_succ _ _ ih1 ih2 =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact Derives.prec_succ (ih1 (by omega)) (ih2 (by omega))
  | rfind_zero _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact Derives.rfind_zero (ih (by omega))
  | rfind_succ _ _ ih1 ih2 =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact Derives.rfind_succ (ih1 (by omega)) (ih2 (by omega))

lemma derives_sound {k : ℕ} {c : Nat.Partrec.Code} {x y : ℕ}
    (h : Derives k c x y) : y ∈ c.eval x := by
  induction h with
  | zero _ _ => rw [eval_zero_eq]; exact Part.mem_some 0
  | succ _ x => rw [eval_succ_eq]; exact Part.mem_some (x + 1)
  | left _ a b => rw [eval_left_eq, Nat.unpair_pair]; exact Part.mem_some a
  | right _ a b => rw [eval_right_eq, Nat.unpair_pair]; exact Part.mem_some b
  | pair _ _ ih1 ih2 =>
    rw [eval_pair_eq, Part.mem_bind_iff]
    exact ⟨_, ih1, (Part.mem_map_iff _).mpr ⟨_, ih2, rfl⟩⟩
  | comp _ _ ih1 ih2 =>
    rw [eval_comp_eq, Part.mem_bind_iff]
    exact ⟨_, ih1, ih2⟩
  | prec_zero _ ih =>
    rw [eval_prec_eq]
    exact ih
  | prec_succ _ _ ih1 ih2 =>
    rw [eval_prec_eq] at ih1 ⊢
    exact Part.mem_bind_iff.mpr ⟨_, ih1, ih2⟩
  | @rfind_zero _ f a m _ ih =>
    rw [eval_rfind'_eq, Part.mem_map_iff]
    refine ⟨0, ?_, Nat.zero_add _⟩
    refine (Nat.mem_rfind (p := fun k =>
      Part.map (fun r => decide (r = 0)) (f.eval (Nat.pair a (k + m))))).mpr ?_
    refine ⟨(Part.mem_map_iff _).mpr ⟨0, by simpa using ih, rfl⟩, fun {j} hj => ?_⟩
    exact absurd hj (Nat.not_lt_zero j)
  | @rfind_succ _ f a m r y _ _ ih1 ih2 =>
    rw [eval_rfind'_eq, Part.mem_map_iff] at ih2 ⊢
    rcases ih2 with ⟨t, ht, hty⟩
    have ht' := (Nat.mem_rfind (p := fun k =>
      Part.map (fun r => decide (r = 0)) (f.eval (Nat.pair a (k + (m + 1)))))).mp ht
    rcases ht' with ⟨ht0, hlt⟩
    refine ⟨t + 1, ?_, by omega⟩
    refine (Nat.mem_rfind (p := fun k =>
      Part.map (fun r => decide (r = 0)) (f.eval (Nat.pair a (k + m))))).mpr ?_
    refine ⟨?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht0
    · intro j hj
      cases j with
      | zero =>
        exact (Part.mem_map_iff _).mpr ⟨_, by simpa using ih1, by simp⟩
      | succ j' =>
        have h := hlt (show j' < t by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

lemma derives_complete {c : Nat.Partrec.Code} {x y : ℕ}
    (h : y ∈ c.eval x) : ∃ k : ℕ, Derives k c x y := by
  induction c generalizing x y with
  | zero =>
    rw [eval_zero_eq, Part.mem_some_iff] at h
    subst h
    exact ⟨1, Derives.zero 0 x⟩
  | succ =>
    rw [eval_succ_eq, Part.mem_some_iff] at h
    subst h
    exact ⟨1, Derives.succ 0 x⟩
  | left =>
    rw [eval_left_eq, Part.mem_some_iff] at h
    subst h
    have hx : Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 = x := Nat.pair_unpair x
    rw [← hx, Nat.unpair_pair]
    exact ⟨1, Derives.left 0 _ _⟩
  | right =>
    rw [eval_right_eq, Part.mem_some_iff] at h
    subst h
    have hx : Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 = x := Nat.pair_unpair x
    rw [← hx, Nat.unpair_pair]
    exact ⟨1, Derives.right 0 _ _⟩
  | pair f g ihf ihg =>
    rw [eval_pair_eq, Part.mem_bind_iff] at h
    rcases h with ⟨a, ha, hb⟩
    rw [Part.mem_map_iff] at hb
    rcases hb with ⟨b, hb, rfl⟩
    rcases ihf ha with ⟨kf, hkf⟩
    rcases ihg hb with ⟨kg, hkg⟩
    exact ⟨max kf kg + 1,
      Derives.pair (derives_mono hkf (le_max_left _ _)) (derives_mono hkg (le_max_right _ _))⟩
  | comp f g ihf ihg =>
    rw [eval_comp_eq, Part.mem_bind_iff] at h
    rcases h with ⟨u, hu, hy⟩
    rcases ihg hu with ⟨kg, hkg⟩
    rcases ihf hy with ⟨kf, hkf⟩
    exact ⟨max kg kf + 1,
      Derives.comp (derives_mono hkg (le_max_left _ _)) (derives_mono hkf (le_max_right _ _))⟩
  | prec f g ihf ihg =>
    have hx : Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 = x := Nat.pair_unpair x
    set a := (Nat.unpair x).1
    set b := (Nat.unpair x).2
    rw [← hx] at h ⊢
    clear_value a b
    clear hx x
    induction b generalizing y with
    | zero =>
      rw [eval_prec_eq] at h
      rcases ihf h with ⟨k, hk⟩
      exact ⟨k + 1, Derives.prec_zero hk⟩
    | succ b ihb =>
      rw [eval_prec_eq, Part.mem_bind_iff] at h
      rcases h with ⟨r, hr, hy⟩
      have hr' : r ∈ (Nat.Partrec.Code.prec f g).eval (Nat.pair a b) := by
        rw [eval_prec_eq]; exact hr
      rcases ihb hr' with ⟨k1, hk1⟩
      rcases ihg hy with ⟨k2, hk2⟩
      exact ⟨max k1 k2 + 1,
        Derives.prec_succ (derives_mono hk1 (le_max_left _ _))
          (derives_mono hk2 (le_max_right _ _))⟩
  | rfind' f ihf =>
    have hx : Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 = x := Nat.pair_unpair x
    set a := (Nat.unpair x).1
    set m := (Nat.unpair x).2
    rw [← hx] at h ⊢
    clear_value a m
    clear hx x
    rw [eval_rfind'_eq, Part.mem_map_iff] at h
    rcases h with ⟨t, ht, rfl⟩
    have ht' := (Nat.mem_rfind (p := fun k =>
      Part.map (fun r => decide (r = 0)) (f.eval (Nat.pair a (k + m))))).mp ht
    rcases ht' with ⟨ht0, hlt⟩
    clear ht
    induction t generalizing m with
    | zero =>
      rw [Nat.zero_add, Part.mem_map_iff] at ht0
      rcases ht0 with ⟨r, hr, hr0⟩
      have hr0' : r = 0 := by simpa using hr0
      subst hr0'
      rcases ihf hr with ⟨k, hk⟩
      exact ⟨k + 1, by simpa [Nat.zero_add] using Derives.rfind_zero hk⟩
    | succ t iht =>
      have h0 := hlt (Nat.zero_lt_succ t)
      rw [Nat.zero_add, Part.mem_map_iff] at h0
      rcases h0 with ⟨r, hr, hrne⟩
      have hrne' : r ≠ 0 := by simpa using hrne
      cases r with
      | zero => exact absurd rfl hrne'
      | succ r' =>
        rcases ihf hr with ⟨k1, hk1⟩
        have ht0' : true ∈ Part.map (fun v => decide (v = 0))
            (f.eval (Nat.pair a (t + (m + 1)))) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht0
        have hlt' : ∀ {j : ℕ}, j < t → false ∈ Part.map (fun v => decide (v = 0))
            (f.eval (Nat.pair a (j + (m + 1)))) := by
          intro j hj
          have h := hlt (Nat.succ_lt_succ hj)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        rcases iht (m + 1) ht0' hlt' with ⟨k2, hk2⟩
        have hres : t + (m + 1) = t + 1 + m := by omega
        rw [hres] at hk2
        exact ⟨max k1 k2 + 1,
          Derives.rfind_succ (derives_mono hk1 (le_max_left _ _))
            (derives_mono hk2 (le_max_right _ _))⟩

inductive DerivesBound (N : ℕ) : ℕ → Nat.Partrec.Code → ℕ → ℕ → Prop
  | zero {k x : ℕ} : k + 1 ≤ N → x ≤ N → DerivesBound N (k + 1) .zero x 0
  | succ {k x : ℕ} : k + 1 ≤ N → x + 1 ≤ N → DerivesBound N (k + 1) .succ x (x + 1)
  | left {k a b : ℕ} : k + 1 ≤ N → 2 ≤ N → Nat.pair a b ≤ N →
      DerivesBound N (k + 1) .left (Nat.pair a b) a
  | right {k a b : ℕ} : k + 1 ≤ N → 3 ≤ N → Nat.pair a b ≤ N →
      DerivesBound N (k + 1) .right (Nat.pair a b) b
  | pair {k : ℕ} {f g : Nat.Partrec.Code} {x a b : ℕ} :
      k + 1 ≤ N → (Nat.Partrec.Code.pair f g).encodeCode ≤ N → Nat.pair a b ≤ N →
      DerivesBound N k f x a → DerivesBound N k g x b →
      DerivesBound N (k + 1) (.pair f g) x (Nat.pair a b)
  | comp {k : ℕ} {f g : Nat.Partrec.Code} {x u y : ℕ} :
      k + 1 ≤ N → (Nat.Partrec.Code.comp f g).encodeCode ≤ N →
      DerivesBound N k g x u → DerivesBound N k f u y →
      DerivesBound N (k + 1) (.comp f g) x y
  | prec_zero {k : ℕ} {f g : Nat.Partrec.Code} {a y : ℕ} :
      k + 1 ≤ N → (Nat.Partrec.Code.prec f g).encodeCode ≤ N → Nat.pair a 0 ≤ N →
      DerivesBound N k f a y → DerivesBound N (k + 1) (.prec f g) (Nat.pair a 0) y
  | prec_succ {k : ℕ} {f g : Nat.Partrec.Code} {a b r y : ℕ} :
      k + 1 ≤ N → (Nat.Partrec.Code.prec f g).encodeCode ≤ N → Nat.pair a (b + 1) ≤ N →
      DerivesBound N k (.prec f g) (Nat.pair a b) r →
      DerivesBound N k g (Nat.pair a (Nat.pair b r)) y →
      DerivesBound N (k + 1) (.prec f g) (Nat.pair a (b + 1)) y
  | rfind_zero {k : ℕ} {f : Nat.Partrec.Code} {a m : ℕ} :
      k + 1 ≤ N → (Nat.Partrec.Code.rfind' f).encodeCode ≤ N → Nat.pair a m ≤ N →
      DerivesBound N k f (Nat.pair a m) 0 →
      DerivesBound N (k + 1) (.rfind' f) (Nat.pair a m) m
  | rfind_succ {k : ℕ} {f : Nat.Partrec.Code} {a m r y : ℕ} :
      k + 1 ≤ N → (Nat.Partrec.Code.rfind' f).encodeCode ≤ N → Nat.pair a m ≤ N →
      DerivesBound N k f (Nat.pair a m) (r + 1) →
      DerivesBound N k (.rfind' f) (Nat.pair a (m + 1)) y →
      DerivesBound N (k + 1) (.rfind' f) (Nat.pair a m) y

lemma derivesBound_mono {N₁ N₂ k : ℕ} {c : Nat.Partrec.Code} {x y : ℕ}
    (h : DerivesBound N₁ k c x y) (hle : N₁ ≤ N₂) : DerivesBound N₂ k c x y := by
  induction h with
  | zero h1 h2 => exact DerivesBound.zero (le_trans h1 hle) (le_trans h2 hle)
  | succ h1 h2 => exact DerivesBound.succ (le_trans h1 hle) (le_trans h2 hle)
  | left h1 h2 h3 => exact DerivesBound.left (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle)
  | right h1 h2 h3 =>
    exact DerivesBound.right (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle)
  | pair h1 h2 h3 _ _ ih1 ih2 =>
    exact DerivesBound.pair (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle) ih1 ih2
  | comp h1 h2 _ _ ih1 ih2 =>
    exact DerivesBound.comp (le_trans h1 hle) (le_trans h2 hle) ih1 ih2
  | prec_zero h1 h2 h3 _ ih =>
    exact DerivesBound.prec_zero (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle) ih
  | prec_succ h1 h2 h3 _ _ ih1 ih2 =>
    exact DerivesBound.prec_succ (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle) ih1 ih2
  | rfind_zero h1 h2 h3 _ ih =>
    exact DerivesBound.rfind_zero (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle) ih
  | rfind_succ h1 h2 h3 _ _ ih1 ih2 =>
    exact DerivesBound.rfind_succ (le_trans h1 hle) (le_trans h2 hle) (le_trans h3 hle) ih1 ih2

lemma derives_exists_bound {k : ℕ} {c : Nat.Partrec.Code} {x y : ℕ}
    (h : Derives k c x y) : ∃ N : ℕ, DerivesBound N k c x y := by
  induction h with
  | zero k x => exact ⟨max (k + 1) x, DerivesBound.zero (le_max_left _ _) (le_max_right _ _)⟩
  | succ k x =>
    exact ⟨max (k + 1) (x + 1), DerivesBound.succ (le_max_left _ _) (le_max_right _ _)⟩
  | left k a b =>
    exact ⟨max (max (k + 1) 2) (Nat.pair a b),
      DerivesBound.left (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)⟩
  | right k a b =>
    exact ⟨max (max (k + 1) 3) (Nat.pair a b),
      DerivesBound.right (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)⟩
  | @pair k f g x a b _ _ ih1 ih2 =>
    rcases ih1 with ⟨N1, hN1⟩
    rcases ih2 with ⟨N2, hN2⟩
    let N := max (max (max (k + 1) (Nat.Partrec.Code.pair f g).encodeCode) (Nat.pair a b))
      (max N1 N2)
    refine ⟨N, DerivesBound.pair (by omega) (by omega) (by omega)
      (derivesBound_mono hN1 (by omega)) (derivesBound_mono hN2 (by omega))⟩
  | @comp k f g x u y _ _ ih1 ih2 =>
    rcases ih1 with ⟨N1, hN1⟩
    rcases ih2 with ⟨N2, hN2⟩
    let N := max (max (k + 1) (Nat.Partrec.Code.comp f g).encodeCode) (max N1 N2)
    refine ⟨N, DerivesBound.comp (by omega) (by omega)
      (derivesBound_mono hN1 (by omega)) (derivesBound_mono hN2 (by omega))⟩
  | @prec_zero k f g a y _ ih =>
    rcases ih with ⟨N1, hN1⟩
    let N := max (max (max (k + 1) (Nat.Partrec.Code.prec f g).encodeCode) (Nat.pair a 0)) N1
    refine ⟨N, DerivesBound.prec_zero (by omega) (by omega) (by omega)
      (derivesBound_mono hN1 (by omega))⟩
  | @prec_succ k f g a b r y _ _ ih1 ih2 =>
    rcases ih1 with ⟨N1, hN1⟩
    rcases ih2 with ⟨N2, hN2⟩
    let N := max (max (max (k + 1) (Nat.Partrec.Code.prec f g).encodeCode) (Nat.pair a (b + 1)))
      (max N1 N2)
    refine ⟨N, DerivesBound.prec_succ (by omega) (by omega) (by omega)
      (derivesBound_mono hN1 (by omega)) (derivesBound_mono hN2 (by omega))⟩
  | @rfind_zero k f a m _ ih =>
    rcases ih with ⟨N1, hN1⟩
    let N := max (max (max (k + 1) (Nat.Partrec.Code.rfind' f).encodeCode) (Nat.pair a m)) N1
    refine ⟨N, DerivesBound.rfind_zero (by omega) (by omega) (by omega)
      (derivesBound_mono hN1 (by omega))⟩
  | @rfind_succ k f a m r y _ _ ih1 ih2 =>
    rcases ih1 with ⟨N1, hN1⟩
    rcases ih2 with ⟨N2, hN2⟩
    let N := max (max (max (k + 1) (Nat.Partrec.Code.rfind' f).encodeCode) (Nat.pair a m))
      (max N1 N2)
    refine ⟨N, DerivesBound.rfind_succ (by omega) (by omega) (by omega)
      (derivesBound_mono hN1 (by omega)) (derivesBound_mono hN2 (by omega))⟩

lemma not_computable_separator (D : Nat.Partrec.Code → Prop)
    (h0 : ∀ c : Nat.Partrec.Code, 0 ∈ c.eval c.encodeCode → D c)
    (h1 : ∀ c : Nat.Partrec.Code, 1 ∈ c.eval c.encodeCode → ¬ D c) :
    ¬ ComputablePred D := by
  intro hcomp
  rw [ComputablePred.computable_iff] at hcomp
  rcases hcomp with ⟨g, hg, hD⟩
  have hof : Computable (Denumerable.ofNat Nat.Partrec.Code) := by
    have : Primrec (fun n : ℕ =>
        (Encodable.decode (α := Nat.Partrec.Code) n).getD Nat.Partrec.Code.zero) :=
      Primrec.option_getD.comp Primrec.decode (Primrec.const Nat.Partrec.Code.zero)
    refine Computable.of_eq this.to_comp fun n => ?_
    have hd : Encodable.decode (α := Nat.Partrec.Code) n =
        some (Denumerable.ofNat Nat.Partrec.Code n) := by
      have h1 := Encodable.encodek (Denumerable.ofNat Nat.Partrec.Code n)
      rwa [Denumerable.encode_ofNat] at h1
    rw [hd]
    rfl
  have hf_comp : Computable (fun n : ℕ =>
      bif g (Denumerable.ofNat Nat.Partrec.Code n) then 1 else 0) :=
    Computable.cond (hg.comp hof) (Computable.const 1) (Computable.const 0)
  have hf_part : Nat.Partrec (fun n : ℕ =>
      Part.some (bif g (Denumerable.ofNat Nat.Partrec.Code n) then 1 else 0)) :=
    Partrec.nat_iff.mp hf_comp
  rcases Nat.Partrec.Code.exists_code.mp hf_part with ⟨c₀, hc₀⟩
  have heval : c₀.eval c₀.encodeCode = Part.some (bif g c₀ then 1 else 0) := by
    have h := congrFun hc₀ c₀.encodeCode
    rw [← Nat.Partrec.Code.encodeCode_eq] at h
    rw [Denumerable.ofNat_encode] at h
    exact h
  have hDc0 : D c₀ ↔ g c₀ = true := by
    rw [hD]
  cases hgc : g c₀
  · have hmem0 : 0 ∈ c₀.eval c₀.encodeCode := by simp [heval, hgc]
    have := hDc0.mp (h0 c₀ hmem0)
    simp [hgc] at this
  · have hmem1 : 1 ∈ c₀.eval c₀.encodeCode := by simp [heval, hgc]
    exact h1 c₀ hmem1 (hDc0.mpr hgc)

end OMA.P_mo_254994

/-! ### Part 3A: Semantic Arithmetic Witness, Soundness, and Standard Construction -/

namespace OMA.P_mo_254994

open OMA.S_mo_254994

section SemanticWitness

variable {M : Type*} {mem : M → M → Prop}

/-- Semantic bundle of the 19 elements of `M` encoding a finite-arithmetic + evaluation witness. -/
structure ArithWitness (M : Type*) where
  V : M
  z : M
  WS : M
  PS0 : M
  PS1 : M
  WA : M
  PA0 : M
  PA1 : M
  PA2 : M
  WM : M
  PM0 : M
  PM1 : M
  PM2 : M
  WE : M
  PE0 : M
  PE1 : M
  PE2 : M
  PE3 : M
  k : M

def ArithWitness.inV (hM : IsSetModel M mem) (W : ArithWitness M) (u : M) : Prop :=
  coveringLe mem (atomOf hM u) W.V

def ArithWitness.relS (hM : IsSetModel M mem) (W : ArithWitness M) (u v : M) : Prop :=
  ∃ w : M, coveringLe mem (atomOf hM w) W.WS ∧
    coveringLe mem (edgeOf hM w u) W.PS0 ∧
    coveringLe mem (edgeOf hM w v) W.PS1

def ArithWitness.relAdd (hM : IsSetModel M mem) (W : ArithWitness M) (u v r : M) : Prop :=
  ∃ w : M, coveringLe mem (atomOf hM w) W.WA ∧
    coveringLe mem (edgeOf hM w u) W.PA0 ∧
    coveringLe mem (edgeOf hM w v) W.PA1 ∧
    coveringLe mem (edgeOf hM w r) W.PA2

def ArithWitness.relMul (hM : IsSetModel M mem) (W : ArithWitness M) (u v r : M) : Prop :=
  ∃ w : M, coveringLe mem (atomOf hM w) W.WM ∧
    coveringLe mem (edgeOf hM w u) W.PM0 ∧
    coveringLe mem (edgeOf hM w v) W.PM1 ∧
    coveringLe mem (edgeOf hM w r) W.PM2

def ArithWitness.relEval (hM : IsSetModel M mem) (W : ArithWitness M) (kk ci x y : M) : Prop :=
  ∃ w : M, coveringLe mem (atomOf hM w) W.WE ∧
    coveringLe mem (edgeOf hM w kk) W.PE0 ∧
    coveringLe mem (edgeOf hM w ci) W.PE1 ∧
    coveringLe mem (edgeOf hM w x) W.PE2 ∧
    coveringLe mem (edgeOf hM w y) W.PE3

def ArithWitness.relPair (hM : IsSetModel M mem) (W : ArithWitness M) (z0 a b p : M) : Prop :=
  (∃ d : M, W.inV hM d ∧ d ≠ z0 ∧ W.relAdd hM a d b ∧
    ∃ bb : M, W.inV hM bb ∧ W.relMul hM b b bb ∧ W.relAdd hM bb a p) ∨
  (∃ d : M, W.inV hM d ∧ W.relAdd hM b d a ∧
    ∃ aa : M, W.inV hM aa ∧ W.relMul hM a a aa ∧
    ∃ s : M, W.inV hM s ∧ W.relAdd hM aa a s ∧ W.relAdd hM s b p)

def IsNumeral (hM : IsSetModel M mem) (W : ArithWitness M) (z0 : M) : ℕ → M → Prop
  | 0, u => u = z0
  | n + 1, u => ∃ v : M, W.inV hM v ∧ IsNumeral hM W z0 n v ∧ W.relS hM v u

/-- Semantic axioms of a finite-arithmetic structure `(V, z0, S, Add, Mul, Eval, k0)`. -/
structure IsArithStruct (hM : IsSetModel M mem) (W : ArithWitness M) (z0 k0 : M) : Prop where
  z_equiv : covEquiv mem W.z (atomOf hM z0)
  k_equiv : covEquiv mem W.k (atomOf hM k0)
  z_inV : W.inV hM z0
  k_inV : W.inV hM k0
  disj_WS : ∀ w : M, coveringLe mem (atomOf hM w) W.WS → ¬ W.inV hM w
  disj_WA : ∀ w : M, coveringLe mem (atomOf hM w) W.WA → ¬ W.inV hM w
  disj_WM : ∀ w : M, coveringLe mem (atomOf hM w) W.WM → ¬ W.inV hM w
  disj_WE : ∀ w : M, coveringLe mem (atomOf hM w) W.WE → ¬ W.inV hM w
  S_no_pred_z : ∀ x : M, W.inV hM x → ¬ W.relS hM x z0
  S_func : ∀ x y1 y2 : M, W.inV hM x → W.inV hM y1 → W.inV hM y2 →
    W.relS hM x y1 → W.relS hM x y2 → y1 = y2
  S_inj : ∀ x1 x2 y : M, W.inV hM x1 → W.inV hM x2 → W.inV hM y →
    W.relS hM x1 y → W.relS hM x2 y → x1 = x2
  S_pred_exists : ∀ x : M, W.inV hM x → x = z0 ∨ ∃ x0 : M, W.inV hM x0 ∧ W.relS hM x0 x
  Add_zero_right : ∀ x : M, W.inV hM x → W.relAdd hM x z0 x
  Add_zero_left : ∀ x : M, W.inV hM x → W.relAdd hM z0 x x
  Add_zero_right_only : ∀ x w : M, W.inV hM x → W.inV hM w → W.relAdd hM x z0 w → w = x
  Add_succ_back : ∀ x y y' w' : M, W.inV hM x → W.inV hM y → W.inV hM y' → W.inV hM w' →
    W.relAdd hM x y' w' → W.relS hM y y' → ∃ w : M, W.inV hM w ∧ W.relAdd hM x y w ∧ W.relS hM w w'
  Add_res_zero : ∀ x y : M, W.inV hM x → W.inV hM y → W.relAdd hM x y z0 → x = z0 ∧ y = z0
  Add_res_succ_back : ∀ x y w w' : M, W.inV hM x → W.inV hM y → W.inV hM w → W.inV hM w' →
    W.relAdd hM x y w' → W.relS hM w w' →
    (y = z0 ∧ x = w') ∨ ∃ y0 : M, W.inV hM y0 ∧ W.relS hM y0 y ∧ W.relAdd hM x y0 w
  Add_step_left : ∀ x y w : M, W.inV hM x → W.inV hM y → W.inV hM w →
    W.relAdd hM x y w → x = w ∨ ∃ x' y0 : M, W.inV hM x' ∧ W.inV hM y0 ∧
      W.relS hM x x' ∧ W.relS hM y0 y ∧ W.relAdd hM x' y0 w
  Mul_zero_right_only : ∀ x w : M, W.inV hM x → W.inV hM w → W.relMul hM x z0 w → w = z0
  Mul_succ_back : ∀ x y y' w' : M, W.inV hM x → W.inV hM y → W.inV hM y' → W.inV hM w' →
    W.relMul hM x y' w' → W.relS hM y y' →
    ∃ w : M, W.inV hM w ∧ W.relMul hM x y w ∧ W.relAdd hM w x w'
  Eval_zero_false : ∀ i x y : M, W.inV hM i → W.inV hM x → W.inV hM y →
    ¬ W.relEval hM z0 i x y

/-- Semantic evaluation axioms for all subcodes of `c`. -/
def EvalAxiomsHolds (hM : IsSetModel M mem) (W : ArithWitness M) (z0 : M) :
    Nat.Partrec.Code → Prop
  | .zero =>
    ∀ k k' i x y : M, W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM x → W.inV hM y →
      W.relS hM k k' → IsNumeral hM W z0 0 i → W.relEval hM k' i x y → y = z0
  | .succ =>
    ∀ k k' i x y : M, W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM x → W.inV hM y →
      W.relS hM k k' → IsNumeral hM W z0 1 i → W.relEval hM k' i x y → W.relS hM x y
  | .left =>
    ∀ k k' i x y : M, W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM x → W.inV hM y →
      W.relS hM k k' → IsNumeral hM W z0 2 i → W.relEval hM k' i x y →
      ∃ a b : M, W.inV hM a ∧ W.inV hM b ∧ W.relPair hM z0 a b x ∧ y = a
  | .right =>
    ∀ k k' i x y : M, W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM x → W.inV hM y →
      W.relS hM k k' → IsNumeral hM W z0 3 i → W.relEval hM k' i x y →
      ∃ a b : M, W.inV hM a ∧ W.inV hM b ∧ W.relPair hM z0 a b x ∧ y = b
  | .pair f g =>
    (∀ k k' i if_ ig x y : M,
      W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM if_ → W.inV hM ig →
      W.inV hM x → W.inV hM y → W.relS hM k k' →
      IsNumeral hM W z0 (Nat.Partrec.Code.pair f g).encodeCode i →
      IsNumeral hM W z0 f.encodeCode if_ → IsNumeral hM W z0 g.encodeCode ig →
      W.relEval hM k' i x y →
      ∃ a b : M, W.inV hM a ∧ W.inV hM b ∧
        W.relEval hM k if_ x a ∧ W.relEval hM k ig x b ∧ W.relPair hM z0 a b y) ∧
    EvalAxiomsHolds hM W z0 f ∧ EvalAxiomsHolds hM W z0 g
  | .comp f g =>
    (∀ k k' i if_ ig x y : M,
      W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM if_ → W.inV hM ig →
      W.inV hM x → W.inV hM y → W.relS hM k k' →
      IsNumeral hM W z0 (Nat.Partrec.Code.comp f g).encodeCode i →
      IsNumeral hM W z0 f.encodeCode if_ → IsNumeral hM W z0 g.encodeCode ig →
      W.relEval hM k' i x y →
      ∃ u : M, W.inV hM u ∧ W.relEval hM k ig x u ∧ W.relEval hM k if_ u y) ∧
    EvalAxiomsHolds hM W z0 f ∧ EvalAxiomsHolds hM W z0 g
  | .prec f g =>
    (∀ k k' i if_ ig x y : M,
      W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM if_ → W.inV hM ig →
      W.inV hM x → W.inV hM y → W.relS hM k k' →
      IsNumeral hM W z0 (Nat.Partrec.Code.prec f g).encodeCode i →
      IsNumeral hM W z0 f.encodeCode if_ → IsNumeral hM W z0 g.encodeCode ig →
      W.relEval hM k' i x y →
      (∃ a : M, W.inV hM a ∧ W.relPair hM z0 a z0 x ∧ W.relEval hM k if_ a y) ∨
      (∃ a b b' p r q pq : M,
        W.inV hM a ∧ W.inV hM b ∧ W.inV hM b' ∧ W.inV hM p ∧
        W.inV hM r ∧ W.inV hM q ∧ W.inV hM pq ∧
        W.relS hM b b' ∧ W.relPair hM z0 a b' x ∧ W.relPair hM z0 a b p ∧
        W.relEval hM k i p r ∧ W.relPair hM z0 b r q ∧
        W.relPair hM z0 a q pq ∧ W.relEval hM k ig pq y)) ∧
    EvalAxiomsHolds hM W z0 f ∧ EvalAxiomsHolds hM W z0 g
  | .rfind' f =>
    (∀ k k' i if_ x y : M,
      W.inV hM k → W.inV hM k' → W.inV hM i → W.inV hM if_ →
      W.inV hM x → W.inV hM y → W.relS hM k k' →
      IsNumeral hM W z0 (Nat.Partrec.Code.rfind' f).encodeCode i →
      IsNumeral hM W z0 f.encodeCode if_ → W.relEval hM k' i x y →
      (∃ a m : M, W.inV hM a ∧ W.inV hM m ∧ W.relPair hM z0 a m x ∧
        W.relEval hM k if_ x z0 ∧ y = m) ∨
      (∃ a m m' p r r' : M,
        W.inV hM a ∧ W.inV hM m ∧ W.inV hM m' ∧ W.inV hM p ∧
        W.inV hM r ∧ W.inV hM r' ∧
        W.relS hM m m' ∧ W.relPair hM z0 a m x ∧ W.relS hM r r' ∧
        W.relEval hM k if_ x r' ∧ W.relPair hM z0 a m' p ∧ W.relEval hM k i p y)) ∧
    EvalAxiomsHolds hM W z0 f

/-! #### Soundness Lemmas on Any `IsArithStruct` -/

lemma isNumeral_unique_elem {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ {n : ℕ} {u1 u2 : M}, W.inV hM u1 → W.inV hM u2 →
      IsNumeral hM W z0 n u1 → IsNumeral hM W z0 n u2 → u1 = u2
  | 0, _, _, _, _, h1, h2 => h1.trans h2.symm
  | n + 1, u1, u2, hu1, hu2, ⟨v1, hv1, hn1, hs1⟩, ⟨v2, hv2, hn2, hs2⟩ => by
    have hv : v1 = v2 := isNumeral_unique_elem hA hv1 hv2 hn1 hn2
    subst hv
    exact hA.S_func v1 u1 u2 hv1 hu1 hu2 hs1 hs2

lemma isNumeral_unique_nat {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ {n1 n2 : ℕ} {u : M}, W.inV hM u →
      IsNumeral hM W z0 n1 u → IsNumeral hM W z0 n2 u → n1 = n2
  | 0, 0, _, _, _, _ => rfl
  | 0, n2 + 1, u, _, h1, ⟨v2, hv2, _, hs2⟩ => by
    subst h1
    exact absurd hs2 (hA.S_no_pred_z v2 hv2)
  | n1 + 1, 0, u, _, ⟨v1, hv1, _, hs1⟩, h2 => by
    subst h2
    exact absurd hs1 (hA.S_no_pred_z v1 hv1)
  | n1 + 1, n2 + 1, u, hu, ⟨v1, hv1, hn1, hs1⟩, ⟨v2, hv2, hn2, hs2⟩ => by
    have hv : v1 = v2 := hA.S_inj v1 v2 u hv1 hv2 hu hs1 hs2
    subst hv
    exact congrArg Nat.succ (isNumeral_unique_nat hA hv1 hn1 hn2)

lemma isNumeral_exists_le {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (_hA : IsArithStruct hM W z0 k0) :
    ∀ {m n : ℕ} {u : M}, W.inV hM u → IsNumeral hM W z0 n u → m ≤ n →
      ∃ v : M, W.inV hM v ∧ IsNumeral hM W z0 m v := by
  intro m n u hu hnu hle
  induction n generalizing u with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact ⟨u, hu, hnu⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨u, hu, hnu⟩
    · rcases hnu with ⟨v, hv, hnv, _⟩
      exact ih hv hnv (by omega)

lemma relAdd_forward {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ {a b : ℕ} {x y w : M}, W.inV hM x → W.inV hM y → W.inV hM w →
      IsNumeral hM W z0 a x → IsNumeral hM W z0 b y → W.relAdd hM x y w →
      IsNumeral hM W z0 (a + b) w := by
  intro a b
  induction b with
  | zero =>
    intro x y w hx _ hw hax hby hadd
    dsimp [IsNumeral] at hby
    subst hby
    have hwx : w = x := hA.Add_zero_right_only x w hx hw hadd
    subst hwx
    simpa using hax
  | succ b ih =>
    intro x y' w' hx hy' hw' hax hby' hadd
    rcases hby' with ⟨y, hy, hby, hsy⟩
    rcases hA.Add_succ_back x y y' w' hx hy hy' hw' hadd hsy with ⟨w, hw, hadd0, hsw⟩
    have hnum := ih hx hy hw hax hby hadd0
    exact ⟨w, hw, hnum, hsw⟩

lemma relAdd_backward {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ {n : ℕ} {x y w : M}, W.inV hM x → W.inV hM y → W.inV hM w →
      IsNumeral hM W z0 n w → W.relAdd hM x y w →
      ∃ a b : ℕ, IsNumeral hM W z0 a x ∧ IsNumeral hM W z0 b y ∧ a + b = n := by
  intro n
  induction n with
  | zero =>
    intro x y w hx hy _ hnw hadd
    dsimp [IsNumeral] at hnw
    subst hnw
    rcases hA.Add_res_zero x y hx hy hadd with ⟨rfl, rfl⟩
    exact ⟨0, 0, rfl, rfl, rfl⟩
  | succ n ih =>
    intro x y w' hx hy hw' hnw' hadd
    rcases hnw' with ⟨w, hw, hnw, hsw⟩
    rcases hA.Add_res_succ_back x y w w' hx hy hw hw' hadd hsw with
      ⟨rfl, rfl⟩ | ⟨y0, hy0, hsy0, hadd0⟩
    · exact ⟨n + 1, 0, ⟨w, hw, hnw, hsw⟩, rfl, by omega⟩
    · rcases ih hx hy0 hw hnw hadd0 with ⟨a, b0, hax, hby0, hab⟩
      exact ⟨a, b0 + 1, hax, ⟨y0, hy0, hby0, hsy0⟩, by omega⟩

lemma relMul_forward {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ {a b : ℕ} {x y w : M}, W.inV hM x → W.inV hM y → W.inV hM w →
      IsNumeral hM W z0 a x → IsNumeral hM W z0 b y → W.relMul hM x y w →
      IsNumeral hM W z0 (a * b) w := by
  intro a b
  induction b with
  | zero =>
    intro x y w hx _ hw _ hby hmul
    dsimp [IsNumeral] at hby
    rw [hby] at hmul
    have hwz : w = z0 := hA.Mul_zero_right_only x w hx hw hmul
    rw [hwz]
    simp [IsNumeral]
  | succ b ih =>
    intro x y' w' hx hy' hw' hax hby' hmul
    rcases hby' with ⟨y, hy, hby, hsy⟩
    rcases hA.Mul_succ_back x y y' w' hx hy hy' hw' hmul hsy with ⟨w, hw, hmul0, hadd⟩
    have hnum := ih hx hy hw hax hby hmul0
    have hsum := relAdd_forward hA hw hx hw' hnum hax hadd
    simpa [Nat.mul_succ] using hsum

lemma relMul_sq_backward {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) {n : ℕ} {u w : M}
    (hu : W.inV hM u) (hw : W.inV hM w)
    (hnw : IsNumeral hM W z0 n w) (hmul : W.relMul hM u u w) :
    ∃ a : ℕ, IsNumeral hM W z0 a u ∧ a * a = n := by
  by_cases huz : u = z0
  · rw [huz] at hmul ⊢
    have hwz : w = z0 := hA.Mul_zero_right_only z0 w hA.z_inV hw hmul
    rw [hwz] at hnw
    have hn0 : n = 0 := isNumeral_unique_nat hA hA.z_inV hnw rfl
    exact ⟨0, rfl, by omega⟩
  · rcases hA.S_pred_exists u hu with rfl | ⟨u0, hu0, hsu0⟩
    · exact absurd rfl huz
    · rcases hA.Mul_succ_back u u0 u w hu hu0 hu hw hmul hsu0 with ⟨t, ht, _, hadd⟩
      rcases relAdd_backward hA ht hu hw hnw hadd with ⟨_, a, _, hau, _⟩
      have hsq := relMul_forward hA hu hu hw hau hau hmul
      exact ⟨a, hau, isNumeral_unique_nat hA hw hsq hnw⟩

lemma relPair_backward {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) {n : ℕ} {a b x : M}
    (ha : W.inV hM a) (hb : W.inV hM b) (hx : W.inV hM x)
    (hnx : IsNumeral hM W z0 n x) (hpair : W.relPair hM z0 a b x) :
    ∃ aN bN : ℕ, IsNumeral hM W z0 aN a ∧ IsNumeral hM W z0 bN b ∧ Nat.pair aN bN = n := by
  rcases hpair with ⟨d, hd, hdz, hadd_ab, bb, hbb, hmul_bb, hadd_p⟩ |
    ⟨d, hd, hadd_ba, aa, haa, hmul_aa, s, hs, hadd_s, hadd_p⟩
  · rcases relAdd_backward hA hbb ha hx hnx hadd_p with ⟨bbN, aN, hbbN, haN, hsum_p⟩
    rcases relMul_sq_backward hA hb hbb hbbN hmul_bb with ⟨bN, hbN, hsq⟩
    rcases relAdd_backward hA ha hd hb hbN hadd_ab with ⟨aN', dN, haN', hdN, hsum_ab⟩
    have haeq : aN' = aN := isNumeral_unique_nat hA ha haN' haN
    rw [haeq] at hsum_ab
    have hdpos : dN ≠ 0 := by
      intro hd0; subst hd0; exact hdz hdN
    have hlt : aN < bN := by omega
    refine ⟨aN, bN, haN, hbN, ?_⟩
    simp [Nat.pair, hlt, hsq, hsum_p]
  · rcases relAdd_backward hA hs hb hx hnx hadd_p with ⟨sN, bN, hsN, hbN, hsum_p⟩
    rcases relAdd_backward hA haa ha hs hsN hadd_s with ⟨aaN, aN, haaN, haN, hsum_s⟩
    rcases relMul_sq_backward hA ha haa haaN hmul_aa with ⟨aN', haN', hsq⟩
    have haeq : aN' = aN := isNumeral_unique_nat hA ha haN' haN
    rw [haeq] at hsq
    rcases relAdd_backward hA hb hd ha haN hadd_ba with ⟨bN', dN, hbN', _, hsum_ba⟩
    have hbeq : bN' = bN := isNumeral_unique_nat hA hb hbN' hbN
    rw [hbeq] at hsum_ba
    have hnlt : ¬ aN < bN := by omega
    refine ⟨aN, bN, haN, hbN, ?_⟩
    simp [Nat.pair, hnlt, hsq, hsum_s, hsum_p]

lemma relPair_forward {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) {aN bN : ℕ} {a b p : M}
    (ha : W.inV hM a) (hb : W.inV hM b) (hp : W.inV hM p)
    (haN : IsNumeral hM W z0 aN a) (hbN : IsNumeral hM W z0 bN b)
    (hpair : W.relPair hM z0 a b p) :
    IsNumeral hM W z0 (Nat.pair aN bN) p := by
  rcases hpair with ⟨d, hd, hdz, hadd_ab, bb, hbb, hmul_bb, hadd_p⟩ |
    ⟨d, hd, hadd_ba, aa, haa, hmul_aa, s, hs, hadd_s, hadd_p⟩
  · rcases relAdd_backward hA ha hd hb hbN hadd_ab with ⟨aN', dN, haN', hdN, hsum_ab⟩
    have haeq : aN' = aN := isNumeral_unique_nat hA ha haN' haN
    rw [haeq] at hsum_ab
    have hdpos : dN ≠ 0 := by intro hd0; subst hd0; exact hdz hdN
    have hlt : aN < bN := by omega
    have hbbN := relMul_forward hA hb hb hbb hbN hbN hmul_bb
    have hpN := relAdd_forward hA hbb ha hp hbbN haN hadd_p
    simpa [Nat.pair, hlt] using hpN
  · rcases relAdd_backward hA hb hd ha haN hadd_ba with ⟨bN', dN, hbN', _, hsum_ba⟩
    have hbeq : bN' = bN := isNumeral_unique_nat hA hb hbN' hbN
    rw [hbeq] at hsum_ba
    have hnlt : ¬ aN < bN := by omega
    have haaN := relMul_forward hA ha ha haa haN haN hmul_aa
    have hsN := relAdd_forward hA haa ha hs haaN haN hadd_s
    have hpN := relAdd_forward hA hs hb hp hsN hbN hadd_p
    simpa [Nat.pair, hnlt] using hpN

/-- Core Soundness Theorem: in ANY `IsArithStruct` satisfying `EvalAxiomsHolds`, any evaluation
at a standard height `kN` and standard input `xN` produces a standard output `yN` satisfying
`Derives kN c xN yN`. -/
lemma eval_sound_in_struct {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ {kN : ℕ} {c : Nat.Partrec.Code} {xN : ℕ} {kv iv xv yv : M},
      EvalAxiomsHolds hM W z0 c →
      W.inV hM kv → W.inV hM iv → W.inV hM xv → W.inV hM yv →
      IsNumeral hM W z0 kN kv → IsNumeral hM W z0 c.encodeCode iv →
      IsNumeral hM W z0 xN xv → W.relEval hM kv iv xv yv →
      ∃ yN : ℕ, IsNumeral hM W z0 yN yv ∧ Derives kN c xN yN := by
  intro kN
  induction kN with
  | zero =>
    intro c xN kv iv xv yv _ _ hiv hxv hyv hkv _ _ heval
    dsimp [IsNumeral] at hkv
    subst hkv
    exact absurd heval (hA.Eval_zero_false iv xv yv hiv hxv hyv)
  | succ kN ih =>
    intro c xN kv' iv xv yv hE hkv' hiv hxv hyv hkv'num hivnum hxvnum heval
    rcases hkv'num with ⟨kv, hkv, hkvnum, hsk⟩
    cases c with
    | zero =>
      have hyz : yv = z0 := hE kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum heval
      exact ⟨0, hyz, Derives.zero kN xN⟩
    | succ =>
      have hsy := hE kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum heval
      exact ⟨xN + 1, ⟨xv, hxv, hxvnum, hsy⟩, Derives.succ kN xN⟩
    | left =>
      rcases hE kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum heval with
        ⟨av, bv, hav, hbv, hpair, rfl⟩
      rcases relPair_backward hA hav hbv hxv hxvnum hpair with ⟨aN, bN, haN, _, hab⟩
      rw [← hab]
      exact ⟨aN, haN, Derives.left kN aN bN⟩
    | right =>
      rcases hE kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum heval with
        ⟨av, bv, hav, hbv, hpair, rfl⟩
      rcases relPair_backward hA hav hbv hxv hxvnum hpair with ⟨aN, bN, _, hbN, hab⟩
      rw [← hab]
      exact ⟨bN, hbN, Derives.right kN aN bN⟩
    | pair f g =>
      rcases hE with ⟨hstep, hEf, hEg⟩
      have hlt := Nat.Partrec.Code.encode_lt_pair f g
      rw [Nat.Partrec.Code.encodeCode_eq] at hlt
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt.1) with ⟨ifv, hifv, hifnum⟩
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt.2) with ⟨igv, higv, hignum⟩
      rcases hstep kv kv' iv ifv igv xv yv hkv hkv' hiv hifv higv hxv hyv hsk
        hivnum hifnum hignum heval with ⟨av, bv, hav, hbv, hevf, hevg, hpair⟩
      rcases ih hEf hkv hifv hxv hav hkvnum hifnum hxvnum hevf with ⟨aN, haN, hderf⟩
      rcases ih hEg hkv higv hxv hbv hkvnum hignum hxvnum hevg with ⟨bN, hbN, hderg⟩
      exact ⟨Nat.pair aN bN, relPair_forward hA hav hbv hyv haN hbN hpair,
        Derives.pair hderf hderg⟩
    | comp f g =>
      rcases hE with ⟨hstep, hEf, hEg⟩
      have hlt := Nat.Partrec.Code.encode_lt_comp f g
      rw [Nat.Partrec.Code.encodeCode_eq] at hlt
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt.1) with ⟨ifv, hifv, hifnum⟩
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt.2) with ⟨igv, higv, hignum⟩
      rcases hstep kv kv' iv ifv igv xv yv hkv hkv' hiv hifv higv hxv hyv hsk
        hivnum hifnum hignum heval with ⟨uv, huv, hevg, hevf⟩
      rcases ih hEg hkv higv hxv huv hkvnum hignum hxvnum hevg with ⟨uN, huN, hderg⟩
      rcases ih hEf hkv hifv huv hyv hkvnum hifnum huN hevf with ⟨yN, hyN, hderf⟩
      exact ⟨yN, hyN, Derives.comp hderg hderf⟩
    | prec f g =>
      rcases hE with ⟨hstep, hEf, hEg⟩
      have hlt := Nat.Partrec.Code.encode_lt_prec f g
      rw [Nat.Partrec.Code.encodeCode_eq] at hlt
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt.1) with ⟨ifv, hifv, hifnum⟩
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt.2) with ⟨igv, higv, hignum⟩
      rcases hstep kv kv' iv ifv igv xv yv hkv hkv' hiv hifv higv hxv hyv hsk
        hivnum hifnum hignum heval with
        ⟨av, hav, hpair, hevf⟩ |
        ⟨av, bv, bv', pv, rv, qv, pqv, hav, hbv, hbv', hpv, hrv, hqv, hpqv,
          hsb, hpair_x, hpair_p, hev_rec, hpair_q, hpair_pq, hevg⟩
      · rcases relPair_backward hA hav hA.z_inV hxv hxvnum hpair with ⟨aN, bN, haN, hbN, hab⟩
        have hb0 : bN = 0 := isNumeral_unique_nat hA hA.z_inV hbN rfl
        subst hb0
        rcases ih hEf hkv hifv hav hyv hkvnum hifnum haN hevf with ⟨yN, hyN, hderf⟩
        rw [← hab]
        exact ⟨yN, hyN, Derives.prec_zero hderf⟩
      · rcases relPair_backward hA hav hbv' hxv hxvnum hpair_x with ⟨aN, b'N, haN, hb'N, hab⟩
        cases b'N with
        | zero =>
          dsimp [IsNumeral] at hb'N
          subst hb'N
          exact absurd hsb (hA.S_no_pred_z bv hbv)
        | succ bN =>
          rcases hb'N with ⟨bv0, hbv0, hbN0, hsb0⟩
          have hbeq : bv = bv0 := hA.S_inj bv bv0 bv' hbv hbv0 hbv' hsb hsb0
          subst hbeq
          have hpN := relPair_forward hA hav hbv hpv haN hbN0 hpair_p
          have hErec : EvalAxiomsHolds hM W z0 (.prec f g) := ⟨hstep, hEf, hEg⟩
          rcases ih hErec hkv hiv hpv hrv hkvnum hivnum hpN hev_rec with
            ⟨rN, hrN, hder_rec⟩
          have hqN := relPair_forward hA hbv hrv hqv hbN0 hrN hpair_q
          have hpqN := relPair_forward hA hav hqv hpqv haN hqN hpair_pq
          rcases ih hEg hkv higv hpqv hyv hkvnum hignum hpqN hevg with ⟨yN, hyN, hderg⟩
          rw [← hab]
          exact ⟨yN, hyN, Derives.prec_succ hder_rec hderg⟩
    | rfind' f =>
      rcases hE with ⟨hstep, hEf⟩
      have hlt := Nat.Partrec.Code.encode_lt_rfind' f
      rw [Nat.Partrec.Code.encodeCode_eq] at hlt
      rcases isNumeral_exists_le hA hiv hivnum (le_of_lt hlt) with ⟨ifv, hifv, hifnum⟩
      rcases hstep kv kv' iv ifv xv yv hkv hkv' hiv hifv hxv hyv hsk
        hivnum hifnum heval with
        ⟨av, mv, hav, hmv, hpair, hevf, rfl⟩ |
        ⟨av, mv, mv', pv, rv, rv', hav, hmv, hmv', hpv, hrv, hrv',
          hsm, hpair_x, hsr, hevf, hpair_p, hev_rec⟩
      · rcases relPair_backward hA hav hmv hxv hxvnum hpair with ⟨aN, mN, haN, hmN, ham⟩
        rcases ih hEf hkv hifv hxv hA.z_inV hkvnum hifnum hxvnum hevf with ⟨r0, hr0, hderf⟩
        have hr0eq : r0 = 0 := isNumeral_unique_nat hA hA.z_inV hr0 rfl
        subst hr0eq
        rw [← ham] at hderf ⊢
        exact ⟨mN, hmN, Derives.rfind_zero hderf⟩
      · rcases relPair_backward hA hav hmv hxv hxvnum hpair_x with ⟨aN, mN, haN, hmN, ham⟩
        have hm'N : IsNumeral hM W z0 (mN + 1) mv' := ⟨mv, hmv, hmN, hsm⟩
        rcases ih hEf hkv hifv hxv hrv' hkvnum hifnum hxvnum hevf with ⟨r'N, hr'N, hderf⟩
        cases r'N with
        | zero =>
          dsimp [IsNumeral] at hr'N
          subst hr'N
          exact absurd hsr (hA.S_no_pred_z rv hrv)
        | succ rN =>
          have hpN := relPair_forward hA hav hmv' hpv haN hm'N hpair_p
          have hErec : EvalAxiomsHolds hM W z0 (.rfind' f) := ⟨hstep, hEf⟩
          rcases ih hErec hkv hiv hpv hyv hkvnum hivnum hpN hev_rec with
            ⟨yN, hyN, hder_rec⟩
          rw [← ham] at hderf ⊢
          exact ⟨yN, hyN, Derives.rfind_succ hderf hder_rec⟩

/-- If `k0` is not any standard numeral `< n`, then every standard numeral `j ≤ n` exists in `W`
and satisfies `∃ d ∈ V, Add(num_j, d, k0)`. -/
lemma exists_numeral_le_k {hM : IsSetModel M mem} {W : ArithWitness M} {z0 k0 : M}
    (hA : IsArithStruct hM W z0 k0) :
    ∀ (n : ℕ), (∀ j < n, ¬ IsNumeral hM W z0 j k0) →
      ∃ x d : M, W.inV hM x ∧ W.inV hM d ∧ IsNumeral hM W z0 n x ∧ W.relAdd hM x d k0 := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨z0, k0, hA.z_inV, hA.k_inV, rfl, hA.Add_zero_left k0 hA.k_inV⟩
  | succ n ih =>
    intro hnot
    rcases ih (fun j hj => hnot j (Nat.lt_succ_of_lt hj)) with ⟨x, d, hx, hd, hnx, hadd⟩
    rcases hA.Add_step_left x d k0 hx hd hA.k_inV hadd with rfl | ⟨x', d0, hx', hd0, hsx, _, hadd'⟩
    · exact absurd hnx (hnot n (Nat.lt_succ_self n))
    · exact ⟨x', d0, hx', hd0, ⟨x, hx, hnx, hsx⟩, hadd'⟩

/-- Semantic embedding between two arithmetic witnesses. -/
def SemEmbeds (hM : IsSetModel M mem) (W1 W2 : ArithWitness M) (z1 k1 z2 k2 : M)
    (WF PF0 PF1 : M) : Prop :=
  (∀ w : M, coveringLe mem (atomOf hM w) WF → ¬ W1.inV hM w ∧ ¬ W2.inV hM w) ∧
  (let F := fun x y => ∃ w : M, coveringLe mem (atomOf hM w) WF ∧
    coveringLe mem (edgeOf hM w x) PF0 ∧ coveringLe mem (edgeOf hM w y) PF1
   F z1 z2 ∧
   (∀ x y1 y2 : M, W1.inV hM x → W2.inV hM y1 → W2.inV hM y2 → F x y1 → F x y2 → y1 = y2) ∧
   (∀ x1 x2 y : M, W1.inV hM x1 → W1.inV hM x2 → W2.inV hM y → F x1 y → F x2 y → x1 = x2) ∧
   (∃ m2 d : M, W2.inV hM m2 ∧ W2.inV hM d ∧ F k1 m2 ∧ W2.relAdd hM m2 d k2) ∧
   (∀ x' y' : M, W1.inV hM x' → W2.inV hM y' → F x' y' →
     x' = z1 ∨ ∃ x y : M, W1.inV hM x ∧ W2.inV hM y ∧
       W1.relS hM x x' ∧ W2.relS hM y y' ∧ F x y))

/-- If `W2` has standard `k2 = num(k2N)` and `SemEmbeds W1 W2` holds, then `k1` is a standard
numeral `m ≤ k2N` in `W1`. -/
lemma semEmbeds_forces_standard_k1 {hM : IsSetModel M mem}
    {W1 W2 : ArithWitness M} {z1 k1 z2 k2 WF PF0 PF1 : M} {k2N : ℕ}
    (hA1 : IsArithStruct hM W1 z1 k1) (hA2 : IsArithStruct hM W2 z2 k2)
    (hk2 : IsNumeral hM W2 z2 k2N k2)
    (hEmb : SemEmbeds hM W1 W2 z1 k1 z2 k2 WF PF0 PF1) :
    ∃ m : ℕ, IsNumeral hM W1 z1 m k1 := by
  rcases hEmb with ⟨_, hFz, hFfunc, _, ⟨m2, d, hm2, hd, hFk1, hadd2⟩, hFback⟩
  rcases relAdd_backward hA2 hm2 hd hA2.k_inV hk2 hadd2 with ⟨m, _, hm2num, _, _⟩
  suffices h : ∀ (j : ℕ) (x y : M), W1.inV hM x → W2.inV hM y → IsNumeral hM W2 z2 j y →
      (∃ w : M, coveringLe mem (atomOf hM w) WF ∧
        coveringLe mem (edgeOf hM w x) PF0 ∧ coveringLe mem (edgeOf hM w y) PF1) →
      IsNumeral hM W1 z1 j x by
    exact ⟨m, h m k1 m2 hA1.k_inV hm2 hm2num hFk1⟩
  intro j
  induction j with
  | zero =>
    intro x y hx hy hjy hFxy
    dsimp [IsNumeral] at hjy
    rw [hjy] at hFxy
    rcases hFback x z2 hx hA2.z_inV hFxy with rfl | ⟨x0, y0, _, hy0, _, hs2, _⟩
    · rfl
    · exact absurd hs2 (hA2.S_no_pred_z y0 hy0)
  | succ j ih =>
    intro x' y' hx' hy' hjy' hFxy'
    rcases hFback x' y' hx' hy' hFxy' with hx'z | ⟨x0, y0, hx0, hy0, hs1, hs2, hF0⟩
    · rw [hx'z] at hFxy'
      have hyz : y' = z2 := hFfunc z1 y' z2 hA1.z_inV hy' hA2.z_inV hFxy' hFz
      rw [hyz] at hjy'
      rcases hjy' with ⟨u, hu, _, hsu⟩
      exact absurd hsu (hA2.S_no_pred_z u hu)
    · rcases hjy' with ⟨y1, hy1, hjy1, hsy1⟩
      have hyeq : y0 = y1 := hA2.S_inj y0 y1 y' hy0 hy1 hy' hs2 hsy1
      subst hyeq
      exact ⟨x0, hx0, ih x0 y0 hx0 hy0 hjy1 hF0, hs1⟩

end SemanticWitness

end OMA.P_mo_254994

/-! ### Part 3B: Standard Finite Witness and Standard Embedding Constructions -/

namespace OMA.P_mo_254994

open OMA.S_mo_254994

section StandardConstruction

variable {M : Type*} {mem : M → M → Prop}

lemma mem_zipWith_pair_iff {α β : Type*} {l1 : List α} {l2 : List β} (hlen : l1.length = l2.length)
    (a : α) (b : β) :
    (a, b) ∈ List.zipWith Prod.mk l1 l2 ↔
      ∃ (i : ℕ) (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i] = a ∧ l2[i] = b := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, List.mem_cons, Prod.mk.injEq, ih hlen]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, hi1, hi2, h1, h2⟩)
        · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, h1, h2⟩
      · rintro ⟨i, hi1, hi2, h1, h2⟩
        cases i with
        | zero => exact Or.inl ⟨h1.symm, h2.symm⟩
        | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi1, Nat.lt_of_succ_lt_succ hi2, h1, h2⟩

lemma nodup_getElem_eq_iff {α : Type*} {l : List α} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    l[i] = l[j] ↔ i = j :=
  ⟨fun h => (List.Nodup.getElem_inj_iff hnd).mp h, fun h => by subst h; rfl⟩

/-- Generic 2-ary relation encoding over a fresh tuple list `W_list` disjoint from `A`. -/
lemma mkTuple2_spec (hM : IsSetModel M mem) (A : M) (T : List (M × M))
    (_hT : ∀ p ∈ T, coveringLe mem (atomOf hM p.1) A ∧ coveringLe mem (atomOf hM p.2) A) :
    let Wl := freshList hM A T.length
    let W := mkAtomSet hM Wl
    let P0 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map Prod.fst))
    let P1 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map Prod.snd))
    (∀ w : M, coveringLe mem (atomOf hM w) W → ¬ coveringLe mem (atomOf hM w) A) ∧
    (∀ u v : M, coveringLe mem (atomOf hM u) A → coveringLe mem (atomOf hM v) A →
      ((∃ w : M, coveringLe mem (atomOf hM w) W ∧
          coveringLe mem (edgeOf hM w u) P0 ∧ coveringLe mem (edgeOf hM w v) P1) ↔
        (u, v) ∈ T)) := by
  intro Wl W P0 P1
  have hlen : Wl.length = T.length := freshList_length hM A T.length
  rcases freshList_not_in_and_nodup hM A T.length with ⟨hnot, hnd⟩
  have hdisj : ∀ w : M, coveringLe mem (atomOf hM w) W → ¬ coveringLe mem (atomOf hM w) A := by
    intro w hw
    exact hnot w ((atomOf_le_mkAtomSet_iff hM Wl w).mp hw)
  refine ⟨hdisj, fun u v hu hv => ?_⟩
  have hmemP : ∀ (f : M × M → M) (w a : M), w ∈ Wl → coveringLe mem (atomOf hM a) A →
      (coveringLe mem (edgeOf hM w a) (mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map f))) ↔
        ∃ (i : ℕ) (hi1 : i < Wl.length) (hi2 : i < T.length), Wl[i] = w ∧ f T[i] = a) := by
    intro f w a hw ha
    have hwa : w ≠ a := fun heq => hnot w hw (heq ▸ ha)
    rw [edgeOf_le_mkEdgeSet_iff hM _ w a hwa]
    have hno_rev : (a, w) ∉ List.zipWith Prod.mk Wl (T.map f) := by
      rw [mem_zipWith_pair_iff (by simp [hlen])]
      rintro ⟨i, hi1, _, h1, _⟩
      have haw : a ∈ Wl := h1 ▸ List.getElem_mem hi1
      exact hnot a haw ha
    rw [or_iff_left hno_rev, mem_zipWith_pair_iff (by simp [hlen])]
    constructor
    · rintro ⟨i, hi1, hi2, h1, h2⟩
      have hi2' : i < T.length := by simpa using hi2
      exact ⟨i, hi1, hi2', h1, by simpa using h2⟩
    · rintro ⟨i, hi1, hi2, h1, h2⟩
      exact ⟨i, hi1, by simpa using hi2, h1, by simpa using h2⟩
  constructor
  · rintro ⟨w, hwW, h0, h1⟩
    have hw : w ∈ Wl := (atomOf_le_mkAtomSet_iff hM Wl w).mp hwW
    rcases (hmemP Prod.fst w u hw hu).mp h0 with ⟨i, hi1, hi2, hwi, hui⟩
    rcases (hmemP Prod.snd w v hw hv).mp h1 with ⟨j, hj1, hj2, hwj, hvj⟩
    have hij : i = j := (nodup_getElem_eq_iff hnd hi1 hj1).mp (hwi.trans hwj.symm)
    subst hij
    have hpair : T[i] = (u, v) := Prod.ext hui hvj
    exact hpair ▸ List.getElem_mem hi2
  · intro huv
    rcases List.mem_iff_getElem.mp huv with ⟨i, hi, hTi⟩
    have hi1 : i < Wl.length := hlen ▸ hi
    refine ⟨Wl[i], (atomOf_le_mkAtomSet_iff hM Wl _).mpr (List.getElem_mem hi1), ?_, ?_⟩
    · exact (hmemP Prod.fst Wl[i] u (List.getElem_mem hi1) hu).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩
    · exact (hmemP Prod.snd Wl[i] v (List.getElem_mem hi1) hv).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩

/-- Generic 3-ary relation encoding over a fresh tuple list `W_list` disjoint from `A`. -/
lemma mkTuple3_spec (hM : IsSetModel M mem) (A : M) (T : List (M × M × M)) :
    let Wl := freshList hM A T.length
    let W := mkAtomSet hM Wl
    let P0 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.1))
    let P1 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.2.1))
    let P2 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.2.2))
    (∀ w : M, coveringLe mem (atomOf hM w) W → ¬ coveringLe mem (atomOf hM w) A) ∧
    (∀ u v r : M, coveringLe mem (atomOf hM u) A → coveringLe mem (atomOf hM v) A →
      coveringLe mem (atomOf hM r) A →
      ((∃ w : M, coveringLe mem (atomOf hM w) W ∧
          coveringLe mem (edgeOf hM w u) P0 ∧ coveringLe mem (edgeOf hM w v) P1 ∧
          coveringLe mem (edgeOf hM w r) P2) ↔
        (u, v, r) ∈ T)) := by
  intro Wl W P0 P1 P2
  have hlen : Wl.length = T.length := freshList_length hM A T.length
  rcases freshList_not_in_and_nodup hM A T.length with ⟨hnot, hnd⟩
  refine ⟨fun w hw => hnot w ((atomOf_le_mkAtomSet_iff hM Wl w).mp hw),
    fun u v r hu hv hr => ?_⟩
  have hmemP : ∀ (f : M × M × M → M) (w a : M), w ∈ Wl → coveringLe mem (atomOf hM a) A →
      (coveringLe mem (edgeOf hM w a) (mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map f))) ↔
        ∃ (i : ℕ) (hi1 : i < Wl.length) (hi2 : i < T.length), Wl[i] = w ∧ f T[i] = a) := by
    intro f w a hw ha
    have hwa : w ≠ a := fun heq => hnot w hw (heq ▸ ha)
    rw [edgeOf_le_mkEdgeSet_iff hM _ w a hwa]
    have hno_rev : (a, w) ∉ List.zipWith Prod.mk Wl (T.map f) := by
      rw [mem_zipWith_pair_iff (by simp [hlen])]
      rintro ⟨i, hi1, _, h1, _⟩
      exact hnot a (h1 ▸ List.getElem_mem hi1) ha
    rw [or_iff_left hno_rev, mem_zipWith_pair_iff (by simp [hlen])]
    constructor
    · rintro ⟨i, hi1, hi2, h1, h2⟩
      exact ⟨i, hi1, by simpa using hi2, h1, by simpa using h2⟩
    · rintro ⟨i, hi1, hi2, h1, h2⟩
      exact ⟨i, hi1, by simpa using hi2, h1, by simpa using h2⟩
  constructor
  · rintro ⟨w, hwW, h0, h1, h2⟩
    have hw : w ∈ Wl := (atomOf_le_mkAtomSet_iff hM Wl w).mp hwW
    rcases (hmemP (fun t => t.1) w u hw hu).mp h0 with ⟨i, hi1, hi2, hwi, hui⟩
    rcases (hmemP (fun t => t.2.1) w v hw hv).mp h1 with ⟨j, hj1, _, hwj, hvj⟩
    rcases (hmemP (fun t => t.2.2) w r hw hr).mp h2 with ⟨l, hl1, _, hwl, hrl⟩
    have hij : i = j := (nodup_getElem_eq_iff hnd hi1 hj1).mp (hwi.trans hwj.symm)
    have hil : i = l := (nodup_getElem_eq_iff hnd hi1 hl1).mp (hwi.trans hwl.symm)
    subst hij; subst hil
    have ht : T[i] = (u, v, r) := Prod.ext hui (Prod.ext hvj hrl)
    exact ht ▸ List.getElem_mem hi2
  · intro huvr
    rcases List.mem_iff_getElem.mp huvr with ⟨i, hi, hTi⟩
    have hi1 : i < Wl.length := hlen ▸ hi
    refine ⟨Wl[i], (atomOf_le_mkAtomSet_iff hM Wl _).mpr (List.getElem_mem hi1), ?_, ?_, ?_⟩
    · exact (hmemP (fun t => t.1) Wl[i] u (List.getElem_mem hi1) hu).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩
    · exact (hmemP (fun t => t.2.1) Wl[i] v (List.getElem_mem hi1) hv).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩
    · exact (hmemP (fun t => t.2.2) Wl[i] r (List.getElem_mem hi1) hr).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩

/-- Generic 4-ary relation encoding over a fresh tuple list `W_list` disjoint from `A`. -/
lemma mkTuple4_spec (hM : IsSetModel M mem) (A : M) (T : List (M × M × M × M)) :
    let Wl := freshList hM A T.length
    let W := mkAtomSet hM Wl
    let P0 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.1))
    let P1 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.2.1))
    let P2 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.2.2.1))
    let P3 := mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map fun t => t.2.2.2))
    (∀ w : M, coveringLe mem (atomOf hM w) W → ¬ coveringLe mem (atomOf hM w) A) ∧
    (∀ a b c d : M, coveringLe mem (atomOf hM a) A → coveringLe mem (atomOf hM b) A →
      coveringLe mem (atomOf hM c) A → coveringLe mem (atomOf hM d) A →
      ((∃ w : M, coveringLe mem (atomOf hM w) W ∧
          coveringLe mem (edgeOf hM w a) P0 ∧ coveringLe mem (edgeOf hM w b) P1 ∧
          coveringLe mem (edgeOf hM w c) P2 ∧ coveringLe mem (edgeOf hM w d) P3) ↔
        (a, b, c, d) ∈ T)) := by
  intro Wl W P0 P1 P2 P3
  have hlen : Wl.length = T.length := freshList_length hM A T.length
  rcases freshList_not_in_and_nodup hM A T.length with ⟨hnot, hnd⟩
  refine ⟨fun w hw => hnot w ((atomOf_le_mkAtomSet_iff hM Wl w).mp hw),
    fun a b c d ha hb hc hd => ?_⟩
  have hmemP : ∀ (f : M × M × M × M → M) (w u : M), w ∈ Wl → coveringLe mem (atomOf hM u) A →
      (coveringLe mem (edgeOf hM w u) (mkEdgeSet hM (List.zipWith Prod.mk Wl (T.map f))) ↔
        ∃ (i : ℕ) (hi1 : i < Wl.length) (hi2 : i < T.length), Wl[i] = w ∧ f T[i] = u) := by
    intro f w u hw hu
    have hwu : w ≠ u := fun heq => hnot w hw (heq ▸ hu)
    rw [edgeOf_le_mkEdgeSet_iff hM _ w u hwu]
    have hno_rev : (u, w) ∉ List.zipWith Prod.mk Wl (T.map f) := by
      rw [mem_zipWith_pair_iff (by simp [hlen])]
      rintro ⟨i, hi1, _, h1, _⟩
      exact hnot u (h1 ▸ List.getElem_mem hi1) hu
    rw [or_iff_left hno_rev, mem_zipWith_pair_iff (by simp [hlen])]
    constructor
    · rintro ⟨i, hi1, hi2, h1, h2⟩
      exact ⟨i, hi1, by simpa using hi2, h1, by simpa using h2⟩
    · rintro ⟨i, hi1, hi2, h1, h2⟩
      exact ⟨i, hi1, by simpa using hi2, h1, by simpa using h2⟩
  constructor
  · rintro ⟨w, hwW, h0, h1, h2, h3⟩
    have hw : w ∈ Wl := (atomOf_le_mkAtomSet_iff hM Wl w).mp hwW
    rcases (hmemP (fun t => t.1) w a hw ha).mp h0 with ⟨i, hi1, hi2, hwi, hai⟩
    rcases (hmemP (fun t => t.2.1) w b hw hb).mp h1 with ⟨j, hj1, _, hwj, hbj⟩
    rcases (hmemP (fun t => t.2.2.1) w c hw hc).mp h2 with ⟨l, hl1, _, hwl, hcl⟩
    rcases (hmemP (fun t => t.2.2.2) w d hw hd).mp h3 with ⟨m, hm1, _, hwm, hdm⟩
    have hij : i = j := (nodup_getElem_eq_iff hnd hi1 hj1).mp (hwi.trans hwj.symm)
    have hil : i = l := (nodup_getElem_eq_iff hnd hi1 hl1).mp (hwi.trans hwl.symm)
    have him : i = m := (nodup_getElem_eq_iff hnd hi1 hm1).mp (hwi.trans hwm.symm)
    subst hij; subst hil; subst him
    have ht : T[i] = (a, b, c, d) := Prod.ext hai (Prod.ext hbj (Prod.ext hcl hdm))
    exact ht ▸ List.getElem_mem hi2
  · intro habcd
    rcases List.mem_iff_getElem.mp habcd with ⟨i, hi, hTi⟩
    have hi1 : i < Wl.length := hlen ▸ hi
    refine ⟨Wl[i], (atomOf_le_mkAtomSet_iff hM Wl _).mpr (List.getElem_mem hi1),
      ?_, ?_, ?_, ?_⟩
    · exact (hmemP (fun t => t.1) Wl[i] a (List.getElem_mem hi1) ha).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩
    · exact (hmemP (fun t => t.2.1) Wl[i] b (List.getElem_mem hi1) hb).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩
    · exact (hmemP (fun t => t.2.2.1) Wl[i] c (List.getElem_mem hi1) hc).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩
    · exact (hmemP (fun t => t.2.2.2) Wl[i] d (List.getElem_mem hi1) hd).mpr
        ⟨i, hi1, hi, rfl, by simp [hTi]⟩

lemma derivesBound_bounds {N k : ℕ} {c : Nat.Partrec.Code} {x y : ℕ}
    (h : DerivesBound N k c x y) : k ≤ N ∧ c.encodeCode ≤ N ∧ x ≤ N ∧ y ≤ N := by
  have hple : ∀ a b : ℕ, a ≤ Nat.pair a b ∧ b ≤ Nat.pair a b := by
    intro a b; unfold Nat.pair; split_ifs <;> constructor <;> nlinarith
  induction h with
  | zero h1 h2 => exact ⟨h1, Nat.zero_le _, h2, Nat.zero_le _⟩
  | succ h1 h2 => exact ⟨h1, by change 1 ≤ N; omega, by omega, h2⟩
  | @left _ a b h1 h2 h3 =>
    exact ⟨h1, by change 2 ≤ N; exact h2, h3, le_trans (hple a b).1 h3⟩
  | @right _ a b h1 h2 h3 =>
    exact ⟨h1, by change 3 ≤ N; exact h2, h3, le_trans (hple a b).2 h3⟩
  | pair h1 h2 h3 _ _ ih1 _ => exact ⟨h1, h2, ih1.2.2.1, h3⟩
  | comp h1 h2 _ _ ih1 ih2 => exact ⟨h1, h2, ih1.2.2.1, ih2.2.2.2⟩
  | prec_zero h1 h2 h3 _ ih => exact ⟨h1, h2, h3, ih.2.2.2⟩
  | prec_succ h1 h2 h3 _ _ _ ih2 => exact ⟨h1, h2, h3, ih2.2.2.2⟩
  | @rfind_zero _ _ a m h1 h2 h3 _ _ =>
    exact ⟨h1, h2, h3, le_trans (hple a m).2 h3⟩
  | rfind_succ h1 h2 h3 _ _ _ ih2 => exact ⟨h1, h2, h3, ih2.2.2.2⟩

/-- Construct a standard finite `ArithWitness` on `{0, ..., N}` witnessing `DerivesBound N`. -/
lemma exists_std_witness (hM : IsSetModel M mem) {N kN : ℕ} {c : Nat.Partrec.Code} {xN yN : ℕ}
    (hder : DerivesBound N kN c xN yN) (hcN : c.encodeCode ≤ N) (hxN : xN ≤ N) (hyN : yN ≤ N)
    (hkN : kN ≤ N) :
    ∃ (W : ArithWitness M) (z0 k0 : M),
      IsArithStruct hM W z0 k0 ∧
      EvalAxiomsHolds hM W z0 c ∧
      IsNumeral hM W z0 kN k0 ∧
      ∃ (iv xv yv : M), W.inV hM iv ∧ W.inV hM xv ∧ W.inV hM yv ∧
        IsNumeral hM W z0 c.encodeCode iv ∧
        IsNumeral hM W z0 xN xv ∧
        IsNumeral hM W z0 yN yv ∧
        W.relEval hM k0 iv xv yv := by
  classical
  let Vl := freshList hM (emptyOf hM) (N + 1)
  have hVlen : Vl.length = N + 1 := freshList_length hM (emptyOf hM) (N + 1)
  have hVnd : Vl.Nodup := (freshList_not_in_and_nodup hM (emptyOf hM) (N + 1)).2
  let V := mkAtomSet hM Vl
  let num : ℕ → M := fun i => Vl.getD i (emptyOf hM)
  have hnum_eq : ∀ (i : ℕ) (hi : i ≤ N), num i = Vl[i]'(by rw [hVlen]; omega) := by
    intro i hi
    simp [num, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hVlen]; omega : i < Vl.length)]
  have hnum_inV : ∀ i ≤ N, coveringLe mem (atomOf hM (num i)) V := by
    intro i hi
    rw [atomOf_le_mkAtomSet_iff hM Vl, hnum_eq i hi]
    exact List.getElem_mem (by rw [hVlen]; omega)
  have hnum_inj : ∀ {i j : ℕ}, i ≤ N → j ≤ N → (num i = num j ↔ i = j) := by
    intro i j hi hj
    rw [hnum_eq i hi, hnum_eq j hj]
    exact nodup_getElem_eq_iff hVnd (by rw [hVlen]; omega) (by rw [hVlen]; omega)
  have hinV_iff : ∀ u : M, coveringLe mem (atomOf hM u) V ↔ ∃ i ≤ N, u = num i := by
    intro u
    rw [atomOf_le_mkAtomSet_iff hM Vl, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hiN : i ≤ N := by rw [hVlen] at hi; omega
      exact ⟨i, hiN, (hnum_eq i hiN).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [hVlen]; omega, (hnum_eq i hi).symm⟩
  -- Build tuple lists
  let TS : List (M × M) := (List.range N).map fun i => (num i, num (i + 1))
  let TA : List (M × M × M) :=
    ((List.range (N + 1)).flatMap fun a =>
      (List.range (N + 1)).filterMap fun b =>
        if a + b ≤ N then some (num a, num b, num (a + b)) else none)
  let TM : List (M × M × M) :=
    ((List.range (N + 1)).flatMap fun a =>
      (List.range (N + 1)).filterMap fun b =>
        if a * b ≤ N then some (num a, num b, num (a * b)) else none)
  let TE : List (M × M × M × M) :=
    ((List.range (N + 1)).flatMap fun kk =>
      (List.range (N + 1)).flatMap fun ci =>
        (List.range (N + 1)).flatMap fun xx =>
          (List.range (N + 1)).filterMap fun yy =>
            if DerivesBound N kk (Denumerable.ofNat Nat.Partrec.Code ci) xx yy then
              some (num kk, num ci, num xx, num yy)
            else none)
  have hTS_inV : ∀ p ∈ TS, coveringLe mem (atomOf hM p.1) V ∧ coveringLe mem (atomOf hM p.2) V := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨hnum_inV i (by omega), hnum_inV (i + 1) (by omega)⟩
  let WSl := freshList hM V TS.length
  let WS := mkAtomSet hM WSl
  let PS0 := mkEdgeSet hM (List.zipWith Prod.mk WSl (TS.map Prod.fst))
  let PS1 := mkEdgeSet hM (List.zipWith Prod.mk WSl (TS.map Prod.snd))
  let WAl := freshList hM V TA.length
  let WA := mkAtomSet hM WAl
  let PA0 := mkEdgeSet hM (List.zipWith Prod.mk WAl (TA.map fun t => t.1))
  let PA1 := mkEdgeSet hM (List.zipWith Prod.mk WAl (TA.map fun t => t.2.1))
  let PA2 := mkEdgeSet hM (List.zipWith Prod.mk WAl (TA.map fun t => t.2.2))
  let WMl := freshList hM V TM.length
  let WM := mkAtomSet hM WMl
  let PM0 := mkEdgeSet hM (List.zipWith Prod.mk WMl (TM.map fun t => t.1))
  let PM1 := mkEdgeSet hM (List.zipWith Prod.mk WMl (TM.map fun t => t.2.1))
  let PM2 := mkEdgeSet hM (List.zipWith Prod.mk WMl (TM.map fun t => t.2.2))
  let WEl := freshList hM V TE.length
  let WE := mkAtomSet hM WEl
  let PE0 := mkEdgeSet hM (List.zipWith Prod.mk WEl (TE.map fun t => t.1))
  let PE1 := mkEdgeSet hM (List.zipWith Prod.mk WEl (TE.map fun t => t.2.1))
  let PE2 := mkEdgeSet hM (List.zipWith Prod.mk WEl (TE.map fun t => t.2.2.1))
  let PE3 := mkEdgeSet hM (List.zipWith Prod.mk WEl (TE.map fun t => t.2.2.2))
  let W : ArithWitness M :=
    { V := V, z := atomOf hM (num 0), WS := WS, PS0 := PS0, PS1 := PS1,
      WA := WA, PA0 := PA0, PA1 := PA1, PA2 := PA2,
      WM := WM, PM0 := PM0, PM1 := PM1, PM2 := PM2,
      WE := WE, PE0 := PE0, PE1 := PE1, PE2 := PE2, PE3 := PE3,
      k := atomOf hM (num kN) }
  have hSspec := mkTuple2_spec hM V TS hTS_inV
  have hAspec := mkTuple3_spec hM V TA
  have hMspec := mkTuple3_spec hM V TM
  have hEspec := mkTuple4_spec hM V TE
  have hS_iff : ∀ {i j : ℕ}, i ≤ N → j ≤ N → (W.relS hM (num i) (num j) ↔ j = i + 1) := by
    intro i j hi hj
    rw [ArithWitness.relS, hSspec.2 (num i) (num j) (hnum_inV i hi) (hnum_inV j hj)]
    simp only [TS, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      have hia : a = i := (hnum_inj (by omega) hi).mp h1
      have hja : a + 1 = j := (hnum_inj (by omega) hj).mp h2
      omega
    · rintro rfl
      exact ⟨i, by omega, rfl, rfl⟩
  have hAdd_iff : ∀ {a b r : ℕ}, a ≤ N → b ≤ N → r ≤ N →
      (W.relAdd hM (num a) (num b) (num r) ↔ a + b = r) := by
    intro a b r ha hb hr
    rw [ArithWitness.relAdd, hAspec.2 (num a) (num b) (num r)
      (hnum_inV a ha) (hnum_inV b hb) (hnum_inV r hr)]
    simp only [TA, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨a', ha', b', hb', hopt⟩
      split_ifs at hopt with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hopt
      have h1 : a' = a := (hnum_inj (by omega) ha).mp hopt.1
      have h2 : b' = b := (hnum_inj (by omega) hb).mp hopt.2.1
      have h3 : a' + b' = r := (hnum_inj hle hr).mp hopt.2.2
      omega
    · intro hsum
      refine ⟨a, by omega, b, by omega, ?_⟩
      simp [hsum, hr]
  have hMul_iff : ∀ {a b r : ℕ}, a ≤ N → b ≤ N → r ≤ N →
      (W.relMul hM (num a) (num b) (num r) ↔ a * b = r) := by
    intro a b r ha hb hr
    rw [ArithWitness.relMul, hMspec.2 (num a) (num b) (num r)
      (hnum_inV a ha) (hnum_inV b hb) (hnum_inV r hr)]
    simp only [TM, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨a', ha', b', hb', hopt⟩
      split_ifs at hopt with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hopt
      have h1 : a' = a := (hnum_inj (by omega) ha).mp hopt.1
      have h2 : b' = b := (hnum_inj (by omega) hb).mp hopt.2.1
      have h3 : a' * b' = r := (hnum_inj hle hr).mp hopt.2.2
      subst h1; subst h2; exact h3
    · intro hprod
      refine ⟨a, by omega, b, by omega, ?_⟩
      simp [hprod, hr]
  have hEval_iff : ∀ {kk ci xx yy : ℕ}, kk ≤ N → ci ≤ N → xx ≤ N → yy ≤ N →
      (W.relEval hM (num kk) (num ci) (num xx) (num yy) ↔
        DerivesBound N kk (Denumerable.ofNat Nat.Partrec.Code ci) xx yy) := by
    intro kk ci xx yy hkk hci hxx hyy
    rw [ArithWitness.relEval, hEspec.2 (num kk) (num ci) (num xx) (num yy)
      (hnum_inV kk hkk) (hnum_inV ci hci) (hnum_inV xx hxx) (hnum_inV yy hyy)]
    simp only [TE, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k', hk', c', hc', x', hx', y', hy', hopt⟩
      split_ifs at hopt with hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hopt
      have h1 : k' = kk := (hnum_inj (by omega) hkk).mp hopt.1
      have h2 : c' = ci := (hnum_inj (by omega) hci).mp hopt.2.1
      have h3 : x' = xx := (hnum_inj (by omega) hxx).mp hopt.2.2.1
      have h4 : y' = yy := (hnum_inj (by omega) hyy).mp hopt.2.2.2
      subst h1; subst h2; subst h3; subst h4; exact hd
    · intro hd
      refine ⟨kk, by omega, ci, by omega, xx, by omega, yy, by omega, ?_⟩
      simp [hd]
  have hNum_iff : ∀ {n i : ℕ}, i ≤ N → (IsNumeral hM W (num 0) n (num i) ↔ n = i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      dsimp [IsNumeral]
      rw [hnum_inj hi (Nat.zero_le N)]
      exact eq_comm
    | succ n ih =>
      intro i hi
      dsimp [IsNumeral]
      constructor
      · rintro ⟨v, hv, hnv, hsv⟩
        rcases (hinV_iff v).mp hv with ⟨j, hj, rfl⟩
        have hnj : n = j := (ih hj).mp hnv
        have hij : i = j + 1 := (hS_iff hj hi).mp hsv
        omega
      · rintro rfl
        exact ⟨num n, hnum_inV n (by omega), (ih (by omega)).mpr rfl,
          (hS_iff (by omega) hi).mpr rfl⟩
  have hPair_of_nat : ∀ {a b : ℕ}, Nat.pair a b ≤ N →
      W.relPair hM (num 0) (num a) (num b) (num (Nat.pair a b)) := by
    intro a b hpN
    have haN : a ≤ N := by
      have : a ≤ Nat.pair a b := by
        unfold Nat.pair
        split_ifs <;> nlinarith
      omega
    have hbN : b ≤ N := by
      have : b ≤ Nat.pair a b := by
        unfold Nat.pair
        split_ifs <;> nlinarith
      omega
    by_cases hlt : a < b
    · left
      have hdN : b - a ≤ N := by omega
      have hbbN : b * b ≤ N := by
        have : Nat.pair a b = b * b + a := by simp [Nat.pair, hlt]
        omega
      refine ⟨num (b - a), hnum_inV (b - a) hdN, ?_, (hAdd_iff haN hdN hbN).mpr (by omega),
        num (b * b), hnum_inV (b * b) hbbN, (hMul_iff hbN hbN hbbN).mpr rfl,
        (hAdd_iff hbbN haN hpN).mpr (by simp [Nat.pair, hlt])⟩
      intro heq
      have := (hnum_inj hdN (Nat.zero_le N)).mp heq
      omega
    · right
      have hdN : a - b ≤ N := by omega
      have haaN : a * a ≤ N := by
        have : Nat.pair a b = a * a + a + b := by simp [Nat.pair, hlt]
        omega
      have hsN : a * a + a ≤ N := by
        have : Nat.pair a b = a * a + a + b := by simp [Nat.pair, hlt]
        omega
      exact ⟨num (a - b), hnum_inV (a - b) hdN, (hAdd_iff hbN hdN haN).mpr (by omega),
        num (a * a), hnum_inV (a * a) haaN, (hMul_iff haN haN haaN).mpr rfl,
        num (a * a + a), hnum_inV (a * a + a) hsN,
        (hAdd_iff haaN haN hsN).mpr rfl,
        (hAdd_iff hsN hbN hpN).mpr (by simp [Nat.pair, hlt])⟩
  have hArith : IsArithStruct hM W (num 0) (num kN) := by
    refine
      { z_equiv := covEquiv_refl _
        k_equiv := covEquiv_refl _
        z_inV := hnum_inV 0 (Nat.zero_le N)
        k_inV := hnum_inV kN hkN
        disj_WS := hSspec.1
        disj_WA := hAspec.1
        disj_WM := hMspec.1
        disj_WE := hEspec.1
        S_no_pred_z := by
          intro x hx hS
          rcases (hinV_iff x).mp hx with ⟨i, hi, rfl⟩
          have := (hS_iff hi (Nat.zero_le N)).mp hS
          omega
        S_func := by
          intro x y1 y2 hx hy1 hy2 hs1 hs2
          rcases (hinV_iff x).mp hx with ⟨i, hi, rfl⟩
          rcases (hinV_iff y1).mp hy1 with ⟨j1, hj1, rfl⟩
          rcases (hinV_iff y2).mp hy2 with ⟨j2, hj2, rfl⟩
          have h1 := (hS_iff hi hj1).mp hs1
          have h2 := (hS_iff hi hj2).mp hs2
          rw [h1, h2]
        S_inj := by
          intro x1 x2 y hx1 hx2 hy hs1 hs2
          rcases (hinV_iff x1).mp hx1 with ⟨i1, hi1, rfl⟩
          rcases (hinV_iff x2).mp hx2 with ⟨i2, hi2, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨j, hj, rfl⟩
          have h1 := (hS_iff hi1 hj).mp hs1
          have h2 := (hS_iff hi2 hj).mp hs2
          have : i1 = i2 := by omega
          rw [this]
        S_pred_exists := by
          intro x hx
          rcases (hinV_iff x).mp hx with ⟨i, hi, rfl⟩
          cases i with
          | zero => exact Or.inl rfl
          | succ i' => exact Or.inr ⟨num i', hnum_inV i' (by omega), (hS_iff (by omega) hi).mpr rfl⟩
        Add_zero_right := by
          intro x hx
          rcases (hinV_iff x).mp hx with ⟨i, hi, rfl⟩
          exact (hAdd_iff hi (Nat.zero_le N) hi).mpr (Nat.add_zero i)
        Add_zero_left := by
          intro x hx
          rcases (hinV_iff x).mp hx with ⟨i, hi, rfl⟩
          exact (hAdd_iff (Nat.zero_le N) hi hi).mpr (Nat.zero_add i)
        Add_zero_right_only := by
          intro x w hx hw hadd
          rcases (hinV_iff x).mp hx with ⟨i, hi, rfl⟩
          rcases (hinV_iff w).mp hw with ⟨j, hj, rfl⟩
          have := (hAdd_iff hi (Nat.zero_le N) hj).mp hadd
          rw [show j = i by omega]
        Add_succ_back := by
          intro x y y' w' hx hy hy' hw' hadd hs
          rcases (hinV_iff x).mp hx with ⟨a, ha, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨b, hb, rfl⟩
          rcases (hinV_iff y').mp hy' with ⟨b', hb', rfl⟩
          rcases (hinV_iff w').mp hw' with ⟨r', hr', rfl⟩
          have hsum := (hAdd_iff ha hb' hr').mp hadd
          have hsb := (hS_iff hb hb').mp hs
          refine ⟨num (a + b), hnum_inV (a + b) (by omega),
            (hAdd_iff ha hb (by omega)).mpr rfl, (hS_iff (by omega) hr').mpr (by omega)⟩
        Add_res_zero := by
          intro x y hx hy hadd
          rcases (hinV_iff x).mp hx with ⟨a, ha, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨b, hb, rfl⟩
          have hsum := (hAdd_iff ha hb (Nat.zero_le N)).mp hadd
          exact ⟨by rw [show a = 0 by omega], by rw [show b = 0 by omega]⟩
        Add_res_succ_back := by
          intro x y w w' hx hy hw hw' hadd hs
          rcases (hinV_iff x).mp hx with ⟨a, ha, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨b, hb, rfl⟩
          rcases (hinV_iff w).mp hw with ⟨r, hr, rfl⟩
          rcases (hinV_iff w').mp hw' with ⟨r', hr', rfl⟩
          have hsum := (hAdd_iff ha hb hr').mp hadd
          have hsr := (hS_iff hr hr').mp hs
          cases b with
          | zero => exact Or.inl ⟨rfl, by rw [show a = r' by omega]⟩
          | succ b0 =>
            exact Or.inr ⟨num b0, hnum_inV b0 (by omega),
              (hS_iff (by omega) hb).mpr rfl, (hAdd_iff ha (by omega) hr).mpr (by omega)⟩
        Add_step_left := by
          intro x y w hx hy hw hadd
          rcases (hinV_iff x).mp hx with ⟨a, ha, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨b, hb, rfl⟩
          rcases (hinV_iff w).mp hw with ⟨r, hr, rfl⟩
          have hsum := (hAdd_iff ha hb hr).mp hadd
          cases b with
          | zero => exact Or.inl (by rw [show a = r by omega])
          | succ b0 =>
            exact Or.inr ⟨num (a + 1), num b0, hnum_inV (a + 1) (by omega),
              hnum_inV b0 (by omega), (hS_iff ha (by omega)).mpr rfl,
              (hS_iff (by omega) hb).mpr rfl, (hAdd_iff (by omega) (by omega) hr).mpr (by omega)⟩
        Mul_zero_right_only := by
          intro x w hx hw hmul
          rcases (hinV_iff x).mp hx with ⟨a, ha, rfl⟩
          rcases (hinV_iff w).mp hw with ⟨r, hr, rfl⟩
          have := (hMul_iff ha (Nat.zero_le N) hr).mp hmul
          rw [show r = 0 by simpa using this.symm]
        Mul_succ_back := by
          intro x y y' w' hx hy hy' hw' hmul hs
          rcases (hinV_iff x).mp hx with ⟨a, ha, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨b, hb, rfl⟩
          rcases (hinV_iff y').mp hy' with ⟨b', hb', rfl⟩
          rcases (hinV_iff w').mp hw' with ⟨r', hr', rfl⟩
          have hprod := (hMul_iff ha hb' hr').mp hmul
          have hsb := (hS_iff hb hb').mp hs
          have habN : a * b ≤ N := by
            rw [hsb, Nat.mul_succ] at hprod
            omega
          refine ⟨num (a * b), hnum_inV (a * b) habN,
            (hMul_iff ha hb habN).mpr rfl,
            (hAdd_iff habN ha hr').mpr (by rw [hsb, Nat.mul_succ] at hprod; exact hprod)⟩
        Eval_zero_false := by
          intro i x y hi hx hy hev
          rcases (hinV_iff i).mp hi with ⟨ci, hci, rfl⟩
          rcases (hinV_iff x).mp hx with ⟨xx, hxx, rfl⟩
          rcases (hinV_iff y).mp hy with ⟨yy, hyy, rfl⟩
          have hd := (hEval_iff (Nat.zero_le N) hci hxx hyy).mp hev
          cases hd }
  have hofEnc : ∀ d : Nat.Partrec.Code, Denumerable.ofNat Nat.Partrec.Code d.encodeCode = d := by
    intro d
    rw [← Nat.Partrec.Code.encodeCode_eq, Denumerable.ofNat_encode]
  have hPair_le : ∀ a b : ℕ, a ≤ Nat.pair a b ∧ b ≤ Nat.pair a b := by
    intro a b
    unfold Nat.pair
    split_ifs <;> constructor <;> nlinarith
  have hEvalAx : ∀ d : Nat.Partrec.Code, EvalAxiomsHolds hM W (num 0) d := by
    intro d
    induction d with
    | zero =>
      intro kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hci0 : 0 = ci := (hNum_iff hci).mp hivnum
      subst hci0
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      have h0 : Denumerable.ofNat Nat.Partrec.Code 0 = .zero := hofEnc .zero
      rw [h0] at hd
      cases hd
      rfl
    | succ =>
      intro kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hci1 : 1 = ci := (hNum_iff hci).mp hivnum
      subst hci1
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      have h1 : Denumerable.ofNat Nat.Partrec.Code 1 = .succ := hofEnc .succ
      rw [h1] at hd
      cases hd
      exact (hS_iff hxx hyy).mpr rfl
    | left =>
      intro kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hci2 : 2 = ci := (hNum_iff hci).mp hivnum
      subst hci2
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      have h2 : Denumerable.ofNat Nat.Partrec.Code 2 = .left := hofEnc .left
      rw [h2] at hd
      cases hd with
      | @left _ _ b _ _ hpairN =>
        have haN : yy ≤ N := le_trans (hPair_le yy b).1 hpairN
        have hbN : b ≤ N := le_trans (hPair_le yy b).2 hpairN
        exact ⟨num yy, num b, hnum_inV yy haN, hnum_inV b hbN, hPair_of_nat hpairN, rfl⟩
    | right =>
      intro kv kv' iv xv yv hkv hkv' hiv hxv hyv hsk hivnum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hci3 : 3 = ci := (hNum_iff hci).mp hivnum
      subst hci3
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      have h3 : Denumerable.ofNat Nat.Partrec.Code 3 = .right := hofEnc .right
      rw [h3] at hd
      cases hd with
      | @right _ a _ _ _ hpairN =>
        have haN : a ≤ N := le_trans (hPair_le a yy).1 hpairN
        have hbN : yy ≤ N := le_trans (hPair_le a yy).2 hpairN
        exact ⟨num a, num yy, hnum_inV a haN, hnum_inV yy hbN, hPair_of_nat hpairN, rfl⟩
    | pair f g ihf ihg =>
      refine ⟨?_, ihf, ihg⟩
      intro kv kv' iv ifv igv xv yv hkv hkv' hiv hifv higv hxv hyv hsk
        hivnum hifnum hignum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff ifv).mp hifv with ⟨cf, hcf, rfl⟩
      rcases (hinV_iff igv).mp higv with ⟨cg, hcg, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hsk' : k2 = k1 + 1 := (hS_iff hk1 hk2).mp hsk
      have hcieq : (Nat.Partrec.Code.pair f g).encodeCode = ci := (hNum_iff hci).mp hivnum
      have hcfeq : f.encodeCode = cf := (hNum_iff hcf).mp hifnum
      have hcgeq : g.encodeCode = cg := (hNum_iff hcg).mp hignum
      subst hsk'; subst hcieq; subst hcfeq; subst hcgeq
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      rw [hofEnc] at hd
      cases hd with
      | @pair _ _ _ _ a b _ _ hpairN hdf hdg =>
        have haN : a ≤ N := le_trans (hPair_le a b).1 hpairN
        have hbN : b ≤ N := le_trans (hPair_le a b).2 hpairN
        refine ⟨num a, num b, hnum_inV a haN, hnum_inV b hbN, ?_, ?_, hPair_of_nat hpairN⟩
        · exact (hEval_iff hk1 hcf hxx haN).mpr (by rw [hofEnc]; exact hdf)
        · exact (hEval_iff hk1 hcg hxx hbN).mpr (by rw [hofEnc]; exact hdg)
    | comp f g ihf ihg =>
      refine ⟨?_, ihf, ihg⟩
      intro kv kv' iv ifv igv xv yv hkv hkv' hiv hifv higv hxv hyv hsk
        hivnum hifnum hignum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff ifv).mp hifv with ⟨cf, hcf, rfl⟩
      rcases (hinV_iff igv).mp higv with ⟨cg, hcg, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hsk' : k2 = k1 + 1 := (hS_iff hk1 hk2).mp hsk
      have hcieq : (Nat.Partrec.Code.comp f g).encodeCode = ci := (hNum_iff hci).mp hivnum
      have hcfeq : f.encodeCode = cf := (hNum_iff hcf).mp hifnum
      have hcgeq : g.encodeCode = cg := (hNum_iff hcg).mp hignum
      subst hsk'; subst hcieq; subst hcfeq; subst hcgeq
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      rw [hofEnc] at hd
      cases hd with
      | @comp _ _ _ _ u _ _ _ hdg hdf =>
        have huN : u ≤ N := (derivesBound_bounds hdf).2.2.1
        refine ⟨num u, hnum_inV u huN, ?_, ?_⟩
        · exact (hEval_iff hk1 hcg hxx huN).mpr (by rw [hofEnc]; exact hdg)
        · exact (hEval_iff hk1 hcf huN hyy).mpr (by rw [hofEnc]; exact hdf)
    | prec f g ihf ihg =>
      refine ⟨?_, ihf, ihg⟩
      intro kv kv' iv ifv igv xv yv hkv hkv' hiv hifv higv hxv hyv hsk
        hivnum hifnum hignum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff ifv).mp hifv with ⟨cf, hcf, rfl⟩
      rcases (hinV_iff igv).mp higv with ⟨cg, hcg, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hsk' : k2 = k1 + 1 := (hS_iff hk1 hk2).mp hsk
      have hcieq : (Nat.Partrec.Code.prec f g).encodeCode = ci := (hNum_iff hci).mp hivnum
      have hcfeq : f.encodeCode = cf := (hNum_iff hcf).mp hifnum
      have hcgeq : g.encodeCode = cg := (hNum_iff hcg).mp hignum
      subst hsk'; subst hcieq; subst hcfeq; subst hcgeq
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      rw [hofEnc] at hd
      cases hd with
      | @prec_zero _ _ _ a _ _ _ hpN hdf =>
        left
        have haN : a ≤ N := le_trans (hPair_le a 0).1 hpN
        refine ⟨num a, hnum_inV a haN, hPair_of_nat hpN,
          (hEval_iff hk1 hcf haN hyy).mpr (by rw [hofEnc]; exact hdf)⟩
      | @prec_succ _ _ _ a b r _ _ _ hpN hdrec hdg =>
        right
        have haN : a ≤ N := le_trans (hPair_le a (b + 1)).1 hpN
        have hb1N : b + 1 ≤ N := le_trans (hPair_le a (b + 1)).2 hpN
        have hbN : b ≤ N := by omega
        have hpabN : Nat.pair a b ≤ N := by
          have : Nat.pair a b ≤ Nat.pair a (b + 1) := by
            unfold Nat.pair
            split_ifs <;> nlinarith
          omega
        have hpqN : Nat.pair a (Nat.pair b r) ≤ N := (derivesBound_bounds hdg).2.2.1
        have hqN : Nat.pair b r ≤ N := le_trans (hPair_le a (Nat.pair b r)).2 hpqN
        have hrN : r ≤ N := le_trans (hPair_le b r).2 hqN
        refine ⟨num a, num b, num (b + 1), num (Nat.pair a b), num r, num (Nat.pair b r),
          num (Nat.pair a (Nat.pair b r)),
          hnum_inV a haN, hnum_inV b hbN, hnum_inV (b + 1) hb1N, hnum_inV _ hpabN,
          hnum_inV r hrN, hnum_inV _ hqN, hnum_inV _ hpqN,
          (hS_iff hbN hb1N).mpr rfl, hPair_of_nat hpN, hPair_of_nat hpabN,
          (hEval_iff hk1 hci hpabN hrN).mpr (by rw [hofEnc]; exact hdrec),
          hPair_of_nat hqN, hPair_of_nat hpqN,
          (hEval_iff hk1 hcg hpqN hyy).mpr (by rw [hofEnc]; exact hdg)⟩
    | rfind' f ihf =>
      refine ⟨?_, ihf⟩
      intro kv kv' iv ifv xv yv hkv hkv' hiv hifv hxv hyv hsk
        hivnum hifnum hev
      rcases (hinV_iff kv).mp hkv with ⟨k1, hk1, rfl⟩
      rcases (hinV_iff kv').mp hkv' with ⟨k2, hk2, rfl⟩
      rcases (hinV_iff iv).mp hiv with ⟨ci, hci, rfl⟩
      rcases (hinV_iff ifv).mp hifv with ⟨cf, hcf, rfl⟩
      rcases (hinV_iff xv).mp hxv with ⟨xx, hxx, rfl⟩
      rcases (hinV_iff yv).mp hyv with ⟨yy, hyy, rfl⟩
      have hsk' : k2 = k1 + 1 := (hS_iff hk1 hk2).mp hsk
      have hcieq : (Nat.Partrec.Code.rfind' f).encodeCode = ci := (hNum_iff hci).mp hivnum
      have hcfeq : f.encodeCode = cf := (hNum_iff hcf).mp hifnum
      subst hsk'; subst hcieq; subst hcfeq
      have hd := (hEval_iff hk2 hci hxx hyy).mp hev
      rw [hofEnc] at hd
      cases hd with
      | @rfind_zero _ _ a _ _ _ hpN hdf =>
        left
        have haN : a ≤ N := le_trans (hPair_le a yy).1 hpN
        have hmN : yy ≤ N := le_trans (hPair_le a yy).2 hpN
        exact ⟨num a, num yy, hnum_inV a haN, hnum_inV yy hmN, hPair_of_nat hpN,
          (hEval_iff hk1 hcf hpN (Nat.zero_le N)).mpr (by rw [hofEnc]; exact hdf), rfl⟩
      | @rfind_succ _ _ a m r _ _ _ hpN hdf hdrec =>
        right
        have haN : a ≤ N := le_trans (hPair_le a m).1 hpN
        have hmN : m ≤ N := le_trans (hPair_le a m).2 hpN
        have hp'N : Nat.pair a (m + 1) ≤ N := (derivesBound_bounds hdrec).2.2.1
        have hm1N : m + 1 ≤ N := le_trans (hPair_le a (m + 1)).2 hp'N
        have hr1N : r + 1 ≤ N := (derivesBound_bounds hdf).2.2.2
        have hrN : r ≤ N := by omega
        exact ⟨num a, num m, num (m + 1), num (Nat.pair a (m + 1)), num r, num (r + 1),
          hnum_inV a haN, hnum_inV m hmN, hnum_inV (m + 1) hm1N, hnum_inV _ hp'N,
          hnum_inV r hrN, hnum_inV (r + 1) hr1N,
          (hS_iff hmN hm1N).mpr rfl, hPair_of_nat hpN, (hS_iff hrN hr1N).mpr rfl,
          (hEval_iff hk1 hcf hpN hr1N).mpr (by rw [hofEnc]; exact hdf),
          hPair_of_nat hp'N,
          (hEval_iff hk1 hci hp'N hyy).mpr (by rw [hofEnc]; exact hdrec)⟩
  refine ⟨W, num 0, num kN, hArith, hEvalAx c, (hNum_iff hkN).mpr rfl,
    num c.encodeCode, num xN, num yN, hnum_inV _ hcN, hnum_inV _ hxN, hnum_inV _ hyN,
    (hNum_iff hcN).mpr rfl, (hNum_iff hxN).mpr rfl, (hNum_iff hyN).mpr rfl, ?_⟩
  exact (hEval_iff hkN hcN hxN hyN).mpr (by rw [hofEnc]; exact hder)

/-- Construct a `SemEmbeds` witness from a standard `k1 = num(k1N)` in `W1` into ANY `W2` whose
`k2` is not a standard numeral `< k1N`. -/
lemma exists_semEmbeds {hM : IsSetModel M mem}
    {W1 W2 : ArithWitness M} {z1 k1 z2 k2 : M} {k1N : ℕ}
    (hA1 : IsArithStruct hM W1 z1 k1) (hA2 : IsArithStruct hM W2 z2 k2)
    (hk1 : IsNumeral hM W1 z1 k1N k1)
    (hnot : ∀ j < k1N, ¬ IsNumeral hM W2 z2 j k2) :
    ∃ WF PF0 PF1 : M, SemEmbeds hM W1 W2 z1 k1 z2 k2 WF PF0 PF1 := by
  have hx_ex : ∀ j ≤ k1N, ∃ x : M, W1.inV hM x ∧ IsNumeral hM W1 z1 j x :=
    fun j hj => isNumeral_exists_le hA1 hA1.k_inV hk1 hj
  have hy_ex : ∀ j ≤ k1N, ∃ y : M, W2.inV hM y ∧ IsNumeral hM W2 z2 j y := by
    intro j hj
    rcases exists_numeral_le_k hA2 j (fun i hi => hnot i (lt_of_lt_of_le hi hj)) with
      ⟨y, _, hy, _, hny, _⟩
    exact ⟨y, hy, hny⟩
  rcases exists_numeral_le_k hA2 k1N hnot with ⟨yk, dk, hyk, hdk, hnyk, haddk⟩
  let xSeq : ℕ → M := fun j => if h : j ≤ k1N then Classical.choose (hx_ex j h) else z1
  let ySeq : ℕ → M := fun j => if h : j ≤ k1N then Classical.choose (hy_ex j h) else z2
  have hxSeq : ∀ j (hj : j ≤ k1N), W1.inV hM (xSeq j) ∧ IsNumeral hM W1 z1 j (xSeq j) := by
    intro j hj
    simp only [xSeq, dif_pos hj]
    exact Classical.choose_spec (hx_ex j hj)
  have hySeq : ∀ j (hj : j ≤ k1N), W2.inV hM (ySeq j) ∧ IsNumeral hM W2 z2 j (ySeq j) := by
    intro j hj
    simp only [ySeq, dif_pos hj]
    exact Classical.choose_spec (hy_ex j hj)
  let A := binUnionOf hM W1.V W2.V
  have h1A : ∀ u : M, W1.inV hM u → coveringLe mem (atomOf hM u) A := by
    intro u hu
    rw [ArithWitness.inV, atomOf_le_iff hM] at hu
    rw [atomOf_le_iff hM]
    rcases hu with ⟨s, hs, hus⟩
    exact ⟨s, (mem_binUnionOf hM W1.V W2.V s).mpr (Or.inl hs), hus⟩
  have h2A : ∀ u : M, W2.inV hM u → coveringLe mem (atomOf hM u) A := by
    intro u hu
    rw [ArithWitness.inV, atomOf_le_iff hM] at hu
    rw [atomOf_le_iff hM]
    rcases hu with ⟨s, hs, hus⟩
    exact ⟨s, (mem_binUnionOf hM W1.V W2.V s).mpr (Or.inr hs), hus⟩
  let TF : List (M × M) := (List.range (k1N + 1)).map fun j => (xSeq j, ySeq j)
  have hTF : ∀ p ∈ TF, coveringLe mem (atomOf hM p.1) A ∧ coveringLe mem (atomOf hM p.2) A := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨h1A _ (hxSeq j (by omega)).1, h2A _ (hySeq j (by omega)).1⟩
  let WFl := freshList hM A TF.length
  let WF := mkAtomSet hM WFl
  let PF0 := mkEdgeSet hM (List.zipWith Prod.mk WFl (TF.map Prod.fst))
  let PF1 := mkEdgeSet hM (List.zipWith Prod.mk WFl (TF.map Prod.snd))
  have hFspec := mkTuple2_spec hM A TF hTF
  have hF_iff : ∀ u v : M, W1.inV hM u → W2.inV hM v →
      ((∃ w : M, coveringLe mem (atomOf hM w) WF ∧
          coveringLe mem (edgeOf hM w u) PF0 ∧ coveringLe mem (edgeOf hM w v) PF1) ↔
        ∃ j ≤ k1N, u = xSeq j ∧ v = ySeq j) := by
    intro u v hu hv
    rw [hFspec.2 u v (h1A u hu) (h2A v hv)]
    simp only [TF, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, by omega, h1.symm, h2.symm⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨j, by omega, rfl, rfl⟩
  have hx0 : xSeq 0 = z1 := (hxSeq 0 (Nat.zero_le _)).2
  have hy0 : ySeq 0 = z2 := (hySeq 0 (Nat.zero_le _)).2
  have hxk : xSeq k1N = k1 :=
    isNumeral_unique_elem hA1 (hxSeq k1N le_rfl).1 hA1.k_inV (hxSeq k1N le_rfl).2 hk1
  have hyk_eq : ySeq k1N = yk :=
    isNumeral_unique_elem hA2 (hySeq k1N le_rfl).1 hyk (hySeq k1N le_rfl).2 hnyk
  refine ⟨WF, PF0, PF1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hnotA := hFspec.1 w hw
    exact ⟨fun h1 => hnotA (h1A w h1), fun h2 => hnotA (h2A w h2)⟩
  · exact (hF_iff z1 z2 hA1.z_inV hA2.z_inV).mpr ⟨0, Nat.zero_le _, hx0.symm, hy0.symm⟩
  · intro x y1 y2 hx hy1 hy2 hf1 hf2
    rcases (hF_iff x y1 hx hy1).mp hf1 with ⟨j1, hj1, rfl, rfl⟩
    rcases (hF_iff _ y2 hx hy2).mp hf2 with ⟨j2, hj2, hxeq, rfl⟩
    have hj : j1 = j2 := isNumeral_unique_nat hA1 (hxSeq j1 hj1).1
      (hxSeq j1 hj1).2 (hxeq ▸ (hxSeq j2 hj2).2)
    rw [hj]
  · intro x1 x2 y hx1 hx2 hy hf1 hf2
    rcases (hF_iff x1 y hx1 hy).mp hf1 with ⟨j1, hj1, rfl, rfl⟩
    rcases (hF_iff x2 _ hx2 hy).mp hf2 with ⟨j2, hj2, rfl, hyeq⟩
    have hj : j1 = j2 := isNumeral_unique_nat hA2 (hySeq j1 hj1).1
      (hySeq j1 hj1).2 (hyeq ▸ (hySeq j2 hj2).2)
    rw [hj]
  · refine ⟨yk, dk, hyk, hdk, ?_, haddk⟩
    exact (hF_iff k1 yk hA1.k_inV hyk).mpr ⟨k1N, le_rfl, hxk.symm, hyk_eq.symm⟩
  · intro x' y' hx' hy' hf
    rcases (hF_iff x' y' hx' hy').mp hf with ⟨j, hj, rfl, rfl⟩
    cases j with
    | zero => exact Or.inl hx0
    | succ j0 =>
      right
      rcases (hxSeq (j0 + 1) hj).2 with ⟨u0, hu0, hnu0, hsu0⟩
      rcases (hySeq (j0 + 1) hj).2 with ⟨v0, hv0, hnv0, hsv0⟩
      have hu_eq : u0 = xSeq j0 :=
        isNumeral_unique_elem hA1 hu0 (hxSeq j0 (by omega)).1 hnu0 (hxSeq j0 (by omega)).2
      have hv_eq : v0 = ySeq j0 :=
        isNumeral_unique_elem hA2 hv0 (hySeq j0 (by omega)).1 hnv0 (hySeq j0 (by omega)).2
      subst hu_eq; subst hv_eq
      exact ⟨xSeq j0, ySeq j0, (hxSeq j0 (by omega)).1, (hySeq j0 (by omega)).1, hsu0, hsv0,
        (hF_iff _ _ (hxSeq j0 (by omega)).1 (hySeq j0 (by omega)).1).mpr
          ⟨j0, by omega, rfl, rfl⟩⟩

end StandardConstruction

end OMA.P_mo_254994

/-! ### Part 3C: First-Order Formulas `fWitness`, `fEmbeds`, `sepSentence`, and Exact Semantics -/

namespace OMA.P_mo_254994

open OMA.S_mo_254994

/-- Extract an `ArithWitness M` from assignment `v` at block offset `b` (`0` or `20`). -/
def witnessOf {M : Type*} (b : ℕ) (v : ℕ → M) : ArithWitness M :=
  { V := v (b + 0)
    z := v (b + 1)
    WS := v (b + 2)
    PS0 := v (b + 3)
    PS1 := v (b + 4)
    WA := v (b + 5)
    PA0 := v (b + 6)
    PA1 := v (b + 7)
    PA2 := v (b + 8)
    WM := v (b + 9)
    PM0 := v (b + 10)
    PM1 := v (b + 11)
    PM2 := v (b + 12)
    WE := v (b + 13)
    PE0 := v (b + 14)
    PE1 := v (b + 15)
    PE2 := v (b + 16)
    PE3 := v (b + 17)
    k := v (b + 18) }

lemma witnessOf_update_gt {M : Type*} {b x : ℕ} (h : b + 18 < x) (v : ℕ → M) (a : M) :
    witnessOf b (Function.update v x a) = witnessOf b v := by
  simp only [witnessOf]
  have h0 : b + 0 ≠ x := by omega
  have h1 : b + 1 ≠ x := by omega
  have h2 : b + 2 ≠ x := by omega
  have h3 : b + 3 ≠ x := by omega
  have h4 : b + 4 ≠ x := by omega
  have h5 : b + 5 ≠ x := by omega
  have h6 : b + 6 ≠ x := by omega
  have h7 : b + 7 ≠ x := by omega
  have h8 : b + 8 ≠ x := by omega
  have h9 : b + 9 ≠ x := by omega
  have h10 : b + 10 ≠ x := by omega
  have h11 : b + 11 ≠ x := by omega
  have h12 : b + 12 ≠ x := by omega
  have h13 : b + 13 ≠ x := by omega
  have h14 : b + 14 ≠ x := by omega
  have h15 : b + 15 ≠ x := by omega
  have h16 : b + 16 ≠ x := by omega
  have h17 : b + 17 ≠ x := by omega
  have h18 : b + 18 ≠ x := by omega
  simp only [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5,
    Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h8,
    Function.update_of_ne h9, Function.update_of_ne h10, Function.update_of_ne h11,
    Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h14,
    Function.update_of_ne h15, Function.update_of_ne h16, Function.update_of_ne h17,
    Function.update_of_ne h18]

lemma witnessOf_update_le20 {M : Type*} {b x : ℕ} (v : ℕ → M) (a : M)
    (hb : b ≤ 20) (hx : 40 ≤ x) :
    witnessOf b (Function.update v x a) = witnessOf b v :=
  witnessOf_update_gt (by omega) v a

/-- Formula macros for block `b` (`b = 0` or `b = 20`). -/
def fInV (b x : ℕ) : Formula :=
  .conj (fIsAtom x) (.le x (b + 0))

def fAllInV (b x : ℕ) (φ : Formula) : Formula :=
  fAll x (fImp (fInV b x) φ)

def fExInV (b x : ℕ) (φ : Formula) : Formula :=
  .ex x (.conj (fInV b x) φ)

def fDisjV (b wVar : ℕ) : Formula :=
  fAll 50 (fImp (.conj (fIsAtom 50) (.le 50 wVar)) (.neg (.le 50 (b + 0))))

def fS (b x y : ℕ) : Formula :=
  fRel2 (b + 2) (b + 3) (b + 4) x y

def fAdd (b x y r : ℕ) : Formula :=
  fRel3 (b + 5) (b + 6) (b + 7) (b + 8) x y r

def fMul (b x y r : ℕ) : Formula :=
  fRel3 (b + 9) (b + 10) (b + 11) (b + 12) x y r

def fEval (b kk ci x y : ℕ) : Formula :=
  fRel4 (b + 13) (b + 14) (b + 15) (b + 16) (b + 17) kk ci x y

def fPair (b a x p : ℕ) : Formula :=
  fOr
    (fExInV b 80 (.conj (.neg (fEquiv 80 (b + 1)))
      (.conj (fAdd b a 80 x)
        (fExInV b 81 (.conj (fMul b x x 81) (fAdd b 81 a p))))))
    (fExInV b 80 (.conj (fAdd b x 80 a)
      (fExInV b 81 (.conj (fMul b a a 81)
        (fExInV b 82 (.conj (fAdd b 81 a 82) (fAdd b 82 x p)))))))

def fIsNumAlt (b a c : ℕ) : ℕ → Formula
  | 0 => fEquiv a (b + 1)
  | n + 1 => fExInV b c (.conj (fS b c a) (fIsNumAlt b c a n))

def fIsNum (b x n : ℕ) : Formula :=
  .ex 70 (.conj (fEquiv 70 x) (fIsNumAlt b 70 71 n))

/-- First-order formula expressing `IsArithStruct` on block `b`. -/
def fArithStruct (b : ℕ) : Formula :=
  let z := b + 1
  let k := b + 18
  .conj (fInV b z)
  (.conj (fInV b k)
  (.conj (fDisjV b (b + 2))
  (.conj (fDisjV b (b + 5))
  (.conj (fDisjV b (b + 9))
  (.conj (fDisjV b (b + 13))
  (.conj (fAllInV b 50 (.neg (fS b 50 z)))
  (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52
    (fImp (fS b 50 51) (fImp (fS b 50 52) (fEquiv 51 52))))))
  (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52
    (fImp (fS b 50 52) (fImp (fS b 51 52) (fEquiv 50 51))))))
  (.conj (fAllInV b 50 (fOr (fEquiv 50 z) (fExInV b 51 (fS b 51 50))))
  (.conj (fAllInV b 50 (fAdd b 50 z 50))
  (.conj (fAllInV b 50 (fAdd b z 50 50))
  (.conj (fAllInV b 50 (fAllInV b 53 (fImp (fAdd b 50 z 53) (fEquiv 53 50))))
  (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52 (fAllInV b 54
    (fImp (fAdd b 50 52 54) (fImp (fS b 51 52)
      (fExInV b 53 (.conj (fAdd b 50 51 53) (fS b 53 54)))))))))
  (.conj (fAllInV b 50 (fAllInV b 51
    (fImp (fAdd b 50 51 z) (.conj (fEquiv 50 z) (fEquiv 51 z)))))
  (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 53 (fAllInV b 54
    (fImp (fAdd b 50 51 54) (fImp (fS b 53 54)
      (fOr (.conj (fEquiv 51 z) (fEquiv 50 54))
        (fExInV b 52 (.conj (fS b 52 51) (fAdd b 50 52 53))))))))))
  (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 53
    (fImp (fAdd b 50 51 53)
      (fOr (fEquiv 50 53)
        (fExInV b 52 (fExInV b 54
          (.conj (fS b 50 52) (.conj (fS b 54 51) (fAdd b 52 54 53))))))))))
  (.conj (fAllInV b 50 (fAllInV b 53 (fImp (fMul b 50 z 53) (fEquiv 53 z))))
  (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52 (fAllInV b 54
    (fImp (fMul b 50 52 54) (fImp (fS b 51 52)
      (fExInV b 53 (.conj (fMul b 50 51 53) (fAdd b 53 50 54)))))))))
  (fAllInV b 62 (fAllInV b 50 (fAllInV b 51 (.neg (fEval b z 62 50 51)))))))))))))))))))))))

/-- First-order formula expressing `EvalAxiomsHolds` for `c` on block `b`. -/
def fEvalAxioms (b : ℕ) : Nat.Partrec.Code → Formula
  | .zero =>
    fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 50 (fAllInV b 51
      (fImp (fS b 65 54) (fImp (fIsNum b 62 0)
        (fImp (fEval b 54 62 50 51) (fEquiv 51 (b + 1)))))))))
  | .succ =>
    fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 50 (fAllInV b 51
      (fImp (fS b 65 54) (fImp (fIsNum b 62 1)
        (fImp (fEval b 54 62 50 51) (fS b 50 51))))))))
  | .left =>
    fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 50 (fAllInV b 51
      (fImp (fS b 65 54) (fImp (fIsNum b 62 2)
        (fImp (fEval b 54 62 50 51)
          (fExInV b 55 (fExInV b 56 (.conj (fPair b 55 56 50) (fEquiv 51 55)))))))))))
  | .right =>
    fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 50 (fAllInV b 51
      (fImp (fS b 65 54) (fImp (fIsNum b 62 3)
        (fImp (fEval b 54 62 50 51)
          (fExInV b 55 (fExInV b 56 (.conj (fPair b 55 56 50) (fEquiv 51 56)))))))))))
  | .pair f g =>
    .conj
      (fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 63 (fAllInV b 64
        (fAllInV b 50 (fAllInV b 51
          (fImp (fS b 65 54)
            (fImp (fIsNum b 62 (Nat.Partrec.Code.pair f g).encodeCode)
              (fImp (fIsNum b 63 f.encodeCode)
                (fImp (fIsNum b 64 g.encodeCode)
                  (fImp (fEval b 54 62 50 51)
                    (fExInV b 55 (fExInV b 56
                      (.conj (fEval b 65 63 50 55)
                        (.conj (fEval b 65 64 50 56) (fPair b 55 56 51)))))))))))))))))
      (.conj (fEvalAxioms b f) (fEvalAxioms b g))
  | .comp f g =>
    .conj
      (fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 63 (fAllInV b 64
        (fAllInV b 50 (fAllInV b 51
          (fImp (fS b 65 54)
            (fImp (fIsNum b 62 (Nat.Partrec.Code.comp f g).encodeCode)
              (fImp (fIsNum b 63 f.encodeCode)
                (fImp (fIsNum b 64 g.encodeCode)
                  (fImp (fEval b 54 62 50 51)
                    (fExInV b 55
                      (.conj (fEval b 65 64 50 55) (fEval b 65 63 55 51)))))))))))))))
      (.conj (fEvalAxioms b f) (fEvalAxioms b g))
  | .prec f g =>
    .conj
      (fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 63 (fAllInV b 64
        (fAllInV b 50 (fAllInV b 51
          (fImp (fS b 65 54)
            (fImp (fIsNum b 62 (Nat.Partrec.Code.prec f g).encodeCode)
              (fImp (fIsNum b 63 f.encodeCode)
                (fImp (fIsNum b 64 g.encodeCode)
                  (fImp (fEval b 54 62 50 51)
                    (fOr
                      (fExInV b 55 (.conj (fPair b 55 (b + 1) 50) (fEval b 65 63 55 51)))
                      (fExInV b 55 (fExInV b 56 (fExInV b 57 (fExInV b 58
                        (fExInV b 59 (fExInV b 60 (fExInV b 61
                          (.conj (fS b 56 57)
                            (.conj (fPair b 55 57 50)
                              (.conj (fPair b 55 56 58)
                                (.conj (fEval b 65 62 58 59)
                                  (.conj (fPair b 56 59 60)
                                    (.conj (fPair b 55 60 61)
                                      (fEval b 65 64 61 51)))))))))))))))))))))))))))
      (.conj (fEvalAxioms b f) (fEvalAxioms b g))
  | .rfind' f =>
    .conj
      (fAllInV b 65 (fAllInV b 54 (fAllInV b 62 (fAllInV b 63
        (fAllInV b 50 (fAllInV b 51
          (fImp (fS b 65 54)
            (fImp (fIsNum b 62 (Nat.Partrec.Code.rfind' f).encodeCode)
              (fImp (fIsNum b 63 f.encodeCode)
                (fImp (fEval b 54 62 50 51)
                  (fOr
                    (fExInV b 55 (fExInV b 56
                      (.conj (fPair b 55 56 50)
                        (.conj (fEval b 65 63 50 (b + 1)) (fEquiv 51 56)))))
                    (fExInV b 55 (fExInV b 56 (fExInV b 57 (fExInV b 58
                      (fExInV b 59 (fExInV b 60
                        (.conj (fS b 56 57)
                          (.conj (fPair b 55 56 50)
                            (.conj (fS b 59 60)
                              (.conj (fEval b 65 63 50 60)
                                (.conj (fPair b 55 57 58)
                                  (fEval b 65 62 58 51)))))))))))))))))))))))
      (fEvalAxioms b f)

def fTarget (b : ℕ) (c : Nat.Partrec.Code) (target : ℕ) : Formula :=
  fExInV b 62 (fExInV b 50 (fExInV b 51
    (.conj (fIsNum b 62 c.encodeCode)
      (.conj (fIsNum b 50 c.encodeCode)
        (.conj (fIsNum b 51 target) (fEval b (b + 18) 62 50 51))))))

def fWitness (b : ℕ) (c : Nat.Partrec.Code) (target : ℕ) : Formula :=
  .conj (fArithStruct b) (.conj (fEvalAxioms b c) (fTarget b c target))

def fEmbeds : Formula :=
  let F := fun x y => fRel2 40 41 42 x y
  .ex 40 (.ex 41 (.ex 42
    (.conj (fAll 50 (fImp (.conj (fIsAtom 50) (.le 50 40))
        (.conj (.neg (.le 50 0)) (.neg (.le 50 20)))))
    (.conj (F 1 21)
    (.conj (fAllInV 0 50 (fAllInV 20 51 (fAllInV 20 52
      (fImp (F 50 51) (fImp (F 50 52) (fEquiv 51 52))))))
    (.conj (fAllInV 0 50 (fAllInV 0 51 (fAllInV 20 52
      (fImp (F 50 52) (fImp (F 51 52) (fEquiv 50 51))))))
    (.conj (fExInV 20 51 (fExInV 20 52 (.conj (F 18 51) (fAdd 20 51 52 38))))
    (fAllInV 0 50 (fAllInV 20 51
      (fImp (F 50 51)
        (fOr (fEquiv 50 1)
          (fExInV 0 52 (fExInV 20 53
            (.conj (fS 0 52 50) (.conj (fS 20 53 51) (F 52 53))))))))))))))))

/-- Bind the 19 variables `b, b+1, ..., b+18` existentially or universally. -/
def fExBlock (b : ℕ) (φ : Formula) : Formula :=
  (List.range 19).foldr (fun i acc => .ex (b + i) acc) φ

def fAllBlock (b : ℕ) (φ : Formula) : Formula :=
  (List.range 19).foldr (fun i acc => fAll (b + i) acc) φ

/-- The separator sentence for `c : Nat.Partrec.Code` in the pure language of `(M, ≤)`. -/
def sepSentence (c : Nat.Partrec.Code) : Formula :=
  fExBlock 0 (.conj (fWitness 0 c 0) (fAllBlock 20 (fImp (fWitness 20 c 1) fEmbeds)))

/-! #### Exact `Holds` Equivalences for All Formulas -/

section FormulaSemantics

variable {M : Type*} {mem : M → M → Prop}

lemma holds_fInV (hM : IsSetModel M mem) {b x : ℕ} (hx : x < 97) (v : ℕ → M) :
    (fInV b x).Holds (coveringLe mem) v ↔
      ∃ u : M, covEquiv mem (v x) (atomOf hM u) ∧ (witnessOf b v).inV hM u := by
  simp only [fInV, Formula.Holds, holds_fIsAtom hM hx, witnessOf, ArithWitness.inV]
  constructor
  · rintro ⟨⟨u, hu⟩, hle⟩
    exact ⟨u, hu, coveringLe_trans hu.2 hle⟩
  · rintro ⟨u, hu, hle⟩
    exact ⟨⟨u, hu⟩, coveringLe_trans hu.1 hle⟩

lemma holds_fAllInV (hM : IsSetModel M mem) {b x : ℕ} (hb : b + 18 < x) (hx : x < 97)
    (φ : Formula) (v : ℕ → M) (P : M → Prop)
    (hφ : ∀ a u : M, covEquiv mem a (atomOf hM u) → (witnessOf b v).inV hM u →
      (φ.Holds (coveringLe mem) (Function.update v x a) ↔ P u)) :
    (fAllInV b x φ).Holds (coveringLe mem) v ↔ ∀ u : M, (witnessOf b v).inV hM u → P u := by
  simp only [fAllInV, holds_fAll, holds_fImp, holds_fInV hM hx, Function.update_self,
    witnessOf_update_gt hb]
  constructor
  · intro h u hu
    exact (hφ (atomOf hM u) u (covEquiv_refl _) hu).mp (h (atomOf hM u) ⟨u, covEquiv_refl _, hu⟩)
  · intro h a ⟨u, hau, hu⟩
    exact (hφ a u hau hu).mpr (h u hu)

lemma holds_fExInV (hM : IsSetModel M mem) {b x : ℕ} (hb : b + 18 < x) (hx : x < 97)
    (φ : Formula) (v : ℕ → M) (P : M → Prop)
    (hφ : ∀ a u : M, covEquiv mem a (atomOf hM u) → (witnessOf b v).inV hM u →
      (φ.Holds (coveringLe mem) (Function.update v x a) ↔ P u)) :
    (fExInV b x φ).Holds (coveringLe mem) v ↔ ∃ u : M, (witnessOf b v).inV hM u ∧ P u := by
  simp only [fExInV, Formula.Holds, holds_fInV hM hx, Function.update_self, witnessOf_update_gt hb]
  constructor
  · rintro ⟨a, ⟨u, hau, hu⟩, hhold⟩
    exact ⟨u, hu, (hφ a u hau hu).mp hhold⟩
  · rintro ⟨u, hu, hP⟩
    exact ⟨atomOf hM u, ⟨u, covEquiv_refl _, hu⟩, (hφ (atomOf hM u) u (covEquiv_refl _) hu).mpr hP⟩

lemma holds_fAllInV_eq (hM : IsSetModel M mem) {b x : ℕ} {φ : Formula} {v : ℕ → M}
    {W : ArithWitness M} {P : M → Prop}
    (hb : b + 18 < x) (hx : x < 97) (hw : witnessOf b v = W)
    (hφ : ∀ a u : M, covEquiv mem a (atomOf hM u) → W.inV hM u →
      witnessOf b (Function.update v x a) = W →
      (φ.Holds (coveringLe mem) (Function.update v x a) ↔ P u)) :
    (fAllInV b x φ).Holds (coveringLe mem) v ↔ ∀ u : M, W.inV hM u → P u := by
  subst hw
  exact holds_fAllInV hM hb hx φ v P fun a u hau hu =>
    hφ a u hau hu (witnessOf_update_gt hb v a)

lemma holds_fExInV_eq (hM : IsSetModel M mem) {b x : ℕ} {φ : Formula} {v : ℕ → M}
    {W : ArithWitness M} {P : M → Prop}
    (hb : b + 18 < x) (hx : x < 97) (hw : witnessOf b v = W)
    (hφ : ∀ a u : M, covEquiv mem a (atomOf hM u) → W.inV hM u →
      witnessOf b (Function.update v x a) = W →
      (φ.Holds (coveringLe mem) (Function.update v x a) ↔ P u)) :
    (fExInV b x φ).Holds (coveringLe mem) v ↔ ∃ u : M, W.inV hM u ∧ P u := by
  subst hw
  exact holds_fExInV hM hb hx φ v P fun a u hau hu =>
    hφ a u hau hu (witnessOf_update_gt hb v a)

lemma holds_fEquiv_atoms (hM : IsSetModel M mem) {x y : ℕ} {ux uy : M} (v : ℕ → M)
    (hx : covEquiv mem (v x) (atomOf hM ux)) (hy : covEquiv mem (v y) (atomOf hM uy)) :
    (fEquiv x y).Holds (coveringLe mem) v ↔ ux = uy := by
  simp only [holds_fEquiv]
  constructor
  · intro h
    exact (atomOf_equiv_iff hM ux uy).mp (covEquiv_trans (covEquiv_symm hx) (covEquiv_trans h hy))
  · rintro rfl
    exact covEquiv_trans hx (covEquiv_symm hy)

lemma holds_fDisjV (hM : IsSetModel M mem) {b wVar : ℕ} (hb : b ≤ 20) (hw : wVar < 50)
    (v : ℕ → M) :
    (fDisjV b wVar).Holds (coveringLe mem) v ↔
      ∀ w : M, coveringLe mem (atomOf hM w) (v wVar) → ¬ (witnessOf b v).inV hM w := by
  have hb50 : b + 0 ≠ 50 := by omega
  have hw50 : wVar ≠ 50 := by omega
  simp only [fDisjV, holds_fAll, holds_fImp, Formula.Holds,
    holds_fIsAtom hM (show (50 : ℕ) < 97 by omega), Function.update_self,
    Function.update_of_ne hb50, Function.update_of_ne hw50, witnessOf, ArithWitness.inV]
  constructor
  · intro h w hwle hV
    exact h (atomOf hM w) ⟨⟨w, covEquiv_refl _⟩, hwle⟩ hV
  · rintro h a ⟨⟨w, haw⟩, haW⟩ haV
    exact h w (coveringLe_trans haw.2 haW) (coveringLe_trans haw.2 haV)

lemma holds_fS (hM : IsSetModel M mem) {b : ℕ} (x y : ℕ) (hb : b ≤ 20) (hx : x < 94) (hy : y < 94)
    (v : ℕ → M) {ux uy : M} (hux : covEquiv mem (v x) (atomOf hM ux))
    (huy : covEquiv mem (v y) (atomOf hM uy))
    (huxV : (witnessOf b v).inV hM ux) (huyV : (witnessOf b v).inV hM uy)
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (witnessOf b v).WS →
      ¬ (witnessOf b v).inV hM w) :
    (fS b x y).Holds (coveringLe mem) v ↔ (witnessOf b v).relS hM ux uy := by
  exact holds_fRel2 hM (by omega) (by omega) (by omega) hx hy v hux huy
    (fun w hw => ⟨fun heq => hdisj w hw (heq ▸ huxV), fun heq => hdisj w hw (heq ▸ huyV)⟩)

lemma holds_fAdd (hM : IsSetModel M mem) {b : ℕ} (x y r : ℕ) (hb : b ≤ 20)
    (hx : x < 94) (hy : y < 94) (hr : r < 94) (v : ℕ → M) {ux uy ur : M}
    (hux : covEquiv mem (v x) (atomOf hM ux)) (huy : covEquiv mem (v y) (atomOf hM uy))
    (hur : covEquiv mem (v r) (atomOf hM ur))
    (huxV : (witnessOf b v).inV hM ux) (huyV : (witnessOf b v).inV hM uy)
    (hurV : (witnessOf b v).inV hM ur)
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (witnessOf b v).WA →
      ¬ (witnessOf b v).inV hM w) :
    (fAdd b x y r).Holds (coveringLe mem) v ↔ (witnessOf b v).relAdd hM ux uy ur := by
  exact holds_fRel3 hM (by omega) (by omega) (by omega) (by omega) hx hy hr v hux huy hur
    (fun w hw => ⟨fun h => hdisj w hw (h ▸ huxV),
      fun h => hdisj w hw (h ▸ huyV), fun h => hdisj w hw (h ▸ hurV)⟩)

lemma holds_fMul (hM : IsSetModel M mem) {b : ℕ} (x y r : ℕ) (hb : b ≤ 20)
    (hx : x < 94) (hy : y < 94) (hr : r < 94) (v : ℕ → M) {ux uy ur : M}
    (hux : covEquiv mem (v x) (atomOf hM ux)) (huy : covEquiv mem (v y) (atomOf hM uy))
    (hur : covEquiv mem (v r) (atomOf hM ur))
    (huxV : (witnessOf b v).inV hM ux) (huyV : (witnessOf b v).inV hM uy)
    (hurV : (witnessOf b v).inV hM ur)
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (witnessOf b v).WM →
      ¬ (witnessOf b v).inV hM w) :
    (fMul b x y r).Holds (coveringLe mem) v ↔ (witnessOf b v).relMul hM ux uy ur := by
  exact holds_fRel3 hM (by omega) (by omega) (by omega) (by omega) hx hy hr v hux huy hur
    (fun w hw => ⟨fun h => hdisj w hw (h ▸ huxV),
      fun h => hdisj w hw (h ▸ huyV), fun h => hdisj w hw (h ▸ hurV)⟩)

lemma holds_fEval (hM : IsSetModel M mem) {b : ℕ} (kk ci x y : ℕ) (hb : b ≤ 20)
    (hkk : kk < 94) (hci : ci < 94) (hx : x < 94) (hy : y < 94) (v : ℕ → M) {uk uc ux uy : M}
    (huk : covEquiv mem (v kk) (atomOf hM uk)) (huc : covEquiv mem (v ci) (atomOf hM uc))
    (hux : covEquiv mem (v x) (atomOf hM ux)) (huy : covEquiv mem (v y) (atomOf hM uy))
    (hukV : (witnessOf b v).inV hM uk) (hucV : (witnessOf b v).inV hM uc)
    (huxV : (witnessOf b v).inV hM ux) (huyV : (witnessOf b v).inV hM uy)
    (hdisj : ∀ w : M, coveringLe mem (atomOf hM w) (witnessOf b v).WE →
      ¬ (witnessOf b v).inV hM w) :
    (fEval b kk ci x y).Holds (coveringLe mem) v ↔ (witnessOf b v).relEval hM uk uc ux uy := by
  exact holds_fRel4 hM (by omega) (by omega) (by omega) (by omega) (by omega)
    hkk hci hx hy v huk huc hux huy
    (fun w hw => ⟨fun h => hdisj w hw (h ▸ hukV), fun h => hdisj w hw (h ▸ hucV),
      fun h => hdisj w hw (h ▸ huxV), fun h => hdisj w hw (h ▸ huyV)⟩)

lemma holds_fS_eq (hM : IsSetModel M mem) {b : ℕ} (x y : ℕ) (hb : b ≤ 20)
    (hx : x < 94) (hy : y < 94) {w : ℕ → M} {W : ArithWitness M} {ux uy : M}
    (hw : witnessOf b w = W) (hux : covEquiv mem (w x) (atomOf hM ux))
    (huy : covEquiv mem (w y) (atomOf hM uy)) (huxV : W.inV hM ux) (huyV : W.inV hM uy)
    (hdisj : ∀ z : M, coveringLe mem (atomOf hM z) W.WS → ¬ W.inV hM z) :
    (fS b x y).Holds (coveringLe mem) w ↔ W.relS hM ux uy := by
  subst hw; exact holds_fS hM x y hb hx hy w hux huy huxV huyV hdisj

lemma holds_fAdd_eq (hM : IsSetModel M mem) {b : ℕ} (x y r : ℕ) (hb : b ≤ 20)
    (hx : x < 94) (hy : y < 94) (hr : r < 94) {w : ℕ → M} {W : ArithWitness M} {ux uy ur : M}
    (hw : witnessOf b w = W) (hux : covEquiv mem (w x) (atomOf hM ux))
    (huy : covEquiv mem (w y) (atomOf hM uy)) (hur : covEquiv mem (w r) (atomOf hM ur))
    (huxV : W.inV hM ux) (huyV : W.inV hM uy) (hurV : W.inV hM ur)
    (hdisj : ∀ z : M, coveringLe mem (atomOf hM z) W.WA → ¬ W.inV hM z) :
    (fAdd b x y r).Holds (coveringLe mem) w ↔ W.relAdd hM ux uy ur := by
  subst hw; exact holds_fAdd hM x y r hb hx hy hr w hux huy hur huxV huyV hurV hdisj

lemma holds_fMul_eq (hM : IsSetModel M mem) {b : ℕ} (x y r : ℕ) (hb : b ≤ 20)
    (hx : x < 94) (hy : y < 94) (hr : r < 94) {w : ℕ → M} {W : ArithWitness M} {ux uy ur : M}
    (hw : witnessOf b w = W) (hux : covEquiv mem (w x) (atomOf hM ux))
    (huy : covEquiv mem (w y) (atomOf hM uy)) (hur : covEquiv mem (w r) (atomOf hM ur))
    (huxV : W.inV hM ux) (huyV : W.inV hM uy) (hurV : W.inV hM ur)
    (hdisj : ∀ z : M, coveringLe mem (atomOf hM z) W.WM → ¬ W.inV hM z) :
    (fMul b x y r).Holds (coveringLe mem) w ↔ W.relMul hM ux uy ur := by
  subst hw; exact holds_fMul hM x y r hb hx hy hr w hux huy hur huxV huyV hurV hdisj

lemma holds_fEval_eq (hM : IsSetModel M mem) {b : ℕ} (kk ci x y : ℕ) (hb : b ≤ 20)
    (hkk : kk < 94) (hci : ci < 94) (hx : x < 94) (hy : y < 94)
    {w : ℕ → M} {W : ArithWitness M} {uk uc ux uy : M}
    (hw : witnessOf b w = W) (huk : covEquiv mem (w kk) (atomOf hM uk))
    (huc : covEquiv mem (w ci) (atomOf hM uc)) (hux : covEquiv mem (w x) (atomOf hM ux))
    (huy : covEquiv mem (w y) (atomOf hM uy))
    (hukV : W.inV hM uk) (hucV : W.inV hM uc) (huxV : W.inV hM ux) (huyV : W.inV hM uy)
    (hdisj : ∀ z : M, coveringLe mem (atomOf hM z) W.WE → ¬ W.inV hM z) :
    (fEval b kk ci x y).Holds (coveringLe mem) w ↔ W.relEval hM uk uc ux uy := by
  subst hw
  exact holds_fEval hM kk ci x y hb hkk hci hx hy w huk huc hux huy hukV hucV huxV huyV hdisj

lemma covEquiv_z_of_hw (hM : IsSetModel M mem) {b : ℕ} {w : ℕ → M} {W : ArithWitness M} {z0 : M}
    (hw : witnessOf b w = W) (hz : covEquiv mem W.z (atomOf hM z0)) :
    covEquiv mem (w (b + 1)) (atomOf hM z0) := by
  have : w (b + 1) = W.z := congrArg ArithWitness.z hw
  rw [this]; exact hz

lemma covEquiv_k_of_hw (hM : IsSetModel M mem) {b : ℕ} {w : ℕ → M} {W : ArithWitness M} {k0 : M}
    (hw : witnessOf b w = W) (hk : covEquiv mem W.k (atomOf hM k0)) :
    covEquiv mem (w (b + 18)) (atomOf hM k0) := by
  have : w (b + 18) = W.k := congrArg ArithWitness.k hw
  rw [this]; exact hk

lemma holds_fPair (hM : IsSetModel M mem) {b a x p : ℕ} (hb : b ≤ 20)
    (ha : a < 80) (hx : x < 80) (hp : p < 80) (v : ℕ → M) {z0 k0 ua ux up : M}
    (hA : IsArithStruct hM (witnessOf b v) z0 k0)
    (hua : covEquiv mem (v a) (atomOf hM ua)) (hux : covEquiv mem (v x) (atomOf hM ux))
    (hup : covEquiv mem (v p) (atomOf hM up))
    (huaV : (witnessOf b v).inV hM ua) (huxV : (witnessOf b v).inV hM ux)
    (hupV : (witnessOf b v).inV hM up) :
    (fPair b a x p).Holds (coveringLe mem) v ↔ (witnessOf b v).relPair hM z0 ua ux up := by
  have ha80 : a ≠ 80 := by omega
  have hx80 : x ≠ 80 := by omega
  have hp80 : p ≠ 80 := by omega
  have ha81 : a ≠ 81 := by omega
  have hx81 : x ≠ 81 := by omega
  have hp81 : p ≠ 81 := by omega
  have ha82 : a ≠ 82 := by omega
  have hx82 : x ≠ 82 := by omega
  have hp82 : p ≠ 82 := by omega
  have h81_82 : (81 : ℕ) ≠ 82 := by omega
  simp only [fPair, holds_fOr, ArithWitness.relPair]
  apply or_congr
  · refine holds_fExInV_eq hM (by omega) (by omega) rfl fun _ ud hud hudV hw0 => ?_
    simp only [Formula.Holds]
    rw [holds_fEquiv_atoms hM _ (by simpa using hud) (covEquiv_z_of_hw hM hw0 hA.z_equiv),
        holds_fAdd_eq hM a 80 x hb (by omega) (by omega) (by omega) hw0
          (by simpa [Function.update_of_ne ha80] using hua) (by simpa using hud)
          (by simpa [Function.update_of_ne hx80] using hux) huaV hudV huxV hA.disj_WA]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine holds_fExInV_eq hM (by omega) (by omega) hw0 fun _ ubb hubb hubbV hw1 => ?_
    simp only [Formula.Holds]
    rw [holds_fMul_eq hM x x 81 hb (by omega) (by omega) (by omega) hw1
          (by simpa [Function.update_of_ne hx81, Function.update_of_ne hx80] using hux)
          (by simpa [Function.update_of_ne hx81, Function.update_of_ne hx80] using hux)
          (by simpa using hubb) huxV huxV hubbV hA.disj_WM,
        holds_fAdd_eq hM 81 a p hb (by omega) (by omega) (by omega) hw1
          (by simpa using hubb)
          (by simpa [Function.update_of_ne ha81, Function.update_of_ne ha80] using hua)
          (by simpa [Function.update_of_ne hp81, Function.update_of_ne hp80] using hup)
          hubbV huaV hupV hA.disj_WA]
  · refine holds_fExInV_eq hM (by omega) (by omega) rfl fun _ ud hud hudV hw0 => ?_
    simp only [Formula.Holds]
    rw [holds_fAdd_eq hM x 80 a hb (by omega) (by omega) (by omega) hw0
          (by simpa [Function.update_of_ne hx80] using hux) (by simpa using hud)
          (by simpa [Function.update_of_ne ha80] using hua) huxV hudV huaV hA.disj_WA]
    refine and_congr_right fun _ => ?_
    refine holds_fExInV_eq hM (by omega) (by omega) hw0 fun _ uaa huaa huaaV hw1 => ?_
    simp only [Formula.Holds]
    rw [holds_fMul_eq hM a a 81 hb (by omega) (by omega) (by omega) hw1
          (by simpa [Function.update_of_ne ha81, Function.update_of_ne ha80] using hua)
          (by simpa [Function.update_of_ne ha81, Function.update_of_ne ha80] using hua)
          (by simpa using huaa) huaV huaV huaaV hA.disj_WM]
    refine and_congr_right fun _ => ?_
    refine holds_fExInV_eq hM (by omega) (by omega) hw1 fun _ us hus husV hw2 => ?_
    simp only [Formula.Holds]
    rw [holds_fAdd_eq hM 81 a 82 hb (by omega) (by omega) (by omega) hw2
          (by simpa [Function.update_of_ne h81_82] using huaa)
          (by simpa [Function.update_of_ne ha82, Function.update_of_ne ha81,
            Function.update_of_ne ha80] using hua)
          (by simpa using hus) huaaV huaV husV hA.disj_WA,
        holds_fAdd_eq hM 82 x p hb (by omega) (by omega) (by omega) hw2
          (by simpa using hus)
          (by simpa [Function.update_of_ne hx82, Function.update_of_ne hx81,
            Function.update_of_ne hx80] using hux)
          (by simpa [Function.update_of_ne hp82, Function.update_of_ne hp81,
            Function.update_of_ne hp80] using hup) husV huxV hupV hA.disj_WA]

lemma holds_fPair_eq (hM : IsSetModel M mem) {b : ℕ} (a x p : ℕ) (hb : b ≤ 20)
    (ha : a < 80) (hx : x < 80) (hp : p < 80) {w : ℕ → M} {W : ArithWitness M} {z0 k0 ua ux up : M}
    (hw : witnessOf b w = W) (hA : IsArithStruct hM W z0 k0)
    (hua : covEquiv mem (w a) (atomOf hM ua)) (hux : covEquiv mem (w x) (atomOf hM ux))
    (hup : covEquiv mem (w p) (atomOf hM up))
    (huaV : W.inV hM ua) (huxV : W.inV hM ux) (hupV : W.inV hM up) :
    (fPair b a x p).Holds (coveringLe mem) w ↔ W.relPair hM z0 ua ux up := by
  subst hw; exact holds_fPair hM hb ha hx hp w hA hua hux hup huaV huxV hupV

lemma holds_fIsNumAlt (hM : IsSetModel M mem) {b : ℕ} (hb : b ≤ 20) :
    ∀ (n a c : ℕ), 70 ≤ a → a < 72 → 70 ≤ c → c < 72 → a ≠ c →
      ∀ (v : ℕ → M) {z0 k0 ua : M},
        IsArithStruct hM (witnessOf b v) z0 k0 →
        covEquiv mem (v a) (atomOf hM ua) → (witnessOf b v).inV hM ua →
        ((fIsNumAlt b a c n).Holds (coveringLe mem) v ↔
          IsNumeral hM (witnessOf b v) z0 n ua) := by
  intro n
  induction n with
  | zero =>
    intro a c _ _ _ _ _ v z0 k0 ua hA hua _
    exact holds_fEquiv_atoms hM v hua hA.z_equiv
  | succ n ih =>
    intro a c ha0 ha1 hc0 hc1 hac v z0 k0 ua hA hua huaV
    dsimp only [fIsNumAlt, IsNumeral]
    refine holds_fExInV_eq hM (by omega) (by omega) rfl fun ac uc huc hucV hw => ?_
    simp only [Formula.Holds]
    have hA' : IsArithStruct hM (witnessOf b (Function.update v c ac)) z0 k0 := hw ▸ hA
    have hs := holds_fS_eq hM c a hb (by omega) (by omega) hw (by simpa using huc)
      (by simpa [Function.update_of_ne hac] using hua) hucV huaV hA.disj_WS
    have hrec := ih c a hc0 hc1 ha0 ha1 hac.symm (Function.update v c ac) hA'
      (by simpa using huc) (hw ▸ hucV)
    rw [hw] at hrec
    rw [hs, hrec, and_comm]

lemma holds_fIsNum (hM : IsSetModel M mem) {b x : ℕ} (hb : b ≤ 20) (hx : x < 70) (n : ℕ)
    (v : ℕ → M) {z0 k0 ux : M} (hA : IsArithStruct hM (witnessOf b v) z0 k0)
    (hux : covEquiv mem (v x) (atomOf hM ux)) (huxV : (witnessOf b v).inV hM ux) :
    (fIsNum b x n).Holds (coveringLe mem) v ↔ IsNumeral hM (witnessOf b v) z0 n ux := by
  have hx70 : x ≠ 70 := by omega
  simp only [fIsNum, Formula.Holds, holds_fEquiv, Function.update_self, Function.update_of_ne hx70]
  constructor
  · rintro ⟨a, haeq, hnum⟩
    have ha : covEquiv mem a (atomOf hM ux) := covEquiv_trans haeq hux
    have hw : witnessOf b (Function.update v 70 a) = witnessOf b v :=
      witnessOf_update_gt (by omega) v a
    have h := (holds_fIsNumAlt hM hb n 70 71 (by omega) (by omega) (by omega) (by omega)
      (by omega) (Function.update v 70 a) (hw ▸ hA) (by simpa using ha) (hw ▸ huxV)).mp hnum
    rwa [hw] at h
  · intro hnum
    refine ⟨atomOf hM ux, covEquiv_symm hux, ?_⟩
    have hw : witnessOf b (Function.update v 70 (atomOf hM ux)) = witnessOf b v :=
      witnessOf_update_gt (by omega) v (atomOf hM ux)
    refine (holds_fIsNumAlt hM hb n 70 71 (by omega) (by omega) (by omega) (by omega)
      (by omega) (Function.update v 70 (atomOf hM ux)) (hw ▸ hA)
      (by simp only [Function.update_self]; exact covEquiv_refl _) (hw ▸ huxV)).mpr ?_
    rwa [hw]

lemma holds_fIsNum_eq (hM : IsSetModel M mem) {b : ℕ} (x : ℕ) (hb : b ≤ 20) (hx : x < 70) (n : ℕ)
    {w : ℕ → M} {W : ArithWitness M} {z0 k0 ux : M}
    (hw : witnessOf b w = W) (hA : IsArithStruct hM W z0 k0)
    (hux : covEquiv mem (w x) (atomOf hM ux)) (huxV : W.inV hM ux) :
    (fIsNum b x n).Holds (coveringLe mem) w ↔ IsNumeral hM W z0 n ux := by
  subst hw; exact holds_fIsNum hM hb hx n w hA hux huxV

end FormulaSemantics

end OMA.P_mo_254994

/-! ### Part 3D: Complete `Holds` Equivalences for `fArithStruct`, `fEvalAxioms`, `fEmbeds` -/

namespace OMA.P_mo_254994

open OMA.S_mo_254994

section FullFormulaEquivs

variable {M : Type*} {mem : M → M → Prop}

lemma holds_fArithStruct (hM : IsSetModel M mem) {b : ℕ} (hb : b ≤ 20) (v : ℕ → M) :
    (fArithStruct b).Holds (coveringLe mem) v ↔
      ∃ z0 k0 : M, IsArithStruct hM (witnessOf b v) z0 k0 := by
  have hdisjS := holds_fDisjV hM hb (show b + 2 < 50 by omega) v
  have hdisjA := holds_fDisjV hM hb (show b + 5 < 50 by omega) v
  have hdisjM := holds_fDisjV hM hb (show b + 9 < 50 by omega) v
  have hdisjE := holds_fDisjV hM hb (show b + 13 < 50 by omega) v
  have hfz := holds_fInV hM (b := b) (x := b + 1) (by omega) v
  have hfk := holds_fInV hM (b := b) (x := b + 18) (by omega) v
  -- Prove a single iff for the 14-conjunct body given the first 6 structural hypotheses
  let W := witnessOf b v
  have hbody : ∀ (z0 k0 : M),
      covEquiv mem W.z (atomOf hM z0) → covEquiv mem W.k (atomOf hM k0) →
      W.inV hM z0 → W.inV hM k0 →
      (∀ w : M, coveringLe mem (atomOf hM w) W.WS → ¬ W.inV hM w) →
      (∀ w : M, coveringLe mem (atomOf hM w) W.WA → ¬ W.inV hM w) →
      (∀ w : M, coveringLe mem (atomOf hM w) W.WM → ¬ W.inV hM w) →
      (∀ w : M, coveringLe mem (atomOf hM w) W.WE → ¬ W.inV hM w) →
      ((Formula.conj (fAllInV b 50 (.neg (fS b 50 (b + 1))))
      (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52
        (fImp (fS b 50 51) (fImp (fS b 50 52) (fEquiv 51 52))))))
      (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52
        (fImp (fS b 50 52) (fImp (fS b 51 52) (fEquiv 50 51))))))
      (.conj (fAllInV b 50 (fOr (fEquiv 50 (b + 1)) (fExInV b 51 (fS b 51 50))))
      (.conj (fAllInV b 50 (fAdd b 50 (b + 1) 50))
      (.conj (fAllInV b 50 (fAdd b (b + 1) 50 50))
      (.conj (fAllInV b 50 (fAllInV b 53 (fImp (fAdd b 50 (b + 1) 53) (fEquiv 53 50))))
      (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52 (fAllInV b 54
        (fImp (fAdd b 50 52 54) (fImp (fS b 51 52)
          (fExInV b 53 (.conj (fAdd b 50 51 53) (fS b 53 54)))))))))
      (.conj (fAllInV b 50 (fAllInV b 51
        (fImp (fAdd b 50 51 (b + 1)) (.conj (fEquiv 50 (b + 1)) (fEquiv 51 (b + 1))))))
      (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 53 (fAllInV b 54
        (fImp (fAdd b 50 51 54) (fImp (fS b 53 54)
          (fOr (.conj (fEquiv 51 (b + 1)) (fEquiv 50 54))
            (fExInV b 52 (.conj (fS b 52 51) (fAdd b 50 52 53))))))))))
      (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 53
        (fImp (fAdd b 50 51 53)
          (fOr (fEquiv 50 53)
            (fExInV b 52 (fExInV b 54
              (.conj (fS b 50 52) (.conj (fS b 54 51) (fAdd b 52 54 53))))))))))
      (.conj (fAllInV b 50 (fAllInV b 53 (fImp (fMul b 50 (b + 1) 53) (fEquiv 53 (b + 1)))))
      (.conj (fAllInV b 50 (fAllInV b 51 (fAllInV b 52 (fAllInV b 54
        (fImp (fMul b 50 52 54) (fImp (fS b 51 52)
          (fExInV b 53 (.conj (fMul b 50 51 53) (fAdd b 53 50 54)))))))))
      (fAllInV b 62 (fAllInV b 50 (fAllInV b 51
        (.neg (fEval b (b + 1) 62 50 51)))))))))))))))))).Holds (coveringLe mem) v ↔
      IsArithStruct hM W z0 k0) := by
    intro z0 k0 hz hk hzV hkV hdS hdA hdM hdE
    trans
      ((∀ x, W.inV hM x → ¬ W.relS hM x z0) ∧
       (∀ x, W.inV hM x → ∀ y1, W.inV hM y1 → ∀ y2, W.inV hM y2 →
         W.relS hM x y1 → W.relS hM x y2 → y1 = y2) ∧
       (∀ x1, W.inV hM x1 → ∀ x2, W.inV hM x2 → ∀ y, W.inV hM y →
         W.relS hM x1 y → W.relS hM x2 y → x1 = x2) ∧
       (∀ x, W.inV hM x → x = z0 ∨ ∃ x0, W.inV hM x0 ∧ W.relS hM x0 x) ∧
       (∀ x, W.inV hM x → W.relAdd hM x z0 x) ∧
       (∀ x, W.inV hM x → W.relAdd hM z0 x x) ∧
       (∀ x, W.inV hM x → ∀ w, W.inV hM w → W.relAdd hM x z0 w → w = x) ∧
       (∀ x, W.inV hM x → ∀ y, W.inV hM y → ∀ y', W.inV hM y' → ∀ w', W.inV hM w' →
         W.relAdd hM x y' w' → W.relS hM y y' →
         ∃ w, W.inV hM w ∧ W.relAdd hM x y w ∧ W.relS hM w w') ∧
       (∀ x, W.inV hM x → ∀ y, W.inV hM y → W.relAdd hM x y z0 → x = z0 ∧ y = z0) ∧
       (∀ x, W.inV hM x → ∀ y, W.inV hM y → ∀ w, W.inV hM w → ∀ w', W.inV hM w' →
         W.relAdd hM x y w' → W.relS hM w w' →
         (y = z0 ∧ x = w') ∨ ∃ y0, W.inV hM y0 ∧ W.relS hM y0 y ∧ W.relAdd hM x y0 w) ∧
       (∀ x, W.inV hM x → ∀ y, W.inV hM y → ∀ w, W.inV hM w → W.relAdd hM x y w →
         x = w ∨ ∃ x', W.inV hM x' ∧ ∃ y0, W.inV hM y0 ∧
           W.relS hM x x' ∧ W.relS hM y0 y ∧ W.relAdd hM x' y0 w) ∧
       (∀ x, W.inV hM x → ∀ w, W.inV hM w → W.relMul hM x z0 w → w = z0) ∧
       (∀ x, W.inV hM x → ∀ y, W.inV hM y → ∀ y', W.inV hM y' → ∀ w', W.inV hM w' →
         W.relMul hM x y' w' → W.relS hM y y' →
         ∃ w, W.inV hM w ∧ W.relMul hM x y w ∧ W.relAdd hM w x w') ∧
       (∀ i, W.inV hM i → ∀ x, W.inV hM x → ∀ y, W.inV hM y → ¬ W.relEval hM z0 i x y))
    · dsimp only [Formula.Holds]
      refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
        (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
        (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))))))))
      · -- 1: S_no_pred_z
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 => ?_
        simp only [Formula.Holds]
        exact not_congr (holds_fS_eq hM 50 (b + 1) hb (by omega) (by omega) hw0
          (by simpa using hu0) (covEquiv_z_of_hw hM hw0 hz) hu0V hzV hdS)
      · -- 2: S_func
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u2 hu2 hu2V hw2 => ?_
        simp only [holds_fImp]
        rw [holds_fS_eq hM 50 51 hb (by omega) (by omega) hw2 (by simpa using hu0)
              (by simpa using hu1) hu0V hu1V hdS,
            holds_fS_eq hM 50 52 hb (by omega) (by omega) hw2 (by simpa using hu0)
              (by simpa using hu2) hu0V hu2V hdS,
            holds_fEquiv_atoms hM _ (by simpa using hu1) (by simpa using hu2)]
      · -- 3: S_inj
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u2 hu2 hu2V hw2 => ?_
        simp only [holds_fImp]
        rw [holds_fS_eq hM 50 52 hb (by omega) (by omega) hw2 (by simpa using hu0)
              (by simpa using hu2) hu0V hu2V hdS,
            holds_fS_eq hM 51 52 hb (by omega) (by omega) hw2 (by simpa using hu1)
              (by simpa using hu2) hu1V hu2V hdS,
            holds_fEquiv_atoms hM _ (by simpa using hu0) (by simpa using hu1)]
      · -- 4: S_pred_exists
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 => ?_
        simp only [holds_fOr]
        rw [holds_fEquiv_atoms hM _ (by simpa using hu0) (covEquiv_z_of_hw hM hw0 hz)]
        refine or_congr_right ?_
        refine holds_fExInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 => ?_
        exact holds_fS_eq hM 51 50 hb (by omega) (by omega) hw1
          (by simpa using hu1) (by simpa using hu0) hu1V hu0V hdS
      · -- 5: Add_zero_right
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 => ?_
        exact holds_fAdd_eq hM 50 (b + 1) 50 hb (by omega) (by omega) (by omega) hw0
          (by simpa using hu0) (covEquiv_z_of_hw hM hw0 hz) (by simpa using hu0) hu0V hzV hu0V hdA
      · -- 6: Add_zero_left
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 => ?_
        exact holds_fAdd_eq hM (b + 1) 50 50 hb (by omega) (by omega) (by omega) hw0
          (covEquiv_z_of_hw hM hw0 hz) (by simpa using hu0) (by simpa using hu0) hzV hu0V hu0V hdA
      · -- 7: Add_zero_right_only
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u3 hu3 hu3V hw1 => ?_
        simp only [holds_fImp]
        rw [holds_fAdd_eq hM 50 (b + 1) 53 hb (by omega) (by omega) (by omega) hw1
              (by simpa using hu0) (covEquiv_z_of_hw hM hw1 hz)
              (by simpa using hu3) hu0V hzV hu3V hdA,
            holds_fEquiv_atoms hM _ (by simpa using hu3) (by simpa using hu0)]
      · -- 8: Add_succ_back
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u2 hu2 hu2V hw2 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ u4 hu4 hu4V hw4 => ?_
        simp only [holds_fImp]
        rw [holds_fAdd_eq hM 50 52 54 hb (by omega) (by omega) (by omega) hw4
              (by simpa using hu0) (by simpa using hu2) (by simpa using hu4) hu0V hu2V hu4V hdA,
            holds_fS_eq hM 51 52 hb (by omega) (by omega) hw4
              (by simpa using hu1) (by simpa using hu2) hu1V hu2V hdS]
        refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
        refine holds_fExInV_eq hM (by omega) (by omega) hw4 fun _ u3 hu3 hu3V hw5 => ?_
        simp only [Formula.Holds]
        rw [holds_fAdd_eq hM 50 51 53 hb (by omega) (by omega) (by omega) hw5
              (by simpa using hu0) (by simpa using hu1) (by simpa using hu3) hu0V hu1V hu3V hdA,
            holds_fS_eq hM 53 54 hb (by omega) (by omega) hw5
              (by simpa using hu3) (by simpa using hu4) hu3V hu4V hdS]
      · -- 9: Add_res_zero
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 => ?_
        simp only [holds_fImp, Formula.Holds]
        rw [holds_fAdd_eq hM 50 51 (b + 1) hb (by omega) (by omega) (by omega) hw1
              (by simpa using hu0) (by simpa using hu1)
              (covEquiv_z_of_hw hM hw1 hz) hu0V hu1V hzV hdA,
            holds_fEquiv_atoms hM _ (by simpa using hu0) (covEquiv_z_of_hw hM hw1 hz),
            holds_fEquiv_atoms hM _ (by simpa using hu1) (covEquiv_z_of_hw hM hw1 hz)]
      · -- 10: Add_res_succ_back
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u3 hu3 hu3V hw3 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ u4 hu4 hu4V hw4 => ?_
        simp only [holds_fImp, holds_fOr, Formula.Holds]
        rw [holds_fAdd_eq hM 50 51 54 hb (by omega) (by omega) (by omega) hw4
              (by simpa using hu0) (by simpa using hu1) (by simpa using hu4) hu0V hu1V hu4V hdA,
            holds_fS_eq hM 53 54 hb (by omega) (by omega) hw4
              (by simpa using hu3) (by simpa using hu4) hu3V hu4V hdS,
            holds_fEquiv_atoms hM _ (by simpa using hu1) (covEquiv_z_of_hw hM hw4 hz),
            holds_fEquiv_atoms hM _ (by simpa using hu0) (by simpa using hu4)]
        refine imp_congr_right fun _ => imp_congr_right fun _ => or_congr_right ?_
        refine holds_fExInV_eq hM (by omega) (by omega) hw4 fun _ u2 hu2 hu2V hw5 => ?_
        simp only [Formula.Holds]
        rw [holds_fS_eq hM 52 51 hb (by omega) (by omega) hw5
              (by simpa using hu2) (by simpa using hu1) hu2V hu1V hdS,
            holds_fAdd_eq hM 50 52 53 hb (by omega) (by omega) (by omega) hw5
              (by simpa using hu0) (by simpa using hu2) (by simpa using hu3) hu0V hu2V hu3V hdA]
      · -- 11: Add_step_left
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u3 hu3 hu3V hw3 => ?_
        simp only [holds_fImp, holds_fOr]
        rw [holds_fAdd_eq hM 50 51 53 hb (by omega) (by omega) (by omega) hw3
              (by simpa using hu0) (by simpa using hu1) (by simpa using hu3) hu0V hu1V hu3V hdA,
            holds_fEquiv_atoms hM _ (by simpa using hu0) (by simpa using hu3)]
        refine imp_congr_right fun _ => or_congr_right ?_
        refine holds_fExInV_eq hM (by omega) (by omega) hw3 fun _ u2 hu2 hu2V hw4 =>
          holds_fExInV_eq hM (by omega) (by omega) hw4 fun _ u4 hu4 hu4V hw5 => ?_
        simp only [Formula.Holds]
        rw [holds_fS_eq hM 50 52 hb (by omega) (by omega) hw5
              (by simpa using hu0) (by simpa using hu2) hu0V hu2V hdS,
            holds_fS_eq hM 54 51 hb (by omega) (by omega) hw5
              (by simpa using hu4) (by simpa using hu1) hu4V hu1V hdS,
            holds_fAdd_eq hM 52 54 53 hb (by omega) (by omega) (by omega) hw5
              (by simpa using hu2) (by simpa using hu4) (by simpa using hu3) hu2V hu4V hu3V hdA]
      · -- 12: Mul_zero_right_only
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u3 hu3 hu3V hw1 => ?_
        simp only [holds_fImp]
        rw [holds_fMul_eq hM 50 (b + 1) 53 hb (by omega) (by omega) (by omega) hw1
              (by simpa using hu0) (covEquiv_z_of_hw hM hw1 hz)
              (by simpa using hu3) hu0V hzV hu3V hdM,
            holds_fEquiv_atoms hM _ (by simpa using hu3) (covEquiv_z_of_hw hM hw1 hz)]
      · -- 13: Mul_succ_back
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ u0 hu0 hu0V hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u1 hu1 hu1V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u2 hu2 hu2V hw2 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ u4 hu4 hu4V hw4 => ?_
        simp only [holds_fImp]
        rw [holds_fMul_eq hM 50 52 54 hb (by omega) (by omega) (by omega) hw4
              (by simpa using hu0) (by simpa using hu2) (by simpa using hu4) hu0V hu2V hu4V hdM,
            holds_fS_eq hM 51 52 hb (by omega) (by omega) hw4
              (by simpa using hu1) (by simpa using hu2) hu1V hu2V hdS]
        refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
        refine holds_fExInV_eq hM (by omega) (by omega) hw4 fun _ u3 hu3 hu3V hw5 => ?_
        simp only [Formula.Holds]
        rw [holds_fMul_eq hM 50 51 53 hb (by omega) (by omega) (by omega) hw5
              (by simpa using hu0) (by simpa using hu1) (by simpa using hu3) hu0V hu1V hu3V hdM,
            holds_fAdd_eq hM 53 50 54 hb (by omega) (by omega) (by omega) hw5
              (by simpa using hu3) (by simpa using hu0) (by simpa using hu4) hu3V hu0V hu4V hdA]
      · -- 14: Eval_zero_false
        refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ ui hui huiV hw0 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u0 hu0 hu0V hw1 =>
          holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ u1 hu1 hu1V hw2 => ?_
        simp only [Formula.Holds]
        exact not_congr (holds_fEval_eq hM (b + 1) 62 50 51 hb (by omega) (by omega) (by omega)
          (by omega) hw2 (covEquiv_z_of_hw hM hw2 hz) (by simpa using hui) (by simpa using hu0)
          (by simpa using hu1) hzV huiV hu0V hu1V hdE)
    · exact
        ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ =>
          { z_equiv := hz, k_equiv := hk, z_inV := hzV, k_inV := hkV,
            disj_WS := hdS, disj_WA := hdA, disj_WM := hdM, disj_WE := hdE,
            S_no_pred_z := h1,
            S_func := fun x y1 y2 hx hy1 hy2 => h2 x hx y1 hy1 y2 hy2,
            S_inj := fun x1 x2 y hx1 hx2 hy => h3 x1 hx1 x2 hx2 y hy,
            S_pred_exists := h4, Add_zero_right := h5, Add_zero_left := h6,
            Add_zero_right_only := fun x w hx hw => h7 x hx w hw,
            Add_succ_back := fun x y y' w' hx hy hy' hw' => h8 x hx y hy y' hy' w' hw',
            Add_res_zero := fun x y hx hy => h9 x hx y hy,
            Add_res_succ_back := fun x y w w' hx hy hw hw' => h10 x hx y hy w hw w' hw',
            Add_step_left := fun x y w hx hy hw hadd =>
              (h11 x hx y hy w hw hadd).imp id (fun ⟨x', hx', y0, hy0, hr⟩ =>
                ⟨x', y0, hx', hy0, hr⟩),
            Mul_zero_right_only := fun x w hx hw => h12 x hx w hw,
            Mul_succ_back := fun x y y' w' hx hy hy' hw' => h13 x hx y hy y' hy' w' hw',
            Eval_zero_false := fun i x y hi hx hy => h14 i hi x hx y hy },
         fun hAr =>
          ⟨hAr.S_no_pred_z,
           fun x hx y1 hy1 y2 hy2 => hAr.S_func x y1 y2 hx hy1 hy2,
           fun x1 hx1 x2 hx2 y hy => hAr.S_inj x1 x2 y hx1 hx2 hy,
           hAr.S_pred_exists, hAr.Add_zero_right, hAr.Add_zero_left,
           fun x hx w hw => hAr.Add_zero_right_only x w hx hw,
           fun x hx y hy y' hy' w' hw' => hAr.Add_succ_back x y y' w' hx hy hy' hw',
           fun x hx y hy => hAr.Add_res_zero x y hx hy,
           fun x hx y hy w hw w' hw' => hAr.Add_res_succ_back x y w w' hx hy hw hw',
           fun x hx y hy w hw hadd =>
             (hAr.Add_step_left x y w hx hy hw hadd).imp id
               (fun ⟨x', y0, hx', hy0, hr⟩ => ⟨x', hx', y0, hy0, hr⟩),
           fun x hx w hw => hAr.Mul_zero_right_only x w hx hw,
           fun x hx y hy y' hy' w' hw' => hAr.Mul_succ_back x y y' w' hx hy hy' hw',
           fun i hi x hx y hy => hAr.Eval_zero_false i x y hi hx hy⟩⟩
  dsimp only [fArithStruct]
  simp only [Formula.Holds, hfz, hfk, hdisjS, hdisjA, hdisjM, hdisjE]
  constructor
  · rintro ⟨⟨z0, hz, hzV⟩, ⟨k0, hk, hkV⟩, hdS, hdA, hdM, hdE, hrest⟩
    exact ⟨z0, k0, (hbody z0 k0 hz hk hzV hkV hdS hdA hdM hdE).mp hrest⟩
  · rintro ⟨z0, k0, hAr⟩
    exact ⟨⟨z0, hAr.z_equiv, hAr.z_inV⟩, ⟨k0, hAr.k_equiv, hAr.k_inV⟩,
      hAr.disj_WS, hAr.disj_WA, hAr.disj_WM, hAr.disj_WE,
      (hbody z0 k0 hAr.z_equiv hAr.k_equiv hAr.z_inV hAr.k_inV
        hAr.disj_WS hAr.disj_WA hAr.disj_WM hAr.disj_WE).mpr hAr⟩

lemma holds_fEvalAxioms (hM : IsSetModel M mem) {b : ℕ} (hb : b ≤ 20) (v : ℕ → M) {z0 k0 : M}
    (hA : IsArithStruct hM (witnessOf b v) z0 k0) (c : Nat.Partrec.Code) :
    (fEvalAxioms b c).Holds (coveringLe mem) v ↔ EvalAxiomsHolds hM (witnessOf b v) z0 c := by
  induction c with
  | zero =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds]
    refine Iff.trans ?_ ⟨fun h k k' i x y hk hk' hi hx hy => h k hk k' hk' i hi x hx y hy,
      fun h k hk k' hk' i hi x hx y hy => h k k' i x y hk hk' hi hx hy⟩
    refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ ux hux huxV hw3 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uy huy huyV hw4 => ?_
    simp only [holds_fImp]
    rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw4
          (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
        holds_fIsNum_eq hM 62 hb (by omega) 0 hw4 hA (by simpa using hui) huiV,
        holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw4
          (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
          huk'V huiV huxV huyV hA.disj_WE,
        holds_fEquiv_atoms hM _ (by simpa using huy) (covEquiv_z_of_hw hM hw4 hA.z_equiv)]
  | succ =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds]
    refine Iff.trans ?_ ⟨fun h k k' i x y hk hk' hi hx hy => h k hk k' hk' i hi x hx y hy,
      fun h k hk k' hk' i hi x hx y hy => h k k' i x y hk hk' hi hx hy⟩
    refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ ux hux huxV hw3 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uy huy huyV hw4 => ?_
    simp only [holds_fImp]
    rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw4
          (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
        holds_fIsNum_eq hM 62 hb (by omega) 1 hw4 hA (by simpa using hui) huiV,
        holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw4
          (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
          huk'V huiV huxV huyV hA.disj_WE,
        holds_fS_eq hM 50 51 hb (by omega) (by omega) hw4
          (by simpa using hux) (by simpa using huy) huxV huyV hA.disj_WS]
  | left =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds]
    trans
      (∀ k, (witnessOf b v).inV hM k → ∀ k', (witnessOf b v).inV hM k' →
        ∀ i, (witnessOf b v).inV hM i → ∀ x, (witnessOf b v).inV hM x →
        ∀ y, (witnessOf b v).inV hM y →
        (witnessOf b v).relS hM k k' → IsNumeral hM (witnessOf b v) z0 2 i →
        (witnessOf b v).relEval hM k' i x y →
        ∃ a, (witnessOf b v).inV hM a ∧ ∃ bv, (witnessOf b v).inV hM bv ∧
          (witnessOf b v).relPair hM z0 a bv x ∧ y = a)
    · refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ ux hux huxV hw3 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uy huy huyV hw4 => ?_
      simp only [holds_fImp]
      rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw4
            (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
          holds_fIsNum_eq hM 62 hb (by omega) 2 hw4 hA (by simpa using hui) huiV,
          holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw4
            (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
            huk'V huiV huxV huyV hA.disj_WE]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      refine holds_fExInV_eq hM (by omega) (by omega) hw4 fun _ ua hua huaV hw5 =>
        holds_fExInV_eq hM (by omega) (by omega) hw5 fun _ ub hub hubV hw6 => ?_
      simp only [Formula.Holds]
      rw [holds_fPair_eq hM 55 56 50 hb (by omega) (by omega) (by omega) hw6 hA
            (by simpa using hua) (by simpa using hub) (by simpa using hux) huaV hubV huxV,
          holds_fEquiv_atoms hM _ (by simpa using huy) (by simpa using hua)]
    · exact
        ⟨fun h k k' i x y hk hk' hi hx hy hsk hin hev =>
          let ⟨a, ha, b, hb', hr⟩ := h k hk k' hk' i hi x hx y hy hsk hin hev
          ⟨a, b, ha, hb', hr⟩,
         fun h k hk k' hk' i hi x hx y hy hsk hin hev =>
          let ⟨a, b, ha, hb', hr⟩ := h k k' i x y hk hk' hi hx hy hsk hin hev
          ⟨a, ha, b, hb', hr⟩⟩
  | right =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds]
    trans
      (∀ k, (witnessOf b v).inV hM k → ∀ k', (witnessOf b v).inV hM k' →
        ∀ i, (witnessOf b v).inV hM i → ∀ x, (witnessOf b v).inV hM x →
        ∀ y, (witnessOf b v).inV hM y →
        (witnessOf b v).relS hM k k' → IsNumeral hM (witnessOf b v) z0 3 i →
        (witnessOf b v).relEval hM k' i x y →
        ∃ a, (witnessOf b v).inV hM a ∧ ∃ bv, (witnessOf b v).inV hM bv ∧
          (witnessOf b v).relPair hM z0 a bv x ∧ y = bv)
    · refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ ux hux huxV hw3 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uy huy huyV hw4 => ?_
      simp only [holds_fImp]
      rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw4
            (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
          holds_fIsNum_eq hM 62 hb (by omega) 3 hw4 hA (by simpa using hui) huiV,
          holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw4
            (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
            huk'V huiV huxV huyV hA.disj_WE]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      refine holds_fExInV_eq hM (by omega) (by omega) hw4 fun _ ua hua huaV hw5 =>
        holds_fExInV_eq hM (by omega) (by omega) hw5 fun _ ub hub hubV hw6 => ?_
      simp only [Formula.Holds]
      rw [holds_fPair_eq hM 55 56 50 hb (by omega) (by omega) (by omega) hw6 hA
            (by simpa using hua) (by simpa using hub) (by simpa using hux) huaV hubV huxV,
          holds_fEquiv_atoms hM _ (by simpa using huy) (by simpa using hub)]
    · exact
        ⟨fun h k k' i x y hk hk' hi hx hy hsk hin hev =>
          let ⟨a, ha, b, hb', hr⟩ := h k hk k' hk' i hi x hx y hy hsk hin hev
          ⟨a, b, ha, hb', hr⟩,
         fun h k hk k' hk' i hi x hx y hy hsk hin hev =>
          let ⟨a, b, ha, hb', hr⟩ := h k k' i x y hk hk' hi hx hy hsk hin hev
          ⟨a, ha, b, hb', hr⟩⟩
  | pair f g ihf ihg =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds, Formula.Holds]
    refine and_congr ?_ (and_congr ihf ihg)
    trans
      (∀ k, (witnessOf b v).inV hM k → ∀ k', (witnessOf b v).inV hM k' →
        ∀ i, (witnessOf b v).inV hM i → ∀ if_, (witnessOf b v).inV hM if_ →
        ∀ ig, (witnessOf b v).inV hM ig → ∀ x, (witnessOf b v).inV hM x →
        ∀ y, (witnessOf b v).inV hM y → (witnessOf b v).relS hM k k' →
        IsNumeral hM (witnessOf b v) z0 (Nat.Partrec.Code.pair f g).encodeCode i →
        IsNumeral hM (witnessOf b v) z0 f.encodeCode if_ →
        IsNumeral hM (witnessOf b v) z0 g.encodeCode ig →
        (witnessOf b v).relEval hM k' i x y →
        ∃ a, (witnessOf b v).inV hM a ∧ ∃ bv, (witnessOf b v).inV hM bv ∧
          (witnessOf b v).relEval hM k if_ x a ∧ (witnessOf b v).relEval hM k ig x bv ∧
          (witnessOf b v).relPair hM z0 a bv y)
    · refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ uif huif huifV hw3 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uig huig huigV hw4 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw4 fun _ ux hux huxV hw5 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw5 fun _ uy huy huyV hw6 => ?_
      simp only [holds_fImp]
      rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw6
            (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
          holds_fIsNum_eq hM 62 hb (by omega) _ hw6 hA (by simpa using hui) huiV,
          holds_fIsNum_eq hM 63 hb (by omega) _ hw6 hA (by simpa using huif) huifV,
          holds_fIsNum_eq hM 64 hb (by omega) _ hw6 hA (by simpa using huig) huigV,
          holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw6
            (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
            huk'V huiV huxV huyV hA.disj_WE]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => imp_congr_right fun _ => ?_
      refine holds_fExInV_eq hM (by omega) (by omega) hw6 fun _ ua hua huaV hw7 =>
        holds_fExInV_eq hM (by omega) (by omega) hw7 fun _ ub hub hubV hw8 => ?_
      simp only [Formula.Holds]
      rw [holds_fEval_eq hM 65 63 50 55 hb (by omega) (by omega) (by omega) (by omega) hw8
            (by simpa using huk) (by simpa using huif) (by simpa using hux) (by simpa using hua)
            hukV huifV huxV huaV hA.disj_WE,
          holds_fEval_eq hM 65 64 50 56 hb (by omega) (by omega) (by omega) (by omega) hw8
            (by simpa using huk) (by simpa using huig) (by simpa using hux) (by simpa using hub)
            hukV huigV huxV hubV hA.disj_WE,
          holds_fPair_eq hM 55 56 51 hb (by omega) (by omega) (by omega) hw8 hA
            (by simpa using hua) (by simpa using hub) (by simpa using huy) huaV hubV huyV]
    · exact
        ⟨fun h k k' i if_ ig x y hk hk' hi hif hig hx hy hsk h1 h2 h3 hev =>
          let ⟨a, ha, b, hb', hr⟩ :=
            h k hk k' hk' i hi if_ hif ig hig x hx y hy hsk h1 h2 h3 hev
          ⟨a, b, ha, hb', hr⟩,
         fun h k hk k' hk' i hi if_ hif ig hig x hx y hy hsk h1 h2 h3 hev =>
          let ⟨a, b, ha, hb', hr⟩ :=
            h k k' i if_ ig x y hk hk' hi hif hig hx hy hsk h1 h2 h3 hev
          ⟨a, ha, b, hb', hr⟩⟩
  | comp f g ihf ihg =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds, Formula.Holds]
    refine and_congr ?_ (and_congr ihf ihg)
    refine Iff.trans ?_
      ⟨fun h k k' i if_ ig x y hk hk' hi hif hig hx hy =>
        h k hk k' hk' i hi if_ hif ig hig x hx y hy,
       fun h k hk k' hk' i hi if_ hif ig hig x hx y hy =>
        h k k' i if_ ig x y hk hk' hi hif hig hx hy⟩
    refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ uif huif huifV hw3 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uig huig huigV hw4 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw4 fun _ ux hux huxV hw5 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw5 fun _ uy huy huyV hw6 => ?_
    simp only [holds_fImp]
    rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw6
          (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
        holds_fIsNum_eq hM 62 hb (by omega) _ hw6 hA (by simpa using hui) huiV,
        holds_fIsNum_eq hM 63 hb (by omega) _ hw6 hA (by simpa using huif) huifV,
        holds_fIsNum_eq hM 64 hb (by omega) _ hw6 hA (by simpa using huig) huigV,
        holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw6
          (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
          huk'V huiV huxV huyV hA.disj_WE]
    refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    refine holds_fExInV_eq hM (by omega) (by omega) hw6 fun _ uu huu huuV hw7 => ?_
    simp only [Formula.Holds]
    rw [holds_fEval_eq hM 65 64 50 55 hb (by omega) (by omega) (by omega) (by omega) hw7
          (by simpa using huk) (by simpa using huig) (by simpa using hux) (by simpa using huu)
          hukV huigV huxV huuV hA.disj_WE,
        holds_fEval_eq hM 65 63 55 51 hb (by omega) (by omega) (by omega) (by omega) hw7
          (by simpa using huk) (by simpa using huif) (by simpa using huu) (by simpa using huy)
          hukV huifV huuV huyV hA.disj_WE]
  | prec f g ihf ihg =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds, Formula.Holds]
    refine and_congr ?_ (and_congr ihf ihg)
    trans
      (∀ k, (witnessOf b v).inV hM k → ∀ k', (witnessOf b v).inV hM k' →
        ∀ i, (witnessOf b v).inV hM i → ∀ if_, (witnessOf b v).inV hM if_ →
        ∀ ig, (witnessOf b v).inV hM ig → ∀ x, (witnessOf b v).inV hM x →
        ∀ y, (witnessOf b v).inV hM y → (witnessOf b v).relS hM k k' →
        IsNumeral hM (witnessOf b v) z0 (Nat.Partrec.Code.prec f g).encodeCode i →
        IsNumeral hM (witnessOf b v) z0 f.encodeCode if_ →
        IsNumeral hM (witnessOf b v) z0 g.encodeCode ig →
        (witnessOf b v).relEval hM k' i x y →
        (∃ a, (witnessOf b v).inV hM a ∧ (witnessOf b v).relPair hM z0 a z0 x ∧
          (witnessOf b v).relEval hM k if_ a y) ∨
        (∃ a, (witnessOf b v).inV hM a ∧ ∃ bv, (witnessOf b v).inV hM bv ∧
          ∃ bv', (witnessOf b v).inV hM bv' ∧ ∃ pv, (witnessOf b v).inV hM pv ∧
          ∃ rv, (witnessOf b v).inV hM rv ∧ ∃ qv, (witnessOf b v).inV hM qv ∧
          ∃ pqv, (witnessOf b v).inV hM pqv ∧
            (witnessOf b v).relS hM bv bv' ∧ (witnessOf b v).relPair hM z0 a bv' x ∧
            (witnessOf b v).relPair hM z0 a bv pv ∧ (witnessOf b v).relEval hM k i pv rv ∧
            (witnessOf b v).relPair hM z0 bv rv qv ∧ (witnessOf b v).relPair hM z0 a qv pqv ∧
            (witnessOf b v).relEval hM k ig pqv y))
    · refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ uif huif huifV hw3 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ uig huig huigV hw4 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw4 fun _ ux hux huxV hw5 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw5 fun _ uy huy huyV hw6 => ?_
      simp only [holds_fImp]
      rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw6
            (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
          holds_fIsNum_eq hM 62 hb (by omega) _ hw6 hA (by simpa using hui) huiV,
          holds_fIsNum_eq hM 63 hb (by omega) _ hw6 hA (by simpa using huif) huifV,
          holds_fIsNum_eq hM 64 hb (by omega) _ hw6 hA (by simpa using huig) huigV,
          holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw6
            (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
            huk'V huiV huxV huyV hA.disj_WE]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => imp_congr_right fun _ => ?_
      simp only [holds_fOr]
      refine or_congr ?_ ?_
      · refine holds_fExInV_eq hM (by omega) (by omega) hw6 fun _ ua hua huaV hw7 => ?_
        simp only [Formula.Holds]
        rw [holds_fPair_eq hM 55 (b + 1) 50 hb (by omega) (by omega) (by omega) hw7 hA
              (by simpa using hua) (covEquiv_z_of_hw hM hw7 hA.z_equiv) (by simpa using hux)
              huaV hA.z_inV huxV,
            holds_fEval_eq hM 65 63 55 51 hb (by omega) (by omega) (by omega) (by omega) hw7
              (by simpa using huk) (by simpa using huif) (by simpa using hua) (by simpa using huy)
              hukV huifV huaV huyV hA.disj_WE]
      · refine holds_fExInV_eq hM (by omega) (by omega) hw6 fun _ ua hua huaV hw7 =>
          holds_fExInV_eq hM (by omega) (by omega) hw7 fun _ ub hub hubV hw8 =>
          holds_fExInV_eq hM (by omega) (by omega) hw8 fun _ ub' hub' hub'V hw9 =>
          holds_fExInV_eq hM (by omega) (by omega) hw9 fun _ up hup hupV hw10 =>
          holds_fExInV_eq hM (by omega) (by omega) hw10 fun _ ur hur hurV hw11 =>
          holds_fExInV_eq hM (by omega) (by omega) hw11 fun _ uq huq huqV hw12 =>
          holds_fExInV_eq hM (by omega) (by omega) hw12 fun _ upq hupq hupqV hw13 => ?_
        simp only [Formula.Holds]
        rw [holds_fS_eq hM 56 57 hb (by omega) (by omega) hw13
              (by simpa using hub) (by simpa using hub') hubV hub'V hA.disj_WS,
            holds_fPair_eq hM 55 57 50 hb (by omega) (by omega) (by omega) hw13 hA
              (by simpa using hua) (by simpa using hub') (by simpa using hux) huaV hub'V huxV,
            holds_fPair_eq hM 55 56 58 hb (by omega) (by omega) (by omega) hw13 hA
              (by simpa using hua) (by simpa using hub) (by simpa using hup) huaV hubV hupV,
            holds_fEval_eq hM 65 62 58 59 hb (by omega) (by omega) (by omega) (by omega) hw13
              (by simpa using huk) (by simpa using hui) (by simpa using hup) (by simpa using hur)
              hukV huiV hupV hurV hA.disj_WE,
            holds_fPair_eq hM 56 59 60 hb (by omega) (by omega) (by omega) hw13 hA
              (by simpa using hub) (by simpa using hur) (by simpa using huq) hubV hurV huqV,
            holds_fPair_eq hM 55 60 61 hb (by omega) (by omega) (by omega) hw13 hA
              (by simpa using hua) (by simpa using huq) (by simpa using hupq) huaV huqV hupqV,
            holds_fEval_eq hM 65 64 61 51 hb (by omega) (by omega) (by omega) (by omega) hw13
              (by simpa using huk) (by simpa using huig) (by simpa using hupq) (by simpa using huy)
              hukV huigV hupqV huyV hA.disj_WE]
    · exact
        ⟨fun h k k' i if_ ig x y hk hk' hi hif hig hx hy hsk h1 h2 h3 hev =>
          (h k hk k' hk' i hi if_ hif ig hig x hx y hy hsk h1 h2 h3 hev).imp id
            (fun ⟨a, ha, bv, hbv, bv', hbv', pv, hpv, rv, hrv, qv, hqv, pqv, hpqv, hr⟩ =>
              ⟨a, bv, bv', pv, rv, qv, pqv, ha, hbv, hbv', hpv, hrv, hqv, hpqv, hr⟩),
         fun h k hk k' hk' i hi if_ hif ig hig x hx y hy hsk h1 h2 h3 hev =>
          (h k k' i if_ ig x y hk hk' hi hif hig hx hy hsk h1 h2 h3 hev).imp id
            (fun ⟨a, bv, bv', pv, rv, qv, pqv, ha, hbv, hbv', hpv, hrv, hqv, hpqv, hr⟩ =>
              ⟨a, ha, bv, hbv, bv', hbv', pv, hpv, rv, hrv, qv, hqv, pqv, hpqv, hr⟩)⟩
  | rfind' f ihf =>
    dsimp only [fEvalAxioms, EvalAxiomsHolds, Formula.Holds]
    refine and_congr ?_ ihf
    trans
      (∀ k, (witnessOf b v).inV hM k → ∀ k', (witnessOf b v).inV hM k' →
        ∀ i, (witnessOf b v).inV hM i → ∀ if_, (witnessOf b v).inV hM if_ →
        ∀ x, (witnessOf b v).inV hM x → ∀ y, (witnessOf b v).inV hM y →
        (witnessOf b v).relS hM k k' →
        IsNumeral hM (witnessOf b v) z0 (Nat.Partrec.Code.rfind' f).encodeCode i →
        IsNumeral hM (witnessOf b v) z0 f.encodeCode if_ →
        (witnessOf b v).relEval hM k' i x y →
        (∃ a, (witnessOf b v).inV hM a ∧ ∃ m, (witnessOf b v).inV hM m ∧
          (witnessOf b v).relPair hM z0 a m x ∧ (witnessOf b v).relEval hM k if_ x z0 ∧ y = m) ∨
        (∃ a, (witnessOf b v).inV hM a ∧ ∃ m, (witnessOf b v).inV hM m ∧
          ∃ m', (witnessOf b v).inV hM m' ∧ ∃ p, (witnessOf b v).inV hM p ∧
          ∃ r, (witnessOf b v).inV hM r ∧ ∃ r', (witnessOf b v).inV hM r' ∧
            (witnessOf b v).relS hM m m' ∧ (witnessOf b v).relPair hM z0 a m x ∧
            (witnessOf b v).relS hM r r' ∧ (witnessOf b v).relEval hM k if_ x r' ∧
            (witnessOf b v).relPair hM z0 a m' p ∧ (witnessOf b v).relEval hM k i p y))
    · refine holds_fAllInV_eq hM (by omega) (by omega) rfl fun _ uk huk hukV hw0 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ uk' huk' huk'V hw1 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw1 fun _ ui hui huiV hw2 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw2 fun _ uif huif huifV hw3 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw3 fun _ ux hux huxV hw4 =>
        holds_fAllInV_eq hM (by omega) (by omega) hw4 fun _ uy huy huyV hw5 => ?_
      simp only [holds_fImp]
      rw [holds_fS_eq hM 65 54 hb (by omega) (by omega) hw5
            (by simpa using huk) (by simpa using huk') hukV huk'V hA.disj_WS,
          holds_fIsNum_eq hM 62 hb (by omega) _ hw5 hA (by simpa using hui) huiV,
          holds_fIsNum_eq hM 63 hb (by omega) _ hw5 hA (by simpa using huif) huifV,
          holds_fEval_eq hM 54 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw5
            (by simpa using huk') (by simpa using hui) (by simpa using hux) (by simpa using huy)
            huk'V huiV huxV huyV hA.disj_WE]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => ?_
      simp only [holds_fOr]
      refine or_congr ?_ ?_
      · refine holds_fExInV_eq hM (by omega) (by omega) hw5 fun _ ua hua huaV hw6 =>
          holds_fExInV_eq hM (by omega) (by omega) hw6 fun _ um hum humV hw7 => ?_
        simp only [Formula.Holds]
        rw [holds_fPair_eq hM 55 56 50 hb (by omega) (by omega) (by omega) hw7 hA
              (by simpa using hua) (by simpa using hum) (by simpa using hux) huaV humV huxV,
            holds_fEval_eq hM 65 63 50 (b + 1) hb (by omega) (by omega) (by omega) (by omega) hw7
              (by simpa using huk) (by simpa using huif) (by simpa using hux)
              (covEquiv_z_of_hw hM hw7 hA.z_equiv) hukV huifV huxV hA.z_inV hA.disj_WE,
            holds_fEquiv_atoms hM _ (by simpa using huy) (by simpa using hum)]
      · refine holds_fExInV_eq hM (by omega) (by omega) hw5 fun _ ua hua huaV hw6 =>
          holds_fExInV_eq hM (by omega) (by omega) hw6 fun _ um hum humV hw7 =>
          holds_fExInV_eq hM (by omega) (by omega) hw7 fun _ um' hum' hum'V hw8 =>
          holds_fExInV_eq hM (by omega) (by omega) hw8 fun _ up hup hupV hw9 =>
          holds_fExInV_eq hM (by omega) (by omega) hw9 fun _ ur hur hurV hw10 =>
          holds_fExInV_eq hM (by omega) (by omega) hw10 fun _ ur' hur' hur'V hw11 => ?_
        simp only [Formula.Holds]
        rw [holds_fS_eq hM 56 57 hb (by omega) (by omega) hw11
              (by simpa using hum) (by simpa using hum') humV hum'V hA.disj_WS,
            holds_fPair_eq hM 55 56 50 hb (by omega) (by omega) (by omega) hw11 hA
              (by simpa using hua) (by simpa using hum) (by simpa using hux) huaV humV huxV,
            holds_fS_eq hM 59 60 hb (by omega) (by omega) hw11
              (by simpa using hur) (by simpa using hur') hurV hur'V hA.disj_WS,
            holds_fEval_eq hM 65 63 50 60 hb (by omega) (by omega) (by omega) (by omega) hw11
              (by simpa using huk) (by simpa using huif) (by simpa using hux) (by simpa using hur')
              hukV huifV huxV hur'V hA.disj_WE,
            holds_fPair_eq hM 55 57 58 hb (by omega) (by omega) (by omega) hw11 hA
              (by simpa using hua) (by simpa using hum') (by simpa using hup) huaV hum'V hupV,
            holds_fEval_eq hM 65 62 58 51 hb (by omega) (by omega) (by omega) (by omega) hw11
              (by simpa using huk) (by simpa using hui) (by simpa using hup) (by simpa using huy)
              hukV huiV hupV huyV hA.disj_WE]
    · exact
        ⟨fun h k k' i if_ x y hk hk' hi hif hx hy hsk h1 h2 hev =>
          (h k hk k' hk' i hi if_ hif x hx y hy hsk h1 h2 hev).imp
            (fun ⟨a, ha, m, hm, hr⟩ => ⟨a, m, ha, hm, hr⟩)
            (fun ⟨a, ha, m, hm, m', hm', p, hp, r, hr, r', hr', hrest⟩ =>
              ⟨a, m, m', p, r, r', ha, hm, hm', hp, hr, hr', hrest⟩),
         fun h k hk k' hk' i hi if_ hif x hx y hy hsk h1 h2 hev =>
          (h k k' i if_ x y hk hk' hi hif hx hy hsk h1 h2 hev).imp
            (fun ⟨a, m, ha, hm, hr⟩ => ⟨a, ha, m, hm, hr⟩)
            (fun ⟨a, m, m', p, r, r', ha, hm, hm', hp, hr, hr', hrest⟩ =>
              ⟨a, ha, m, hm, m', hm', p, hp, r, hr, r', hr', hrest⟩)⟩

lemma holds_fTarget (hM : IsSetModel M mem) {b : ℕ} (hb : b ≤ 20) (v : ℕ → M) {z0 k0 : M}
    (hA : IsArithStruct hM (witnessOf b v) z0 k0) (c : Nat.Partrec.Code) (target : ℕ) :
    (fTarget b c target).Holds (coveringLe mem) v ↔
      ∃ iv xv yv : M, (witnessOf b v).inV hM iv ∧ (witnessOf b v).inV hM xv ∧
        (witnessOf b v).inV hM yv ∧
        IsNumeral hM (witnessOf b v) z0 c.encodeCode iv ∧
        IsNumeral hM (witnessOf b v) z0 c.encodeCode xv ∧
        IsNumeral hM (witnessOf b v) z0 target yv ∧
        (witnessOf b v).relEval hM k0 iv xv yv := by
  dsimp only [fTarget]
  trans
    (∃ i, (witnessOf b v).inV hM i ∧ ∃ x, (witnessOf b v).inV hM x ∧
      ∃ y, (witnessOf b v).inV hM y ∧
        IsNumeral hM (witnessOf b v) z0 c.encodeCode i ∧
        IsNumeral hM (witnessOf b v) z0 c.encodeCode x ∧
        IsNumeral hM (witnessOf b v) z0 target y ∧
        (witnessOf b v).relEval hM k0 i x y)
  · refine holds_fExInV_eq hM (by omega) (by omega) rfl fun _ ui hui huiV hw0 =>
      holds_fExInV_eq hM (by omega) (by omega) hw0 fun _ ux hux huxV hw1 =>
      holds_fExInV_eq hM (by omega) (by omega) hw1 fun _ uy huy huyV hw2 => ?_
    simp only [Formula.Holds]
    rw [holds_fIsNum_eq hM 62 hb (by omega) c.encodeCode hw2 hA (by simpa using hui) huiV,
        holds_fIsNum_eq hM 50 hb (by omega) c.encodeCode hw2 hA (by simpa using hux) huxV,
        holds_fIsNum_eq hM 51 hb (by omega) target hw2 hA (by simpa using huy) huyV,
        holds_fEval_eq hM (b + 18) 62 50 51 hb (by omega) (by omega) (by omega) (by omega) hw2
          (covEquiv_k_of_hw hM hw2 hA.k_equiv) (by simpa using hui) (by simpa using hux)
          (by simpa using huy) hA.k_inV huiV huxV huyV hA.disj_WE]
  · exact
      ⟨fun ⟨i, hi, x, hx, y, hy, hr⟩ => ⟨i, x, y, hi, hx, hy, hr⟩,
       fun ⟨i, x, y, hi, hx, hy, hr⟩ => ⟨i, hi, x, hx, y, hy, hr⟩⟩

lemma holds_fWitness (hM : IsSetModel M mem) {b : ℕ} (hb : b ≤ 20) (v : ℕ → M)
    (c : Nat.Partrec.Code) (target : ℕ) :
    (fWitness b c target).Holds (coveringLe mem) v ↔
      ∃ z0 k0 : M, IsArithStruct hM (witnessOf b v) z0 k0 ∧
        EvalAxiomsHolds hM (witnessOf b v) z0 c ∧
        ∃ iv xv yv : M, (witnessOf b v).inV hM iv ∧ (witnessOf b v).inV hM xv ∧
          (witnessOf b v).inV hM yv ∧
          IsNumeral hM (witnessOf b v) z0 c.encodeCode iv ∧
          IsNumeral hM (witnessOf b v) z0 c.encodeCode xv ∧
          IsNumeral hM (witnessOf b v) z0 target yv ∧
          (witnessOf b v).relEval hM k0 iv xv yv := by
  simp only [fWitness, Formula.Holds, holds_fArithStruct hM hb]
  constructor
  · rintro ⟨⟨z0, k0, hA⟩, hE, hT⟩
    exact ⟨z0, k0, hA, (holds_fEvalAxioms hM hb v hA c).mp hE,
      (holds_fTarget hM hb v hA c target).mp hT⟩
  · rintro ⟨z0, k0, hA, hE, hT⟩
    exact ⟨⟨z0, k0, hA⟩, (holds_fEvalAxioms hM hb v hA c).mpr hE,
      (holds_fTarget hM hb v hA c target).mpr hT⟩

lemma holds_fEmbeds (hM : IsSetModel M mem) (v : ℕ → M) {z1 k1 z2 k2 : M}
    (hA1 : IsArithStruct hM (witnessOf 0 v) z1 k1)
    (hA2 : IsArithStruct hM (witnessOf 20 v) z2 k2) :
    fEmbeds.Holds (coveringLe mem) v ↔
      ∃ WF PF0 PF1 : M,
        SemEmbeds hM (witnessOf 0 v) (witnessOf 20 v) z1 k1 z2 k2 WF PF0 PF1 := by
  dsimp only [fEmbeds, Formula.Holds, SemEmbeds]
  refine exists_congr fun WF => exists_congr fun PF0 => exists_congr fun PF1 => ?_
  set v' := Function.update (Function.update (Function.update v 40 WF) 41 PF0) 42 PF1
  have hw0 : witnessOf 0 v' = witnessOf 0 v := by
    simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, Nat.zero_le, le_refl]
  have hw20 : witnessOf 20 v' = witnessOf 20 v := by
    simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, le_refl]
  have hdisj_iff :
      (fAll 50 (fImp (.conj (fIsAtom 50) (.le 50 40))
        (.conj (.neg (.le 50 0)) (.neg (.le 50 20))))).Holds (coveringLe mem) v' ↔
      (∀ w : M, coveringLe mem (atomOf hM w) WF →
        ¬ (witnessOf 0 v).inV hM w ∧ ¬ (witnessOf 20 v).inV hM w) := by
    simp only [holds_fAll, holds_fImp, Formula.Holds,
      holds_fIsAtom hM (show (50 : ℕ) < 97 by omega), Function.update_self,
      Function.update_of_ne (show (40 : ℕ) ≠ 50 by omega),
      Function.update_of_ne (show (0 : ℕ) ≠ 50 by omega),
      Function.update_of_ne (show (20 : ℕ) ≠ 50 by omega)]
    have hv40 : v' 40 = WF := by simp [v']
    have hv0 : v' 0 = (witnessOf 0 v).V := congrArg ArithWitness.V hw0
    have hv20 : v' 20 = (witnessOf 20 v).V := congrArg ArithWitness.V hw20
    rw [hv40, hv0, hv20]
    constructor
    · intro h w hw
      exact h (atomOf hM w) ⟨⟨w, covEquiv_refl _⟩, hw⟩
    · rintro h a ⟨⟨w, haw⟩, haW⟩
      rcases h w (coveringLe_trans haw.2 haW) with ⟨h1, h2⟩
      exact ⟨fun ha1 => h1 (coveringLe_trans haw.2 ha1),
        fun ha2 => h2 (coveringLe_trans haw.2 ha2)⟩
  rw [hdisj_iff]
  refine and_congr_right fun hdisj => ?_
  have hF' : ∀ (x y : ℕ) (hx : x < 94) (hy : y < 94) (w : ℕ → M) {ux uy : M},
      w 40 = WF → w 41 = PF0 → w 42 = PF1 →
      covEquiv mem (w x) (atomOf hM ux) → covEquiv mem (w y) (atomOf hM uy) →
      (witnessOf 0 v).inV hM ux → (witnessOf 20 v).inV hM uy →
      ((fRel2 40 41 42 x y).Holds (coveringLe mem) w ↔
        ∃ wf : M, coveringLe mem (atomOf hM wf) WF ∧
          coveringLe mem (edgeOf hM wf ux) PF0 ∧ coveringLe mem (edgeOf hM wf uy) PF1) := by
    intro x y hx hy w ux uy h40 h41 h42 hux huy huxV huyV
    have h := holds_fRel2 hM (show (40 : ℕ) < 94 by omega) (show (41 : ℕ) < 94 by omega)
      (show (42 : ℕ) < 94 by omega) hx hy w hux huy fun wf hwf => by
        rw [h40] at hwf
        rcases hdisj wf hwf with ⟨hn1, hn2⟩
        exact ⟨fun heq => hn1 (heq ▸ huxV), fun heq => hn2 (heq ▸ huyV)⟩
    rwa [h40, h41, h42] at h
  have hv40 : v' 40 = WF := by simp [v']
  have hv41 : v' 41 = PF0 := by simp [v']
  have hv42 : v' 42 = PF1 := by simp [v']
  have hz1' : covEquiv mem (v' 1) (atomOf hM z1) := covEquiv_z_of_hw hM hw0 hA1.z_equiv
  have hk1' : covEquiv mem (v' 18) (atomOf hM k1) := covEquiv_k_of_hw hM hw0 hA1.k_equiv
  have hz2' : covEquiv mem (v' 21) (atomOf hM z2) := covEquiv_z_of_hw hM hw20 hA2.z_equiv
  have hk2' : covEquiv mem (v' 38) (atomOf hM k2) := covEquiv_k_of_hw hM hw20 hA2.k_equiv
  refine and_congr (hF' 1 21 (by omega) (by omega) v' hv40 hv41 hv42 hz1' hz2'
    hA1.z_inV hA2.z_inV) ?_
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · -- F functional
    refine Iff.trans ?_ ⟨fun h x y1 y2 hx hy1 hy2 => h x hx y1 hy1 y2 hy2,
      fun h x hx y1 hy1 y2 hy2 => h x y1 y2 hx hy1 hy2⟩
    refine holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u0 hu0 hu0V _ =>
      holds_fAllInV_eq hM (by omega) (by omega)
        (by simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, le_refl])
        fun _ u1 hu1 hu1V hw20_1 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw20_1 fun _ u2 hu2 hu2V _ => ?_
    simp only [holds_fImp]
    rw [hF' 50 51 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
          (by simpa using hu0) (by simpa using hu1) hu0V hu1V,
        hF' 50 52 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
          (by simpa using hu0) (by simpa using hu2) hu0V hu2V,
        holds_fEquiv_atoms hM _ (by simpa using hu1) (by simpa using hu2)]
  · -- F injective
    refine Iff.trans ?_ ⟨fun h x1 x2 y hx1 hx2 hy => h x1 hx1 x2 hx2 y hy,
      fun h x1 hx1 x2 hx2 y hy => h x1 x2 y hx1 hx2 hy⟩
    refine holds_fAllInV_eq hM (by omega) (by omega) hw0 fun _ u0 hu0 hu0V hw0_1 =>
      holds_fAllInV_eq hM (by omega) (by omega) hw0_1 fun _ u1 hu1 hu1V _ =>
      holds_fAllInV_eq hM (by omega) (by omega)
        (by simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, le_refl])
        fun _ u2 hu2 hu2V _ => ?_
    simp only [holds_fImp]
    rw [hF' 50 52 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
          (by simpa using hu0) (by simpa using hu2) hu0V hu2V,
        hF' 51 52 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
          (by simpa using hu1) (by simpa using hu2) hu1V hu2V,
        holds_fEquiv_atoms hM _ (by simpa using hu0) (by simpa using hu1)]
  · -- k1 maps below k2
    trans
      (∃ m2, (witnessOf 20 v).inV hM m2 ∧ ∃ d, (witnessOf 20 v).inV hM d ∧
        (∃ w, coveringLe mem (atomOf hM w) WF ∧
          coveringLe mem (edgeOf hM w k1) PF0 ∧ coveringLe mem (edgeOf hM w m2) PF1) ∧
        (witnessOf 20 v).relAdd hM m2 d k2)
    · refine holds_fExInV_eq hM (by omega) (by omega) hw20 fun _ u1 hu1 hu1V hw20_1 =>
        holds_fExInV_eq hM (by omega) (by omega) hw20_1 fun _ u2 hu2 hu2V hw20_2 => ?_
      simp only [Formula.Holds]
      rw [hF' 18 51 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
            (by simpa using hk1') (by simpa using hu1) hA1.k_inV hu1V,
          holds_fAdd_eq hM 51 52 38 (b := 20) (by omega) (by omega) (by omega) (by omega) hw20_2
            (by simpa using hu1) (by simpa using hu2) (by simpa using hk2')
            hu1V hu2V hA2.k_inV hA2.disj_WA]
    · exact ⟨fun ⟨m2, hm2, d, hd, hr⟩ => ⟨m2, d, hm2, hd, hr⟩,
        fun ⟨m2, d, hm2, hd, hr⟩ => ⟨m2, hm2, d, hd, hr⟩⟩
  · -- F backward closed under predecessors
    trans
      (∀ x', (witnessOf 0 v).inV hM x' → ∀ y', (witnessOf 20 v).inV hM y' →
        (∃ w, coveringLe mem (atomOf hM w) WF ∧
          coveringLe mem (edgeOf hM w x') PF0 ∧ coveringLe mem (edgeOf hM w y') PF1) →
        x' = z1 ∨ ∃ x, (witnessOf 0 v).inV hM x ∧ ∃ y, (witnessOf 20 v).inV hM y ∧
          (witnessOf 0 v).relS hM x x' ∧ (witnessOf 20 v).relS hM y y' ∧
          (∃ w, coveringLe mem (atomOf hM w) WF ∧
            coveringLe mem (edgeOf hM w x) PF0 ∧ coveringLe mem (edgeOf hM w y) PF1))
    · refine holds_fAllInV_eq hM (by omega) (by omega) hw0 fun a0 u0 hu0 hu0V _ =>
        holds_fAllInV_eq hM (by omega) (by omega)
          (by simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, le_refl])
          fun a1 u1 hu1 hu1V _ => ?_
      simp only [holds_fImp, holds_fOr]
      rw [hF' 50 51 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
            (by simpa using hu0) (by simpa using hu1) hu0V hu1V,
          holds_fEquiv_atoms hM _ (by simpa using hu0) (by simpa using hz1')]
      refine imp_congr_right fun _ => or_congr_right ?_
      refine holds_fExInV_eq hM (by omega) (by omega)
          (by simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, Nat.zero_le, le_refl])
          fun a2 u2 hu2 hu2V _ =>
        holds_fExInV_eq hM (by omega) (by omega)
          (by simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, le_refl])
          fun a3 u3 hu3 hu3V hw20_3 => ?_
      have hw0_3 : witnessOf 0 (Function.update (Function.update
          (Function.update (Function.update v' 50 a0) 51 a1) 52 a2) 53 a3) = witnessOf 0 v := by
        simp only [v', witnessOf_update_le20, Nat.reduceLeDiff, Nat.zero_le, le_refl]
      simp only [Formula.Holds]
      rw [holds_fS_eq hM 52 50 (b := 0) (by omega) (by omega) (by omega) hw0_3
            (by simpa using hu2) (by simpa using hu0) hu2V hu0V hA1.disj_WS,
          holds_fS_eq hM 53 51 (b := 20) (by omega) (by omega) (by omega) hw20_3
            (by simpa using hu3) (by simpa using hu1) hu3V hu1V hA2.disj_WS,
          hF' 52 53 (by omega) (by omega) _ (by simp [hv40]) (by simp [hv41]) (by simp [hv42])
            (by simpa using hu2) (by simpa using hu3) hu2V hu3V]
    · exact
        ⟨fun h x' y' hx' hy' hf =>
          (h x' hx' y' hy' hf).imp id (fun ⟨x, hx, y, hy, hr⟩ => ⟨x, y, hx, hy, hr⟩),
         fun h x' hx' y' hy' hf =>
          (h x' y' hx' hy' hf).imp id (fun ⟨x, y, hx, hy, hr⟩ => ⟨x, hx, y, hy, hr⟩)⟩

/-- Overwrite variables `b, b+1, ..., b+18` in assignment `v` with the fields of `W`. -/
def setBlock (b : ℕ) (W : ArithWitness M) (v : ℕ → M) : ℕ → M :=
  Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update v
    (b + 0) W.V) (b + 1) W.z) (b + 2) W.WS) (b + 3) W.PS0) (b + 4) W.PS1) (b + 5) W.WA)
    (b + 6) W.PA0) (b + 7) W.PA1) (b + 8) W.PA2) (b + 9) W.WM) (b + 10) W.PM0) (b + 11) W.PM1)
    (b + 12) W.PM2) (b + 13) W.WE) (b + 14) W.PE0) (b + 15) W.PE1) (b + 16) W.PE2)
    (b + 17) W.PE3) (b + 18) W.k

lemma witnessOf_setBlock (b : ℕ) (W : ArithWitness M) (v : ℕ → M) :
    witnessOf b (setBlock b W v) = W := by
  cases W
  simp [witnessOf, setBlock]

lemma witnessOf_0_setBlock_20 (W2 : ArithWitness M) (v : ℕ → M) :
    witnessOf 0 (setBlock 20 W2 v) = witnessOf 0 v := by
  simp [witnessOf, setBlock]

lemma holds_fExBlock {rel : M → M → Prop} (b : ℕ) (φ : Formula) (v : ℕ → M) :
    (fExBlock b φ).Holds rel v ↔ ∃ W : ArithWitness M, φ.Holds rel (setBlock b W v) := by
  dsimp only [fExBlock, List.range, List.range.loop, List.foldr, Formula.Holds]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, h⟩
    exact ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩, h⟩
  · rintro ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩,
      h⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, h⟩

lemma holds_fAllBlock {rel : M → M → Prop} (b : ℕ) (φ : Formula) (v : ℕ → M) :
    (fAllBlock b φ).Holds rel v ↔ ∀ W : ArithWitness M, φ.Holds rel (setBlock b W v) := by
  simp only [fAllBlock, List.range, List.range.loop, List.foldr, holds_fAll]
  constructor
  · rintro h ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
    exact h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
  · intro h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    exact h ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩

/-- Main Separation Theorem: `sepSentence c` holds in ANY `IsSetModel` when
`0 ∈ c.eval c.encodeCode`, and fails in ANY `IsSetModel` when `1 ∈ c.eval c.encodeCode`. -/
lemma sepSentence_holds_of_zero (hM : IsSetModel M mem) (c : Nat.Partrec.Code)
    (h0 : 0 ∈ c.eval c.encodeCode) (v : ℕ → M) :
    (sepSentence c).Holds (coveringLe mem) v := by
  rcases derives_complete h0 with ⟨k0, hk0⟩
  rcases derives_exists_bound hk0 with ⟨N, hN⟩
  have hbds := derivesBound_bounds hN
  rcases exists_std_witness hM hN hbds.2.1 hbds.2.2.1 hbds.2.2.2 hbds.1 with
    ⟨W1, z1, k1, hA1, hE1, hk1num, i1, x1, y1, hi1, hx1, hy1, hi1n, hx1n, hy1n, hev1⟩
  rw [sepSentence, holds_fExBlock]
  refine ⟨W1, ?_⟩
  simp only [Formula.Holds, holds_fWitness hM (show (0 : ℕ) ≤ 20 by omega), witnessOf_setBlock]
  refine ⟨⟨z1, k1, hA1, hE1, i1, x1, y1, hi1, hx1, hy1, hi1n, hx1n, hy1n, hev1⟩, ?_⟩
  rw [holds_fAllBlock]
  intro W2
  rw [holds_fImp, holds_fWitness hM (show (20 : ℕ) ≤ 20 by omega), witnessOf_setBlock]
  rintro ⟨z2, k2, hA2, hE2, i2, x2, y2, hi2, hx2, hy2, hi2n, hx2n, hy2n, hev2⟩
  have hnot : ∀ j < k0, ¬ IsNumeral hM W2 z2 j k2 := by
    intro j _ hjk
    rcases eval_sound_in_struct hA2 hE2 hA2.k_inV hi2 hx2 hy2 hjk hi2n hx2n hev2 with
      ⟨yN, hyN, hder⟩
    have hy1 : yN = 1 := isNumeral_unique_nat hA2 hy2 hyN hy2n
    subst hy1
    have h1 : 1 ∈ c.eval c.encodeCode := derives_sound hder
    have h01 : (0 : ℕ) = 1 := Part.mem_unique h0 h1
    omega
  rw [holds_fEmbeds hM _ (by rw [witnessOf_0_setBlock_20, witnessOf_setBlock]; exact hA1)
        (by rw [witnessOf_setBlock]; exact hA2)]
  rw [witnessOf_0_setBlock_20, witnessOf_setBlock, witnessOf_setBlock]
  exact exists_semEmbeds hA1 hA2 hk1num hnot

lemma sepSentence_not_holds_of_one (hM : IsSetModel M mem) (c : Nat.Partrec.Code)
    (h1 : 1 ∈ c.eval c.encodeCode) (v : ℕ → M) :
    ¬ (sepSentence c).Holds (coveringLe mem) v := by
  rcases derives_complete h1 with ⟨k1N, hk1N⟩
  rcases derives_exists_bound hk1N with ⟨N, hN⟩
  have hbds := derivesBound_bounds hN
  rcases exists_std_witness hM hN hbds.2.1 hbds.2.2.1 hbds.2.2.2 hbds.1 with
    ⟨W2, z2, k2, hA2, hE2, hk2num, i2, x2, y2, hi2, hx2, hy2, hi2n, hx2n, hy2n, hev2⟩
  rw [sepSentence, holds_fExBlock]
  rintro ⟨W1, hconj⟩
  simp only [Formula.Holds, holds_fWitness hM (show (0 : ℕ) ≤ 20 by omega), witnessOf_setBlock,
    holds_fAllBlock, holds_fImp] at hconj
  rcases hconj with ⟨⟨z1, k1, hA1, hE1, i1, x1, y1, hi1, hx1, hy1, hi1n, hx1n, hy1n, hev1⟩, hall⟩
  have hw2 : (fWitness 20 c 1).Holds (coveringLe mem) (setBlock 20 W2 (setBlock 0 W1 v)) := by
    rw [holds_fWitness hM (show (20 : ℕ) ≤ 20 by omega), witnessOf_setBlock]
    exact ⟨z2, k2, hA2, hE2, i2, x2, y2, hi2, hx2, hy2, hi2n, hx2n, hy2n, hev2⟩
  have hemb := hall W2 hw2
  rw [holds_fEmbeds hM _ (by rw [witnessOf_0_setBlock_20, witnessOf_setBlock]; exact hA1)
        (by rw [witnessOf_setBlock]; exact hA2)] at hemb
  rw [witnessOf_0_setBlock_20, witnessOf_setBlock, witnessOf_setBlock] at hemb
  rcases hemb with ⟨WF, PF0, PF1, hsem⟩
  rcases semEmbeds_forces_standard_k1 hA1 hA2 hk2num hsem with ⟨m, hm⟩
  rcases eval_sound_in_struct hA1 hE1 hA1.k_inV hi1 hx1 hy1 hm hi1n hx1n hev1 with
    ⟨yN, hyN, hder⟩
  have hy0 : yN = 0 := isNumeral_unique_nat hA1 hy1 hyN hy1n
  subst hy0
  have h0 : 0 ∈ c.eval c.encodeCode := derives_sound hder
  have h01 : (0 : ℕ) = 1 := Part.mem_unique h0 h1
  omega

end FullFormulaEquivs

/-! ### Part 4: Free Variables, Computability of `sepSentence`, and Final Undecidability -/

section FreeVars

@[simp] lemma freeVars_fOr (φ ψ : Formula) :
    (fOr φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [fOr, Formula.freeVars]

@[simp] lemma freeVars_fImp (φ ψ : Formula) :
    (fImp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [fImp, Formula.freeVars]

@[simp] lemma freeVars_fAll (x : ℕ) (φ : Formula) :
    (fAll x φ).freeVars = φ.freeVars.erase x := by
  simp [fAll, Formula.freeVars]

@[simp] lemma freeVars_fEquiv (x y : ℕ) :
    (fEquiv x y).freeVars = {x, y} := by
  ext z
  simp [fEquiv, Formula.freeVars]
  tauto

lemma freeVars_fIsBot {x z : ℕ} (hx : x < 99) (hz : z ∈ (fIsBot x).freeVars) : z = x := by
  simp only [fIsBot, freeVars_fAll, Formula.freeVars, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton] at hz
  omega

lemma freeVars_fIsOne {x z : ℕ} (hx : x < 98) (hz : z ∈ (fIsOne x).freeVars) : z = x := by
  simp only [fIsOne, Formula.freeVars, freeVars_fAll, freeVars_fImp, freeVars_fOr,
    Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h1 | ⟨hne, h2⟩
  · exact freeVars_fIsBot (by omega) h1
  · rcases h2 with (rfl | rfl) | h3 | (rfl | rfl)
    · omega
    · rfl
    · have := freeVars_fIsBot (show (98 : ℕ) < 99 by omega) h3; omega
    · rfl
    · omega

lemma freeVars_fIsAtom {p z : ℕ} (hp : p < 97) (hz : z ∈ (fIsAtom p).freeVars) : z = p := by
  simp only [fIsAtom, Formula.freeVars, freeVars_fAll, freeVars_fImp, freeVars_fOr,
    Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h1 | h2 | ⟨hne, h3⟩
  · exact freeVars_fIsBot (by omega) h1
  · exact freeVars_fIsOne (by omega) h2
  · rcases h3 with (rfl | rfl) | h4 | h5 | (rfl | rfl)
    · omega
    · rfl
    · have := freeVars_fIsBot (show (97 : ℕ) < 99 by omega) h4; omega
    · have := freeVars_fIsOne (show (97 : ℕ) < 98 by omega) h5; omega
    · rfl
    · omega

lemma freeVars_fHasEdge {g p q z : ℕ} (hg : g < 95) (hp : p < 95) (hq : q < 95)
    (hz : z ∈ (fHasEdge g p q).freeVars) : z = g ∨ z = p ∨ z = q := by
  simp only [fHasEdge, Formula.freeVars, freeVars_fAll, freeVars_fImp, freeVars_fOr,
    freeVars_fEquiv, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton] at hz
  rcases hz with ⟨hne95, h⟩
  rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | ⟨hne96, h1⟩ | ⟨hne96, h2⟩
  · omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · omega
  · exact Or.inr (Or.inr rfl)
  · omega
  · rcases h1 with ha | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · have := freeVars_fIsAtom (show (96 : ℕ) < 97 by omega) ha; omega
    · omega
    · omega
    · omega
    · exact Or.inr (Or.inl rfl)
    · omega
    · exact Or.inr (Or.inr rfl)
  · rcases h2 with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · omega
    · exact Or.inr (Or.inr rfl)
    · omega
    · omega
    · omega

lemma freeVars_fRel2 {W P0 P1 x y z : ℕ} (hW : W < 94) (hP0 : P0 < 94) (hP1 : P1 < 94)
    (hx : x < 94) (hy : y < 94) (hz : z ∈ (fRel2 W P0 P1 x y).freeVars) :
    z = W ∨ z = P0 ∨ z = P1 ∨ z = x ∨ z = y := by
  simp only [fRel2, Formula.freeVars, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hz
  rcases hz with ⟨hne94, ha | (rfl | rfl) | he0 | he1⟩
  · have := freeVars_fIsAtom (show (94 : ℕ) < 97 by omega) ha; omega
  · omega
  · exact Or.inl rfl
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he0 with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he1 with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

lemma freeVars_fRel3 {W P0 P1 P2 x y r z : ℕ} (hW : W < 94) (hP0 : P0 < 94) (hP1 : P1 < 94)
    (hP2 : P2 < 94) (hx : x < 94) (hy : y < 94) (hr : r < 94)
    (hz : z ∈ (fRel3 W P0 P1 P2 x y r).freeVars) :
    z = W ∨ z = P0 ∨ z = P1 ∨ z = P2 ∨ z = x ∨ z = y ∨ z = r := by
  simp only [fRel3, Formula.freeVars, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hz
  rcases hz with ⟨hne94, ha | (rfl | rfl) | he0 | he1 | he2⟩
  · have := freeVars_fIsAtom (show (94 : ℕ) < 97 by omega) ha; omega
  · omega
  · exact Or.inl rfl
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he0 with rfl | rfl | rfl <;>
      omega
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he1 with rfl | rfl | rfl <;>
      omega
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he2 with rfl | rfl | rfl <;>
      omega

lemma freeVars_fRel4 {W P0 P1 P2 P3 k c x y z : ℕ} (hW : W < 94) (hP0 : P0 < 94) (hP1 : P1 < 94)
    (hP2 : P2 < 94) (hP3 : P3 < 94) (hk : k < 94) (hc : c < 94) (hx : x < 94) (hy : y < 94)
    (hz : z ∈ (fRel4 W P0 P1 P2 P3 k c x y).freeVars) :
    z = W ∨ z = P0 ∨ z = P1 ∨ z = P2 ∨ z = P3 ∨ z = k ∨ z = c ∨ z = x ∨ z = y := by
  simp only [fRel4, Formula.freeVars, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hz
  rcases hz with ⟨hne94, ha | (rfl | rfl) | he0 | he1 | he2 | he3⟩
  · have := freeVars_fIsAtom (show (94 : ℕ) < 97 by omega) ha; omega
  · omega
  · exact Or.inl rfl
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he0 with rfl | rfl | rfl <;>
      omega
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he1 with rfl | rfl | rfl <;>
      omega
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he2 with rfl | rfl | rfl <;>
      omega
  · rcases freeVars_fHasEdge (by omega) (by omega) (by omega) he3 with rfl | rfl | rfl <;>
      omega

lemma freeVars_fInV {b x z : ℕ} (hx : x < 97) (hz : z ∈ (fInV b x).freeVars) :
    z = x ∨ z = b := by
  simp only [fInV, Formula.freeVars, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hz
  rcases hz with ha | rfl | rfl
  · exact Or.inl (freeVars_fIsAtom hx ha)
  · exact Or.inl rfl
  · exact Or.inr (by omega)

lemma freeVars_fAllInV {b x z : ℕ} {φ : Formula} (hx : x < 97)
    (hz : z ∈ (fAllInV b x φ).freeVars) : z = b ∨ (z ∈ φ.freeVars ∧ z ≠ x) := by
  simp only [fAllInV, freeVars_fAll, freeVars_fImp, Finset.mem_erase, Finset.mem_union] at hz
  rcases hz with ⟨hne, h1 | h2⟩
  · rcases freeVars_fInV hx h1 with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
  · exact Or.inr ⟨h2, hne⟩

lemma freeVars_fExInV {b x z : ℕ} {φ : Formula} (hx : x < 97)
    (hz : z ∈ (fExInV b x φ).freeVars) : z = b ∨ (z ∈ φ.freeVars ∧ z ≠ x) := by
  simp only [fExInV, Formula.freeVars, Finset.mem_erase, Finset.mem_union] at hz
  rcases hz with ⟨hne, h1 | h2⟩
  · rcases freeVars_fInV hx h1 with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
  · exact Or.inr ⟨h2, hne⟩

lemma freeVars_fDisjV {b wVar z : ℕ} (hw : wVar < 50) (hz : z ∈ (fDisjV b wVar).freeVars) :
    z = b ∨ z = wVar := by
  simp only [fDisjV, freeVars_fAll, freeVars_fImp, Formula.freeVars, Finset.mem_erase,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with ⟨hne50, (ha | (rfl | rfl)) | (rfl | rfl)⟩
  · have := freeVars_fIsAtom (show (50 : ℕ) < 97 by omega) ha; omega
  · omega
  · exact Or.inr rfl
  · omega
  · exact Or.inl (by omega)

lemma freeVars_fS {b x y z : ℕ} (hb : b ≤ 20) (hx : x < 94) (hy : y < 94)
    (hz : z ∈ (fS b x y).freeVars) : (b ≤ z ∧ z ≤ b + 18) ∨ z = x ∨ z = y := by
  rcases freeVars_fRel2 (by omega) (by omega) (by omega) hx hy hz with
    rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl (by omega) | tauto

lemma freeVars_fAdd {b x y r z : ℕ} (hb : b ≤ 20) (hx : x < 94) (hy : y < 94) (hr : r < 94)
    (hz : z ∈ (fAdd b x y r).freeVars) : (b ≤ z ∧ z ≤ b + 18) ∨ z = x ∨ z = y ∨ z = r := by
  rcases freeVars_fRel3 (by omega) (by omega) (by omega) (by omega) hx hy hr hz with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl (by omega) | tauto

lemma freeVars_fMul {b x y r z : ℕ} (hb : b ≤ 20) (hx : x < 94) (hy : y < 94) (hr : r < 94)
    (hz : z ∈ (fMul b x y r).freeVars) : (b ≤ z ∧ z ≤ b + 18) ∨ z = x ∨ z = y ∨ z = r := by
  rcases freeVars_fRel3 (by omega) (by omega) (by omega) (by omega) hx hy hr hz with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl (by omega) | tauto

lemma freeVars_fEval {b kk ci x y z : ℕ} (hb : b ≤ 20) (hkk : kk < 94) (hci : ci < 94)
    (hx : x < 94) (hy : y < 94) (hz : z ∈ (fEval b kk ci x y).freeVars) :
    (b ≤ z ∧ z ≤ b + 18) ∨ z = kk ∨ z = ci ∨ z = x ∨ z = y := by
  rcases freeVars_fRel4 (by omega) (by omega) (by omega) (by omega) (by omega)
      hkk hci hx hy hz with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by omega) | tauto

lemma freeVars_fPair {b a x p z : ℕ} (hb : b ≤ 20) (ha : a < 80) (hx : x < 80) (hp : p < 80)
    (hz : z ∈ (fPair b a x p).freeVars) : (b ≤ z ∧ z ≤ b + 18) ∨ z = a ∨ z = x ∨ z = p := by
  simp only [fPair, freeVars_fOr, Finset.mem_union] at hz
  rcases hz with hL | hR
  · rcases freeVars_fExInV (show (80 : ℕ) < 97 by omega) hL with rfl | ⟨h1, hne80⟩
    · exact Or.inl (by omega)
    · simp only [Formula.freeVars, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | hadd | hex81
      · omega
      · exact Or.inl (by omega)
      · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) hadd with
          h | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (show (81 : ℕ) < 97 by omega) hex81 with rfl | ⟨h2, hne81⟩
        · exact Or.inl (by omega)
        · simp only [Formula.freeVars, Finset.mem_union] at h2
          rcases h2 with hmul | hadd2
          · rcases freeVars_fMul hb (by omega) (by omega) (by omega) hmul with
              h | rfl | rfl | rfl <;> omega
          · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) hadd2 with
              h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fExInV (show (80 : ℕ) < 97 by omega) hR with rfl | ⟨h1, hne80⟩
    · exact Or.inl (by omega)
    · simp only [Formula.freeVars, Finset.mem_union] at h1
      rcases h1 with hadd | hex81
      · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) hadd with
          h | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (show (81 : ℕ) < 97 by omega) hex81 with rfl | ⟨h2, hne81⟩
        · exact Or.inl (by omega)
        · simp only [Formula.freeVars, Finset.mem_union] at h2
          rcases h2 with hmul | hex82
          · rcases freeVars_fMul hb (by omega) (by omega) (by omega) hmul with
              h | rfl | rfl | rfl <;> omega
          · rcases freeVars_fExInV (show (82 : ℕ) < 97 by omega) hex82 with rfl | ⟨h3, hne82⟩
            · exact Or.inl (by omega)
            · simp only [Formula.freeVars, Finset.mem_union] at h3
              rcases h3 with ha1 | ha2
              · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) ha1 with
                  h | rfl | rfl | rfl <;> omega
              · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) ha2 with
                  h | rfl | rfl | rfl <;> omega

lemma freeVars_fIsNumAlt {b : ℕ} (hb : b ≤ 20) :
    ∀ (n a c z : ℕ), a < 94 → c < 94 → z ∈ (fIsNumAlt b a c n).freeVars →
      (b ≤ z ∧ z ≤ b + 18) ∨ z = a := by
  intro n
  induction n with
  | zero =>
    intro a c z _ _ hz
    simp only [fIsNumAlt, freeVars_fEquiv, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by omega)
  | succ n ih =>
    intro a c z ha hc hz
    rcases freeVars_fExInV (by omega) hz with rfl | ⟨h1, hnec⟩
    · exact Or.inl (by omega)
    · simp only [Formula.freeVars, Finset.mem_union] at h1
      rcases h1 with hs | hr
      · rcases freeVars_fS hb hc ha hs with h | rfl | rfl <;> omega
      · rcases ih c a z hc ha hr with h | rfl <;> omega

lemma freeVars_fIsNum {b x n z : ℕ} (hb : b ≤ 20) (hz : z ∈ (fIsNum b x n).freeVars) :
    (b ≤ z ∧ z ≤ b + 18) ∨ z = x := by
  simp only [fIsNum, Formula.freeVars, freeVars_fEquiv, Finset.mem_erase, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with ⟨hne70, (rfl | rfl) | hnum⟩
  · omega
  · exact Or.inr rfl
  · rcases freeVars_fIsNumAlt hb n 70 71 z (by omega) (by omega) hnum with h | rfl
    · exact Or.inl h
    · omega

/-- Helper: close a bounded-variable free-variable check when a subformula has all free vars
in `block b ∪ S`. -/
lemma freeVars_fArithStruct {b z : ℕ} (hb : b ≤ 20) (hz : z ∈ (fArithStruct b).freeVars) :
    b ≤ z ∧ z ≤ b + 18 := by
  dsimp only [fArithStruct] at hz
  simp only [Formula.freeVars, Finset.mem_union] at hz
  rcases hz with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases freeVars_fInV (by omega) h with rfl | rfl <;> omega
  · rcases freeVars_fInV (by omega) h with rfl | rfl <;> omega
  · rcases freeVars_fDisjV (by omega) h with rfl | rfl <;> omega
  · rcases freeVars_fDisjV (by omega) h with rfl | rfl <;> omega
  · rcases freeVars_fDisjV (by omega) h with rfl | rfl <;> omega
  · rcases freeVars_fDisjV (by omega) h with rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    simp only [Formula.freeVars] at h
    rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h52⟩; · omega
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | h | rfl | rfl
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · omega
    · omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h52⟩; · omega
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | h | rfl | rfl
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · omega
    · omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    simp only [freeVars_fOr, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | h
    · omega
    · omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h51⟩; · omega
      rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h53⟩; · omega
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | rfl | rfl
    · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · omega
    · omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h52⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    simp only [freeVars_fImp, Finset.mem_union] at h
    rcases h with h | h | h
    · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h53⟩; · omega
      simp only [Formula.freeVars, Finset.mem_union] at h
      rcases h with h | h
      · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    simp only [freeVars_fImp, Formula.freeVars, freeVars_fEquiv, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | (rfl | rfl) | (rfl | rfl)
    · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · omega
    · omega
    · omega
    · omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h53⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    simp only [freeVars_fImp, freeVars_fOr, Formula.freeVars, freeVars_fEquiv, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | ((rfl | rfl) | (rfl | rfl)) | h
    · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · omega
    · omega
    · omega
    · omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h52⟩; · omega
      simp only [Formula.freeVars, Finset.mem_union] at h
      rcases h with h | h
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h53⟩; · omega
    simp only [freeVars_fImp, freeVars_fOr, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | (rfl | rfl) | h
    · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · omega
    · omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h52⟩; · omega
      rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h54⟩; · omega
      simp only [Formula.freeVars, Finset.mem_union] at h
      rcases h with h | h | h
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h53⟩; · omega
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | rfl | rfl
    · rcases freeVars_fMul hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · omega
    · omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h52⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    simp only [freeVars_fImp, Finset.mem_union] at h
    rcases h with h | h | h
    · rcases freeVars_fMul hb (by omega) (by omega) (by omega) h with h | rfl | rfl | rfl <;> omega
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h53⟩; · omega
      simp only [Formula.freeVars, Finset.mem_union] at h
      rcases h with h | h
      · rcases freeVars_fMul hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
      · rcases freeVars_fAdd hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    simp only [Formula.freeVars] at h
    rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
      h | rfl | rfl | rfl | rfl <;> omega

lemma freeVars_fEvalAxioms {b : ℕ} (hb : b ≤ 20) (c : Nat.Partrec.Code) :
    ∀ {z : ℕ}, z ∈ (fEvalAxioms b c).freeVars → b ≤ z ∧ z ≤ b + 18 := by
  induction c with
  | zero =>
    intro z h
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | h | h | rfl | rfl
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fIsNum hb h with h | rfl <;> omega
    · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
        h | rfl | rfl | rfl | rfl <;> omega
    · omega
    · omega
  | succ =>
    intro z h
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    simp only [freeVars_fImp, Finset.mem_union] at h
    rcases h with h | h | h | h
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fIsNum hb h with h | rfl <;> omega
    · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
        h | rfl | rfl | rfl | rfl <;> omega
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
  | left =>
    intro z h
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    simp only [freeVars_fImp, Finset.mem_union] at h
    rcases h with h | h | h | h
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fIsNum hb h with h | rfl <;> omega
    · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
        h | rfl | rfl | rfl | rfl <;> omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
      rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h56⟩; · omega
      simp only [Formula.freeVars, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h
      rcases h with h | rfl | rfl
      · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
      · omega
      · omega
  | right =>
    intro z h
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
    simp only [freeVars_fImp, Finset.mem_union] at h
    rcases h with h | h | h | h
    · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
    · rcases freeVars_fIsNum hb h with h | rfl <;> omega
    · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
        h | rfl | rfl | rfl | rfl <;> omega
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
      rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h56⟩; · omega
      simp only [Formula.freeVars, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h
      rcases h with h | rfl | rfl
      · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl <;> omega
      · omega
      · omega
  | pair f g ihf ihg =>
    intro z h
    simp only [fEvalAxioms, Formula.freeVars, Finset.mem_union] at h
    rcases h with h | hf | hg
    · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h63⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h64⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
      simp only [freeVars_fImp, Finset.mem_union] at h
      rcases h with h | h | h | h | h | h
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h56⟩; · omega
        simp only [Formula.freeVars, Finset.mem_union] at h
        rcases h with h | h | h
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
    · exact ihf hf
    · exact ihg hg
  | comp f g ihf ihg =>
    intro z h
    simp only [fEvalAxioms, Formula.freeVars, Finset.mem_union] at h
    rcases h with h | hf | hg
    · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h63⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h64⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
      simp only [freeVars_fImp, Finset.mem_union] at h
      rcases h with h | h | h | h | h | h
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
        simp only [Formula.freeVars, Finset.mem_union] at h
        rcases h with h | h
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
    · exact ihf hf
    · exact ihg hg
  | prec f g ihf ihg =>
    intro z h
    simp only [fEvalAxioms, Formula.freeVars, Finset.mem_union] at h
    rcases h with h | hf | hg
    · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h63⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h64⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
      simp only [freeVars_fImp, freeVars_fOr, Finset.mem_union] at h
      rcases h with h | h | h | h | h | h | h
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
        simp only [Formula.freeVars, Finset.mem_union] at h
        rcases h with h | h
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h56⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h57⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h58⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h59⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h60⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h61⟩; · omega
        simp only [Formula.freeVars, Finset.mem_union] at h
        rcases h with h | h | h | h | h | h | h
        · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
    · exact ihf hf
    · exact ihg hg
  | rfind' f ihf =>
    intro z h
    simp only [fEvalAxioms, Formula.freeVars, Finset.mem_union] at h
    rcases h with h | hf
    · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h65⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h54⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h62⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h63⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · omega
      rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · omega
      simp only [freeVars_fImp, freeVars_fOr, Finset.mem_union] at h
      rcases h with h | h | h | h | h | h
      · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fIsNum hb h with h | rfl <;> omega
      · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
          h | rfl | rfl | rfl | rfl <;> omega
      · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h56⟩; · omega
        simp only [Formula.freeVars, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at h
        rcases h with h | h | rfl | rfl
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
        · omega
        · omega
      · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h55⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h56⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h57⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h58⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h59⟩; · omega
        rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h60⟩; · omega
        simp only [Formula.freeVars, Finset.mem_union] at h
        rcases h with h | h | h | h | h | h
        · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fS hb (by omega) (by omega) h with h | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
        · rcases freeVars_fPair hb (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl <;> omega
        · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
            h | rfl | rfl | rfl | rfl <;> omega
    · exact ihf hf

lemma freeVars_fTarget {b z : ℕ} (hb : b ≤ 20) (c : Nat.Partrec.Code) (target : ℕ)
    (h : z ∈ (fTarget b c target).freeVars) : b ≤ z ∧ z ≤ b + 18 := by
  rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h62⟩; · omega
  rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h50⟩; · omega
  rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h51⟩; · omega
  simp only [Formula.freeVars, Finset.mem_union] at h
  rcases h with h | h | h | h
  · rcases freeVars_fIsNum hb h with h | rfl <;> omega
  · rcases freeVars_fIsNum hb h with h | rfl <;> omega
  · rcases freeVars_fIsNum hb h with h | rfl <;> omega
  · rcases freeVars_fEval hb (by omega) (by omega) (by omega) (by omega) h with
      h | rfl | rfl | rfl | rfl <;> omega

lemma freeVars_fWitness {b z : ℕ} (hb : b ≤ 20) (c : Nat.Partrec.Code) (target : ℕ)
    (h : z ∈ (fWitness b c target).freeVars) : b ≤ z ∧ z ≤ b + 18 := by
  simp only [fWitness, Formula.freeVars, Finset.mem_union] at h
  rcases h with h | h | h
  · exact freeVars_fArithStruct hb h
  · exact freeVars_fEvalAxioms hb c h
  · exact freeVars_fTarget hb c target h

lemma freeVars_fEmbeds {z : ℕ} (h : z ∈ fEmbeds.freeVars) :
    (0 ≤ z ∧ z ≤ 18) ∨ (20 ≤ z ∧ z ≤ 38) := by
  dsimp only [fEmbeds] at h
  simp only [Formula.freeVars, Finset.mem_erase, Finset.mem_union] at h
  rcases h with ⟨h40, h41, h42, h | h | h | h | h | h⟩
  · simp only [freeVars_fAll, freeVars_fImp, Formula.freeVars, Finset.mem_erase,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with ⟨h50, (ha | (rfl | rfl)) | (rfl | rfl) | (rfl | rfl)⟩
    · have := freeVars_fIsAtom (show (50 : ℕ) < 97 by omega) ha; omega
    · omega
    · omega
    · omega
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (by omega)
  · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
      rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · exact Or.inl (by omega)
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · exact Or.inr (by omega)
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h52⟩; · exact Or.inr (by omega)
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | h | rfl | rfl
    · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · omega
    · omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · exact Or.inl (by omega)
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · exact Or.inl (by omega)
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h52⟩; · exact Or.inr (by omega)
    simp only [freeVars_fImp, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | h | rfl | rfl
    · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · omega
    · omega
  · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h51⟩; · exact Or.inr (by omega)
    rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h52⟩; · exact Or.inr (by omega)
    simp only [Formula.freeVars, Finset.mem_union] at h
    rcases h with h | h
    · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases freeVars_fAdd (show (20 : ℕ) ≤ 20 by omega) (by omega) (by omega) (by omega) h with
        h | rfl | rfl | rfl <;> omega
  · rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h50⟩; · exact Or.inl (by omega)
    rcases freeVars_fAllInV (by omega) h with rfl | ⟨h, h51⟩; · exact Or.inr (by omega)
    simp only [freeVars_fImp, freeVars_fOr, freeVars_fEquiv, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with h | (rfl | rfl) | h
    · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
        rfl | rfl | rfl | rfl | rfl <;> omega
    · omega
    · exact Or.inl (by omega)
    · rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h52⟩; · exact Or.inl (by omega)
      rcases freeVars_fExInV (by omega) h with rfl | ⟨h, h53⟩; · exact Or.inr (by omega)
      simp only [Formula.freeVars, Finset.mem_union] at h
      rcases h with h | h | h
      · rcases freeVars_fS (show (0 : ℕ) ≤ 20 by omega) (by omega) (by omega) h with
          h | rfl | rfl <;> omega
      · rcases freeVars_fS (show (20 : ℕ) ≤ 20 by omega) (by omega) (by omega) h with
          h | rfl | rfl <;> omega
      · rcases freeVars_fRel2 (by omega) (by omega) (by omega) (by omega) (by omega) h with
          rfl | rfl | rfl | rfl | rfl <;> omega

lemma freeVars_fExBlock (b : ℕ) (φ : Formula) (z : ℕ) :
    z ∈ (fExBlock b φ).freeVars ↔ z ∈ φ.freeVars ∧ ¬ (b ≤ z ∧ z ≤ b + 18) := by
  dsimp only [fExBlock, List.range, List.range.loop, List.foldr, Formula.freeVars]
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hz⟩
    exact ⟨hz, by omega⟩
  · rintro ⟨hz, hnot⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hz⟩

lemma freeVars_fAllBlock (b : ℕ) (φ : Formula) (z : ℕ) :
    z ∈ (fAllBlock b φ).freeVars ↔ z ∈ φ.freeVars ∧ ¬ (b ≤ z ∧ z ≤ b + 18) := by
  simp only [fAllBlock, List.range, List.range.loop, List.foldr, freeVars_fAll, Finset.mem_erase]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hz⟩
    exact ⟨hz, by omega⟩
  · rintro ⟨hz, hnot⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hz⟩

lemma isSentence_sepSentence (c : Nat.Partrec.Code) : (sepSentence c).IsSentence := by
  rw [Formula.IsSentence, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [sepSentence, freeVars_fExBlock] at hz
  rcases hz with ⟨hconj, hnot0⟩
  simp only [Formula.freeVars, Finset.mem_union] at hconj
  rcases hconj with hw1 | hall2
  · exact hnot0 (freeVars_fWitness (by omega) c 0 hw1)
  · rw [freeVars_fAllBlock] at hall2
    rcases hall2 with ⟨himp, hnot20⟩
    simp only [freeVars_fImp, Finset.mem_union] at himp
    rcases himp with hw2 | hemb
    · exact hnot20 (freeVars_fWitness (by omega) c 1 hw2)
    · rcases freeVars_fEmbeds hemb with h0 | h20
      · exact hnot0 h0
      · exact hnot20 h20

end FreeVars

section CodeComputability

lemma primrec_nat_pair : Primrec₂ Nat.pair := by
  have heq : (fun p : ℕ × ℕ => Nat.pair p.1 p.2) =
      (fun p : ℕ × ℕ => if p.1 < p.2 then p.2 * p.2 + p.1 else p.1 * p.1 + p.1 + p.2) := by
    funext ⟨a, b⟩; rfl
  show Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
  rw [heq]
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd) Primrec.fst)
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst Primrec.fst) Primrec.fst)
      Primrec.snd)

def codeNeg (x : ℕ) : ℕ := Nat.pair 2 x
def codeConj (x y : ℕ) : ℕ := Nat.pair 3 (Nat.pair x y)
def codeEx (v x : ℕ) : ℕ := Nat.pair 4 (Nat.pair v x)
def codeImp (x y : ℕ) : ℕ := codeNeg (codeConj x (codeNeg y))
def codeAll (v x : ℕ) : ℕ := codeNeg (codeEx v (codeNeg x))
def codeAllInV (b v x : ℕ) : ℕ := codeAll v (codeImp (fInV b v).code x)
def codeExInV (b v x : ℕ) : ℕ := codeEx v (codeConj (fInV b v).code x)

lemma primrec_codeNeg : Primrec codeNeg :=
  primrec_nat_pair.comp (Primrec.const 2) Primrec.id

lemma primrec_codeConj : Primrec₂ codeConj :=
  primrec_nat_pair.comp (Primrec.const 3) (primrec_nat_pair.comp Primrec.fst Primrec.snd)

lemma primrec_codeEx : Primrec₂ codeEx :=
  primrec_nat_pair.comp (Primrec.const 4) (primrec_nat_pair.comp Primrec.fst Primrec.snd)

lemma primrec_codeImp : Primrec₂ codeImp :=
  primrec_codeNeg.comp
    (primrec_codeConj.comp Primrec.fst (primrec_codeNeg.comp Primrec.snd))

lemma primrec_codeAll (v : ℕ) : Primrec (codeAll v) :=
  primrec_codeNeg.comp
    (primrec_codeEx.comp (Primrec.const v) (primrec_codeNeg.comp Primrec.id))

lemma primrec_codeAllInV (b v : ℕ) : Primrec (codeAllInV b v) :=
  (primrec_codeAll v).comp (primrec_codeImp.comp (Primrec.const (fInV b v).code) Primrec.id)

lemma primrec_codeExInV (b v : ℕ) : Primrec (codeExInV b v) :=
  (primrec_codeEx.comp (Primrec.const v)
    (primrec_codeConj.comp (Primrec.const (fInV b v).code) Primrec.id))

lemma codeConj_eq (φ ψ : Formula) : (Formula.conj φ ψ).code = codeConj φ.code ψ.code := rfl
lemma codeEx_eq (v : ℕ) (φ : Formula) : (Formula.ex v φ).code = codeEx v φ.code := rfl
lemma codeImp_eq (φ ψ : Formula) : (fImp φ ψ).code = codeImp φ.code ψ.code := rfl
lemma codeAll_eq (v : ℕ) (φ : Formula) : (fAll v φ).code = codeAll v φ.code := rfl
lemma codeAllInV_eq (b v : ℕ) (φ : Formula) :
    (fAllInV b v φ).code = codeAllInV b v φ.code := rfl
lemma codeExInV_eq (b v : ℕ) (φ : Formula) :
    (fExInV b v φ).code = codeExInV b v φ.code := rfl

def numStateGen (c0 v70 v71 s0 s1 : ℕ) : ℕ → ℕ
  | 0 => c0
  | n + 1 =>
    Nat.pair
      (codeEx 71 (codeConj v71 (codeConj s0 (Nat.unpair (numStateGen c0 v70 v71 s0 s1 n)).2)))
      (codeEx 70 (codeConj v70 (codeConj s1 (Nat.unpair (numStateGen c0 v70 v71 s0 s1 n)).1)))

lemma primrec_numStateGen (c0 v70 v71 s0 s1 : ℕ) : Primrec (numStateGen c0 v70 v71 s0 s1) := by
  let step : Unit → ℕ × ℕ → ℕ := fun _ p =>
    Nat.pair
      (codeEx 71 (codeConj v71 (codeConj s0 (Nat.unpair p.2).2)))
      (codeEx 70 (codeConj v70 (codeConj s1 (Nat.unpair p.2).1)))
  have hstep : Primrec₂ step := by
    have hih : Primrec (fun p : Unit × (ℕ × ℕ) => Nat.unpair p.2.2) :=
      Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
    exact primrec_nat_pair.comp
      (primrec_codeEx.comp (Primrec.const 71)
        (primrec_codeConj.comp (Primrec.const v71)
          (primrec_codeConj.comp (Primrec.const s0) (Primrec.snd.comp hih))))
      (primrec_codeEx.comp (Primrec.const 70)
        (primrec_codeConj.comp (Primrec.const v70)
          (primrec_codeConj.comp (Primrec.const s1) (Primrec.fst.comp hih))))
  have hrec := Primrec.nat_rec (f := fun _ : Unit => c0) (g := step) (Primrec.const c0) hstep
  refine Primrec.of_eq (hrec.comp (Primrec.const ()) Primrec.id) fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => step () (n, x)) ih

def numState (b : ℕ) : ℕ → ℕ :=
  numStateGen (Nat.pair (fIsNumAlt b 70 71 0).code (fIsNumAlt b 71 70 0).code)
    (fInV b 70).code (fInV b 71).code (fS b 71 70).code (fS b 70 71).code

lemma numState_eq (b : ℕ) :
    ∀ n : ℕ, numState b n = Nat.pair (fIsNumAlt b 70 71 n).code (fIsNumAlt b 71 70 n).code
  | 0 => rfl
  | n + 1 => by
    change Nat.pair
      (codeEx 71 (codeConj (fInV b 71).code (codeConj (fS b 71 70).code
        (Nat.unpair (numState b n)).2)))
      (codeEx 70 (codeConj (fInV b 70).code (codeConj (fS b 70 71).code
        (Nat.unpair (numState b n)).1))) = _
    rw [numState_eq b n, Nat.unpair_pair]
    simp only [fIsNumAlt, codeExInV_eq, codeExInV, codeConj_eq]

lemma primrec_numState (b : ℕ) : Primrec (numState b) :=
  primrec_numStateGen _ _ _ _ _

lemma primrec_fIsNum_code (b x : ℕ) : Primrec (fun n : ℕ => (fIsNum b x n).code) := by
  have h : Primrec (fun n : ℕ =>
      codeEx 70 (codeConj (fEquiv 70 x).code (Nat.unpair (numState b n)).1)) :=
    primrec_codeEx.comp (Primrec.const 70)
      (primrec_codeConj.comp (Primrec.const (fEquiv 70 x).code)
        (Primrec.fst.comp (Primrec.unpair.comp (primrec_numState b))))
  refine Primrec.of_eq h fun n => ?_
  rw [numState_eq, Nat.unpair_pair]
  simp only [fIsNum, codeEx_eq, codeConj_eq]

def codeBinAxiom (b bodyCode n nf ng rf rg : ℕ) : ℕ :=
  codeConj
    (codeAllInV b 65 (codeAllInV b 54 (codeAllInV b 62 (codeAllInV b 63 (codeAllInV b 64
      (codeAllInV b 50 (codeAllInV b 51
        (codeImp (fS b 65 54).code
          (codeImp (fIsNum b 62 n).code
            (codeImp (fIsNum b 63 nf).code
              (codeImp (fIsNum b 64 ng).code bodyCode)))))))))))
    (codeConj rf rg)

def pairBodyCode (b : ℕ) : ℕ :=
  (fImp (fEval b 54 62 50 51)
    (fExInV b 55 (fExInV b 56
      (.conj (fEval b 65 63 50 55)
        (.conj (fEval b 65 64 50 56) (fPair b 55 56 51)))))).code

def compBodyCode (b : ℕ) : ℕ :=
  (fImp (fEval b 54 62 50 51)
    (fExInV b 55 (.conj (fEval b 65 64 50 55) (fEval b 65 63 55 51)))).code

def precBodyCode (b : ℕ) : ℕ :=
  (fImp (fEval b 54 62 50 51)
    (fOr
      (fExInV b 55 (.conj (fPair b 55 (b + 1) 50) (fEval b 65 63 55 51)))
      (fExInV b 55 (fExInV b 56 (fExInV b 57 (fExInV b 58
        (fExInV b 59 (fExInV b 60 (fExInV b 61
          (.conj (fS b 56 57)
            (.conj (fPair b 55 57 50)
              (.conj (fPair b 55 56 58)
                (.conj (fEval b 65 62 58 59)
                  (.conj (fPair b 56 59 60)
                    (.conj (fPair b 55 60 61)
                      (fEval b 65 64 61 51)))))))))))))))).code

def rfindBodyCode (b : ℕ) : ℕ :=
  (fImp (fEval b 54 62 50 51)
    (fOr
      (fExInV b 55 (fExInV b 56
        (.conj (fPair b 55 56 50)
          (.conj (fEval b 65 63 50 (b + 1)) (fEquiv 51 56)))))
      (fExInV b 55 (fExInV b 56 (fExInV b 57 (fExInV b 58
        (fExInV b 59 (fExInV b 60
          (.conj (fS b 56 57)
            (.conj (fPair b 55 56 50)
              (.conj (fS b 59 60)
                (.conj (fEval b 65 63 50 60)
                  (.conj (fPair b 55 57 58)
                    (fEval b 65 62 58 51)))))))))))))).code

def codeRfindAxiom (b n nf rf : ℕ) : ℕ :=
  codeConj
    (codeAllInV b 65 (codeAllInV b 54 (codeAllInV b 62 (codeAllInV b 63
      (codeAllInV b 50 (codeAllInV b 51
        (codeImp (fS b 65 54).code
          (codeImp (fIsNum b 62 n).code
            (codeImp (fIsNum b 63 nf).code (rfindBodyCode b))))))))))
    rf

lemma primrec_codeBinAxiom_comp {α : Type*} [Primcodable α] (b bodyCode : ℕ)
    {fn fnf fng frf frg : α → ℕ}
    (hn : Primrec fn) (hnf : Primrec fnf) (hng : Primrec fng)
    (hrf : Primrec frf) (hrg : Primrec frg) :
    Primrec (fun a => codeBinAxiom b bodyCode (fn a) (fnf a) (fng a) (frf a) (frg a)) := by
  dsimp only [codeBinAxiom]
  refine primrec_codeConj.comp ?_ (primrec_codeConj.comp hrf hrg)
  refine (primrec_codeAllInV b 65).comp ((primrec_codeAllInV b 54).comp
    ((primrec_codeAllInV b 62).comp ((primrec_codeAllInV b 63).comp
      ((primrec_codeAllInV b 64).comp ((primrec_codeAllInV b 50).comp
        ((primrec_codeAllInV b 51).comp ?_))))))
  refine primrec_codeImp.comp (Primrec.const (fS b 65 54).code) ?_
  refine primrec_codeImp.comp ((primrec_fIsNum_code b 62).comp hn) ?_
  refine primrec_codeImp.comp ((primrec_fIsNum_code b 63).comp hnf) ?_
  exact primrec_codeImp.comp ((primrec_fIsNum_code b 64).comp hng) (Primrec.const bodyCode)

lemma primrec_codeRfindAxiom_comp {α : Type*} [Primcodable α] (b : ℕ)
    {fn fnf frf : α → ℕ} (hn : Primrec fn) (hnf : Primrec fnf) (hrf : Primrec frf) :
    Primrec (fun a => codeRfindAxiom b (fn a) (fnf a) (frf a)) := by
  dsimp only [codeRfindAxiom]
  refine primrec_codeConj.comp ?_ hrf
  refine (primrec_codeAllInV b 65).comp ((primrec_codeAllInV b 54).comp
    ((primrec_codeAllInV b 62).comp ((primrec_codeAllInV b 63).comp
      ((primrec_codeAllInV b 50).comp ((primrec_codeAllInV b 51).comp ?_)))))
  refine primrec_codeImp.comp (Primrec.const (fS b 65 54).code) ?_
  refine primrec_codeImp.comp ((primrec_fIsNum_code b 62).comp hn) ?_
  exact primrec_codeImp.comp ((primrec_fIsNum_code b 63).comp hnf) (Primrec.const (rfindBodyCode b))

lemma primrec_fEvalAxioms_code (b : ℕ) :
    Primrec (fun n : ℕ => (fEvalAxioms b (Denumerable.ofNat Nat.Partrec.Code n)).code) := by
  let f : Unit → ℕ → ℕ :=
    fun _ n => (fEvalAxioms b (Denumerable.ofNat Nat.Partrec.Code n)).code
  let step : List ℕ → ℕ := fun L =>
    let n := L.length
    if n = 0 then (fEvalAxioms b .zero).code
    else if n = 1 then (fEvalAxioms b .succ).code
    else if n = 2 then (fEvalAxioms b .left).code
    else if n = 3 then (fEvalAxioms b .right).code
    else
      let q := (n - 4) / 4
      let r := (n - 4) % 4
      let nf := (Nat.unpair q).1
      let ng := (Nat.unpair q).2
      let rf := (L[nf]?).getD 0
      let rg := (L[ng]?).getD 0
      let rq := (L[q]?).getD 0
      if r = 0 then codeBinAxiom b (pairBodyCode b) n nf ng rf rg
      else if r = 1 then codeBinAxiom b (precBodyCode b) n nf ng rf rg
      else if r = 2 then codeBinAxiom b (compBodyCode b) n nf ng rf rg
      else codeRfindAxiom b n q rq
  have hstep : Primrec step := by
    have hlen : Primrec (fun L : List ℕ => L.length) := Primrec.list_length
    have hq : Primrec (fun L : List ℕ => (L.length - 4) / 4) :=
      Primrec.nat_div.comp (Primrec.nat_sub.comp hlen (Primrec.const 4)) (Primrec.const 4)
    have hr : Primrec (fun L : List ℕ => (L.length - 4) % 4) :=
      Primrec.nat_mod.comp (Primrec.nat_sub.comp hlen (Primrec.const 4)) (Primrec.const 4)
    have hnf : Primrec (fun L : List ℕ => (Nat.unpair ((L.length - 4) / 4)).1) :=
      Primrec.fst.comp (Primrec.unpair.comp hq)
    have hng : Primrec (fun L : List ℕ => (Nat.unpair ((L.length - 4) / 4)).2) :=
      Primrec.snd.comp (Primrec.unpair.comp hq)
    have hrf : Primrec (fun L : List ℕ => (L[(Nat.unpair ((L.length - 4) / 4)).1]?).getD 0) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hnf) (Primrec.const 0)
    have hrg : Primrec (fun L : List ℕ => (L[(Nat.unpair ((L.length - 4) / 4)).2]?).getD 0) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hng) (Primrec.const 0)
    have hrq : Primrec (fun L : List ℕ => (L[(L.length - 4) / 4]?).getD 0) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hq) (Primrec.const 0)
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const _) ?_
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const _) ?_
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 2)) (Primrec.const _) ?_
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 3)) (Primrec.const _) ?_
    refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
      (primrec_codeBinAxiom_comp b (pairBodyCode b) hlen hnf hng hrf hrg) ?_
    refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
      (primrec_codeBinAxiom_comp b (precBodyCode b) hlen hnf hng hrf hrg) ?_
    refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
      (primrec_codeBinAxiom_comp b (compBodyCode b) hlen hnf hng hrf hrg) ?_
    exact primrec_codeRfindAxiom_comp b hlen hq hrq
  have hg : Primrec₂ (fun (_ : Unit) (L : List ℕ) => some (step L)) :=
    Primrec.option_some.comp (hstep.comp Primrec.snd)
  have hstrong : Primrec₂ f := by
    refine Primrec.nat_strong_rec f hg fun _ n => ?_
    congr 1
    set L := List.map (f ()) (List.range n)
    have hLlen : L.length = n := by simp [L]
    have hLget : ∀ m < n, (L[m]?).getD 0 = f () m := by
      intro m hm
      simp [L, List.getElem?_eq_getElem (show m < (List.map (f ()) (List.range n)).length by
        simp [hm])]
    have hof_enc : ∀ d : Nat.Partrec.Code, Denumerable.ofNat Nat.Partrec.Code d.encodeCode = d := by
      intro d
      rw [← Nat.Partrec.Code.encodeCode_eq]
      exact Denumerable.ofNat_encode d
    have hc_enc : (Denumerable.ofNat Nat.Partrec.Code n).encodeCode = n := by
      rw [← Nat.Partrec.Code.encodeCode_eq]
      exact Denumerable.encode_ofNat (α := Nat.Partrec.Code) n
    dsimp only [step, f]
    rw [hLlen]
    cases hc : Denumerable.ofNat Nat.Partrec.Code n with
    | zero =>
      rw [hc] at hc_enc
      have hn : n = 0 := hc_enc.symm
      subst hn; simp
    | succ =>
      rw [hc] at hc_enc
      have hn : n = 1 := hc_enc.symm
      subst hn; simp
    | left =>
      rw [hc] at hc_enc
      have hn : n = 2 := hc_enc.symm
      subst hn; simp
    | right =>
      rw [hc] at hc_enc
      have hn : n = 3 := hc_enc.symm
      subst hn; simp
    | pair cf cg =>
      rw [hc] at hc_enc
      have hne : n = 2 * (2 * Nat.pair cf.encodeCode cg.encodeCode) + 4 := hc_enc.symm
      have hlt := Nat.Partrec.Code.encode_lt_pair cf cg
      rw [Nat.Partrec.Code.encodeCode_eq, hc_enc] at hlt
      have hq : (n - 4) / 4 = Nat.pair cf.encodeCode cg.encodeCode := by omega
      have hr : (n - 4) % 4 = 0 := by omega
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp only [h0, h1, h2, h3, hq, hr, Nat.unpair_pair, ↓reduceIte]
      rw [hLget cf.encodeCode hlt.1, hLget cg.encodeCode hlt.2]
      dsimp only [f]
      rw [hof_enc cf, hof_enc cg, ← hc_enc]
      simp only [fEvalAxioms, codeBinAxiom, pairBodyCode, codeConj_eq, codeAllInV_eq, codeImp_eq]
    | prec cf cg =>
      rw [hc] at hc_enc
      have hne : n = 2 * (2 * Nat.pair cf.encodeCode cg.encodeCode) + 1 + 4 := hc_enc.symm
      have hlt := Nat.Partrec.Code.encode_lt_prec cf cg
      rw [Nat.Partrec.Code.encodeCode_eq, hc_enc] at hlt
      have hq : (n - 4) / 4 = Nat.pair cf.encodeCode cg.encodeCode := by omega
      have hr : (n - 4) % 4 = 1 := by omega
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp only [h0, h1, h2, h3, hq, hr, Nat.unpair_pair, ↓reduceIte, Nat.reduceEqDiff]
      rw [hLget cf.encodeCode hlt.1, hLget cg.encodeCode hlt.2]
      dsimp only [f]
      rw [hof_enc cf, hof_enc cg, ← hc_enc]
      simp only [fEvalAxioms, codeBinAxiom, precBodyCode, codeConj_eq, codeAllInV_eq, codeImp_eq]
    | comp cf cg =>
      rw [hc] at hc_enc
      have hne : n = 2 * (2 * Nat.pair cf.encodeCode cg.encodeCode + 1) + 4 := hc_enc.symm
      have hlt := Nat.Partrec.Code.encode_lt_comp cf cg
      rw [Nat.Partrec.Code.encodeCode_eq, hc_enc] at hlt
      have hq : (n - 4) / 4 = Nat.pair cf.encodeCode cg.encodeCode := by omega
      have hr : (n - 4) % 4 = 2 := by omega
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp only [h0, h1, h2, h3, hq, hr, Nat.unpair_pair, ↓reduceIte, Nat.reduceEqDiff]
      rw [hLget cf.encodeCode hlt.1, hLget cg.encodeCode hlt.2]
      dsimp only [f]
      rw [hof_enc cf, hof_enc cg, ← hc_enc]
      simp only [fEvalAxioms, codeBinAxiom, compBodyCode, codeConj_eq, codeAllInV_eq, codeImp_eq]
    | rfind' cf =>
      rw [hc] at hc_enc
      have hne : n = 2 * (2 * cf.encodeCode + 1) + 1 + 4 := hc_enc.symm
      have hlt := Nat.Partrec.Code.encode_lt_rfind' cf
      rw [Nat.Partrec.Code.encodeCode_eq, hc_enc] at hlt
      have hq : (n - 4) / 4 = cf.encodeCode := by omega
      have hr : (n - 4) % 4 = 3 := by omega
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp only [h0, h1, h2, h3, hq, hr, ↓reduceIte, Nat.reduceEqDiff]
      rw [hLget cf.encodeCode hlt]
      dsimp only [f]
      rw [hof_enc cf, ← hc_enc]
      simp only [fEvalAxioms, codeRfindAxiom, rfindBodyCode, codeConj_eq, codeAllInV_eq, codeImp_eq]
  exact hstrong.comp (Primrec.const ()) Primrec.id

lemma primrec_fTarget_code (b target : ℕ) :
    Primrec (fun n : ℕ => (fTarget b (Denumerable.ofNat Nat.Partrec.Code n) target).code) := by
  have h : Primrec (fun n : ℕ =>
      codeExInV b 62 (codeExInV b 50 (codeExInV b 51
        (codeConj (fIsNum b 62 n).code
          (codeConj (fIsNum b 50 n).code
            (codeConj (fIsNum b 51 target).code (fEval b (b + 18) 62 50 51).code)))))) :=
    (primrec_codeExInV b 62).comp ((primrec_codeExInV b 50).comp ((primrec_codeExInV b 51).comp
      (primrec_codeConj.comp (primrec_fIsNum_code b 62)
        (primrec_codeConj.comp (primrec_fIsNum_code b 50)
          (Primrec.const (codeConj (fIsNum b 51 target).code
            (fEval b (b + 18) 62 50 51).code))))))
  refine Primrec.of_eq h fun n => ?_
  have hc : (Denumerable.ofNat Nat.Partrec.Code n).encodeCode = n := by
    rw [← Nat.Partrec.Code.encodeCode_eq]
    exact Denumerable.encode_ofNat (α := Nat.Partrec.Code) n
  dsimp only [fTarget]
  rw [hc]
  simp only [codeExInV_eq, codeConj_eq]

lemma primrec_fWitness_code (b target : ℕ) :
    Primrec (fun n : ℕ => (fWitness b (Denumerable.ofNat Nat.Partrec.Code n) target).code) := by
  have h : Primrec (fun n : ℕ =>
      codeConj (fArithStruct b).code
        (codeConj (fEvalAxioms b (Denumerable.ofNat Nat.Partrec.Code n)).code
          (fTarget b (Denumerable.ofNat Nat.Partrec.Code n) target).code)) :=
    primrec_codeConj.comp (Primrec.const _)
      (primrec_codeConj.comp (primrec_fEvalAxioms_code b) (primrec_fTarget_code b target))
  refine Primrec.of_eq h fun _ => ?_
  simp only [fWitness, codeConj_eq]

def codeExBlock (b : ℕ) (x : ℕ) : ℕ :=
  (List.range 19).foldr (fun i acc => codeEx (b + i) acc) x

def codeAllBlock (b : ℕ) (x : ℕ) : ℕ :=
  (List.range 19).foldr (fun i acc => codeAll (b + i) acc) x

lemma foldr_codeEx_eq (b : ℕ) (l : List ℕ) (φ : Formula) :
    (l.foldr (fun i acc => .ex (b + i) acc) φ).code =
      l.foldr (fun i acc => codeEx (b + i) acc) φ.code := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, codeEx_eq, ih]

lemma foldr_codeAll_eq (b : ℕ) (l : List ℕ) (φ : Formula) :
    (l.foldr (fun i acc => fAll (b + i) acc) φ).code =
      l.foldr (fun i acc => codeAll (b + i) acc) φ.code := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, codeAll_eq, ih]

lemma codeExBlock_eq (b : ℕ) (φ : Formula) :
    (fExBlock b φ).code = codeExBlock b φ.code :=
  foldr_codeEx_eq b (List.range 19) φ

lemma codeAllBlock_eq (b : ℕ) (φ : Formula) :
    (fAllBlock b φ).code = codeAllBlock b φ.code :=
  foldr_codeAll_eq b (List.range 19) φ

lemma primrec_foldr_codeEx (b : ℕ) (l : List ℕ) :
    Primrec (fun x => l.foldr (fun i acc => codeEx (b + i) acc) x) := by
  induction l with
  | nil => exact Primrec.id
  | cons a t ih => exact primrec_codeEx.comp (Primrec.const (b + a)) ih

lemma primrec_foldr_codeAll (b : ℕ) (l : List ℕ) :
    Primrec (fun x => l.foldr (fun i acc => codeAll (b + i) acc) x) := by
  induction l with
  | nil => exact Primrec.id
  | cons a t ih => exact (primrec_codeAll (b + a)).comp ih

lemma primrec_codeExBlock (b : ℕ) : Primrec (codeExBlock b) :=
  primrec_foldr_codeEx b (List.range 19)

lemma primrec_codeAllBlock (b : ℕ) : Primrec (codeAllBlock b) :=
  primrec_foldr_codeAll b (List.range 19)

lemma computable_sepSentence_code :
    Computable (fun c : Nat.Partrec.Code => (sepSentence c).code) := by
  have hnat : Primrec (fun n : ℕ =>
      codeExBlock 0
        (codeConj (fWitness 0 (Denumerable.ofNat Nat.Partrec.Code n) 0).code
          (codeAllBlock 20
            (codeImp (fWitness 20 (Denumerable.ofNat Nat.Partrec.Code n) 1).code
              fEmbeds.code)))) :=
    (primrec_codeExBlock 0).comp
      (primrec_codeConj.comp (primrec_fWitness_code 0 0)
        ((primrec_codeAllBlock 20).comp
          (primrec_codeImp.comp (primrec_fWitness_code 20 1) (Primrec.const fEmbeds.code))))
  have hcomp : Primrec (fun c : Nat.Partrec.Code =>
      codeExBlock 0
        (codeConj (fWitness 0 (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)) 0).code
          (codeAllBlock 20
            (codeImp (fWitness 20 (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)) 1).code
              fEmbeds.code)))) :=
    hnat.comp Primrec.encode
  refine (Primrec.of_eq hcomp fun c => ?_).to_comp
  rw [Denumerable.ofNat_encode]
  simp only [sepSentence, codeExBlock_eq, codeAllBlock_eq, codeConj_eq, codeImp_eq]

end CodeComputability

/-! ### Final Undecidability Theorems -/

/-- No model `(M, mem)` satisfying the five elementary set-theory axioms `IsSetModel` has a
decidable first-order covering-family theory. -/
theorem forall_not_hasDecidableCoveringTheory {M : Type*} (mem : M → M → Prop)
    (hM : IsSetModel M mem) : ¬ HasDecidableCoveringTheory M mem := by
  intro hdec
  rw [HasDecidableCoveringTheory, ComputablePred.computable_iff] at hdec
  rcases hdec with ⟨g, hg, hiff⟩
  refine not_computable_separator (fun c => sepSentence c ∈ CoveringTheory M mem)
    (fun c h0 => ⟨isSentence_sepSentence c, fun v => sepSentence_holds_of_zero hM c h0 v⟩)
    (fun c h1 hmem => sepSentence_not_holds_of_one hM c h1 (fun _ => emptyOf hM)
      (hmem.2 (fun _ => emptyOf hM))) ?_
  rw [ComputablePred.computable_iff]
  refine ⟨fun c => g (sepSentence c).code, hg.comp computable_sepSentence_code, ?_⟩
  funext c
  apply propext
  have hcode : (∃ φ : Formula, φ.code = (sepSentence c).code ∧ φ ∈ CoveringTheory M mem) ↔
      sepSentence c ∈ CoveringTheory M mem :=
    ⟨fun ⟨φ, hc, hm⟩ => formula_code_injective hc ▸ hm, fun hm => ⟨sepSentence c, rfl, hm⟩⟩
  have hg_eq := congrFun hiff (sepSentence c).code
  rw [← hcode, hg_eq]

/-- In particular, the first-order theory of the covering-family order on `ZFSet.{0}` is
undecidable. -/
theorem not_decidable_zfset : ¬ HasDecidableCoveringTheory ZFSet.{0} (· ∈ ·) :=
  forall_not_hasDecidableCoveringTheory (· ∈ ·) zfset_isSetModel

/-- No model in `Type 1` satisfying `IsSetModel` has a decidable covering-family theory. -/
theorem not_exists_decidable_setModel :
    ¬ ∃ (M : Type 1) (mem : M → M → Prop),
      IsSetModel M mem ∧ HasDecidableCoveringTheory M mem := by
  rintro ⟨M, mem, hM, hdec⟩
  exact forall_not_hasDecidableCoveringTheory mem hM hdec

end OMA.P_mo_254994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254994.main) :=
  OMA.P_mo_254994.not_exists_decidable_setModel
