import OMAStatements.S_mo_491229
import Mathlib.Data.ZMod.Defs
import Mathlib.ModelTheory.Skolem
import Mathlib.Tactic.FinCases

namespace Mo491229Proof

open FirstOrder Language Cardinal OMA.S_mo_491229

/-! ### 1. The coherent 3-fiber cyclic-orientation language, structure, and theory -/

/-- Relational language with a single 4-ary relation symbol. -/
def oriLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 4 => Unit
    | _ => Empty

lemma oriLang_card_le_aleph0 : oriLang.card ≤ Cardinal.aleph0 := by
  rw [Language.card, Language.Symbols, Cardinal.mk_sum, Cardinal.mk_sigma, Cardinal.mk_sigma]
  simp only [Cardinal.lift_id]
  have h1 : Cardinal.sum (fun i : ℕ => #(oriLang.Functions i)) = 0 := by
    simp [oriLang]
  have h2 : Cardinal.sum (fun i : ℕ => #(oriLang.Relations i)) ≤
      Cardinal.sum (fun _ : ℕ => (1 : Cardinal.{0})) := by
    refine Cardinal.sum_le_sum _ _ fun i => ?_
    match i with
    | 4 => simp [oriLang]
    | 0 | 1 | 2 | 3 | n + 5 => simp [oriLang]
  have h3 : Cardinal.sum (fun _ : ℕ => (1 : Cardinal.{0})) = Cardinal.aleph0 := by
    simp
  rw [h1, zero_add]
  exact h2.trans_eq h3

/-- Coherent cyclic-orientation relation on `α × Fin 3`: `(u, v)` and `(w, z)` lie in (possibly
distinct) fibers and both step by `+1` or both step by `+2` in `Fin 3`. -/
def OriRel {α : Type} (u v w z : α × Fin 3) : Prop :=
  u.1 = v.1 ∧ w.1 = z.1 ∧
    ((v.2 = u.2 + 1 ∧ z.2 = w.2 + 1) ∨ (v.2 = u.2 + 2 ∧ z.2 = w.2 + 2))

/-- Canonical `oriLang`-structure on `α × Fin 3`. -/
instance oriStructure (α : Type) : oriLang.Structure (α × Fin 3) where
  funMap f := f.elim
  RelMap {n} r xs :=
    match n, r with
    | 4, () => OriRel (xs 0) (xs 1) (xs 2) (xs 3)

lemma oriRel_diag {α : Type} {u v : α × Fin 3} :
    OriRel u v u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := by
  rcases u with ⟨ua, ui⟩
  rcases v with ⟨va, vi⟩
  unfold OriRel
  fin_cases ui <;> fin_cases vi <;> simp

/-- Shorthand for `OriRel` in an arbitrary `oriLang`-structure `M`. -/
def QRel (M : Type) [oriLang.Structure M] (u v w z : M) : Prop :=
  Structure.RelMap (L := oriLang) (n := 4) () ![u, v, w, z]

lemma qRel_prod {α : Type} (u v w z : α × Fin 3) :
    QRel (α × Fin 3) u v w z ↔ OriRel u v w z :=
  Iff.rfl

/-- Atomic 4-ary formula `Q(&a, &b, &c, &d)` in `oriLang`. -/
def qAtom {k : ℕ} (a b c d : Fin k) : oriLang.BoundedFormula Empty k :=
  Relations.boundedFormula (L := oriLang) (n := 4) () ![&a, &b, &c, &d]

lemma realize_qAtom {M : Type} [oriLang.Structure M] {k : ℕ} (a b c d : Fin k) (xs : Fin k → M) :
    (qAtom a b c d).Realize Empty.elim xs ↔ QRel M (xs a) (xs b) (xs c) (xs d) := by
  simp only [qAtom, Relations.boundedFormula, QRel]
  refine iff_of_eq (congrArg (Structure.RelMap (L := oriLang) (n := 4) ()) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- Complete theory of the countably infinite coherent 3-fiber structure `ℕ × Fin 3`. -/
def oriTheory : oriLang.Theory :=
  oriLang.completeTheory (ℕ × Fin 3)

lemma oriTheory_isComplete : oriTheory.IsComplete :=
  (Language.completeTheory.isMaximal oriLang (ℕ × Fin 3)).isComplete

lemma natProdFin3_card : #(ℕ × Fin 3) = Cardinal.aleph0 := by
  rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.mk_fin]
  simp

lemma natProdFin3_model : (ℕ × Fin 3) ⊨ oriTheory :=
  Language.model_completeTheory

/-! ### 2. Structural axioms, `ℵ₀`-categoricity, and arbitrary infinite bases -/

/-- Semantic structural laws characterizing infinite models of `oriTheory`. -/
structure OriAxioms (M : Type) [oriLang.Structure M] : Prop where
  support : ∀ u v w z : M, QRel M u v w z → QRel M u v u v ∧ QRel M w z w z
  irrefl : ∀ u : M, ¬ QRel M u u u u
  pair_symm : ∀ u v : M, QRel M u v u v → QRel M v u v u
  fib_trans : ∀ u v w : M, QRel M u v u v → QRel M v w v w → u = w ∨ QRel M u w u w
  symm : ∀ u v w z : M, QRel M u v w z → QRel M w z u v
  trans : ∀ u₁ v₁ u₂ v₂ u₃ v₃ : M,
    QRel M u₁ v₁ u₂ v₂ → QRel M u₂ v₂ u₃ v₃ → QRel M u₁ v₁ u₃ v₃
  flip : ∀ u v w z : M, QRel M u v w z → QRel M v u z w
  dichot : ∀ u₁ v₁ u₂ v₂ : M,
    QRel M u₁ v₁ u₁ v₁ → QRel M u₂ v₂ u₂ v₂ → QRel M u₁ v₁ u₂ v₂ ∨ QRel M u₁ v₁ v₂ u₂
  anti : ∀ u v : M, ¬ QRel M u v v u
  fiber3 : ∀ u : M, ∃ v w : M,
    QRel M u v v w ∧ QRel M v w w u ∧
      ∀ t : M, t = u ∨ QRel M u t u t → t = u ∨ t = v ∨ t = w
  many_fibers : ∀ m : ℕ, ∃ f : Fin m → M,
    ∀ i j : Fin m, i ≠ j → f i ≠ f j ∧ ¬ QRel M (f i) (f j) (f i) (f j)

lemma fin3_step_cases {a b : Fin 3} :
    (b = a + 1 ∨ b = a + 2) ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp

lemma fin3_add2_iff {a b : Fin 3} :
    b = a + 2 ↔ a = b + 1 := by
  fin_cases a <;> fin_cases b <;> simp

lemma fin3_not_both {a b : Fin 3} (h1 : b = a + 1) (h2 : b = a + 2) : False := by
  fin_cases a <;> fin_cases b <;> simp at h1 h2

lemma oriAxioms_prod (α : Type) [Infinite α] : OriAxioms (α × Fin 3) where
  support u v w z h := by
    rcases h with ⟨huv, hwz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨⟨huv, huv, Or.inl ⟨h1, h1⟩⟩, ⟨hwz, hwz, Or.inl ⟨h2, h2⟩⟩⟩
    · exact ⟨⟨huv, huv, Or.inr ⟨h1, h1⟩⟩, ⟨hwz, hwz, Or.inr ⟨h2, h2⟩⟩⟩
  irrefl u h := (oriRel_diag.mp h).2 rfl
  pair_symm u v h := by
    rw [qRel_prod, oriRel_diag] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩
  fib_trans u v w h1 h2 := by
    rw [qRel_prod, oriRel_diag] at h1 h2
    by_cases h : u.2 = w.2
    · exact Or.inl (Prod.ext (h1.1.trans h2.1) h)
    · exact Or.inr (oriRel_diag.mpr ⟨h1.1.trans h2.1, h⟩)
  symm u v w z h := by
    rcases h with ⟨huv, hwz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hwz, huv, Or.inl ⟨h2, h1⟩⟩
    · exact ⟨hwz, huv, Or.inr ⟨h2, h1⟩⟩
  trans u₁ v₁ u₂ v₂ u₃ v₃ h12 h23 := by
    rcases h12 with ⟨ha, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      rcases h23 with ⟨_, hc, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact ⟨ha, hc, Or.inl ⟨h1, h4⟩⟩
    · exact False.elim (fin3_not_both h2 h3)
    · exact False.elim (fin3_not_both h3 h2)
    · exact ⟨ha, hc, Or.inr ⟨h1, h4⟩⟩
  flip u v w z h := by
    rcases h with ⟨huv, hwz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨huv.symm, hwz.symm, Or.inr ⟨fin3_add2_iff.mpr h1, fin3_add2_iff.mpr h2⟩⟩
    · exact ⟨huv.symm, hwz.symm, Or.inl ⟨fin3_add2_iff.mp h1, fin3_add2_iff.mp h2⟩⟩
  dichot u₁ v₁ u₂ v₂ h1 h2 := by
    rw [qRel_prod, oriRel_diag] at h1 h2
    rcases fin3_step_cases.mpr h1.2 with ha | ha <;>
      rcases fin3_step_cases.mpr h2.2 with hb | hb
    · exact Or.inl ⟨h1.1, h2.1, Or.inl ⟨ha, hb⟩⟩
    · exact Or.inr ⟨h1.1, h2.1.symm, Or.inl ⟨ha, fin3_add2_iff.mp hb⟩⟩
    · exact Or.inr ⟨h1.1, h2.1.symm, Or.inr ⟨ha, fin3_add2_iff.mpr hb⟩⟩
    · exact Or.inl ⟨h1.1, h2.1, Or.inr ⟨ha, hb⟩⟩
  anti u v h := by
    rcases h with ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact fin3_not_both h1 (fin3_add2_iff.mpr h2)
    · exact fin3_not_both (fin3_add2_iff.mp h2) h1
  fiber3 u := by
    rcases u with ⟨ua, ui⟩
    refine ⟨(ua, ui + 1), (ua, ui + 2), ?_, ?_, ?_⟩
    · change OriRel (ua, ui) (ua, ui + 1) (ua, ui + 1) (ua, ui + 2)
      refine ⟨rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩
      fin_cases ui <;> rfl
    · change OriRel (ua, ui + 1) (ua, ui + 2) (ua, ui + 2) (ua, ui)
      refine ⟨rfl, rfl, Or.inl ⟨?_, ?_⟩⟩
      · fin_cases ui <;> rfl
      · fin_cases ui <;> rfl
    · rintro ⟨b, j⟩ (h | h)
      · exact Or.inl h
      · rw [qRel_prod, oriRel_diag] at h
        rcases h with ⟨hb, hj⟩
        dsimp only at hb hj
        subst hb
        rcases fin3_step_cases.mpr hj with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  many_fibers m := by
    obtain ⟨g, hg⟩ := Infinite.natEmbedding α
    refine ⟨fun i => (g i.1, 0), fun i j hij => ?_⟩
    have hne : g i.1 ≠ g j.1 := fun h => hij (Fin.ext (hg h))
    refine ⟨fun h => hne (congrArg Prod.fst h), fun h => hne (oriRel_diag.mp h).1⟩

/-- Helper turning universal quantifiers into an `oriLang.Sentence`. -/
def iterAll : ∀ k : ℕ, oriLang.BoundedFormula Empty k → oriLang.Sentence
  | 0, φ => φ
  | k + 1, φ => iterAll k (BoundedFormula.all φ)

lemma realize_iterAll {M : Type} [oriLang.Structure M] :
    ∀ (k : ℕ) (φ : oriLang.BoundedFormula Empty k),
      M ⊨ iterAll k φ ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    simp only [iterAll, Sentence.Realize, Formula.Realize]
    exact ⟨fun h xs => by
        rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → M) xs] at h,
      fun h => by
        rw [Subsingleton.elim (default : Empty → M) Empty.elim]
        exact h default⟩
  | k + 1, φ => by
    simp only [iterAll, realize_iterAll k, BoundedFormula.realize_all]
    exact ⟨fun h xs => by simpa [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last k)),
      fun h xs x => h (Fin.snoc xs x)⟩

/-- Helper turning existential quantifiers into an `oriLang.Sentence`. -/
def iterEx : ∀ k : ℕ, oriLang.BoundedFormula Empty k → oriLang.Sentence
  | 0, φ => φ
  | k + 1, φ => iterEx k (BoundedFormula.ex φ)

lemma realize_iterEx {M : Type} [oriLang.Structure M] :
    ∀ (k : ℕ) (φ : oriLang.BoundedFormula Empty k),
      M ⊨ iterEx k φ ↔ ∃ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    simp only [iterEx, Sentence.Realize, Formula.Realize]
    exact ⟨fun h => ⟨default, by rwa [Subsingleton.elim (default : Empty → M) Empty.elim] at h⟩,
      fun ⟨xs, h⟩ => by
        rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → M) xs]⟩
  | k + 1, φ => by
    simp only [iterEx, realize_iterEx k, BoundedFormula.realize_ex]
    exact ⟨fun ⟨xs, x, h⟩ => ⟨Fin.snoc xs x, h⟩,
      fun ⟨xs, h⟩ => ⟨Fin.init xs, xs (Fin.last k), by simpa [Fin.snoc_init_self] using h⟩⟩

/-- Every sentence holding in `M` holds in `N` when for every `σ`, `M ⊨ σ → N ⊨ σ`. Transfer of
`OriAxioms` along elementary equivalence / `completeTheory`. -/
lemma oriAxioms_of_sentences {M N : Type} [oriLang.Structure M] [oriLang.Structure N]
    (hMN : ∀ σ : oriLang.Sentence, M ⊨ σ → N ⊨ σ) (hM : OriAxioms M) : OriAxioms N := by
  have transferAll : ∀ (k : ℕ) (φ : oriLang.BoundedFormula Empty k),
      (∀ xs : Fin k → M, φ.Realize Empty.elim xs) →
      (∀ xs : Fin k → N, φ.Realize Empty.elim xs) := fun k φ h =>
    (realize_iterAll k φ).mp (hMN _ ((realize_iterAll k φ).mpr h))
  have transferEx : ∀ (k : ℕ) (φ : oriLang.BoundedFormula Empty k),
      (∃ xs : Fin k → M, φ.Realize Empty.elim xs) →
      (∃ xs : Fin k → N, φ.Realize Empty.elim xs) := fun k φ h =>
    (realize_iterEx k φ).mp (hMN _ ((realize_iterEx k φ).mpr h))
  refine
    { support := fun u v w z => ?_
      irrefl := fun u => ?_
      pair_symm := fun u v => ?_
      fib_trans := fun u v w => ?_
      symm := fun u v w z => ?_
      trans := fun u₁ v₁ u₂ v₂ u₃ v₃ => ?_
      flip := fun u v w z => ?_
      dichot := fun u₁ v₁ u₂ v₂ => ?_
      anti := fun u v => ?_
      fiber3 := fun u => ?_
      many_fibers := fun m => ?_ }
  · have h := transferAll 4 (qAtom 0 1 2 3 ⟹ (qAtom 0 1 0 1 ⊓ qAtom 2 3 2 3))
      (fun xs => by simpa [realize_qAtom] using hM.support (xs 0) (xs 1) (xs 2) (xs 3))
      ![u, v, w, z]
    simpa [realize_qAtom] using h
  · have h := transferAll 1 (∼ (qAtom 0 0 0 0))
      (fun xs => by simpa [realize_qAtom] using hM.irrefl (xs 0)) ![u]
    simpa [realize_qAtom] using h
  · have h := transferAll 2 (qAtom 0 1 0 1 ⟹ qAtom 1 0 1 0)
      (fun xs => by simpa [realize_qAtom] using hM.pair_symm (xs 0) (xs 1)) ![u, v]
    simpa [realize_qAtom] using h
  · have h := transferAll 3
      (qAtom 0 1 0 1 ⟹ (qAtom 1 2 1 2 ⟹ ((Term.bdEqual (&0) (&2)) ⊔ qAtom 0 2 0 2)))
      (fun xs => by simpa [realize_qAtom] using hM.fib_trans (xs 0) (xs 1) (xs 2)) ![u, v, w]
    simpa [realize_qAtom] using h
  · have h := transferAll 4 (qAtom 0 1 2 3 ⟹ qAtom 2 3 0 1)
      (fun xs => by simpa [realize_qAtom] using hM.symm (xs 0) (xs 1) (xs 2) (xs 3))
      ![u, v, w, z]
    simpa [realize_qAtom] using h
  · have h := transferAll 6 (qAtom 0 1 2 3 ⟹ (qAtom 2 3 4 5 ⟹ qAtom 0 1 4 5))
      (fun xs => by
        simpa [realize_qAtom] using hM.trans (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5))
      ![u₁, v₁, u₂, v₂, u₃, v₃]
    simpa [realize_qAtom] using h
  · have h := transferAll 4 (qAtom 0 1 2 3 ⟹ qAtom 1 0 3 2)
      (fun xs => by simpa [realize_qAtom] using hM.flip (xs 0) (xs 1) (xs 2) (xs 3))
      ![u, v, w, z]
    simpa [realize_qAtom] using h
  · have h := transferAll 4
      (qAtom 0 1 0 1 ⟹ (qAtom 2 3 2 3 ⟹ (qAtom 0 1 2 3 ⊔ qAtom 0 1 3 2)))
      (fun xs => by simpa [realize_qAtom] using hM.dichot (xs 0) (xs 1) (xs 2) (xs 3))
      ![u₁, v₁, u₂, v₂]
    simpa [realize_qAtom] using h
  · have h := transferAll 2 (∼ (qAtom 0 1 1 0))
      (fun xs => by simpa [realize_qAtom] using hM.anti (xs 0) (xs 1)) ![u, v]
    simpa [realize_qAtom] using h
  · let body : oriLang.BoundedFormula Empty 4 :=
      ((Term.bdEqual (Term.var (Sum.inr 3)) (&0)) ⊔ qAtom 0 3 0 3) ⟹
        ((Term.bdEqual (Term.var (Sum.inr 3)) (&0)) ⊔
          ((Term.bdEqual (Term.var (Sum.inr 3)) (&1)) ⊔ (Term.bdEqual (Term.var (Sum.inr 3)) (&2))))
    let φ : oriLang.BoundedFormula Empty 1 :=
      BoundedFormula.ex (BoundedFormula.ex
        (qAtom 0 1 1 2 ⊓ (qAtom 1 2 2 0 ⊓ BoundedFormula.all body)))
    have h := transferAll 1 φ
      (fun xs => by
        obtain ⟨v, w, h1, h2, h3⟩ := hM.fiber3 (xs 0)
        simp only [φ, body, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
          BoundedFormula.realize_all,
          BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          realize_qAtom, Term.realize_var, Sum.elim_inr]
        refine ⟨v, w, by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2, fun t ht => ?_⟩
        simpa [Fin.snoc] using h3 t (by simpa [Fin.snoc] using ht))
      ![u]
    simp only [φ, body, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, realize_qAtom, Term.realize_var, Sum.elim_inr] at h
    rcases h with ⟨v, w, h1, h2, h3⟩
    refine ⟨v, w, by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2, fun t ht => ?_⟩
    simpa [Fin.snoc] using h3 t (by simpa [Fin.snoc] using ht)
  · let pairs : List (Fin m × Fin m) :=
      (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter (fun j => i != j)).map fun j => (i, j)
    let stepF : Fin m × Fin m → oriLang.BoundedFormula Empty m → oriLang.BoundedFormula Empty m :=
      fun p acc => ((∼ (Term.bdEqual (&p.1) (&p.2))) ⊓ (∼ (qAtom p.1 p.2 p.1 p.2))) ⊓ acc
    have hfold : ∀ {A : Type} [oriLang.Structure A] (xs : Fin m → A) (ls : List (Fin m × Fin m)),
        (ls.foldr stepF ⊤).Realize Empty.elim xs ↔
          ∀ p ∈ ls, xs p.1 ≠ xs p.2 ∧ ¬ QRel A (xs p.1) (xs p.2) (xs p.1) (xs p.2) := by
      intro A _ xs ls
      induction ls with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons, stepF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, realize_qAtom, List.mem_cons, forall_eq_or_imp]
        exact and_congr_right fun _ => ih
    let ψ : oriLang.BoundedFormula Empty m := pairs.foldr stepF ⊤
    have hψ : ∀ {A : Type} [oriLang.Structure A] (xs : Fin m → A),
        ψ.Realize Empty.elim xs ↔
          ∀ p ∈ pairs, xs p.1 ≠ xs p.2 ∧ ¬ QRel A (xs p.1) (xs p.2) (xs p.1) (xs p.2) :=
      fun xs => hfold xs pairs
    have hmem : ∀ i j : Fin m, i ≠ j → (i, j) ∈ pairs := by
      intro i j hij
      simp [pairs, List.mem_finRange, hij]
    obtain ⟨f, hf⟩ := transferEx m ψ (by
      obtain ⟨g, hg⟩ := hM.many_fibers m
      exact ⟨g, (hψ g).mpr fun p hp => by
        simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          bne_iff_ne] at hp
        rcases hp with ⟨i, _, j, ⟨_, hij⟩, rfl⟩
        exact hg i j hij⟩)
    exact ⟨f, fun i j hij => (hψ f).mp hf (i, j) (hmem i j hij)⟩

/-- Any countably infinite structure satisfying `OriAxioms` is isomorphic to `ℕ × Fin 3`. -/
lemma iso_natProdFin3_of_oriAxioms (M : Type) [oriLang.Structure M]
    (hAx : OriAxioms M) (hCard : #M = Cardinal.aleph0) :
    Nonempty ((ℕ × Fin 3) ≃[oriLang] M) := by
  let fibSetoid : Setoid M :=
    { r := fun u v => u = v ∨ QRel M u v u v
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := fun h => h.elim (fun e => Or.inl e.symm) (fun q => Or.inr (hAx.pair_symm _ _ q))
          trans := by
            rintro u v w (rfl | h1) (rfl | h2)
            · exact Or.inl rfl
            · exact Or.inr h2
            · exact Or.inr h1
            · exact hAx.fib_trans u v w h1 h2 } }
  let B := Quotient fibSetoid
  have hCountM : Countable M := Cardinal.mk_le_aleph0_iff.mp hCard.le
  have hCountB : Countable B := Quotient.countable
  have hInfB : Infinite B := by
    rw [← not_finite_iff_infinite]
    intro hFin
    cases nonempty_fintype B with
    | intro inst =>
      obtain ⟨f, hf⟩ := hAx.many_fibers (Fintype.card B + 1)
      have hInj : Function.Injective (fun i => Quotient.mk fibSetoid (f i)) := by
        intro i j hij
        by_contra hne
        rcases Quotient.exact hij with h1 | h2
        · exact (hf i j hne).1 h1
        · exact (hf i j hne).2 h2
      have hle := Fintype.card_le_of_injective _ hInj
      rw [Fintype.card_fin] at hle
      exact Nat.not_succ_le_self (Fintype.card B) hle
  have hCardB : #B = Cardinal.aleph0 :=
    le_antisymm (Cardinal.mk_le_aleph0) (Cardinal.aleph0_le_mk B)
  obtain ⟨eB⟩ : Nonempty (ℕ ≃ B) := Cardinal.eq.mp (Cardinal.mk_nat.trans hCardB.symm)
  have hNeM : Nonempty M :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hCard]; exact Cardinal.aleph0_ne_zero)
  let u₀ : M := Classical.arbitrary M
  let v₀ : M := Classical.choose (hAx.fiber3 u₀)
  have hv₀ : QRel M u₀ v₀ u₀ v₀ := by
    obtain ⟨w₀, h1, _, _⟩ := Classical.choose_spec (hAx.fiber3 u₀)
    exact (hAx.support _ _ _ _ h1).1
  let Pos : M → M → Prop := fun x y => QRel M u₀ v₀ x y
  have pos_ne : ∀ {x y : M}, Pos x y → x ≠ y := by
    rintro x _ h rfl
    exact hAx.irrefl x (hAx.support _ _ _ _ h).2
  have pos_fib : ∀ {x y : M}, Pos x y → fibSetoid.r x y := fun h =>
    Or.inr (hAx.support _ _ _ _ h).2
  have oriented_triple : ∀ c₀ : M, ∃ p₁ p₂ : M,
      Pos c₀ p₁ ∧ Pos p₁ p₂ ∧ Pos p₂ c₀ ∧
        ∀ t : M, fibSetoid.r c₀ t → t = c₀ ∨ t = p₁ ∨ t = p₂ := by
    intro c₀
    obtain ⟨c₁, c₂, h012, h120, hall⟩ := hAx.fiber3 c₀
    have h01 : QRel M c₀ c₁ c₀ c₁ := (hAx.support _ _ _ _ h012).1
    rcases hAx.dichot u₀ v₀ c₀ c₁ hv₀ h01 with hp01 | hp10
    · have hp12 : Pos c₁ c₂ := hAx.trans _ _ _ _ _ _ hp01 h012
      have hp20 : Pos c₂ c₀ := hAx.trans _ _ _ _ _ _ hp12 h120
      exact ⟨c₁, c₂, hp01, hp12, hp20,
        fun t ht => hall t (ht.elim (fun e => Or.inl e.symm) Or.inr)⟩
    · have h1021 : QRel M c₁ c₀ c₂ c₁ := hAx.flip _ _ _ _ h012
      have h2102 : QRel M c₂ c₁ c₀ c₂ := hAx.flip _ _ _ _ h120
      have hp21 : Pos c₂ c₁ := hAx.trans _ _ _ _ _ _ hp10 h1021
      have hp02 : Pos c₀ c₂ := hAx.trans _ _ _ _ _ _ hp21 h2102
      refine ⟨c₂, c₁, hp02, hp21, hp10, fun t ht => ?_⟩
      rcases hall t (ht.elim (fun e => Or.inl e.symm) Or.inr) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  let c₀ : ℕ → M := fun a => Quotient.out (eB a)
  let p₁ : ℕ → M := fun a => Classical.choose (oriented_triple (c₀ a))
  let p₂ : ℕ → M := fun a => Classical.choose (Classical.choose_spec (oriented_triple (c₀ a)))
  have hSpec : ∀ a : ℕ,
      Pos (c₀ a) (p₁ a) ∧ Pos (p₁ a) (p₂ a) ∧ Pos (p₂ a) (c₀ a) ∧
        ∀ t : M, fibSetoid.r (c₀ a) t → t = c₀ a ∨ t = p₁ a ∨ t = p₂ a :=
    fun a => Classical.choose_spec (Classical.choose_spec (oriented_triple (c₀ a)))
  let Φ : ℕ × Fin 3 → M := fun ⟨a, i⟩ =>
    match i with
    | 0 => c₀ a
    | 1 => p₁ a
    | 2 => p₂ a
  have hPosStep : ∀ (a : ℕ) (i : Fin 3), Pos (Φ (a, i)) (Φ (a, i + 1)) := by
    intro a i
    rcases hSpec a with ⟨h01, h12, h20, _⟩
    fin_cases i
    · exact h01
    · exact h12
    · exact h20
  have hQuot : ∀ (a : ℕ) (i : Fin 3), Quotient.mk fibSetoid (Φ (a, i)) = eB a := by
    intro a i
    rcases hSpec a with ⟨h01, _, h20, _⟩
    have hc : Quotient.mk fibSetoid (c₀ a) = eB a := Quotient.out_eq (eB a)
    fin_cases i
    · exact hc
    · exact (Quotient.sound (pos_fib h01)).symm.trans hc
    · exact (Quotient.sound (pos_fib h20)).trans hc
  have hInj : Function.Injective Φ := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hij
    have hab : a = b := eB.injective ((hQuot a i).symm.trans ((congrArg _ hij).trans (hQuot b j)))
    subst hab
    rcases hSpec a with ⟨h01, h12, h20, _⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (pos_ne h01 hij)
    · exact False.elim (pos_ne h20 hij.symm)
    · exact False.elim (pos_ne h01 hij.symm)
    · rfl
    · exact False.elim (pos_ne h12 hij)
    · exact False.elim (pos_ne h20 hij)
    · exact False.elim (pos_ne h12 hij.symm)
    · rfl
  have hSurj : Function.Surjective Φ := by
    intro t
    let a : ℕ := eB.symm (Quotient.mk fibSetoid t)
    have hrel : fibSetoid.r (c₀ a) t :=
      Quotient.exact ((Quotient.out_eq (eB a)).trans (eB.apply_symm_apply _))
    rcases (hSpec a).2.2.2 t hrel with ht | ht | ht
    · exact ⟨(a, 0), ht.symm⟩
    · exact ⟨(a, 1), ht.symm⟩
    · exact ⟨(a, 2), ht.symm⟩
  have hQ : ∀ p q r s : ℕ × Fin 3,
      QRel M (Φ p) (Φ q) (Φ r) (Φ s) ↔ OriRel p q r s := by
    intro p q r s
    constructor
    · intro h
      obtain ⟨hpq, hrs⟩ := hAx.support _ _ _ _ h
      have hne1 : p ≠ q := fun e => by subst e; exact hAx.irrefl _ hpq
      have hne2 : r ≠ s := fun e => by subst e; exact hAx.irrefl _ hrs
      have hf1 : p.1 = q.1 := eB.injective
        ((hQuot p.1 p.2).symm.trans ((Quotient.sound (Or.inr hpq)).trans (hQuot q.1 q.2)))
      have hf2 : r.1 = s.1 := eB.injective
        ((hQuot r.1 r.2).symm.trans ((Quotient.sound (Or.inr hrs)).trans (hQuot s.1 s.2)))
      have hi1 : p.2 ≠ q.2 := fun e => hne1 (Prod.ext hf1 e)
      have hi2 : r.2 ≠ s.2 := fun e => hne2 (Prod.ext hf2 e)
      refine ⟨hf1, hf2, ?_⟩
      rcases fin3_step_cases.mpr hi1 with ha | ha <;>
        rcases fin3_step_cases.mpr hi2 with hb | hb
      · exact Or.inl ⟨ha, hb⟩
      · exfalso
        have hpPos : Pos (Φ p) (Φ q) := by
          cases p; cases q; simp only at hf1 ha; subst hf1 ha; exact hPosStep _ _
        have hsPos : Pos (Φ s) (Φ r) := by
          have hb' := fin3_add2_iff.mp hb
          cases r; cases s; simp only at hf2 hb'; subst hf2 hb'; exact hPosStep _ _
        have h1 : QRel M (Φ r) (Φ s) (Φ s) (Φ r) :=
          hAx.trans _ _ _ _ _ _ (hAx.symm _ _ _ _ h)
            (hAx.trans _ _ _ _ _ _ (hAx.symm _ _ _ _ hpPos) hsPos)
        exact hAx.anti _ _ h1
      · exfalso
        have hqPos : Pos (Φ q) (Φ p) := by
          have ha' := fin3_add2_iff.mp ha
          cases p; cases q; simp only at hf1 ha'; subst hf1 ha'; exact hPosStep _ _
        have hrPos : Pos (Φ r) (Φ s) := by
          cases r; cases s; simp only at hf2 hb; subst hf2 hb; exact hPosStep _ _
        have h1 : QRel M (Φ p) (Φ q) (Φ q) (Φ p) :=
          hAx.trans _ _ _ _ _ _ h (hAx.trans _ _ _ _ _ _ (hAx.symm _ _ _ _ hrPos) hqPos)
        exact hAx.anti _ _ h1
      · exact Or.inr ⟨ha, hb⟩
    · rintro ⟨hf1, hf2, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · have hpPos : Pos (Φ p) (Φ q) := by
          cases p; cases q; simp only at hf1 ha; subst hf1 ha; exact hPosStep _ _
        have hrPos : Pos (Φ r) (Φ s) := by
          cases r; cases s; simp only at hf2 hb; subst hf2 hb; exact hPosStep _ _
        exact hAx.trans _ _ _ _ _ _ (hAx.symm _ _ _ _ hpPos) hrPos
      · have hqPos : Pos (Φ q) (Φ p) := by
          have ha' := fin3_add2_iff.mp ha
          cases p; cases q; simp only at hf1 ha'; subst hf1 ha'; exact hPosStep _ _
        have hsPos : Pos (Φ s) (Φ r) := by
          have hb' := fin3_add2_iff.mp hb
          cases r; cases s; simp only at hf2 hb'; subst hf2 hb'; exact hPosStep _ _
        exact hAx.flip _ _ _ _ (hAx.trans _ _ _ _ _ _ (hAx.symm _ _ _ _ hqPos) hsPos)
  refine ⟨{ Equiv.ofBijective Φ ⟨hInj, hSurj⟩ with
    map_fun' := fun f => f.elim
    map_rel' := fun {n} r xs => by
      match n, r with
      | 4, () =>
        have heq : (fun i : Fin 4 => Φ (xs i)) = ![Φ (xs 0), Φ (xs 1), Φ (xs 2), Φ (xs 3)] := by
          ext i; fin_cases i <;> rfl
        change Structure.RelMap (L := oriLang) (n := 4) () (fun i => Φ (xs i)) ↔
          OriRel (xs 0) (xs 1) (xs 2) (xs 3)
        rw [heq]
        exact hQ (xs 0) (xs 1) (xs 2) (xs 3) }⟩

lemma oriTheory_isAleph0Categorical : IsAleph0Categorical oriTheory := by
  refine ⟨oriLang_card_le_aleph0, oriTheory_isComplete,
    ⟨ℕ × Fin 3, oriStructure ℕ, natProdFin3_model, natProdFin3_card⟩, ?_⟩
  intro M N _ _ hM hN hCM hCN
  have hAxM : OriAxioms M :=
    oriAxioms_of_sentences (fun σ hσ => hM.realize_of_mem σ hσ) (oriAxioms_prod ℕ)
  have hAxN : OriAxioms N :=
    oriAxioms_of_sentences (fun σ hσ => hN.realize_of_mem σ hσ) (oriAxioms_prod ℕ)
  obtain ⟨eM⟩ := iso_natProdFin3_of_oriAxioms M hAxM hCM
  obtain ⟨eN⟩ := iso_natProdFin3_of_oriAxioms N hAxN hCN
  exact ⟨eN.comp eM.symm⟩

/-- For every infinite type `α`, `α × Fin 3` is a model of `oriTheory`. -/
lemma prod_model_oriTheory (α : Type) [Infinite α] : (α × Fin 3) ⊨ oriTheory := by
  obtain ⟨S, _, hSCard⟩ :=
    exists_elementarySubstructure_card_eq oriLang (∅ : Set (α × Fin 3)) Cardinal.aleph0
      le_rfl (by simp) (by simpa using oriLang_card_le_aleph0)
      (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact Cardinal.aleph0_le_mk (α × Fin 3))
  rw [Cardinal.lift_id, Cardinal.lift_id] at hSCard
  have hElem : ∀ σ : oriLang.Sentence, (α × Fin 3) ⊨ σ ↔ ↥S ⊨ σ :=
    fun σ => (S.subtype.map_sentence σ).symm
  have hAxS : OriAxioms ↥S :=
    oriAxioms_of_sentences (fun σ h => (hElem σ).mp h) (oriAxioms_prod α)
  obtain ⟨eS⟩ := iso_natProdFin3_of_oriAxioms ↥S hAxS hSCard
  rw [Theory.model_iff]
  intro σ hσ
  have hNat : (ℕ × Fin 3) ⊨ σ := hσ
  have hS : ↥S ⊨ σ := by
    simp only [Sentence.Realize, Formula.Realize] at hNat ⊢
    exact (StrongHomClass.realize_boundedFormula eS σ (v := _) (xs := _)).mpr hNat
      |> fun h => by
        rwa [Subsingleton.elim (eS ∘ _) _, Subsingleton.elim (eS ∘ _) _] at h
  exact (hElem σ).mpr hS

/-! ### 3. Exact computation `gaifmanInvariant oriTheory = 1` -/

lemma definable_empty_image_equiv {L : Language.{0, 0}} {M N : Type}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {n : ℕ} {S : Set (Fin n → M)}
    (hS : (∅ : Set M).Definable L S) :
    (∅ : Set N).Definable L { v : Fin n → N | (e.symm ∘ v) ∈ S } := by
  rw [Set.definable_iff_exists_formula_sum] at hS ⊢
  rcases hS with ⟨φ, rfl⟩
  let r : ↥(∅ : Set M) ⊕ Fin n → ↥(∅ : Set N) ⊕ Fin n :=
    Sum.map (fun a => False.elim a.2) id
  refine ⟨φ.relabel r, ?_⟩
  ext v
  have h1 : (φ.relabel r).Realize (Sum.elim Subtype.val v) ↔
      φ.Realize (Sum.elim Subtype.val v ∘ r) := Formula.realize_relabel
  have hfun : Sum.elim Subtype.val v ∘ r = e ∘ Sum.elim Subtype.val (e.symm ∘ v) := by
    ext x
    cases x with
    | inl a => exact False.elim a.2
    | inr i => simp [r]
  exact (h1.trans (by rw [hfun]; exact StrongHomClass.realize_formula e φ)).symm

lemma definable_empty_preserved {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (e : M ≃[L] M) {n : ℕ} {S : Set (Fin n → M)} (hS : (∅ : Set M).Definable L S)
    (v : Fin n → M) : (e ∘ v) ∈ S ↔ v ∈ S := by
  rw [Set.definable_iff_exists_formula_sum] at hS
  rcases hS with ⟨φ, rfl⟩
  change φ.Realize (Sum.elim Subtype.val (e ∘ v)) ↔ φ.Realize (Sum.elim Subtype.val v)
  have h : φ.Realize (e ∘ Sum.elim Subtype.val v) ↔
      φ.Realize (Sum.elim Subtype.val v) := StrongHomClass.realize_formula e φ
  refine (iff_of_eq (congrArg φ.Realize (funext fun x => ?_))).trans h
  cases x with
  | inl a => exact False.elim a.2
  | inr i => rfl

def tupleEquiv_of_langEquiv {L : Language.{0, 0}} {M N : Type}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {ι : Type}
    (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n) :
    @Language.Equiv (formulaTupleLanguage φs) M N
      (formulaTupleStructure M φs) (formulaTupleStructure N φs) :=
  let strM : (formulaTupleLanguage φs).Structure M := formulaTupleStructure M φs
  let strN : (formulaTupleLanguage φs).Structure N := formulaTupleStructure N φs
  @Language.Equiv.mk (formulaTupleLanguage φs) M N strM strN e.toEquiv
    (fun f => f.elim)
    (fun r xs => by
      change (φs r.1).2.Realize Empty.elim ((e ∘ xs) ∘ Fin.cast r.2) ↔
        (φs r.1).2.Realize Empty.elim (xs ∘ Fin.cast r.2)
      have h := StrongHomClass.realize_boundedFormula e (φs r.1).2
        (v := Empty.elim) (xs := xs ∘ Fin.cast r.2)
      have hv : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun x => x.elim
      rw [hv] at h
      exact h)

def gaifmanGraph_iso_of_langEquiv {L : Language.{0, 0}} {M N : Type}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {ι : Type}
    (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n) :
    gaifmanGraph M φs ≃g gaifmanGraph N φs where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [gaifmanGraph]
    refine and_congr e.injective.ne_iff ⟨?_, ?_⟩
    · rintro ⟨i, c, hc, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩
      refine ⟨i, e.symm ∘ c, ?_, ⟨ja, by change e.symm (c ja) = a; rw [hja]; exact e.left_inv a⟩,
        ⟨jb, by change e.symm (c jb) = b; rw [hjb]; exact e.left_inv b⟩⟩
      have h := StrongHomClass.realize_boundedFormula e.symm (φs i).2 (v := Empty.elim) (xs := c)
      have hv : (e.symm ∘ Empty.elim : Empty → M) = Empty.elim := funext fun x => x.elim
      rw [hv] at h
      exact h.mpr hc
    · rintro ⟨i, c, hc, ⟨ja, rfl⟩, ⟨jb, rfl⟩⟩
      refine ⟨i, e ∘ c, ?_, ⟨ja, rfl⟩, ⟨jb, rfl⟩⟩
      have h := StrongHomClass.realize_boundedFormula e (φs i).2 (v := Empty.elim) (xs := c)
      have hv : (e ∘ Empty.elim : Empty → N) = Empty.elim := funext fun x => x.elim
      rw [hv] at h
      exact h.mpr hc

lemma modelGaifmanInvariant_le_of_equiv {L : Language.{0, 0}} {M N : Type}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    modelGaifmanInvariant (L := L) M ≤ modelGaifmanInvariant (L := L) N := by
  refine iSup_le fun ι => iSup_le fun hι => iSup_le fun φs => iSup_le fun hSame => ?_
  have hSameN : SameDefinableRelations N φs := by
    intro n S
    let _ : (formulaTupleLanguage φs).Structure M := formulaTupleStructure M φs
    let _ : (formulaTupleLanguage φs).Structure N := formulaTupleStructure N φs
    let eT : M ≃[formulaTupleLanguage φs] N := tupleEquiv_of_langEquiv e φs
    constructor
    · intro hS
      have hM := (hSame n _).mp (definable_empty_image_equiv e.symm hS)
      have hN := definable_empty_image_equiv eT hM
      have heq : { v : Fin n → N | (eT.symm ∘ v) ∈ { w : Fin n → M | (e.symm.symm ∘ w) ∈ S } } =
          S := by
        ext v
        change (e.symm.symm ∘ (e.symm ∘ v)) ∈ S ↔ v ∈ S
        have hcomp : e.symm.symm ∘ (e.symm ∘ v) = v := funext fun i => e.apply_symm_apply (v i)
        rw [hcomp]
      rwa [heq] at hN
    · intro hS
      have hM := (hSame n _).mpr (definable_empty_image_equiv eT.symm hS)
      have hN := definable_empty_image_equiv e hM
      have heq : { v : Fin n → N | (e.symm ∘ v) ∈ { w : Fin n → M | (eT.symm.symm ∘ w) ∈ S } } =
          S := by
        ext v
        change (e ∘ (e.symm ∘ v)) ∈ S ↔ v ∈ S
        have hcomp : e ∘ (e.symm ∘ v) = v := funext fun i => e.apply_symm_apply (v i)
        rw [hcomp]
      rwa [heq] at hN
  have hDiam : (gaifmanGraph M φs).ediam = (gaifmanGraph N φs).ediam := by
    let fIso : gaifmanGraph M φs ≃g gaifmanGraph N φs := gaifmanGraph_iso_of_langEquiv e φs
    simp only [SimpleGraph.ediam_def]
    refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun q => ?_)
    · have hle : ∀ {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
          (f : G ≃g H) (x y : A), H.edist (f x) (f y) ≤ G.edist x y := by
        intro A B G H f x y
        refine le_iInf fun w => ?_
        let w' : H.Walk (f x) (f y) := w.map ⟨f, fun h => f.map_rel_iff.mpr h⟩
        have hw : (w'.length : ℕ∞) = (w.length : ℕ∞) := congrArg _ (w.length_map _)
        rw [← hw]
        exact SimpleGraph.edist_le w'
      have hd : (gaifmanGraph N φs).edist (fIso p.1) (fIso p.2) =
          (gaifmanGraph M φs).edist p.1 p.2 :=
        le_antisymm (hle fIso p.1 p.2) (by simpa using hle fIso.symm (fIso p.1) (fIso p.2))
      rw [← hd]
      exact le_iSup (fun q : N × N => (gaifmanGraph N φs).edist q.1 q.2) (fIso p.1, fIso p.2)
    · have hle : ∀ {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
          (f : G ≃g H) (x y : A), H.edist (f x) (f y) ≤ G.edist x y := by
        intro A B G H f x y
        refine le_iInf fun w => ?_
        let w' : H.Walk (f x) (f y) := w.map ⟨f, fun h => f.map_rel_iff.mpr h⟩
        have hw : (w'.length : ℕ∞) = (w.length : ℕ∞) := congrArg _ (w.length_map _)
        rw [← hw]
        exact SimpleGraph.edist_le w'
      have hd : (gaifmanGraph M φs).edist (fIso.symm q.1) (fIso.symm q.2) =
          (gaifmanGraph N φs).edist q.1 q.2 :=
        le_antisymm (hle fIso.symm q.1 q.2)
          (by simpa using hle fIso (fIso.symm q.1) (fIso.symm q.2))
      rw [← hd]
      exact le_iSup (fun p : M × M => (gaifmanGraph M φs).edist p.1 p.2)
        (fIso.symm q.1, fIso.symm q.2)
  rw [hDiam]
  exact le_iSup_of_le ι (le_iSup_of_le hι (le_iSup_of_le φs (le_iSup_of_le hSameN le_rfl)))

lemma modelGaifmanInvariant_congr {L : Language.{0, 0}} {M N : Type}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    modelGaifmanInvariant (L := L) M = modelGaifmanInvariant (L := L) N :=
  le_antisymm (modelGaifmanInvariant_le_of_equiv e) (modelGaifmanInvariant_le_of_equiv e.symm)

/-- Fiber-preserving rotations with a base permutation are automorphisms of `ℕ × Fin 3`. -/
def oriRotAut (τ : Equiv.Perm ℕ) (s : ℕ → Fin 3) : (ℕ × Fin 3) ≃[oriLang] (ℕ × Fin 3) where
  toFun p := (τ p.1, p.2 + s p.1)
  invFun p := (τ.symm p.1, p.2 - s (τ.symm p.1))
  left_inv p :=
    Prod.ext (τ.left_inv p.1) (by dsimp only; rw [τ.symm_apply_apply, add_sub_cancel_right])
  right_inv p := Prod.ext (τ.right_inv p.1) (sub_add_cancel p.2 (s (τ.symm p.1)))
  map_fun' f := f.elim
  map_rel' {n} r xs := by
    match n, r with
    | 4, () =>
      change OriRel (τ (xs 0).1, (xs 0).2 + s (xs 0).1) (τ (xs 1).1, (xs 1).2 + s (xs 1).1)
          (τ (xs 2).1, (xs 2).2 + s (xs 2).1) (τ (xs 3).1, (xs 3).2 + s (xs 3).1) ↔
        OriRel (xs 0) (xs 1) (xs 2) (xs 3)
      simp only [OriRel, τ.injective.eq_iff]
      refine and_congr_right fun h01 => and_congr_right fun h23 => ?_
      rw [h01, h23]
      have step : ∀ a b c d : Fin 3, b + c = a + c + d ↔ b = a + d := by
        intro a b c d; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
      simp only [step]

/-- Global orientation reversal with a base permutation is an automorphism of `ℕ × Fin 3`. -/
def oriRevAut (τ : Equiv.Perm ℕ) (c : Fin 3) : (ℕ × Fin 3) ≃[oriLang] (ℕ × Fin 3) where
  toFun p := (τ p.1, c - p.2)
  invFun p := (τ.symm p.1, c - p.2)
  left_inv p := Prod.ext (τ.left_inv p.1) (sub_sub_cancel c p.2)
  right_inv p := Prod.ext (τ.right_inv p.1) (sub_sub_cancel c p.2)
  map_fun' f := f.elim
  map_rel' {n} r xs := by
    match n, r with
    | 4, () =>
      change OriRel (τ (xs 0).1, c - (xs 0).2) (τ (xs 1).1, c - (xs 1).2)
          (τ (xs 2).1, c - (xs 2).2) (τ (xs 3).1, c - (xs 3).2) ↔
        OriRel (xs 0) (xs 1) (xs 2) (xs 3)
      simp only [OriRel, τ.injective.eq_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      have h12 : (1 : Fin 3) + 2 = 0 := rfl
      have s1 : ∀ a b : Fin 3, c - b = c - a + 1 ↔ b = a + 2 := by
        intro a b
        constructor <;> intro h
        · calc b = c - (c - b) := (sub_sub_cancel c b).symm
            _ = c - (c - a + 1) := by rw [h]
            _ = a - 1 := by rw [← sub_sub, sub_sub_cancel]
            _ = a - 1 + (1 + 2) := by rw [h12, add_zero]
            _ = a + 2 := by rw [← add_assoc, sub_add_cancel]
        · have haux : c - a - 2 + 1 + 2 = c - a + 1 := by
            rw [add_right_comm, sub_add_cancel]
          rw [h, ← sub_sub, ← add_zero (c - a - 2), ← h12, ← add_assoc, haux]
      have s2 : ∀ a b : Fin 3, c - b = c - a + 2 ↔ b = a + 1 := by
        intro a b
        rw [← fin3_add2_iff, ← s1 b a]
        exact ⟨fun h => by rw [h, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero],
          fun h => by rw [h, add_assoc, h12, add_zero]⟩
      simp only [s1, s2, or_comm]

/-- Involution flipping only fiber `0` on `ℕ × Fin 3`. -/
def flipZero (p : ℕ × Fin 3) : ℕ × Fin 3 :=
  if p.1 = 0 then (0, -p.2) else p

lemma flipZero_involutive : Function.Involutive flipZero := by
  rintro ⟨a, i⟩
  by_cases ha : a = 0
  · subst ha; exact Prod.ext rfl (neg_neg i)
  · simp [flipZero, ha]

lemma not_flipZero_preserves_all {ι : Type}
    (φs : ι → Σ n : ℕ, oriLang.BoundedFormula Empty n)
    (hSame : SameDefinableRelations (ℕ × Fin 3) φs)
    (hPres : ∀ (i : ι) (c : Fin (φs i).1 → ℕ × Fin 3),
      (φs i).2.Realize Empty.elim c → (φs i).2.Realize Empty.elim (flipZero ∘ c)) : False := by
  let _ : (formulaTupleLanguage φs).Structure (ℕ × Fin 3) :=
    formulaTupleStructure (ℕ × Fin 3) φs
  let eFlip : (ℕ × Fin 3) ≃[formulaTupleLanguage φs] (ℕ × Fin 3) :=
    { toFun := flipZero
      invFun := flipZero
      left_inv := flipZero_involutive
      right_inv := flipZero_involutive
      map_fun' := fun f => f.elim
      map_rel' := fun r xs => by
        change (φs r.1).2.Realize Empty.elim (flipZero ∘ (xs ∘ Fin.cast r.2)) ↔
          (φs r.1).2.Realize Empty.elim (xs ∘ Fin.cast r.2)
        refine ⟨fun h => ?_, hPres r.1 _⟩
        have h' := hPres r.1 _ h
        have hcomp : (flipZero ∘ (flipZero ∘ (xs ∘ Fin.cast r.2))) = xs ∘ Fin.cast r.2 :=
          funext fun j => flipZero_involutive _
        rwa [hcomp] at h' }
  let SQ : Set (Fin 4 → ℕ × Fin 3) := { xs | OriRel (xs 0) (xs 1) (xs 2) (xs 3) }
  have hDefL : (∅ : Set (ℕ × Fin 3)).Definable oriLang SQ := by
    rw [Set.definable_iff_exists_formula_sum]
    let ψ : oriLang.Formula (↥(∅ : Set (ℕ × Fin 3)) ⊕ Fin 4) :=
      Relations.boundedFormula (L := oriLang) (n := 4) ()
        (fun i : Fin 4 => Term.var (Sum.inl (Sum.inr i)))
    refine ⟨ψ, ?_⟩
    ext xs
    rfl
  have hDefT : (∅ : Set (ℕ × Fin 3)).Definable (formulaTupleLanguage φs) SQ :=
    (hSame 4 SQ).mp hDefL
  let w : Fin 4 → ℕ × Fin 3 := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  have hw : w ∈ SQ := ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hfw : (eFlip ∘ w) ∈ SQ := (definable_empty_preserved eFlip hDefT w).mpr hw
  change OriRel (flipZero (0, 0)) (flipZero (0, 1)) (flipZero (1, 0)) (flipZero (1, 1)) at hfw
  rcases hfw with ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact absurd (congrArg Fin.val h1) (by change ¬ (2 = 1); omega)
  · exact absurd (congrArg Fin.val h2) (by change ¬ (1 = 2); omega)

lemma gaifmanGraph_complete_of_sameDef {ι : Type}
    (φs : ι → Σ n : ℕ, oriLang.BoundedFormula Empty n)
    (hSame : SameDefinableRelations (ℕ × Fin 3) φs) {u v : ℕ × Fin 3} (huv : u ≠ v) :
    (gaifmanGraph (ℕ × Fin 3) φs).Adj u v := by
  have adj_map : ∀ (g : (ℕ × Fin 3) ≃[oriLang] (ℕ × Fin 3)) {x y : ℕ × Fin 3},
      (gaifmanGraph (ℕ × Fin 3) φs).Adj x y →
        (gaifmanGraph (ℕ × Fin 3) φs).Adj (g x) (g y) :=
    fun g {x y} hxy => (gaifmanGraph_iso_of_langEquiv g φs).map_rel_iff.mpr hxy
  have hExSame : ∃ x y : ℕ × Fin 3, x.1 = y.1 ∧ (gaifmanGraph (ℕ × Fin 3) φs).Adj x y := by
    by_contra hNo
    push Not at hNo
    refine not_flipZero_preserves_all φs hSame fun i c hc => ?_
    have hSub : ∀ j k : Fin (φs i).1, (c j).1 = 0 → (c k).1 = 0 → (c j).2 = (c k).2 := by
      intro j k hj hk
      by_contra hne
      have hcne : c j ≠ c k := fun e => hne (congrArg Prod.snd e)
      exact hNo (c j) (c k) (hj.trans hk.symm) ⟨hcne, i, c, hc, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
    let i₀ : Fin 3 :=
      if h : ∃ j : Fin (φs i).1, (c j).1 = 0 then (c (Classical.choose h)).2 else 0
    let g := oriRotAut (Equiv.refl ℕ) (fun a => if a = 0 then i₀ else 0)
    have hgc : (g ∘ c) = (flipZero ∘ c) := by
      funext j
      change g (c j) = flipZero (c j)
      by_cases hj : (c j).1 = 0
      · have hex : ∃ k : Fin (φs i).1, (c k).1 = 0 := ⟨j, hj⟩
        have hi₀ : i₀ = (c j).2 := by
          simp only [i₀, dif_pos hex]
          exact hSub (Classical.choose hex) j (Classical.choose_spec hex) hj
        have hdouble : ∀ t : Fin 3, t + t = -t := by intro t; fin_cases t <;> rfl
        rcases hcj : c j with ⟨a, t⟩
        have ha : a = 0 := by simpa [hcj] using hj
        have ht : i₀ = t := by simpa [hcj] using hi₀
        subst ha ht
        exact Prod.ext rfl (hdouble i₀)
      · rcases hcj : c j with ⟨a, t⟩
        have ha : a ≠ 0 := by simpa [hcj] using hj
        change (a, t + (if a = 0 then i₀ else 0)) = if a = 0 then (0, -t) else (a, t)
        simp [ha]
    have hg := StrongHomClass.realize_boundedFormula g (φs i).2 (v := Empty.elim) (xs := c)
    have hv : (g ∘ Empty.elim : Empty → ℕ × Fin 3) = Empty.elim := funext fun x => x.elim
    rw [hv, hgc] at hg
    exact hg.mpr hc
  have hExDiff : ∃ x y : ℕ × Fin 3, x.1 ≠ y.1 ∧ (gaifmanGraph (ℕ × Fin 3) φs).Adj x y := by
    by_contra hNo
    push Not at hNo
    refine not_flipZero_preserves_all φs hSame fun i c hc => ?_
    by_cases h0 : ∃ j : Fin (φs i).1, (c j).1 = 0
    · rcases h0 with ⟨j₀, hj₀⟩
      have hall0 : ∀ k : Fin (φs i).1, (c k).1 = 0 := by
        intro k
        by_contra hk
        have hcne : c j₀ ≠ c k := fun e => hk ((congrArg Prod.fst e).symm.trans hj₀)
        exact hNo (c j₀) (c k) (fun e => hk (e.symm.trans hj₀))
          ⟨hcne, i, c, hc, ⟨j₀, rfl⟩, ⟨k, rfl⟩⟩
      let g := oriRevAut (Equiv.refl ℕ) 0
      have hgc : (g ∘ c) = (flipZero ∘ c) := by
        funext k
        change g (c k) = flipZero (c k)
        have hk := hall0 k
        rcases hck : c k with ⟨a, t⟩
        have ha : a = 0 := by simpa [hck] using hk
        subst ha
        exact Prod.ext rfl (zero_sub t)
      have hg := StrongHomClass.realize_boundedFormula g (φs i).2 (v := Empty.elim) (xs := c)
      have hv : (g ∘ Empty.elim : Empty → ℕ × Fin 3) = Empty.elim := funext fun x => x.elim
      rw [hv, hgc] at hg
      exact hg.mpr hc
    · push Not at h0
      have hfc : (flipZero ∘ c) = c := by
        ext k : 1
        simp [flipZero, h0 k]
      rwa [hfc]
  by_cases hfib : u.1 = v.1
  · rcases hExSame with ⟨x, y, hxyf, hAdj⟩
    have hxys : x.2 ≠ y.2 := fun e => hAdj.1 (Prod.ext hxyf e)
    have huvs : u.2 ≠ v.2 := fun e => huv (Prod.ext hfib e)
    let τ : Equiv.Perm ℕ := Equiv.swap x.1 u.1
    by_cases hdir : v.2 - u.2 = y.2 - x.2
    · let g := oriRotAut τ (fun _ => u.2 - x.2)
      have hgx : g x = u := Prod.ext (Equiv.swap_apply_left x.1 u.1) (add_sub_cancel x.2 u.2)
      have hgy : g y = v := by
        refine Prod.ext ?_ ?_
        · change τ y.1 = v.1; rw [← hxyf, ← hfib]; exact Equiv.swap_apply_left x.1 u.1
        · change y.2 + (u.2 - x.2) = v.2
          rw [add_sub_left_comm, ← hdir, add_sub_cancel]
      rw [← hgx, ← hgy]
      exact adj_map g hAdj
    · have hneg : u.2 + x.2 - y.2 = v.2 := by
        have hstep : ∀ {a b : Fin 3}, a ≠ b → b - a = 1 ∨ b - a = 2 := by
          intro a b hab
          rcases fin3_step_cases.mpr hab with rfl | rfl
          · exact Or.inl (add_sub_cancel_left a 1)
          · exact Or.inr (add_sub_cancel_left a 2)
        have hsum : (v.2 - u.2) + (y.2 - x.2) = 0 := by
          rcases hstep huvs with h1 | h1 <;> rcases hstep hxys with h2 | h2
          · exact False.elim (hdir (h1.trans h2.symm))
          · rw [h1, h2]; rfl
          · rw [h1, h2]; rfl
          · exact False.elim (hdir (h1.trans h2.symm))
        calc u.2 + x.2 - y.2 = u.2 - (y.2 - x.2) := (sub_sub_eq_add_sub u.2 y.2 x.2).symm
          _ = u.2 - (y.2 - x.2) + ((v.2 - u.2) + (y.2 - x.2)) := by rw [hsum, add_zero]
          _ = v.2 := by rw [add_comm (v.2 - u.2), ← add_assoc, sub_add_cancel, add_sub_cancel]
      let g := oriRevAut τ (u.2 + x.2)
      have hgx : g x = u := Prod.ext (Equiv.swap_apply_left x.1 u.1) (add_sub_cancel_right u.2 x.2)
      have hgy : g y = v := by
        refine Prod.ext ?_ hneg
        change τ y.1 = v.1; rw [← hxyf, ← hfib]; exact Equiv.swap_apply_left x.1 u.1
      rw [← hgx, ← hgy]
      exact adj_map g hAdj
  · rcases hExDiff with ⟨x, y, hxyf, hAdj⟩
    let τ₁ : Equiv.Perm ℕ := Equiv.swap x.1 u.1
    let τ₂ : Equiv.Perm ℕ := Equiv.swap (τ₁ y.1) v.1
    let τ : Equiv.Perm ℕ := τ₁.trans τ₂
    have hτx : τ x.1 = u.1 := by
      have h1 : u.1 ≠ τ₁ y.1 := fun e =>
        hxyf (τ₁.injective ((Equiv.swap_apply_left x.1 u.1).trans e))
      simp [τ, τ₂, Equiv.swap_apply_of_ne_of_ne h1 hfib, τ₁]
    have hτy : τ y.1 = v.1 := by simp [τ, τ₂]
    let g := oriRotAut τ (fun a => if a = x.1 then u.2 - x.2 else v.2 - y.2)
    have hgx : g x = u := Prod.ext hτx (by change x.2 + (if x.1 = x.1 then _ else _) = u.2; simp)
    have hgy : g y = v := Prod.ext hτy
      (by change y.2 + (if y.1 = x.1 then _ else _) = v.2; simp [hxyf.symm])
    rw [← hgx, ← hgy]
    exact adj_map g hAdj

/-- Single-formula tuple capturing `oriLang`. -/
abbrev baseTuple : Unit → Σ n : ℕ, oriLang.BoundedFormula Empty n :=
  fun () => ⟨4, qAtom 0 1 2 3⟩

def toBaseTerm {β : Type} : oriLang.Term β → (formulaTupleLanguage baseTuple).Term β
  | .var x => .var x
  | .func f _ => f.elim

def fromBaseTerm {β : Type} : (formulaTupleLanguage baseTuple).Term β → oriLang.Term β
  | .var x => .var x
  | .func f _ => f.elim

lemma realize_toBaseTerm {β : Type} (w : β → ℕ × Fin 3) (t : oriLang.Term β) :
    @Term.realize (formulaTupleLanguage baseTuple) (ℕ × Fin 3)
      (formulaTupleStructure (ℕ × Fin 3) baseTuple) β w (toBaseTerm t) = Term.realize w t := by
  cases t with
  | var _ => rfl
  | func f _ => exact f.elim

lemma realize_fromBaseTerm {β : Type} (w : β → ℕ × Fin 3)
    (t : (formulaTupleLanguage baseTuple).Term β) :
    Term.realize w (fromBaseTerm t) =
      @Term.realize (formulaTupleLanguage baseTuple) (ℕ × Fin 3)
        (formulaTupleStructure (ℕ × Fin 3) baseTuple) β w t := by
  cases t with
  | var _ => rfl
  | func f _ => exact f.elim

def toBaseBounded {α : Type} :
    ∀ {k : ℕ}, oriLang.BoundedFormula α k → (formulaTupleLanguage baseTuple).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (toBaseTerm t₁) (toBaseTerm t₂)
  | _, .rel (l := l) R ts =>
    match l, R with
    | 4, () => .rel ⟨(), rfl⟩ fun i => toBaseTerm (ts i)
  | _, .imp f₁ f₂ => .imp (toBaseBounded f₁) (toBaseBounded f₂)
  | _, .all f => .all (toBaseBounded f)

def fromBaseBounded {α : Type} :
    ∀ {k : ℕ}, (formulaTupleLanguage baseTuple).BoundedFormula α k → oriLang.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (fromBaseTerm t₁) (fromBaseTerm t₂)
  | _, .rel r ts =>
    .rel (l := 4) () fun i => fromBaseTerm (ts (Fin.cast r.2 i))
  | _, .imp f₁ f₂ => .imp (fromBaseBounded f₁) (fromBaseBounded f₂)
  | _, .all f => .all (fromBaseBounded f)

lemma realize_toBaseBounded {α : Type} :
    ∀ {k : ℕ} (φ : oriLang.BoundedFormula α k) (v : α → ℕ × Fin 3) (xs : Fin k → ℕ × Fin 3),
      @BoundedFormula.Realize (formulaTupleLanguage baseTuple) (ℕ × Fin 3)
        (formulaTupleStructure (ℕ × Fin 3) baseTuple) α k (toBaseBounded φ) v xs ↔
        φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    change @Term.realize _ _ (formulaTupleStructure (ℕ × Fin 3) baseTuple) _
        (Sum.elim v xs) (toBaseTerm t₁) =
      @Term.realize _ _ (formulaTupleStructure (ℕ × Fin 3) baseTuple) _
        (Sum.elim v xs) (toBaseTerm t₂) ↔
      Term.realize (Sum.elim v xs) t₁ = Term.realize (Sum.elim v xs) t₂
    rw [realize_toBaseTerm, realize_toBaseTerm]
  | _, .rel (l := l) R ts, v, xs => by
    match l, R with
    | 4, () =>
      have h := fun i => realize_toBaseTerm (Sum.elim v xs) (ts i)
      dsimp only [toBaseBounded]
      change (qAtom (k := 4) 0 1 2 3).Realize Empty.elim
          (fun i : Fin 4 => @Term.realize _ _ (formulaTupleStructure (ℕ × Fin 3) baseTuple) _
            (Sum.elim v xs) (toBaseTerm (ts i))) ↔
        OriRel (Term.realize (Sum.elim v xs) (ts 0)) (Term.realize (Sum.elim v xs) (ts 1))
          (Term.realize (Sum.elim v xs) (ts 2)) (Term.realize (Sum.elim v xs) (ts 3))
      rw [realize_qAtom, qRel_prod, h 0, h 1, h 2, h 3]
  | _, .imp f₁ f₂, v, xs =>
    imp_congr (realize_toBaseBounded f₁ v xs) (realize_toBaseBounded f₂ v xs)
  | _, .all f, v, xs =>
    forall_congr' fun x => realize_toBaseBounded f v (Fin.snoc xs x)

lemma realize_fromBaseBounded {α : Type} :
    ∀ {k : ℕ} (φ : (formulaTupleLanguage baseTuple).BoundedFormula α k)
      (v : α → ℕ × Fin 3) (xs : Fin k → ℕ × Fin 3),
      (fromBaseBounded φ).Realize v xs ↔
        @BoundedFormula.Realize (formulaTupleLanguage baseTuple) (ℕ × Fin 3)
          (formulaTupleStructure (ℕ × Fin 3) baseTuple) α k φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    change Term.realize (Sum.elim v xs) (fromBaseTerm t₁) =
        Term.realize (Sum.elim v xs) (fromBaseTerm t₂) ↔
      @Term.realize _ _ (formulaTupleStructure (ℕ × Fin 3) baseTuple) _
        (Sum.elim v xs) t₁ =
      @Term.realize _ _ (formulaTupleStructure (ℕ × Fin 3) baseTuple) _
        (Sum.elim v xs) t₂
    rw [realize_fromBaseTerm, realize_fromBaseTerm]
  | _, .rel r ts, v, xs => by
    rcases r with ⟨⟨⟩, hl⟩
    change 4 = _ at hl
    subst hl
    have h := fun i => realize_fromBaseTerm (Sum.elim v xs) (ts i)
    dsimp only [fromBaseBounded]
    change OriRel (Term.realize (Sum.elim v xs) (fromBaseTerm (ts 0)))
        (Term.realize (Sum.elim v xs) (fromBaseTerm (ts 1)))
        (Term.realize (Sum.elim v xs) (fromBaseTerm (ts 2)))
        (Term.realize (Sum.elim v xs) (fromBaseTerm (ts 3))) ↔
      (qAtom (k := 4) 0 1 2 3).Realize Empty.elim
        (fun i : Fin 4 => @Term.realize _ _ (formulaTupleStructure (ℕ × Fin 3) baseTuple) _
          (Sum.elim v xs) (ts i))
    rw [realize_qAtom, qRel_prod, h 0, h 1, h 2, h 3]
  | _, .imp f₁ f₂, v, xs =>
    imp_congr (realize_fromBaseBounded f₁ v xs) (realize_fromBaseBounded f₂ v xs)
  | _, .all f, v, xs =>
    forall_congr' fun x => realize_fromBaseBounded f v (Fin.snoc xs x)

lemma baseTuple_sameDef : SameDefinableRelations (ℕ × Fin 3) baseTuple := by
  intro n S
  let _ : (formulaTupleLanguage baseTuple).Structure (ℕ × Fin 3) :=
    formulaTupleStructure (ℕ × Fin 3) baseTuple
  simp only [Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨toBaseBounded φ, ?_⟩
    ext v
    exact (realize_toBaseBounded φ (Sum.elim Subtype.val v) _).symm
  · rintro ⟨φ, rfl⟩
    refine ⟨fromBaseBounded φ, ?_⟩
    ext v
    exact (realize_fromBaseBounded φ (Sum.elim Subtype.val v) _).symm

lemma modelGaifmanInvariant_natProdFin3 : modelGaifmanInvariant (L := oriLang) (ℕ × Fin 3) = 1 := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ι => iSup_le fun _ => iSup_le fun φs => iSup_le fun hSame => ?_
    rw [SimpleGraph.ediam_def]
    refine iSup_le fun p => ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr
        (gaifmanGraph_complete_of_sameDef φs hSame hp))
  · have hAdj : (gaifmanGraph (ℕ × Fin 3) baseTuple).Adj (0, 0) (0, 1) := by
      refine ⟨by simp, (), ![(0, 0), (0, 1), (0, 0), (0, 1)], ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
      change (qAtom (k := 4) 0 1 2 3).Realize Empty.elim ![(0, 0), (0, 1), (0, 0), (0, 1)]
      rw [realize_qAtom, qRel_prod]
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    have hEdist : (gaifmanGraph (ℕ × Fin 3) baseTuple).edist (0, 0) (0, 1) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hAdj
    have hDiam : (1 : ℕ∞) ≤ (gaifmanGraph (ℕ × Fin 3) baseTuple).ediam := by
      rw [← hEdist, SimpleGraph.ediam_def]
      exact le_iSup (fun p : (ℕ × Fin 3) × (ℕ × Fin 3) =>
        (gaifmanGraph (ℕ × Fin 3) baseTuple).edist p.1 p.2) ((0, 0), (0, 1))
    exact hDiam.trans (le_iSup_of_le Unit (le_iSup_of_le inferInstance
      (le_iSup_of_le baseTuple (le_iSup_of_le baseTuple_sameDef le_rfl))))

lemma oriTheory_gaifmanInvariant : gaifmanInvariant oriTheory = 1 := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun M => iSup_le fun str => iSup_le fun hM => iSup_le fun hCM => ?_
    let _ : oriLang.Structure M := str
    obtain ⟨_, _, _, hCat⟩ := oriTheory_isAleph0Categorical
    obtain ⟨e⟩ := hCat M (ℕ × Fin 3) hM natProdFin3_model hCM natProdFin3_card
    rw [modelGaifmanInvariant_congr (L := oriLang) e, modelGaifmanInvariant_natProdFin3]
  · rw [← modelGaifmanInvariant_natProdFin3]
    exact le_iSup_of_le (ℕ × Fin 3) (le_iSup_of_le (oriStructure ℕ)
      (le_iSup_of_le natProdFin3_model (le_iSup_of_le natProdFin3_card le_rfl)))

/-! ### 4. Every `ℵ₀`-categorical theory interprets `oriTheory` without parameters -/

/-- Existential sentence asserting the existence of at least `m` pairwise distinct elements. -/
def iterExGen {L : Language.{0, 0}} : ∀ k : ℕ, L.BoundedFormula Empty k → L.Sentence
  | 0, φ => φ
  | k + 1, φ => iterExGen k (BoundedFormula.ex φ)

lemma realize_iterExGen {L : Language.{0, 0}} {M : Type} [L.Structure M] :
    ∀ (k : ℕ) (φ : L.BoundedFormula Empty k),
      M ⊨ iterExGen k φ ↔ ∃ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    simp only [iterExGen, Sentence.Realize, Formula.Realize]
    exact ⟨fun h => ⟨default, by rwa [Subsingleton.elim (default : Empty → M) Empty.elim] at h⟩,
      fun ⟨xs, h⟩ => by
        rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → M) xs]⟩
  | k + 1, φ => by
    simp only [iterExGen, realize_iterExGen k, BoundedFormula.realize_ex]
    exact ⟨fun ⟨xs, x, h⟩ => ⟨Fin.snoc xs x, h⟩,
      fun ⟨xs, h⟩ => ⟨Fin.init xs, xs (Fin.last k), by simpa [Fin.snoc_init_self] using h⟩⟩

def atLeastSentence (L : Language.{0, 0}) (m : ℕ) : L.Sentence :=
  let pairs : List (Fin m × Fin m) :=
    (List.finRange m).flatMap fun i =>
      ((List.finRange m).filter (fun j => i != j)).map fun j => (i, j)
  iterExGen m (pairs.foldr (fun p acc => (∼ (Term.bdEqual (&p.1) (&p.2))) ⊓ acc) ⊤)

lemma realize_atLeastSentence {L : Language.{0, 0}} {M : Type} [L.Structure M] (m : ℕ) :
    M ⊨ atLeastSentence L m ↔ ∃ f : Fin m → M, Function.Injective f := by
  simp only [atLeastSentence, realize_iterExGen]
  let pairs : List (Fin m × Fin m) :=
    (List.finRange m).flatMap fun i =>
      ((List.finRange m).filter (fun j => i != j)).map fun j => (i, j)
  have hfold : ∀ xs : Fin m → M,
      (pairs.foldr (fun p acc => (∼ (Term.bdEqual (&p.1) (&p.2))) ⊓ acc)
        (⊤ : L.BoundedFormula Empty m)).Realize Empty.elim xs ↔
        ∀ p ∈ pairs, xs p.1 ≠ xs p.2 := by
    intro xs
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldr_cons, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => ih
  refine exists_congr fun f => (hfold f).trans ⟨fun h i j hij => ?_, fun hf p hp => ?_⟩
  · by_contra hne
    exact h (i, j) (by simp [pairs, List.mem_finRange, hne]) hij
  · simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      bne_iff_ne] at hp
    rcases hp with ⟨i, _, j, ⟨_, hne⟩, rfl⟩
    exact fun hij => hne (hf hij)

lemma infinite_of_aleph0Categorical {L : Language.{0, 0}} {T : L.Theory}
    (hCat : IsAleph0Categorical T) (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] :
    Infinite M := by
  obtain ⟨_, hComp, ⟨M₀, str₀, hM₀, hCM₀⟩, _⟩ := hCat
  let _ : L.Structure M₀ := str₀
  have hInf₀ : Infinite M₀ := Cardinal.infinite_iff.mpr hCM₀.ge
  have hSentence : ∀ m : ℕ, M ⊨ atLeastSentence L m := by
    intro m
    obtain ⟨g, hg⟩ := Infinite.natEmbedding M₀
    have h0 : M₀ ⊨ atLeastSentence L m :=
      (realize_atLeastSentence m).mpr ⟨fun i => g i.1, fun i j h => Fin.ext (hg h)⟩
    have _ : Nonempty M₀ := ⟨g 0⟩
    have _ : M₀ ⊨ T := hM₀
    rcases hComp.2 (atLeastSentence L m) with h | hnot
    · exact h (Theory.ModelType.of T M) default default
    · exact False.elim ((hnot (Theory.ModelType.of T M₀) default default) h0)
  rw [← not_finite_iff_infinite]
  intro hFin
  cases nonempty_fintype M with
  | intro _ =>
    obtain ⟨f, hf⟩ := (realize_atLeastSentence (L := L) (Fintype.card M + 1)).mp
      (hSentence (Fintype.card M + 1))
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self (Fintype.card M) hle

/-- Positive cyclic-shift formula `(y₀, y₁, y₂) = (x₁, x₂, x₀)` between two 3-blocks in a `4 * 3`
tuple. -/
def cycBlock (L : Language.{0, 0}) (a b : Fin 4) : L.BoundedFormula Empty (4 * 3) :=
  let idx : Fin 4 → Fin 3 → Fin (4 * 3) := fun i j => finProdFinEquiv (i, j)
  (Term.bdEqual (&(idx b 0)) (&(idx a 1))) ⊓
    ((Term.bdEqual (&(idx b 1)) (&(idx a 2))) ⊓ (Term.bdEqual (&(idx b 2)) (&(idx a 0))))

lemma realize_cycBlock {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (a b : Fin 4) (xs : Fin 4 → Fin 3 → M) :
    (cycBlock L a b).Realize Empty.elim (flattenTuples xs) ↔
      xs b 0 = xs a 1 ∧ xs b 1 = xs a 2 ∧ xs b 2 = xs a 0 := by
  simp [cycBlock, flattenTuples]

/-- Universal 3-dimensional quotient-free parameter-free interpretation of `oriLang` in any
language `L`, using only equality on ordered triples of pairwise distinct elements. -/
abbrev oriInterpretation (L : Language.{0, 0}) : ParameterFreeInterpretation L oriLang where
  dim := 3
  dim_pos := Nat.succ_pos 2
  dom :=
    (∼ (Term.bdEqual (&0) (&1))) ⊓ ((∼ (Term.bdEqual (&1) (&2))) ⊓ (∼ (Term.bdEqual (&0) (&2))))
  equiv := (Term.bdEqual (&0) (&3)) ⊓ ((Term.bdEqual (&1) (&4)) ⊓ (Term.bdEqual (&2) (&5)))
  rel {n} R :=
    match n, R with
    | 4, () => (cycBlock L 0 1 ⊓ cycBlock L 2 3) ⊔ (cycBlock L 1 0 ⊓ cycBlock L 3 2)
  func f := f.elim

lemma equivRel_oriInterpretation {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x y : (oriInterpretation L).Domain M) :
    (oriInterpretation L).EquivRel M x y ↔ x = y := by
  simp only [ParameterFreeInterpretation.EquivRel, oriInterpretation, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

/-- Cyclic permutation `(x₀, x₁, x₂) ↦ (x₁, x₂, x₀)` on the domain of distinct triples. -/
def rotTriple {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) : (oriInterpretation L).Domain M :=
  ⟨![x.1 1, x.1 2, x.1 0], by
    have hx : x.1 0 ≠ x.1 1 ∧ x.1 1 ≠ x.1 2 ∧ x.1 0 ≠ x.1 2 := by
      simpa [oriInterpretation] using x.2
    simp [oriInterpretation, hx.1.symm, hx.2.1, hx.2.2.symm]⟩

lemma rotTriple_cubed {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) : rotTriple (rotTriple (rotTriple x)) = x := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> rfl

lemma rotTriple_ne {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) : rotTriple x ≠ x := by
  have hx : x.1 0 ≠ x.1 1 ∧ x.1 1 ≠ x.1 2 ∧ x.1 0 ≠ x.1 2 := by
    simpa [oriInterpretation] using x.2
  intro h
  exact hx.1 (congrFun (congrArg Subtype.val h) 0).symm

lemma rotTriple_sq_ne {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) : rotTriple (rotTriple x) ≠ x := by
  intro h
  have h' := congrArg rotTriple h
  rw [rotTriple_cubed] at h'
  exact rotTriple_ne x h'.symm

def iterRot {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) : Fin 3 → (oriInterpretation L).Domain M
  | 0 => x
  | 1 => rotTriple x
  | 2 => rotTriple (rotTriple x)

lemma iterRot_add {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) (i j : Fin 3) :
    iterRot (iterRot x i) j = iterRot x (i + j) := by
  fin_cases i <;> fin_cases j
  all_goals simp [iterRot, rotTriple_cubed]

lemma iterRot_inj {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : (oriInterpretation L).Domain M) : Function.Injective (iterRot x) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (rotTriple_ne x hij.symm)
  · exact False.elim (rotTriple_sq_ne x hij.symm)
  · exact False.elim (rotTriple_ne x hij)
  · rfl
  · exact False.elim (rotTriple_ne (rotTriple x) hij.symm)
  · exact False.elim (rotTriple_sq_ne x hij)
  · exact False.elim (rotTriple_ne (rotTriple x) hij)
  · rfl

lemma cyc_iff_rotTriple {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x y : (oriInterpretation L).Domain M) :
    (y.1 0 = x.1 1 ∧ y.1 1 = x.1 2 ∧ y.1 2 = x.1 0) ↔ y = rotTriple x := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

lemma interprets_oriTheory {L : Language.{0, 0}} {T : L.Theory}
    (hCat : IsAleph0Categorical T) : Interprets T oriTheory := by
  let I := oriInterpretation L
  refine ⟨I, fun M _ _ hM => ?_⟩
  have _ : M ⊨ T := hM
  have _ : Infinite M := infinite_of_aleph0Categorical hCat M
  obtain ⟨g, hg⟩ := Infinite.natEmbedding M
  let mkTriple : ℕ → I.Domain M := fun n =>
    ⟨![g 0, g 1, g (n + 2)], by
      have h01 : g 0 ≠ g 1 := hg.ne (by omega)
      have h12 : g 1 ≠ g (n + 2) := hg.ne (by omega)
      have h02 : g 0 ≠ g (n + 2) := hg.ne (by omega)
      simp [I, oriInterpretation, h01, h12, h02]⟩
  have hValid : I.ValidIn M :=
    { domain_nonempty := ⟨mkTriple 0⟩
      equiv_isEquivalence :=
        { refl := fun x => (equivRel_oriInterpretation x x).mpr rfl
          symm := fun h => (equivRel_oriInterpretation _ _).mpr
            ((equivRel_oriInterpretation _ _).mp h).symm
          trans := fun h1 h2 => (equivRel_oriInterpretation _ _).mpr
            (((equivRel_oriInterpretation _ _).mp h1).trans
              ((equivRel_oriInterpretation _ _).mp h2)) }
      rel_congr := fun R xs ys hxy hR => by
        have hEq : xs = ys := funext fun i => (equivRel_oriInterpretation _ _).mp (hxy i)
        rwa [← hEq]
      func_congr := fun f => f.elim
      func_total := fun f => f.elim
      func_unique := fun f => f.elim }
  refine ⟨hValid, ?_⟩
  let _ : oriLang.Structure (I.Carrier M hValid) := I.interpretedStructure M hValid
  let orbSetoid : Setoid (I.Domain M) :=
    { r := fun x y => ∃ i : Fin 3, y = iterRot x i
      iseqv :=
        { refl := fun x => ⟨0, rfl⟩
          symm := by rintro x y ⟨i, rfl⟩; exact ⟨-i, by rw [iterRot_add, add_neg_cancel]; rfl⟩
          trans := by rintro x y z ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, iterRot_add x i j⟩ } }
  let Orb := Quotient orbSetoid
  have _ : Infinite Orb := by
    refine Infinite.of_injective (fun n : ℕ => Quotient.mk orbSetoid (mkTriple n)) ?_
    intro a b hab
    obtain ⟨i, hi⟩ := Quotient.exact hab
    have hval := congrFun (congrArg Subtype.val hi) 2
    fin_cases i
    · change g (b + 2) = g (a + 2) at hval
      exact Nat.add_right_cancel (hg hval.symm)
    · change g (b + 2) = g 0 at hval
      have := hg hval; omega
    · change g (b + 2) = g 1 at hval
      have := hg hval; omega
  let Ψ : Orb × Fin 3 → I.Carrier M hValid :=
    fun p => Quotient.mk (I.setoid M hValid) (iterRot (Quotient.out p.1) p.2)
  have mk_inj : Function.Injective (Quotient.mk (I.setoid M hValid)) :=
    fun _ _ h => (equivRel_oriInterpretation _ _).mp (Quotient.exact h)
  have hΨInj : Function.Injective Ψ := by
    rintro ⟨o₁, i₁⟩ ⟨o₂, i₂⟩ h
    have heq : iterRot (Quotient.out o₁) i₁ = iterRot (Quotient.out o₂) i₂ := mk_inj h
    have ho : o₁ = o₂ := by
      have hs1 : orbSetoid.r (Quotient.out o₁) (iterRot (Quotient.out o₁) i₁) := ⟨i₁, rfl⟩
      have hs2 : orbSetoid.r (Quotient.out o₂) (iterRot (Quotient.out o₂) i₂) := ⟨i₂, rfl⟩
      have h1 : Quotient.mk orbSetoid (iterRot (Quotient.out o₁) i₁) = o₁ :=
        (Quotient.sound hs1).symm.trans (Quotient.out_eq o₁)
      have h2 : Quotient.mk orbSetoid (iterRot (Quotient.out o₂) i₂) = o₂ :=
        (Quotient.sound hs2).symm.trans (Quotient.out_eq o₂)
      exact h1.symm.trans ((congrArg _ heq).trans h2)
    subst ho
    exact Prod.ext rfl (iterRot_inj (Quotient.out o₁) heq)
  have hΨSurj : Function.Surjective Ψ := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let o : Orb := Quotient.mk orbSetoid x
    obtain ⟨i, hi⟩ : orbSetoid.r (Quotient.out o) x := Quotient.exact (Quotient.out_eq o)
    exact ⟨(o, i), congrArg _ hi.symm⟩
  have hStep : ∀ p q : Orb × Fin 3,
      iterRot (Quotient.out q.1) q.2 = rotTriple (iterRot (Quotient.out p.1) p.2) ↔
        p.1 = q.1 ∧ q.2 = p.2 + 1 := by
    intro p q
    have hr : rotTriple (iterRot (Quotient.out p.1) p.2) =
        iterRot (Quotient.out p.1) (p.2 + 1) := iterRot_add (Quotient.out p.1) p.2 1
    rw [hr]
    constructor
    · intro h
      have hψ : Ψ q = Ψ (p.1, p.2 + 1) := congrArg (Quotient.mk (I.setoid M hValid)) h
      have heq := hΨInj hψ
      exact ⟨(congrArg Prod.fst heq).symm, congrArg Prod.snd heq⟩
    · rintro ⟨h1, h2⟩
      rw [← h1, h2]
  let eIso : (Orb × Fin 3) ≃[oriLang] I.Carrier M hValid :=
    { Equiv.ofBijective Ψ ⟨hΨInj, hΨSurj⟩ with
      map_fun' := fun f => f.elim
      map_rel' := fun {n} R xs => by
        match n, R with
        | 4, () =>
          have hout : ∀ k : Fin 4,
              Quotient.out (Ψ (xs k)) = iterRot (Quotient.out (xs k).1) (xs k).2 :=
            fun k => mk_inj (Quotient.out_eq (Ψ (xs k)))
          change ((cycBlock L 0 1 ⊓ cycBlock L 2 3) ⊔ (cycBlock L 1 0 ⊓ cycBlock L 3 2)).Realize
              Empty.elim (flattenTuples (fun k => (Quotient.out (Ψ (xs k))).1)) ↔
            OriRel (xs 0) (xs 1) (xs 2) (xs 3)
          simp only [hout, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
            realize_cycBlock, cyc_iff_rotTriple, hStep, OriRel]
          constructor
          · rintro (⟨⟨h01, s01⟩, ⟨h23, s23⟩⟩ | ⟨⟨h10, s10⟩, ⟨h32, s32⟩⟩)
            · exact ⟨h01, h23, Or.inl ⟨s01, s23⟩⟩
            · exact ⟨h10.symm, h32.symm,
                Or.inr ⟨fin3_add2_iff.mpr s10, fin3_add2_iff.mpr s32⟩⟩
          · rintro ⟨h01, h23, ⟨s01, s23⟩ | ⟨s01, s23⟩⟩
            · exact Or.inl ⟨⟨h01, s01⟩, ⟨h23, s23⟩⟩
            · exact Or.inr ⟨⟨h01.symm, fin3_add2_iff.mp s01⟩,
                ⟨h23.symm, fin3_add2_iff.mp s23⟩⟩ }
  have hOrbModel : (Orb × Fin 3) ⊨ oriTheory := prod_model_oriTheory Orb
  rw [Theory.model_iff] at hOrbModel ⊢
  intro σ hσ
  have h0 : (Orb × Fin 3) ⊨ σ := hOrbModel σ hσ
  simp only [Sentence.Realize, Formula.Realize] at h0 ⊢
  have he := StrongHomClass.realize_boundedFormula eIso σ
    (v := (default : Empty → Orb × Fin 3)) (xs := (default : Fin 0 → Orb × Fin 3))
  rw [Subsingleton.elim (eIso ∘ default) (default : Empty → I.Carrier M hValid),
    Subsingleton.elim (eIso ∘ default) (default : Fin 0 → I.Carrier M hValid)] at he
  exact he.mpr h0

end Mo491229Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491229.main) := by
  rintro ⟨L, T, hCat, hGt, _, hNo⟩
  refine hNo ⟨Mo491229Proof.oriLang, Mo491229Proof.oriTheory,
    Mo491229Proof.oriTheory_isAleph0Categorical,
    Mo491229Proof.interprets_oriTheory hCat, ?_⟩
  rwa [Mo491229Proof.oriTheory_gaifmanInvariant]
