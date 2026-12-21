import OMAStatements.S_mo_298826

namespace OMA.P_mo_298826

open OMA.S_mo_298826
open FirstOrder Language
open scoped FirstOrder Cardinal

/-- The base language has one binary symbol, interpreted as equality of first coordinates. -/
local instance fibres (I : Type) : Language.order.Structure (I × ℕ) where
  funMap := fun f => Empty.elim f
  RelMap := fun r v =>
    match r with
    | .le => (v 0).1 = (v 1).1

def stage {I : Type} [LinearOrder I] (i : I) :
    @Language.Substructure Language.order (I × ℕ) (fibres I) where
  carrier := {x | x.2 ≠ 0 ∨ x.1 ≤ i}
  fun_mem := fun f => Empty.elim f

/-- Swapping two points in the same fibre preserves the base structure. -/
noncomputable def fibreSwap {I : Type} [DecidableEq I] (a b : I × ℕ) (h : a.1 = b.1) :
    @Language.Equiv Language.order (I × ℕ) (I × ℕ) (fibres I) (fibres I) := by
  have preserves (x : I × ℕ) : (Equiv.swap a b x).1 = x.1 := by
    by_cases ha : x = a
    · subst x
      simpa only [Equiv.swap_apply_left] using h.symm
    by_cases hb : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using h
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  refine ⟨Equiv.swap a b, ?_, ?_⟩
  · intro n f
    exact Empty.elim f
  · intro n r v
    cases r
    change (Equiv.swap a b (v 0)).1 = (Equiv.swap a b (v 1)).1 ↔ (v 0).1 = (v 1).1
    rw [preserves, preserves]

/-- A fresh point with positive second coordinate can replace any witness outside a stage. -/
noncomputable def elementaryStage {I : Type} [LinearOrder I] (i : I) :
    @Language.ElementarySubstructure Language.order (I × ℕ) (fibres I) where
  toSubstructure := stage i
  isElementary' := by
    classical
    refine fun _ ψ v => (stage i).subtype.isElementary_of_exists ?_ ψ v
    intro n φ x a hφ
    by_cases ha : a ∈ stage i
    · exact ⟨⟨a, ha⟩, hφ⟩
    let k := Finset.univ.sup (fun j : Fin n => (x j : I × ℕ).2)
    let b : I × ℕ := (a.1, k + 1)
    have hb : b ∈ stage i := Or.inl (Nat.succ_ne_zero k)
    let e := fibreSwap a b rfl
    have hfix (j : Fin n) : e (x j : I × ℕ) = x j := by
      have hja : (x j : I × ℕ) ≠ a := by
        intro h
        exact ha (h ▸ (x j).property)
      have hjk : (x j : I × ℕ).2 ≤ k := Finset.le_sup (f := fun j : Fin n => (x j : I × ℕ).2) (Finset.mem_univ j)
      have hjb : (x j : I × ℕ) ≠ b := by
        intro h
        have heq := congrArg Prod.snd h
        change (x j : I × ℕ).2 = k + 1 at heq
        omega
      exact Equiv.swap_apply_of_ne_of_ne hja hjb
    have he : e a = b := Equiv.swap_apply_left a b
    have hv : (e : I × ℕ → I × ℕ) ∘ ((stage i).subtype ∘ x) = (stage i).subtype ∘ x :=
      funext hfix
    refine ⟨⟨b, hb⟩, ?_⟩
    have h := (StrongHomClass.realize_boundedFormula e φ).2 hφ
    rwa [Fin.comp_snoc, hv, he, Unique.eq_default (⇑e ∘ default)] at h

abbrev Expanded := Language.order.sum Language.order

def fibreAtom {n : ℕ} (i j : Fin n) : Expanded.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := Expanded) (.inl Language.orderRel.le)
    (.var (.inr i)) (.var (.inr j))

def rankAtom {n : ℕ} (i j : Fin n) : Expanded.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := Expanded) (.inr Language.orderRel.le)
    (.var (.inr i)) (.var (.inr j))

def representatives : Expanded.Sentence :=
  (show Expanded.BoundedFormula Empty 3 from rankAtom 2 0 ⊓ fibreAtom 1 2).ex.all.all

def uniqueness : Expanded.Sentence :=
  (show Expanded.BoundedFormula Empty 4 from
    (((rankAtom 1 0).not ⊓ (rankAtom 2 0).not) ⊓ (fibreAtom 1 3 ⊓ fibreAtom 2 3)).imp
      (Term.bdEqual (.var (.inr 1)) (.var (.inr 2)))).all.all.all.all

def sameFibre {M : Type} (s : Expanded.Structure M) (x y : M) : Prop :=
  s.RelMap (.inl Language.orderRel.le) ![x, y]

lemma realize_rankAtom {M : Type} (s : Expanded.Structure M) {n : ℕ}
    (i j : Fin n) (v : Empty → M) (xs : Fin n → M) :
    letI := s
    (rankAtom i j).Realize v xs ↔ rankLE s (xs i) (xs j) := by
  letI := s
  exact BoundedFormula.realize_rel₂ (L := Expanded) (R := .inr Language.orderRel.le)
    (t₁ := .var (.inr i)) (t₂ := .var (.inr j)) (v := v) (xs := xs)

lemma realize_fibreAtom {M : Type} (s : Expanded.Structure M) {n : ℕ}
    (i j : Fin n) (v : Empty → M) (xs : Fin n → M) :
    letI := s
    (fibreAtom i j).Realize v xs ↔ sameFibre s (xs i) (xs j) := by
  letI := s
  exact BoundedFormula.realize_rel₂ (L := Expanded) (R := .inl Language.orderRel.le)
    (t₁ := .var (.inr i)) (t₂ := .var (.inr j)) (v := v) (xs := xs)

lemma realizes_representatives {M : Type} (s : Expanded.Structure M) :
    @Sentence.Realize Expanded M s representatives ↔
      ∀ b x : M, ∃ y : M, rankLE s y b ∧ sameFibre s x y := by
  letI := s
  simp only [representatives, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_rankAtom, realize_fibreAtom] <;> rfl

lemma realizes_uniqueness {M : Type} (s : Expanded.Structure M) :
    @Sentence.Realize Expanded M s uniqueness ↔
      ∀ b x z y : M, (¬ rankLE s x b ∧ ¬ rankLE s z b) ∧
        (sameFibre s x y ∧ sameFibre s z y) → x = z := by
  letI := s
  simp only [uniqueness, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_rankAtom, realize_fibreAtom, Term.realize_var, Sum.elim_inr] <;> rfl

lemma countable_of_segment {M : Type} (s : Expanded.Structure M)
    (hr : @Sentence.Realize Expanded M s representatives)
    (hu : @Sentence.Realize Expanded M s uniqueness) (b : M)
    (hc : Countable {x : M // rankLE s x b}) : Countable M := by
  classical
  let f (x : {x : M // ¬ rankLE s x b}) : {x : M // rankLE s x b} :=
    ⟨Classical.choose ((realizes_representatives s).1 hr b x),
      (Classical.choose_spec ((realizes_representatives s).1 hr b x)).1⟩
  have hf (x : {x : M // ¬ rankLE s x b}) : sameFibre s x (f x) :=
    (Classical.choose_spec ((realizes_representatives s).1 hr b x)).2
  have hinj : Function.Injective f := by
    intro x z h
    apply Subtype.ext
    exact (realizes_uniqueness s).1 hu b x z (f x)
      ⟨⟨x.2, z.2⟩, hf x, h.symm ▸ hf z⟩
  letI : Countable {x : M // ¬ rankLE s x b} := hinj.countable
  exact (Equiv.sumCompl (fun x => rankLE s x b)).symm.injective.countable

end OMA.P_mo_298826

open OMA.S_mo_298826 OMA.P_mo_298826
open FirstOrder Language
open scoped FirstOrder Cardinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298826.main) := by
  intro h
  obtain ⟨α, hα, _, hαchain⟩ := h Language.order ∅
  let I := α.ToType
  obtain ⟨i0⟩ := Ordinal.nonempty_toType_iff.mpr hα
  letI := fibres I
  let A : I → Language.order.ElementarySubstructure (I × ℕ) := elementaryStage
  have hs : StrictMono A := by
    intro i j hij
    refine lt_of_le_not_ge (fun x hx => ?_) ?_
    · change x.2 ≠ 0 ∨ x.1 ≤ i at hx
      change x.2 ≠ 0 ∨ x.1 ≤ j
      exact hx.imp_right (fun hx => hx.trans hij.le)
    · intro hji
      have hx : (j, 0) ∈ A j := Or.inr le_rfl
      have hbad := hji hx
      change (0 : ℕ) ≠ 0 ∨ j ≤ i at hbad
      exact hbad.elim (fun hn => hn rfl) (not_le_of_gt hij)
  have hnonempty (i : I) : Nonempty (A i) :=
    ⟨⟨(i, 1), Or.inl Nat.one_ne_zero⟩⟩
  have hunion (x : I × ℕ) : ∃ i, x ∈ A i := ⟨x.1, Or.inr le_rfl⟩
  have hmodel : @Language.Theory.Model Language.order (I × ℕ) (fibres I) ∅ :=
    ⟨fun _ hm => False.elim hm⟩
  let sStar := expand Language.order (I × ℕ) (fibres I) (fun x y => ∀ i, y ∈ A i → x ∈ A i)
  obtain ⟨B, sB, hequiv, hsize, hsegments⟩ :=
    hαchain (I × ℕ) (fibres I) A hs hnonempty hunion hmodel
  have hr : @Sentence.Realize Expanded (I × ℕ) sStar representatives := by
    apply (realizes_representatives sStar).2
    intro b x
    exact ⟨(x.1, 1), fun _ _ => Or.inl Nat.one_ne_zero, rfl⟩
  have hu : @Sentence.Realize Expanded (I × ℕ) sStar uniqueness := by
    apply (realizes_uniqueness sStar).2
    rintro b x z y ⟨⟨hx, hz⟩, hxy, hzy⟩
    have hx0 : x.2 = 0 := by
      by_contra hn
      exact hx (fun _ _ => Or.inl hn)
    have hz0 : z.2 = 0 := by
      by_contra hn
      exact hz (fun _ _ => Or.inl hn)
    change x.1 = y.1 at hxy
    change z.1 = y.1 at hzy
    exact Prod.ext (hxy.trans hzy.symm) (hx0.trans hz0.symm)
  obtain ⟨b⟩ : Nonempty B := hequiv.nonempty_iff.mp ⟨(i0, 1)⟩
  have hc := countable_of_segment sB ((hequiv.realize_sentence representatives).mp hr)
    ((hequiv.realize_sentence uniqueness).mp hu) b
    (Cardinal.mk_le_aleph0_iff.mp (hsegments b).le)
  have hle := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [hsize] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle
