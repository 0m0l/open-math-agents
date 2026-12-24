import OMAStatements.S_mo_142761

namespace OMA.S_mo_142761

open FirstOrder Language

private def tZero {α : Type*} : L_PA.Term α :=
  Term.func PAFunc.zero ![]

private def tSucc {α : Type*} (t : L_PA.Term α) : L_PA.Term α :=
  Term.func PAFunc.succ ![t]

private def tAdd {α : Type*} (t₁ t₂ : L_PA.Term α) : L_PA.Term α :=
  Term.func PAFunc.add ![t₁, t₂]

private lemma realize_tZero {M : Type*} [L_PA.Structure M] {α : Type*} (v : α → M) :
    (tZero (α := α)).realize v = paZero M := by
  simp only [tZero, paZero, Term.realize_func]
  exact congrArg (Structure.funMap (L := L_PA) (n := 0) PAFunc.zero) (Subsingleton.elim _ _)

private lemma realize_tSucc {M : Type*} [L_PA.Structure M] {α : Type*} (v : α → M)
    (t : L_PA.Term α) :
    (tSucc t).realize v = paSucc (t.realize v) := by
  simp only [tSucc, paSucc, Term.realize_func]
  refine congrArg (Structure.funMap (L := L_PA) (n := 1) PAFunc.succ) ?_
  funext i
  fin_cases i
  rfl

private lemma realize_tAdd {M : Type*} [L_PA.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L_PA.Term α) :
    (tAdd t₁ t₂).realize v = paAdd (t₁.realize v) (t₂.realize v) := by
  simp only [tAdd, paAdd, Term.realize_func]
  refine congrArg (Structure.funMap (L := L_PA) (n := 2) PAFunc.add) ?_
  funext i
  fin_cases i <;> rfl

private lemma pa_zero_add {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ x : M, paAdd (paZero M) x = x := by
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    (tAdd tZero (Term.var (Sum.inr ()))).equal (Term.var (Sum.inr ()))
  have hreal : ∀ (p : Fin 0 → M) (x : M),
      φ.Realize (Sum.elim p (fun _ => x)) ↔ paAdd (paZero M) x = x := by
    intro p x
    simp [φ, realize_tAdd, realize_tZero]
  intro x
  rw [← hreal Fin.elim0 x]
  apply hPA.ind_schema 0 φ Fin.elim0
  · rw [hreal]
    exact hPA.add_zero (paZero M)
  · intro y hy
    rw [hreal] at hy ⊢
    rw [hPA.add_succ, hy]

private lemma pa_succ_add {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) (a : M) :
    ∀ x : M, paAdd (paSucc a) x = paSucc (paAdd a x) := by
  let φ : L_PA.Formula (Fin 1 ⊕ Unit) :=
    (tAdd (tSucc (Term.var (Sum.inl 0))) (Term.var (Sum.inr ()))).equal
      (tSucc (tAdd (Term.var (Sum.inl 0)) (Term.var (Sum.inr ()))))
  have hreal : ∀ (x : M),
      φ.Realize (Sum.elim ![a] (fun _ => x)) ↔ paAdd (paSucc a) x = paSucc (paAdd a x) := by
    intro x
    simp [φ, realize_tAdd, realize_tSucc]
  intro x
  rw [← hreal x]
  apply hPA.ind_schema 1 φ ![a]
  · rw [hreal]
    rw [hPA.add_zero, hPA.add_zero]
  · intro y hy
    rw [hreal] at hy ⊢
    rw [hPA.add_succ, hy, hPA.add_succ]

private lemma pa_zero_or_succ {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ x : M, x = paZero M ∨ ∃ y : M, x = paSucc y := by
  let xVar : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let yVar : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    ((Term.var (Sum.inr ())).equal tZero) ⊔
      BoundedFormula.ex (xVar.bdEqual (tSucc yVar))
  have hreal : ∀ (x : M),
      φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔ x = paZero M ∨ ∃ y : M, x = paSucc y := by
    intro x
    simp [φ, Formula.Realize, BoundedFormula.Realize, Term.equal, Term.bdEqual,
      realize_tZero, realize_tSucc, xVar, yVar, Fin.snoc]
  intro x
  rw [← hreal x]
  apply hPA.ind_schema 0 φ Fin.elim0
  · rw [hreal]
    exact Or.inl rfl
  · intro y _
    rw [hreal]
    exact Or.inr ⟨y, rfl⟩

private lemma pa_even_or_odd {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ x : M, (∃ y : M, paAdd y y = x) ∨
      (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x) := by
  let xVar : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let yVar : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    BoundedFormula.ex ((tAdd yVar yVar).bdEqual xVar) ⊔
      BoundedFormula.ex ((tAdd (tAdd yVar yVar) (tSucc tZero)).bdEqual xVar)
  have hreal : ∀ (x : M),
      φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔
        (∃ y : M, paAdd y y = x) ∨
        (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x) := by
    intro x
    simp [φ, Formula.Realize, BoundedFormula.Realize, Term.equal, Term.bdEqual,
      realize_tAdd, realize_tSucc, realize_tZero, xVar, yVar, Fin.snoc]
  intro x
  rw [← hreal x]
  apply hPA.ind_schema 0 φ Fin.elim0
  · rw [hreal]
    exact Or.inl ⟨paZero M, hPA.add_zero (paZero M)⟩
  · intro z hz
    rw [hreal] at hz ⊢
    rcases hz with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine Or.inr ⟨y, ?_⟩
      rw [hPA.add_succ, hPA.add_zero, hy]
    · refine Or.inl ⟨paSucc y, ?_⟩
      rw [hPA.add_succ, pa_succ_add hPA, ← hy, hPA.add_succ, hPA.add_zero]

end OMA.S_mo_142761

theorem OMA.solution : type_of% @OMA.S_mo_142761.main := by
  intro M hStr hPA
  refine ⟨OMA.S_mo_142761.pa_even_or_odd hPA, ?_⟩
  rintro ⟨m, e, he0, hem, hadd⟩
  have h0 : ∃ z : M, OMA.S_mo_142761.paAdd (OMA.S_mo_142761.paZero M) z = m :=
    ⟨m, OMA.S_mo_142761.pa_zero_add hPA m⟩
  have hm : ∃ z : M, OMA.S_mo_142761.paAdd m z = m :=
    ⟨OMA.S_mo_142761.paZero M, hPA.add_zero m⟩
  rcases OMA.S_mo_142761.pa_even_or_odd hPA (OMA.S_mo_142761.paSucc m) with
    ⟨y, hy⟩ | ⟨y, hy⟩
  · have hy_ne : y ≠ OMA.S_mo_142761.paZero M := by
      intro hy0
      rw [hy0, hPA.add_zero] at hy
      exact hPA.succ_ne_zero m hy.symm
    rcases OMA.S_mo_142761.pa_zero_or_succ hPA y with hy0 | ⟨y', hy'⟩
    · exact hy_ne hy0
    · have hy_mem : ∃ z : M, OMA.S_mo_142761.paAdd y z = m := by
        refine ⟨y', ?_⟩
        apply hPA.succ_inj
        rw [← hPA.add_succ, ← hy', hy]
      have he_eq : e ⟨y, hy_mem⟩ + e ⟨y, hy_mem⟩ = e ⟨OMA.S_mo_142761.paZero M, h0⟩ := by
        apply hadd
        right
        rw [hPA.add_zero, hy]
      rw [he0 h0, ← two_mul] at he_eq
      have h2ne : (2 : @PadicInt 2 ⟨Nat.prime_two⟩) ≠ 0 := two_ne_zero
      have hey0 : e ⟨y, hy_mem⟩ = 0 := (mul_eq_zero.mp he_eq).resolve_left h2ne
      rw [← he0 h0] at hey0
      have hinj : (⟨y, hy_mem⟩ : {x : M // ∃ z : M, OMA.S_mo_142761.paAdd x z = m}) =
          ⟨OMA.S_mo_142761.paZero M, h0⟩ := e.injective hey0
      exact hy_ne (congrArg Subtype.val hinj)
  · have hy_eq : OMA.S_mo_142761.paAdd y y = m := by
      apply hPA.succ_inj
      rw [← hPA.add_zero (OMA.S_mo_142761.paAdd y y), ← hPA.add_succ]
      exact hy
    have hy_mem : ∃ z : M, OMA.S_mo_142761.paAdd y z = m := ⟨y, hy_eq⟩
    have he_eq : e ⟨y, hy_mem⟩ + e ⟨y, hy_mem⟩ = e ⟨m, hm⟩ := by
      apply hadd
      left
      exact hy_eq
    rw [hem hm, ← two_mul] at he_eq
    have hz := congrArg (@PadicInt.toZMod 2 ⟨Nat.prime_two⟩) he_eq
    rw [map_mul, map_ofNat, map_neg, map_one] at hz
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul] at hz
    exact absurd hz (by decide)
