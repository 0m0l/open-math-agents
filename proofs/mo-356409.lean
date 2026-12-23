-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_356409

open FirstOrder

namespace MO356409Disproof

universe u v w w'

/-- A `GeneralizedPositive` bounded formula is preserved by any surjective endomorphism of a
vertex-transitive first-order structure. -/
private lemma realize_of_generalizedPositive
    {L : Language.{u, v}} {α : Type w'}
    {M : Type w} [L.Structure M]
    (h : M →[L] M) (hsurj : Function.Surjective h)
    (htrans : ∀ x y : M, ∃ e : M ≃[L] M, e x = y) :
    ∀ {n : ℕ} {ψ : L.BoundedFormula α n},
      OMA.S_mo_356409.GeneralizedPositive ψ →
      ∀ (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs → ψ.Realize (h ∘ v) (h ∘ xs) := by
  intro n ψ hψ
  induction hψ with
  | falsum =>
    intro v xs hf
    exact hf
  | verum =>
    intro v xs _
    simp
  | equal a b =>
    intro v xs heq
    simp only [Language.BoundedFormula.realize_bdEqual] at heq ⊢
    rw [← Sum.comp_elim, Language.HomClass.realize_term, Language.HomClass.realize_term, heq]
  | rel r t =>
    intro v xs hrel
    simp only [Language.BoundedFormula.realize_rel] at hrel ⊢
    have hfun : (fun i => (t i).realize (Sum.elim (h ∘ v) (h ∘ xs))) =
        h ∘ (fun i => (t i).realize (Sum.elim v xs)) := by
      ext i
      rw [← Sum.comp_elim, Language.HomClass.realize_term]
      rfl
    rw [hfun]
    exact h.map_rel r _ hrel
  | conj _ _ ih1 ih2 =>
    intro v xs hconj
    simp only [Language.BoundedFormula.realize_inf] at hconj ⊢
    exact ⟨ih1 v xs hconj.1, ih2 v xs hconj.2⟩
  | disj _ _ ih1 ih2 =>
    intro v xs hdisj
    simp only [Language.BoundedFormula.realize_sup] at hdisj ⊢
    rcases hdisj with h1 | h2
    · exact Or.inl (ih1 v xs h1)
    · exact Or.inr (ih2 v xs h2)
  | ex _ ih =>
    intro v xs hex
    simp only [Language.BoundedFormula.realize_ex] at hex ⊢
    rcases hex with ⟨x, hx⟩
    refine ⟨h x, ?_⟩
    rw [← Fin.comp_snoc]
    exact ih v (Fin.snoc xs x) hx
  | @guardedAll n φ guard _ ih =>
    intro v xs hall
    simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
      Language.BoundedFormula.realize_relabel] at hall ⊢
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨e, he⟩ := htrans (h x) x
    have hguard_x :
        Language.BoundedFormula.Realize guard
          (Sum.elim v (Fin.snoc xs x ∘ Fin.castAdd 0) ∘ fun _ : Fin 1 => Sum.inr (Fin.last n))
          (Fin.snoc xs x ∘ Fin.natAdd (n + 1)) := by
      have harg1 :
          (Sum.elim (h ∘ v) (Fin.snoc (h ∘ xs) (h x) ∘ Fin.castAdd 0) ∘
            fun _ : Fin 1 => Sum.inr (Fin.last n)) = (fun _ : Fin 1 => h x) := by
        ext i
        simp
      have harg2 :
          (Sum.elim v (Fin.snoc xs x ∘ Fin.castAdd 0) ∘
            fun _ : Fin 1 => Sum.inr (Fin.last n)) = (fun _ : Fin 1 => x) := by
        ext i
        simp
      have hfin0_1 :
          (Fin.snoc (h ∘ xs) (h x) ∘ (Fin.natAdd (n + 1) : Fin 0 → Fin (n + 1))) = default :=
        Subsingleton.elim _ _
      have hfin0_2 :
          (Fin.snoc xs x ∘ (Fin.natAdd (n + 1) : Fin 0 → Fin (n + 1))) = default :=
        Subsingleton.elim _ _
      rw [harg1, hfin0_1] at hy
      rw [harg2, hfin0_2]
      have hcomp : (e ∘ fun _ : Fin 1 => h x) = (fun _ : Fin 1 => x) := by
        ext i
        exact he
      have heq := Language.StrongHomClass.realize_formula e guard (v := fun _ : Fin 1 => h x)
      rw [hcomp] at heq
      exact heq.mpr hy
    have hφx := hall x hguard_x
    have hφhx := ih v (Fin.snoc xs x) hφx
    rw [Fin.comp_snoc] at hφhx
    exact hφhx

private lemma realize_formula_of_generalizedPositive
    {L : Language.{u, v}} {α : Type w'}
    {M : Type w} [L.Structure M]
    (h : M →[L] M) (hsurj : Function.Surjective h)
    (htrans : ∀ x y : M, ∃ e : M ≃[L] M, e x = y)
    {ψ : L.Formula α} (hψ : OMA.S_mo_356409.GeneralizedPositive ψ)
    (v : α → M) (hv : ψ.Realize v) :
    ψ.Realize (h ∘ v) := by
  change Language.BoundedFormula.Realize ψ v default at hv
  change Language.BoundedFormula.Realize ψ (h ∘ v) default
  have hstep := realize_of_generalizedPositive h hsurj htrans hψ v default hv
  have hfin0 : (h ∘ (default : Fin 0 → M)) = default := Subsingleton.elim _ _
  rw [hfin0] at hstep
  exact hstep

private def counterRel : ℕ → Type v
  | 2 => PUnit.{v + 1}
  | 4 => PUnit.{v + 1}
  | _ => PEmpty.{v + 1}

private def counterLang : Language.{u, v} where
  Functions _ := PEmpty.{u + 1}
  Relations := counterRel.{v}

private instance : counterLang.{u, v}.IsRelational := fun _ => ⟨PEmpty.elim⟩

private def relR : counterLang.{u, v}.Relations 2 := PUnit.unit

private def relQ : counterLang.{u, v}.Relations 4 := PUnit.unit

private def termsR : Fin 2 → counterLang.{u, v}.Term (Fin 2 ⊕ Fin 2) :=
  ![Language.Term.var (Sum.inr 0), Language.Term.var (Sum.inr 1)]

private def termsQ : Fin 4 → counterLang.{u, v}.Term (Fin 2 ⊕ Fin 2) :=
  ![Language.Term.var (Sum.inr 0), Language.Term.var (Sum.inr 1),
    Language.Term.var (Sum.inl 0), Language.Term.var (Sum.inl 1)]

private def counterPhi : counterLang.{u, v}.Formula (Fin 2) :=
  (((Language.Relations.boundedFormula relR termsR).imp
    (Language.Relations.boundedFormula relQ termsQ)).all).all

private lemma realize_counterPhi {M : Type w} [counterLang.{u, v}.Structure M] (a : Fin 2 → M) :
    counterPhi.{u, v}.Realize a ↔
      ∀ x₀ x₁ : M,
        Language.Structure.RelMap relR ![x₀, x₁] →
        Language.Structure.RelMap relQ ![x₀, x₁, a 0, a 1] := by
  unfold counterPhi Language.Formula.Realize
  simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
    Language.BoundedFormula.realize_rel]
  refine forall_congr' fun x₀ => forall_congr' fun x₁ => imp_congr ?_ ?_
  · refine iff_of_eq (congrArg (Language.Structure.RelMap relR) ?_)
    ext i
    match i with
    | ⟨0, _⟩ => simp [termsR]; exact Fin.snoc_last _ _
    | ⟨1, _⟩ => simp [termsR]; exact Fin.snoc_last _ _
  · refine iff_of_eq (congrArg (Language.Structure.RelMap relQ) ?_)
    ext i
    match i with
    | ⟨0, _⟩ => simp [termsQ]; exact Fin.snoc_last _ _
    | ⟨1, _⟩ => simp [termsQ]; exact Fin.snoc_last _ _
    | ⟨2, _⟩ => simp [termsQ]
    | ⟨3, _⟩ => simp [termsQ]

private lemma isClosed_counterPhi {M : Type w} [TopologicalSpace M] [counterLang.{u, v}.Structure M]
    (hclosed : OMA.S_mo_356409.HasClosedRelations counterLang.{u, v} M) :
    IsClosed {a : Fin 2 → M | counterPhi.{u, v}.Realize a} := by
  have hset :
      {a : Fin 2 → M | counterPhi.{u, v}.Realize a} =
        ⋂ x₀ : M, ⋂ x₁ : M, ⋂ (_ : Language.Structure.RelMap relR ![x₀, x₁]),
          {a : Fin 2 → M | Language.Structure.RelMap relQ ![x₀, x₁, a 0, a 1]} := by
    ext a
    simp [realize_counterPhi]
  rw [hset]
  refine isClosed_iInter fun x₀ => isClosed_iInter fun x₁ => isClosed_iInter fun _ => ?_
  have hcont : Continuous (fun a : Fin 2 → M => (![x₀, x₁, a 0, a 1] : Fin 4 → M)) := by
    refine continuous_pi fun i => ?_
    match i with
    | ⟨0, _⟩ => exact continuous_const
    | ⟨1, _⟩ => exact continuous_const
    | ⟨2, _⟩ => exact continuous_apply 0
    | ⟨3, _⟩ => exact continuous_apply 1
  exact (hclosed 4 relQ).preimage hcont

private abbrev Cantor : Type w := ULift.{w} (ℕ → Bool)

private def zeroSeq : ℕ → Bool := fun _ => false

private def e0Seq : ℕ → Bool := fun n => decide (n = 0)

private lemma e0Seq_ne_zeroSeq : e0Seq ≠ zeroSeq := by
  intro h
  have h0 := congrFun h 0
  simp [e0Seq, zeroSeq] at h0

private def diffSeq (x y : Cantor.{w}) : ℕ → Bool :=
  fun n => xor (x.down n) (y.down n)

private def shiftSeq (f : ℕ → Bool) : ℕ → Bool :=
  fun n => f (n + 1)

private def shiftFun (x : Cantor.{w}) : Cantor.{w} :=
  ULift.up (shiftSeq x.down)

private def translateFun (c : ℕ → Bool) (x : Cantor.{w}) : Cantor.{w} :=
  ULift.up (fun n => xor (x.down n) (c n))

private lemma shiftSeq_zeroSeq : shiftSeq zeroSeq = zeroSeq := by
  ext n
  rfl

private lemma shiftSeq_e0Seq : shiftSeq e0Seq = zeroSeq := by
  ext n
  simp [shiftSeq, e0Seq, zeroSeq]

private def cantorRelMap : ∀ {k : ℕ}, counterLang.{u, v}.Relations k → (Fin k → Cantor.{w}) → Prop
  | 2, _, t => diffSeq (t 0) (t 1) = zeroSeq ∨ diffSeq (t 0) (t 1) = e0Seq
  | 4, _, t =>
      (diffSeq (t 0) (t 1) = zeroSeq ∧ diffSeq (t 2) (t 3) = zeroSeq) ∨
      (diffSeq (t 0) (t 1) = zeroSeq ∧ diffSeq (t 2) (t 3) = e0Seq) ∨
      (diffSeq (t 0) (t 1) = e0Seq ∧ diffSeq (t 2) (t 3) = e0Seq)
  | 0, r, _ => PEmpty.elim r
  | 1, r, _ => PEmpty.elim r
  | 3, r, _ => PEmpty.elim r
  | _ + 5, r, _ => PEmpty.elim r

private instance cantorStruct : counterLang.{u, v}.Structure Cantor.{w} where
  funMap f := PEmpty.elim f
  RelMap := cantorRelMap.{u, v, w}

private def shiftHom : Cantor.{w} →[counterLang.{u, v}] Cantor.{w} where
  toFun := shiftFun
  map_fun' f _ := PEmpty.elim f
  map_rel' := by
    intro k r t hrel
    match k with
    | 0 => exact PEmpty.elim r
    | 1 => exact PEmpty.elim r
    | 2 =>
      have hshift :
          diffSeq (shiftFun (t 0)) (shiftFun (t 1)) = shiftSeq (diffSeq (t 0) (t 1)) := by
        ext n
        rfl
      change diffSeq (shiftFun (t 0)) (shiftFun (t 1)) = zeroSeq ∨
        diffSeq (shiftFun (t 0)) (shiftFun (t 1)) = e0Seq
      rw [hshift]
      rcases hrel with h0 | h1
      · left; rw [h0, shiftSeq_zeroSeq]
      · left; rw [h1, shiftSeq_e0Seq]
    | 3 => exact PEmpty.elim r
    | 4 =>
      have hshift01 :
          diffSeq (shiftFun (t 0)) (shiftFun (t 1)) = shiftSeq (diffSeq (t 0) (t 1)) := by
        ext n
        rfl
      have hshift23 :
          diffSeq (shiftFun (t 2)) (shiftFun (t 3)) = shiftSeq (diffSeq (t 2) (t 3)) := by
        ext n
        rfl
      change (diffSeq (shiftFun (t 0)) (shiftFun (t 1)) = zeroSeq ∧
          diffSeq (shiftFun (t 2)) (shiftFun (t 3)) = zeroSeq) ∨ _
      left
      rw [hshift01, hshift23]
      rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [h1, shiftSeq_zeroSeq], by rw [h2, shiftSeq_zeroSeq]⟩
      · exact ⟨by rw [h1, shiftSeq_zeroSeq], by rw [h2, shiftSeq_e0Seq]⟩
      · exact ⟨by rw [h1, shiftSeq_e0Seq], by rw [h2, shiftSeq_e0Seq]⟩
    | _ + 5 => exact PEmpty.elim r

private lemma shiftHom_surjective : Function.Surjective (shiftHom.{u, v, w}) := by
  intro y
  refine ⟨ULift.up (fun n => match n with | 0 => false | n + 1 => y.down n), ?_⟩
  cases y
  rfl

private def translateEquiv (c : ℕ → Bool) : Cantor.{w} ≃[counterLang.{u, v}] Cantor.{w} where
  toFun := translateFun c
  invFun := translateFun c
  left_inv := by
    intro x
    cases x with
    | up f =>
      change ULift.up (fun n => xor (xor (f n) (c n)) (c n)) = ULift.up f
      congr
      ext n
      cases f n <;> cases c n <;> rfl
  right_inv := by
    intro x
    cases x with
    | up f =>
      change ULift.up (fun n => xor (xor (f n) (c n)) (c n)) = ULift.up f
      congr
      ext n
      cases f n <;> cases c n <;> rfl
  map_fun' f _ := PEmpty.elim f
  map_rel' := by
    intro k r t
    have hdiff : ∀ x y : Cantor.{w},
        diffSeq (translateFun c x) (translateFun c y) = diffSeq x y := by
      intro x y
      ext n
      simp only [diffSeq, translateFun]
      cases x.down n <;> cases y.down n <;> cases c n <;> rfl
    match k with
    | 0 => exact PEmpty.elim r
    | 1 => exact PEmpty.elim r
    | 2 =>
      change (diffSeq (translateFun c (t 0)) (translateFun c (t 1)) = zeroSeq ∨
        diffSeq (translateFun c (t 0)) (translateFun c (t 1)) = e0Seq) ↔ _
      rw [hdiff]
      rfl
    | 3 => exact PEmpty.elim r
    | 4 =>
      change ((diffSeq (translateFun c (t 0)) (translateFun c (t 1)) = zeroSeq ∧
          diffSeq (translateFun c (t 2)) (translateFun c (t 3)) = zeroSeq) ∨
        (diffSeq (translateFun c (t 0)) (translateFun c (t 1)) = zeroSeq ∧
          diffSeq (translateFun c (t 2)) (translateFun c (t 3)) = e0Seq) ∨
        (diffSeq (translateFun c (t 0)) (translateFun c (t 1)) = e0Seq ∧
          diffSeq (translateFun c (t 2)) (translateFun c (t 3)) = e0Seq)) ↔ _
      rw [hdiff, hdiff]
      rfl
    | _ + 5 => exact PEmpty.elim r

private lemma cantor_vertex_transitive :
    ∀ x y : Cantor.{w}, ∃ e : Cantor.{w} ≃[counterLang.{u, v}] Cantor.{w}, e x = y := by
  intro x y
  refine ⟨translateEquiv.{u, v, w} (diffSeq x y), ?_⟩
  cases x with
  | up fx =>
    cases y with
    | up fy =>
      change ULift.up (fun n => xor (fx n) (xor (fx n) (fy n))) = ULift.up fy
      congr
      ext n
      cases fx n <;> cases fy n <;> rfl

private lemma cantor_hasClosedRelations [TopologicalSpace Bool] [DiscreteTopology Bool] :
    OMA.S_mo_356409.HasClosedRelations counterLang.{u, v} Cantor.{w} := by
  have hdiff_cont : ∀ {k : ℕ} (i j : Fin k),
      Continuous (fun t : Fin k → Cantor.{w} => diffSeq (t i) (t j)) := by
    intro k i j
    refine continuous_pi fun n => ?_
    have hi : Continuous (fun t : Fin k → Cantor.{w} => (t i).down n) :=
      (continuous_apply n).comp (continuous_uliftDown.comp (continuous_apply i))
    have hj : Continuous (fun t : Fin k → Cantor.{w} => (t j).down n) :=
      (continuous_apply n).comp (continuous_uliftDown.comp (continuous_apply j))
    have hxor : Continuous (fun p : Bool × Bool => xor p.1 p.2) := continuous_of_discreteTopology
    exact hxor.comp (hi.prodMk hj)
  have hclosed_eq : ∀ {k : ℕ} (i j : Fin k) (target : ℕ → Bool),
      IsClosed {t : Fin k → Cantor.{w} | diffSeq (t i) (t j) = target} := by
    intro k i j target
    exact isClosed_singleton.preimage (hdiff_cont i j)
  intro k r
  match k with
  | 0 => exact PEmpty.elim r
  | 1 => exact PEmpty.elim r
  | 2 =>
    change IsClosed ({t : Fin 2 → Cantor.{w} | diffSeq (t 0) (t 1) = zeroSeq} ∪
      {t : Fin 2 → Cantor.{w} | diffSeq (t 0) (t 1) = e0Seq})
    exact (hclosed_eq 0 1 zeroSeq).union (hclosed_eq 0 1 e0Seq)
  | 3 => exact PEmpty.elim r
  | 4 =>
    change IsClosed (({t : Fin 4 → Cantor.{w} | diffSeq (t 0) (t 1) = zeroSeq} ∩
        {t : Fin 4 → Cantor.{w} | diffSeq (t 2) (t 3) = zeroSeq}) ∪
      (({t : Fin 4 → Cantor.{w} | diffSeq (t 0) (t 1) = zeroSeq} ∩
        {t : Fin 4 → Cantor.{w} | diffSeq (t 2) (t 3) = e0Seq}) ∪
      ({t : Fin 4 → Cantor.{w} | diffSeq (t 0) (t 1) = e0Seq} ∩
        {t : Fin 4 → Cantor.{w} | diffSeq (t 2) (t 3) = e0Seq})))
    exact ((hclosed_eq 0 1 zeroSeq).inter (hclosed_eq 2 3 zeroSeq)).union
      (((hclosed_eq 0 1 zeroSeq).inter (hclosed_eq 2 3 e0Seq)).union
        ((hclosed_eq 0 1 e0Seq).inter (hclosed_eq 2 3 e0Seq)))
  | _ + 5 => exact PEmpty.elim r

end MO356409Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356409.main) := by
  intro hmain
  obtain ⟨k, σ, ψ, hgp, hequiv⟩ :=
    hmain MO356409Disproof.counterLang 2 MO356409Disproof.counterPhi
      (fun M _ _ _ _ _ hcl => MO356409Disproof.isClosed_counterPhi hcl)
  let : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  have hcl : OMA.S_mo_356409.HasClosedRelations MO356409Disproof.counterLang
      MO356409Disproof.Cantor :=
    MO356409Disproof.cantor_hasClosedRelations
  let a : Fin 2 → MO356409Disproof.Cantor :=
    ![ULift.up MO356409Disproof.zeroSeq, ULift.up MO356409Disproof.e0Seq]
  have hda : MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.e0Seq := by
    ext n
    simp [a, MO356409Disproof.diffSeq, MO356409Disproof.zeroSeq]
  have hphi_a : MO356409Disproof.counterPhi.Realize a := by
    rw [MO356409Disproof.realize_counterPhi]
    intro x₀ x₁ hR
    change (MO356409Disproof.diffSeq x₀ x₁ = MO356409Disproof.zeroSeq ∧
        MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.zeroSeq) ∨
      (MO356409Disproof.diffSeq x₀ x₁ = MO356409Disproof.zeroSeq ∧
        MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.e0Seq) ∨
      (MO356409Disproof.diffSeq x₀ x₁ = MO356409Disproof.e0Seq ∧
        MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.e0Seq)
    rw [hda]
    rcases hR with h0 | h1
    · exact Or.inr (Or.inl ⟨h0, rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, rfl⟩)
  obtain ⟨i, hσi, hψi⟩ := (hequiv MO356409Disproof.Cantor hcl a).mp hphi_a
  have hψi_shift : (ψ i).Realize (MO356409Disproof.shiftFun ∘ a) :=
    MO356409Disproof.realize_formula_of_generalizedPositive
      MO356409Disproof.shiftHom
      MO356409Disproof.shiftHom_surjective
      MO356409Disproof.cantor_vertex_transitive
      (hgp i) a hψi
  have hphi_shift : MO356409Disproof.counterPhi.Realize (MO356409Disproof.shiftFun ∘ a) :=
    (hequiv MO356409Disproof.Cantor hcl (MO356409Disproof.shiftFun ∘ a)).mpr ⟨i, hσi, hψi_shift⟩
  rw [MO356409Disproof.realize_counterPhi] at hphi_shift
  have hR01 : Language.Structure.RelMap MO356409Disproof.relR
      ![ULift.up MO356409Disproof.zeroSeq, ULift.up MO356409Disproof.e0Seq] := by
    right
    exact hda
  have hQbad := hphi_shift (ULift.up MO356409Disproof.zeroSeq)
    (ULift.up MO356409Disproof.e0Seq) hR01
  have hds :
      MO356409Disproof.diffSeq ((MO356409Disproof.shiftFun ∘ a) 0)
        ((MO356409Disproof.shiftFun ∘ a) 1) = MO356409Disproof.zeroSeq := by
    ext n
    simp [a, MO356409Disproof.shiftFun, MO356409Disproof.diffSeq,
      MO356409Disproof.shiftSeq, MO356409Disproof.zeroSeq, MO356409Disproof.e0Seq]
  change (MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.zeroSeq ∧
      MO356409Disproof.diffSeq ((MO356409Disproof.shiftFun ∘ a) 0)
        ((MO356409Disproof.shiftFun ∘ a) 1) = MO356409Disproof.zeroSeq) ∨
    (MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.zeroSeq ∧
      MO356409Disproof.diffSeq ((MO356409Disproof.shiftFun ∘ a) 0)
        ((MO356409Disproof.shiftFun ∘ a) 1) = MO356409Disproof.e0Seq) ∨
    (MO356409Disproof.diffSeq (a 0) (a 1) = MO356409Disproof.e0Seq ∧
      MO356409Disproof.diffSeq ((MO356409Disproof.shiftFun ∘ a) 0)
        ((MO356409Disproof.shiftFun ∘ a) 1) = MO356409Disproof.e0Seq) at hQbad
  rw [hda, hds] at hQbad
  rcases hQbad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · exact MO356409Disproof.e0Seq_ne_zeroSeq h
  · exact MO356409Disproof.e0Seq_ne_zeroSeq h
  · exact MO356409Disproof.e0Seq_ne_zeroSeq h.symm
