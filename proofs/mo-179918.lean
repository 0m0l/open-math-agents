import OMAStatements.S_mo_179918

open FirstOrder FirstOrder.Language OMA.S_mo_179918 Filter

universe u v w

namespace OMA

variable {L : FirstOrder.Language.{u,v}} {U : Type w} [L.Structure U]

def TraceApprox (D : Set U) {n : ℕ} (φ : L.Formula (Fin n ⊕ Unit)) : Prop :=
  ∀ F : Finset U, ∃ b : Fin n → U, ∀ a ∈ F,
    a ∈ D ↔ φ.Realize (Sum.elim b (fun _ : Unit => a))

lemma realize_signed_trace {B V : Type*} [Finite B] [L.Structure V]
    (P : B → Prop) [DecidablePred P] {n : ℕ} (φ : L.Formula (Fin n ⊕ Unit))
    (s : B → V) :
    (Formula.iExs (Fin n) (Formula.iInf fun a : B =>
      let θ := φ.relabel (Sum.elim Sum.inr (fun _ => Sum.inl a) : Fin n ⊕ Unit → B ⊕ Fin n)
      if P a then θ else θ.not)).Realize s ↔
    ∃ c : Fin n → V, ∀ a : B, P a ↔ φ.Realize (Sum.elim c (fun _ : Unit => s a)) := by
  simp only [Formula.realize_iExs, Formula.realize_iInf]
  apply exists_congr
  intro c
  apply forall_congr'
  intro a
  have he : Sum.elim s c ∘ (Sum.elim Sum.inr (fun _ => Sum.inl a) : Fin n ⊕ Unit → B ⊕ Fin n) =
      Sum.elim c (fun _ : Unit => s a) := by
    funext i; cases i <;> rfl
  by_cases ha : P a <;> simp [ha, he]

lemma approx_of_ext (D : Set U) {n : ℕ} (φ : L.Formula (Fin n ⊕ Unit))
    {N : Type*} [L.Structure N] (f : L.ElementaryEmbedding U N) (b : Fin n → N)
    (hb : ∀ a : U, a ∈ D ↔ φ.Realize (Sum.elim b (fun _ : Unit => f a))) :
    TraceApprox D φ := by
  classical
  intro F
  let P : ↥F → Prop := fun a => (a : U) ∈ D
  let ψ : L.Formula ↥F := Formula.iExs (Fin n) (Formula.iInf fun a : ↥F =>
    let θ := φ.relabel (Sum.elim Sum.inr (fun _ => Sum.inl a) : Fin n ⊕ Unit → ↥F ⊕ Fin n)
    if P a then θ else θ.not)
  have hN : ψ.Realize (f ∘ Subtype.val) :=
    (realize_signed_trace P φ (f ∘ Subtype.val)).2 ⟨b, fun a => hb a⟩
  have hU := (f.map_formula ψ Subtype.val).1 hN
  obtain ⟨c, hc⟩ := (realize_signed_trace P φ Subtype.val).1 hU
  exact ⟨c, fun a ha => hc ⟨a, ha⟩⟩

lemma approx_transfer (D C : Set U) (he : C ∈ e L D ∅) {n : ℕ}
    (φ : L.Formula (Fin n ⊕ Unit)) (h : TraceApprox C φ) : TraceApprox D φ := by
  classical
  intro F
  let A := ↥(∅ : Set U)
  let B := ↥F
  let inc : L →ᴸ L.sum unaryLanguage := LHom.sumInl
  let R : (L.sum unaryLanguage).Relations 1 := Sum.inr ⟨rfl⟩
  let g (a : B) : Fin n ⊕ Unit → (A ⊕ B) ⊕ Fin n :=
    Sum.elim Sum.inr (fun _ => Sum.inl (Sum.inr a))
  let ψ : (L.sum unaryLanguage).Formula A :=
    Formula.iAlls B (Formula.iExs (Fin n) (Formula.iInf fun a : B =>
      (R.formula₁ (Term.var (Sum.inl (Sum.inr a)))).iff ((inc.onFormula φ).relabel (g a))))
  have hw (X : Set U) : expansionRealize L X ∅ ψ ↔
      ∀ s : B → U, ∃ b : Fin n → U, ∀ a : B,
        s a ∈ X ↔ φ.Realize (Sum.elim b (fun _ : Unit => s a)) := by
    let _ : (L.sum unaryLanguage).Structure U := predicateExpansion L X
    let _ : inc.IsExpansionOn U := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    change ψ.Realize (fun a : A => a.val) ↔ _
    simp only [ψ, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_iInf]
    apply forall_congr'
    intro s
    apply exists_congr
    intro b
    apply forall_congr'
    intro a
    simp only [Formula.realize_iff, Formula.realize_rel₁, Term.realize_var,
      Formula.realize_relabel, LHom.realize_onFormula]
    have hv : Sum.elim (Sum.elim (fun a : A => a.val) s) b ∘ g a =
        Sum.elim b (fun _ : Unit => s a) := by
      funext i; cases i <;> rfl
    rw [hv]
    rfl
  have hc : expansionRealize L C ∅ ψ := (hw C).2 (fun s => by
    obtain ⟨b, hb⟩ := h (Finset.univ.image s)
    exact ⟨b, fun a => hb (s a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)⟩)
  obtain ⟨b, hb⟩ := (hw D).1 (he ψ |>.mp hc) Subtype.val
  exact ⟨b, fun a ha => hb ⟨a, ha⟩⟩

lemma ext_of_approx [Nonempty U] (D : Set U) {n : ℕ} (φ : L.Formula (Fin n ⊕ Unit))
    (h : TraceApprox D φ) : ExternallyDefinable L D := by
  classical
  let I := Finset (ULift.{max u v} U)
  let p : Ultrafilter I := Ultrafilter.of (atTop : Filter I)
  let M : I → Type w := fun _ => U
  let _ : ∀ i, L.Structure (M i) := fun _ => inferInstanceAs (L.Structure U)
  let _ : ∀ i, Nonempty (M i) := fun _ => inferInstanceAs (Nonempty U)
  let N := (p : Filter I).Product M
  let _ : L.Structure N := Ultraproduct.structure
  let q : (I → U) → N := fun x => (x : (p : Filter I).Product M)
  let f : L.ElementaryEmbedding U N :=
    ⟨fun a => q (fun _ => a), fun _ ψ x => by
      change ψ.Realize (fun j => q (fun _ => x j)) ↔ ψ.Realize x
      exact (Ultraproduct.realize_formula_cast (u := p) (M := M) ψ
        (fun j _ => x j)).trans (@eventually_const I (p : Filter I) _ (ψ.Realize x))⟩
  let b (F : I) := Classical.choose (h (F.image ULift.down))
  refine ⟨n, φ, N, inferInstance, f, fun i => q (fun F => b F i), fun a => ?_⟩
  let x : Fin n ⊕ Unit → I → U := Sum.elim (fun i F => b F i) (fun _ _ => a)
  have hx : (fun i => q (x i)) = Sum.elim (fun i => q (fun F => b F i)) (fun _ : Unit => f a) := by
    funext i; cases i <;> rfl
  rw [← hx]
  change a ∈ D ↔ φ.Realize (fun i => (x i : N))
  rw [Ultraproduct.realize_formula_cast (u := p) (M := M) φ x]
  have hlarge : ∀ᶠ F in (p : Filter I), ({ULift.up a} : I) ≤ F :=
    Ultrafilter.of_le (atTop : Filter I) (eventually_ge_atTop _)
  have htrace : ∀ᶠ F in (p : Filter I), a ∈ D ↔ φ.Realize (fun i => x i F) := by
    apply hlarge.mono
    intro F hF
    have ha : a ∈ F.image ULift.down :=
      Finset.mem_image.mpr ⟨ULift.up a, hF (Finset.mem_singleton_self _), rfl⟩
    have hp := Classical.choose_spec (h (F.image ULift.down)) a ha
    have hv : (fun i => x i F) = Sum.elim (b F) (fun _ : Unit => a) := by
      funext i; cases i <;> rfl
    rw [hv]
    exact hp
  exact (@eventually_const I (p : Filter I) _ (a ∈ D)).symm.trans (eventually_congr htrace)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_179918.main := by
  intro L U s κ hκ hi _ D
  constructor
  · rintro ⟨n, φ, N, sN, f, b, hb⟩
    exact ⟨n, φ, D, fun _ => Iff.rfl, OMA.approx_of_ext D φ f b hb⟩
  · rintro ⟨n, φ, C, hC, hF⟩
    have : Nonempty U := Cardinal.mk_ne_zero_iff.mp (by
      rw [hκ]
      exact (Cardinal.aleph0_pos.trans hi.aleph0_lt).ne')
    exact OMA.ext_of_approx D φ (OMA.approx_transfer D C hC φ hF)
