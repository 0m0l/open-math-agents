import OMAStatements.S_mo_376168

open OMA.S_mo_376168

universe u v w

namespace OMA.Mo376168

lemma generated_unique {I : Type u} {X : I → Type v}
    {G : ∀ i j, (X i ≃ X j) → Prop}
    (h : ∀ i (e : X i ≃ X i), Generated G e → e = Equiv.refl _)
    {i j : I} {e f : X i ≃ X j} (he : Generated G e) (hf : Generated G f) :
    e = f := by
  have hh : e.trans f.symm = Equiv.refl (X i) :=
    h i _ (Generated.comp he (Generated.inv hf))
  apply Equiv.ext
  intro x
  apply f.symm.injective
  change f.symm (e x) = f.symm (f x)
  rw [f.symm_apply_apply]
  exact congrArg (fun g : X i ≃ X i => g x) hh

lemma generated_cast {I : Type u} {X : I → Type v}
    {G : ∀ i j, (X i ≃ X j) → Prop}
    {U : Type w} (r : U → I) {q t : U} (p : q = t) :
    Generated G (Equiv.cast (congrArg (fun a => X (r a)) p)) := by
  cases p
  simpa using (Generated.id (G := G) (r q))

end OMA.Mo376168

open OMA.Mo376168

theorem OMA.solution : type_of% @OMA.S_mo_376168.main := by
  intro I X G
  constructor
  · intro h
    let R : Setoid I :=
      { r := fun i j => ∃ e : X i ≃ X j, Generated G e
        iseqv := ⟨fun i => ⟨Equiv.refl _, Generated.id i⟩,
          fun ⟨e, he⟩ => ⟨e.symm, Generated.inv he⟩,
          fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e.trans f, Generated.comp he hf⟩⟩ }
    let U := Quotient R
    let code : I → U := Quotient.mk R
    have hs : Function.Surjective code := by
      intro q
      refine Quotient.inductionOn q ?_
      intro i
      exact ⟨i, rfl⟩
    let rep : U → I := fun q => Classical.choose (hs q)
    have hrep (q : U) : code (rep q) = q := Classical.choose_spec (hs q)
    have hn (i : I) : ∃ e : X i ≃ X (rep (code i)), Generated G e :=
      Quotient.exact (hrep (code i)).symm
    let n (i : I) : X i ≃ X (rep (code i)) := Classical.choose (hn i)
    have ng (i : I) : Generated G (n i) := Classical.choose_spec (hn i)
    have ht (i j : I) (p : code i = code j) :
        Generated G (((n i).trans (Equiv.cast (congrArg (fun q => X (rep q)) p))).trans
          (n j).symm) :=
      Generated.comp (Generated.comp (ng i) (generated_cast rep p)) (Generated.inv (ng j))
    refine ⟨U, code, fun q => X (rep q), n, hs, ?_⟩
    intro i j e
    constructor
    · intro he
      have p : code i = code j := Quotient.sound (show R.r i j from ⟨e, he⟩)
      exact ⟨p, generated_unique h he (ht i j p)⟩
    · rintro ⟨p, rfl⟩
      exact ht i j p
  · rintro ⟨U, code, El, n, hs, h⟩ i e he
    obtain ⟨p, heq⟩ := (h i i e).mp he
    rw [heq]
    apply Equiv.ext
    intro x
    change (n i).symm ((n i) x) = x
    exact (n i).symm_apply_apply x
