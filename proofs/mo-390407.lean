import OMAStatements.S_mo_390407

/-!
The abstract free-term and Kleisli constructions are standard. See
"Syntax and Semantics for Operations with Scopes", Section 2,
https://people.cs.kuleuven.be/~tom.schrijvers/Research/papers/lics2018.pdf
for the setting of algebraic operations. The argument here constructs and
verifies the representation by primitive pairs, symbols, atoms and nil.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_390407

variable {Op X Y A : Type} {ar : Op → ℕ}

private theorem pack_injective {n : ℕ} {f g : Fin n → Datum Op X}
    (h : pack f = pack g) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack, pack] at h
    obtain ⟨h₀, hs⟩ := Datum.pair.inj h
    funext i
    exact Fin.cases h₀ (fun j => congrFun (ih hs) j) i

private theorem encode_injective {s t : Term ar X} (h : encode s = encode t) :
    s = t := by
  induction s generalizing t with
  | var x =>
    cases t with
    | var y => exact congrArg Term.var (Datum.atom.inj h)
    | app p g => cases h
  | app o f ih =>
    cases t with
    | var y => cases h
    | app p g =>
      rw [encode, encode] at h
      obtain ⟨head, tail⟩ := Datum.pair.inj h
      obtain rfl := Datum.symbol.inj head
      exact congrArg (Term.app o) (funext fun i => ih i (congrFun (pack_injective tail) i))

private theorem valid (t : Term ar X) : Well ar (encode t) := by
  induction t with
  | var x => exact .atom x
  | app o f ih => exact .app o _ ih

private theorem liftDatum {d : Datum Op X} (hd : Well ar d) :
    ∃ t : Term ar X, encode t = d := by
  induction hd with
  | atom x => exact ⟨.var x, rfl⟩
  | app o f h ih =>
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice ih
    refine ⟨.app o g, ?_⟩
    rw [encode, funext hg]

private theorem subst_pack (σ : X → Datum Op Y) {n : ℕ} (f : Fin n → Datum Op X) :
    substData σ (pack f) = pack (fun i => substData σ (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, substData, pack, ih]

private theorem natural (σ : X → Term ar Y) (t : Term ar X) :
    encode (substTerm σ t) = substData (fun x => encode (σ x)) (encode t) := by
  induction t with
  | var x => rfl
  | app o f ih =>
    rw [substTerm, encode, encode, substData, substData, subst_pack, funext ih]

private def foldTerm (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A) :
    Term ar X → A
  | .var x => η x
  | .app o f => op o (fun i => foldTerm η op (f i))

private theorem evaluation (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A) :
    ∃! e : {d : Datum Op X // Well ar d} → A, IsEvaluation η op e := by
  let decode (d : {d : Datum Op X // Well ar d}) := (liftDatum d.property).choose
  have inverse (d : {d : Datum Op X // Well ar d}) : encode (decode d) = d.val :=
    (liftDatum d.property).choose_spec
  let E (d : {d : Datum Op X // Well ar d}) := foldTerm η op (decode d)
  have he : IsEvaluation η op E := by
    constructor
    · intro x
      have hx : decode ⟨.atom x, .atom x⟩ = Term.var x := encode_injective (inverse _)
      unfold E
      rw [hx, foldTerm]
    · intro o f h
      let g (i : Fin (ar o)) := decode ⟨f i, h i⟩
      have hg : (fun i => encode (g i)) = f := funext fun i => inverse ⟨f i, h i⟩
      have ha : decode ⟨.pair (.symbol o) (pack f), .app o f h⟩ = Term.app o g := by
        apply encode_injective
        rw [inverse, encode, hg]
      unfold E
      rw [ha, foldTerm]
  refine ⟨E, he, ?_⟩
  intro e he'
  funext d
  obtain ⟨d, hd⟩ := d
  induction hd with
  | atom x => exact (he'.1 x).trans (he.1 x).symm
  | app o f h ih =>
    exact (he'.2 o f h).trans ((congrArg (op o) (funext ih)).trans (he.2 o f h).symm)

end OMA.S_mo_390407

open OMA.S_mo_390407

theorem OMA.solution : type_of% @OMA.S_mo_390407.main := by
  intro Op ar
  refine ⟨?_, ?_, fun {_} _ => rfl, fun {_} t => valid t, ?_, fun {_ _} => natural, ?_, ?_⟩
  · intro X t
    induction t with
    | var x => rfl
    | app o f ih => rw [substTerm, funext ih]
  · intro X Y Z σ τ t
    induction t with
    | var x => rfl
    | app o f ih => rw [substTerm, substTerm, substTerm, funext ih]
  · intro X Y d hd
    obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice (fun x => liftDatum (hd x))
    exact ⟨σ, hσ, fun τ hτ => funext fun x => encode_injective ((hτ x).trans (hσ x).symm)⟩
  · intro X Y σ d hσ hd
    obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice (fun x => liftDatum (hσ x))
    obtain ⟨t, rfl⟩ := liftDatum hd
    have h := valid (substTerm τ t)
    rw [natural, funext hτ] at h
    exact h
  · intro X A η op
    exact evaluation η op
