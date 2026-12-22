import OMAStatements.S_mo_374889

/-!
# Proof of mo-374889

`Diffeo` (orbits of the group action) and unoriented diffeomorphism are equivalence relations,
so equality of their quotient classes gives the relation itself. Concordance classes map onto
diffeomorphism classes; two classes have the same image iff a homeomorphism moves one to the
other, i.e. iff they lie in one `TopMCG`-orbit. When every homeomorphism is topologically
concordant to the identity, diffeomorphic structures are concordant, which gives the bijection,
the cardinality transfer, and the factor-two bound (representatives `s` and `rev s`).
Models: `Fin 28` with trivial homeomorphism group and `rev s = -s`, and `Bool` acted on by
`ℤ/2` with only the identity concordant to `id`.
-/

namespace OMA.mo_374889_proof

open OMA.S_mo_374889

theorem quotRel_of_eq {α : Type} {r : α → α → Prop} (hrefl : ∀ a, r a a)
    (hsymm : ∀ a b, r a b → r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun x y hxy => propext ⟨fun hax => htrans _ _ _ hax hxy,
      fun hay => htrans _ _ _ hay (hsymm _ _ hxy)⟩)
  have e : f (Quot.mk r a) = f (Quot.mk r b) := by rw [h]
  have h2 : f (Quot.mk r a) := hrefl a
  rw [e] at h2
  exact h2

section Sys

variable (S : SmoothingSystem)

theorem sm_act_inv_act (g : S.Homeo) (s : S.Smooth) : S.act (S.inv g) (S.act g s) = s := by
  rw [← S.mul_act, S.inv_mul, S.one_act]

theorem diffeo_refl (s : S.Smooth) : Diffeo S s s := ⟨S.one, S.one_act s⟩

theorem diffeo_symm (s t : S.Smooth) (h : Diffeo S s t) : Diffeo S t s := by
  obtain ⟨g, hg⟩ := h
  refine ⟨S.inv g, ?_⟩
  rw [← hg, sm_act_inv_act]

theorem diffeo_trans (s t u : S.Smooth) (h1 : Diffeo S s t) (h2 : Diffeo S t u) :
    Diffeo S s u := by
  obtain ⟨g, hg⟩ := h1
  obtain ⟨h, hh⟩ := h2
  refine ⟨S.mul h g, ?_⟩
  rw [S.mul_act, hg, hh]

theorem diffeo_of_quot {s t : S.Smooth}
    (h : Quot.mk (Diffeo S) s = Quot.mk (Diffeo S) t) : Diffeo S s t :=
  quotRel_of_eq (diffeo_refl S) (diffeo_symm S) (diffeo_trans S) h

theorem conc_of_quot {s t : S.Smooth}
    (h : Quot.mk S.Concordant s = Quot.mk S.Concordant t) : S.Concordant s t :=
  quotRel_of_eq S.conc_refl S.conc_symm S.conc_trans h

theorem conc_of_diffeo (hT : TrivialTopMCG S) {s t : S.Smooth} (h : Diffeo S s t) :
    S.Concordant s t := by
  obtain ⟨g, hg⟩ := h
  rw [← hg]
  exact S.conc_of_topConc g s (hT g)

theorem rev_orbit (R : OrientationReversal S) (s t : S.Smooth) (h : Diffeo S s t) :
    Diffeo S (R.rev s) (R.rev t) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := R.rev_diffeo g s
  exact ⟨g', by rw [hg', hg]⟩

theorem udiffeo_symm (R : OrientationReversal S) (s t : S.Smooth)
    (h : UnorientedDiffeo S R s t) : UnorientedDiffeo S R t s := by
  cases h with
  | inl h => exact Or.inl (diffeo_symm S _ _ h)
  | inr h =>
    have h2 := rev_orbit S R _ _ h
    rw [R.rev_involution] at h2
    exact Or.inr (diffeo_symm S _ _ h2)

theorem udiffeo_trans (R : OrientationReversal S) (s t u : S.Smooth)
    (h1 : UnorientedDiffeo S R s t) (h2 : UnorientedDiffeo S R t u) :
    UnorientedDiffeo S R s u := by
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (diffeo_trans S _ _ _ h1 h2)
    | inr h2 => exact Or.inr (diffeo_trans S _ _ _ (rev_orbit S R _ _ h1) h2)
  | inr h1 =>
    cases h2 with
    | inl h2 => exact Or.inr (diffeo_trans S _ _ _ h1 h2)
    | inr h2 =>
      have h3 := rev_orbit S R _ _ h1
      rw [R.rev_involution] at h3
      exact Or.inl (diffeo_trans S _ _ _ h3 h2)

theorem udiffeo_of_quot (R : OrientationReversal S) {s t : S.Smooth}
    (h : Quot.mk (UnorientedDiffeo S R) s = Quot.mk (UnorientedDiffeo S R) t) :
    UnorientedDiffeo S R s t :=
  quotRel_of_eq (fun a : S.Smooth => Or.inl (diffeo_refl S a)) (udiffeo_symm S R) (udiffeo_trans S R) h

theorem part1 (hHC : HCobordism S) :
    (∀ d : DiffeoClasses S, ∃ c : ConcClasses S, concToDiffeo S hHC c = d) ∧
    (∀ c₁ c₂ : ConcClasses S,
      concToDiffeo S hHC c₁ = concToDiffeo S hHC c₂ ↔
        ∃ m : TopMCG S, mcgAct S m c₁ = c₂) := by
  constructor
  · intro d
    induction d using Quot.ind with
    | _ s => exact ⟨Quot.mk _ s, rfl⟩
  · intro c₁ c₂
    induction c₁ using Quot.ind with
    | _ s₁ =>
    induction c₂ using Quot.ind with
    | _ s₂ =>
    constructor
    · intro h
      obtain ⟨g, hg⟩ := diffeo_of_quot S h
      refine ⟨Quot.mk _ g, ?_⟩
      show Quot.mk S.Concordant (S.act g s₁) = Quot.mk S.Concordant s₂
      rw [hg]
    · rintro ⟨m, hm⟩
      induction m using Quot.ind with
      | _ g =>
      have hm' : Quot.mk S.Concordant (S.act g s₁) = Quot.mk S.Concordant s₂ := hm
      rw [← hm']
      exact Quot.sound ⟨g, rfl⟩

theorem part2 (hHC : HCobordism S) (hT : TrivialTopMCG S) :
    (∀ s₁ s₂ : S.Smooth, S.Concordant s₁ s₂ ↔ Diffeo S s₁ s₂) ∧
    IsBijective (concToDiffeo S hHC) := by
  refine ⟨fun s₁ s₂ => ⟨hHC s₁ s₂, conc_of_diffeo S hT⟩, ?_, (part1 S hHC).1⟩
  intro c₁ c₂
  induction c₁ using Quot.ind with
  | _ s₁ =>
  induction c₂ using Quot.ind with
  | _ s₂ =>
  intro h
  exact Quot.sound (conc_of_diffeo S hT (diffeo_of_quot S h))

def pick (R : OrientationReversal S) {k : Nat} (rep : Fin k → S.Smooth) (j : Fin (2 * k)) :
    S.Smooth :=
  if h : j.val < k then rep ⟨j.val, h⟩ else R.rev (rep ⟨j.val - k, by have := j.isLt; omega⟩)

theorem pick_lt (R : OrientationReversal S) {k : Nat} (rep : Fin k → S.Smooth) (j : Fin (2 * k))
    (h : j.val < k) : pick S R rep j = rep ⟨j.val, h⟩ := by
  unfold pick
  rw [dif_pos h]

theorem pick_ge (R : OrientationReversal S) {k : Nat} (rep : Fin k → S.Smooth) (j : Fin (2 * k))
    (h : ¬ j.val < k) :
    pick S R rep j = R.rev (rep ⟨j.val - k, by have := j.isLt; omega⟩) := by
  unfold pick
  rw [dif_neg h]

theorem part3 (hHC : HCobordism S) (hT : TrivialTopMCG S) :
    (∀ k : Nat, HasCard (DiffeoClasses S) k → HasCard (ConcClasses S) k) ∧
    (∀ (R : OrientationReversal S) (k : Nat),
      IsFiniteCovered (UnorientedDiffeoClasses S R) k →
        IsFiniteCovered (ConcClasses S) (2 * k)) := by
  have hb := (part2 S hHC hT).2
  constructor
  · rintro k ⟨e, he⟩
    let e' : Fin k → ConcClasses S := fun i => Classical.choose (hb.2 (e i))
    have he' : ∀ i, concToDiffeo S hHC (e' i) = e i := fun i => Classical.choose_spec (hb.2 (e i))
    refine ⟨e', fun i j hij => ?_, fun c => ?_⟩
    · apply he.1
      rw [← he' i, ← he' j, hij]
    · obtain ⟨i, hi⟩ := he.2 (concToDiffeo S hHC c)
      exact ⟨i, hb.1 _ _ (by rw [he' i, hi])⟩
  · rintro R k ⟨f, hf⟩
    let rep : Fin k → S.Smooth := fun i => Classical.choose (Quot.exists_rep (f i))
    have hrep : ∀ i, Quot.mk _ (rep i) = f i := fun i => Classical.choose_spec (Quot.exists_rep (f i))
    refine ⟨fun j => Quot.mk _ (pick S R rep j), fun c => ?_⟩
    induction c using Quot.ind with
    | _ s =>
    obtain ⟨i, hi⟩ := hf (Quot.mk _ s)
    have hu : UnorientedDiffeo S R (rep i) s := by
      apply udiffeo_of_quot S R
      rw [hrep i, hi]
    cases hu with
    | inl h =>
      refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
      show Quot.mk _ (pick S R rep ⟨i.val, _⟩) = _
      rw [pick_lt S R rep _ i.isLt]
      exact Quot.sound (conc_of_diffeo S hT h)
    | inr h =>
      refine ⟨⟨i.val + k, by have := i.isLt; omega⟩, ?_⟩
      show Quot.mk _ (pick S R rep ⟨i.val + k, _⟩) = _
      rw [pick_ge S R rep _ (by show ¬ (i.val + k < k); omega)]
      have e : ∀ (j : Fin k), j.val = i.val → rep j = rep i := by
        intro j hj
        exact congrArg rep (Fin.ext hj)
      rw [e _ (by simp)]
      exact Quot.sound (conc_of_diffeo S hT h)

end Sys

/-! ## Models -/

def rev28 (s : Fin 28) : Fin 28 := ⟨(28 - s.val) % 28, Nat.mod_lt _ (by decide)⟩

theorem rev28_rev28 (s : Fin 28) : rev28 (rev28 s) = s := by
  apply Fin.ext
  simp only [rev28]
  have := s.isLt
  omega

def S28 : SmoothingSystem where
  Smooth := Fin 28
  Homeo := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl
  act := fun _ s => s
  one_act := fun _ => rfl
  mul_act := fun _ _ _ => rfl
  IsTopConcordant := fun _ => True
  topConc_one := trivial
  topConc_mul := fun _ _ _ _ => trivial
  topConc_inv := fun _ _ => trivial
  topConc_conj := fun _ _ _ => trivial
  Concordant := fun a b => a = b
  conc_refl := fun _ => rfl
  conc_symm := fun _ _ h => h.symm
  conc_trans := fun _ _ _ h1 h2 => h1.trans h2
  conc_of_topConc := fun _ _ _ => rfl
  conc_act := fun _ _ _ h => h

def R28 : OrientationReversal S28 where
  rev := rev28
  rev_involution := rev28_rev28
  rev_conc := fun _ _ h => congrArg rev28 h
  rev_diffeo := fun _ _ => ⟨(), rfl⟩

theorem part4 : ∃ (S : SmoothingSystem) (R : OrientationReversal S),
      HCobordism S ∧ TrivialTopMCG S ∧
      HasCard (ConcClasses S) 28 ∧ HasCard (DiffeoClasses S) 28 ∧
      IsFiniteCovered (UnorientedDiffeoClasses S R) 15 ∧
      ∃ s₁ s₂ : S.Smooth, UnorientedDiffeo S R s₁ s₂ ∧ ¬ S.Concordant s₁ s₂ := by
  refine ⟨S28, R28, fun s₁ s₂ h => ⟨(), h⟩, fun _ => trivial, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => Quot.mk _ i, fun i j h => conc_of_quot S28 h, fun c => ?_⟩
    induction c using Quot.ind with
    | _ s => exact ⟨s, rfl⟩
  · refine ⟨fun i => Quot.mk _ i, fun i j h => ?_, fun c => ?_⟩
    · obtain ⟨_, hg⟩ := diffeo_of_quot S28 h
      exact hg
    · induction c using Quot.ind with
      | _ s => exact ⟨s, rfl⟩
  · refine ⟨fun i => Quot.mk _ (⟨i.val, by have := i.isLt; omega⟩ : Fin 28), fun c => ?_⟩
    induction c using Quot.ind with
    | _ s =>
    have hs := s.isLt
    by_cases h : s.val < 15
    · refine ⟨⟨s.val, h⟩, ?_⟩
      show Quot.mk _ (⟨s.val, _⟩ : Fin 28) = Quot.mk _ s
      rfl
    · refine ⟨⟨28 - s.val, by omega⟩, ?_⟩
      apply Quot.sound
      refine Or.inr ⟨(), ?_⟩
      show rev28 ⟨28 - s.val, _⟩ = s
      apply Fin.ext
      simp only [rev28]
      omega
  · refine ⟨(1 : Fin 28), (27 : Fin 28), Or.inr ⟨(), rfl⟩, ?_⟩
    intro h
    have h' : (1 : Fin 28) = 27 := h
    exact absurd h' (by decide)

def S2 : SmoothingSystem where
  Smooth := Bool
  Homeo := Bool
  one := false
  mul := fun g h => xor g h
  inv := fun g => g
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide
  act := fun g s => xor g s
  one_act := by decide
  mul_act := by decide
  IsTopConcordant := fun g => g = false
  topConc_one := rfl
  topConc_mul := by decide
  topConc_inv := by decide
  topConc_conj := by decide
  Concordant := fun a b => a = b
  conc_refl := fun _ => rfl
  conc_symm := fun _ _ h => h.symm
  conc_trans := fun _ _ _ h1 h2 => h1.trans h2
  conc_of_topConc := by decide
  conc_act := fun _ _ _ h => by rw [h]

theorem part5 : ∃ S : SmoothingSystem,
      HCobordism S ∧ ¬ TrivialTopMCG S ∧
      ∃ s₁ s₂ : S.Smooth, Diffeo S s₁ s₂ ∧ ¬ S.Concordant s₁ s₂ := by
  refine ⟨S2, fun s₁ s₂ h => ⟨false, ?_⟩, fun h => ?_, false, true, ⟨true, rfl⟩, ?_⟩
  · show xor false s₁ = s₂
    rw [← h]
    cases s₁ <;> rfl
  · have h' : true = false := h true
    exact absurd h' (by decide)
  · intro h
    have h' : false = true := h
    exact absurd h' (by decide)

end OMA.mo_374889_proof

theorem OMA.solution : type_of% @OMA.S_mo_374889.main :=
  ⟨fun S hHC => OMA.mo_374889_proof.part1 S hHC,
   fun S hHC hT => OMA.mo_374889_proof.part2 S hHC hT,
   fun S hHC hT => OMA.mo_374889_proof.part3 S hHC hT,
   OMA.mo_374889_proof.part4, OMA.mo_374889_proof.part5⟩
