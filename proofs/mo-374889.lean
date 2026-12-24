import OMAStatements.S_mo_374889
import Mathlib

-- Problem: mo-374889
-- Upstream: https://mathoverflow.net/questions/374889
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_374889
namespace OMA.Aux_mo_374889

variable (S : SmoothingSystem) (hc : HCobordism S)

lemma dex {a b : S.Smooth} (h : Quot.mk (Diffeo S) a = Quot.mk _ b) :
    Diffeo S a b := by
  let r : Setoid S.Smooth := {
    r := Diffeo S
    iseqv := by
      constructor
      · exact fun x => ⟨S.one, S.one_act x⟩
      · rintro x _ ⟨g, rfl⟩
        exact ⟨S.inv g, by rw [← S.mul_act, S.inv_mul, S.one_act]⟩
      · rintro x _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
        exact ⟨S.mul k g, S.mul_act _ _ _⟩ }
  exact @Quotient.exact _ r a b h

include hc in
lemma onto : ∀ d, ∃ c, concToDiffeo S hc c = d := by
  intro d
  induction d using Quot.ind with
  | _ x => exact ⟨Quot.mk _ x, rfl⟩

lemma dc (ht : TrivialTopMCG S) {a b} (h : Diffeo S a b) : S.Concordant a b := by
  obtain ⟨g, rfl⟩ := h
  exact S.conc_of_topConc g a (ht g)

include hc in
lemma bij (ht : TrivialTopMCG S) : IsBijective (concToDiffeo S hc) := by
  refine ⟨?_, onto S hc⟩
  intro a b
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y => exact fun h => Quot.sound (dc S ht (dex S (a := x) (b := y) h))

lemma transfer {A B : Type} {f : A → B} (hf : IsBijective f) {k} (h : HasCard B k) :
    HasCard A k := by
  obtain ⟨e, hi, hs⟩ := h
  choose g hg using hf.2
  refine ⟨fun i => g (e i), fun i j he => hi i j ?_, ?_⟩
  · simpa only [hg] using congrArg f he
  · intro a
    obtain ⟨i, hi'⟩ := hs (f a)
    exact ⟨i, hf.1 _ _ ((hg _).trans hi')⟩

lemma cover (ht : TrivialTopMCG S) (R : OrientationReversal S) (k : ℕ)
    (h : IsFiniteCovered (UnorientedDiffeoClasses S R) k) :
    IsFiniteCovered (ConcClasses S) (2 * k) := by
  let q : S.Smooth → ConcClasses S := Quot.mk S.Concordant
  let u := Quot.mk (UnorientedDiffeo S R)
  let pair := fun x => ({q x, q (R.rev x)} : Set (ConcClasses S))
  have same {x y} (hd : Diffeo S x y) : pair x = pair y := by
    have hh := dc S ht hd
    have e : q x = q y := Quot.sound hh
    have er : q (R.rev x) = q (R.rev y) := Quot.sound (R.rev_conc _ _ hh)
    unfold pair
    rw [e, er]
  have well : ∀ x y, UnorientedDiffeo S R x y → pair x = pair y := by
    rintro x y (hd | hd)
    · exact same hd
    · rw [← same hd]
      unfold pair
      rw [R.rev_involution, Set.pair_comm]
  obtain ⟨f, hf⟩ := h
  have reps : ∀ i, ∃ x, u x = f i := fun i => Quot.exists_rep (f i)
  choose a ha using reps
  let E : Fin (2 * k) ≃ Fin 2 × Fin k := finProdFinEquiv.symm
  let F := fun p : Fin 2 × Fin k => if p.1 = 0 then q (a p.2) else q (R.rev (a p.2))
  refine ⟨F ∘ E, ?_⟩
  intro c
  induction c using Quot.ind with
  | _ x =>
    obtain ⟨i, hi⟩ := hf (u x)
    have hp : pair (a i) = pair x :=
      congrArg (Quot.lift pair well) ((ha i).trans hi)
    have hm : q x ∈ pair (a i) := by rw [hp]; exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hm with he | he
    · exact ⟨E.symm (0,i), by rw [Function.comp_apply, E.apply_symm_apply]; exact he.symm⟩
    · exact ⟨E.symm (1,i), by rw [Function.comp_apply, E.apply_symm_apply]; exact (Set.mem_singleton_iff.mp he).symm⟩

open scoped Fin.CommRing

def model (t : Fin 28) : SmoothingSystem where
  Smooth := Fin 28
  Homeo := Fin 28
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel
  act g x := t * g + x
  one_act := by simp
  mul_act := by simp [mul_add, add_assoc]
  IsTopConcordant g := t * g = 0
  topConc_one := mul_zero _
  topConc_mul := by intro g h a b; rw [mul_add, a, b, zero_add]
  topConc_inv := by intro g a; rw [mul_neg, a, neg_zero]
  topConc_conj := by intro g h a; rw [add_right_comm, add_neg_cancel, zero_add]; exact a
  Concordant := Eq
  conc_refl := Eq.refl
  conc_symm := fun _ _ => Eq.symm
  conc_trans := fun _ _ _ => Eq.trans
  conc_of_topConc := by intro g x a; rw [a, zero_add]
  conc_act := by rintro g x _ rfl; rfl

lemma cob (t) : HCobordism (model t) := by
  intro x y h
  exact ⟨(model t).one, ((model t).one_act x).trans h⟩

def rev : OrientationReversal (model 0) where
  rev := fun x : Fin 28 => -x
  rev_involution := fun x : Fin 28 => neg_neg x
  rev_conc := fun _ _ h => congrArg (fun x : Fin 28 => -x) h
  rev_diffeo := by
    intro g x
    change Fin 28 at g x
    exact ⟨g, by change (0 : Fin 28) * g + -x = -(0 * g + x); simp⟩

lemma cardEq {r : Fin 28 → Fin 28 → Prop} (hr : ∀ a b, r a b → a = b) :
    HasCard (Quot r) 28 := by
  refine ⟨Quot.mk r, fun i j h => congrArg (Quot.lift id hr) h, ?_⟩
  exact fun x => Quot.exists_rep x

def embed (i : Fin 15) : Fin 28 := ⟨i.val, by omega⟩

lemma small : IsFiniteCovered (UnorientedDiffeoClasses (model 0) rev) 15 := by
  have rep : ∀ x : Fin 28, ∃ i : Fin 15, embed i = x ∨ -embed i = x := by decide
  refine ⟨fun i => Quot.mk _ (embed i), ?_⟩
  intro c
  induction c using Quot.ind with
  | _ x =>
    obtain ⟨i, hi⟩ := rep x
    refine ⟨i, Quot.sound ?_⟩
    rcases hi with h | h
    · exact Or.inl (cob 0 _ _ h)
    · exact Or.inr (cob 0 _ _ h)

end OMA.Aux_mo_374889
open OMA.Aux_mo_374889

theorem OMA.solution : type_of% @OMA.S_mo_374889.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S hc
    refine ⟨onto S hc, ?_⟩
    intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        constructor
        · intro h
          obtain ⟨g, hg⟩ := dex S (a := x) (b := y) h
          exact ⟨Quot.mk _ g, congrArg (Quot.mk S.Concordant) hg⟩
        · rintro ⟨m, hm⟩
          induction m using Quot.ind with
          | _ g =>
            exact (Quot.sound (show Diffeo S x (S.act g x) from ⟨g, rfl⟩)).trans
              (congrArg (concToDiffeo S hc) hm)
  · intro S hc ht
    exact ⟨fun x y => ⟨hc x y, dc S ht⟩, bij S hc ht⟩
  · intro S hc ht
    exact ⟨fun _ => transfer (bij S hc ht), cover S ht⟩
  · have ht : TrivialTopMCG (model 0) := fun g : Fin 28 => zero_mul g
    refine ⟨model 0, rev, cob 0, ht, cardEq (r := Eq) (fun _ _ h => h),
      cardEq (r := Diffeo (model 0)) (fun _ _ h => dc _ ht h), small,
      (1 : Fin 28), (-1 : Fin 28), Or.inr ?_, ?_⟩
    · exact cob 0 _ _ rfl
    · exact show (1 : Fin 28) ≠ -1 by decide
  · refine ⟨model 1, cob 1, ?_, (0 : Fin 28), (1 : Fin 28), ⟨(1 : Fin 28), ?_⟩, ?_⟩
    · intro ht
      exact (show (1 : Fin 28) * 1 ≠ 0 by decide) (ht (1 : Fin 28))
    · rfl
    · exact show (0 : Fin 28) ≠ 1 by decide
