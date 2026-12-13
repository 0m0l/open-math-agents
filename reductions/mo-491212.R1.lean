import OMAStatements.S_mo_491212

/-!
# Reduction of `OMA.S_mo_491212.main` to the 3-layer rigidity and Kleitman-Rothschild asymptotics

We prove outright:
1. The exact Stirling-number decomposition of finite preorders:
   `preorderCount n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * partialOrderCount k`.
2. Normalization of the 3-layer sampling distribution:
   `∑ R : Rel n, samplingMass R = 1`.
3. The total-variation reduction: assuming
   - `H1`: almost all 3-layer sampler outputs have unique representation
     (`|Image3Layer n| / normalizer n → 1`), and
   - `H2`: the Kleitman-Rothschild asymptotic `partialOrderCount n / normalizer n → 1`,
   we deduce `preorderCount n / normalizer n → 1` (using the Stirling decomposition and
   elementary bounds on `normalizer k / normalizer n`) and hence `Tendsto totalVariation atTop (nhds 0)`.
-/

namespace OMA.R_mo_491212_R1

open Filter OMA.S_mo_491212
open scoped BigOperators

/-- Almost all sampled 3-layer pairs `(L, S)` yield distinct partial orders: the cardinality of
the image of `relationFromLayers` is asymptotically equal to `normalizer n`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
        (normalizer n : ℝ))
    Filter.atTop (nhds 1)

/-- Kleitman-Rothschild asymptotic enumeration of finite partial orders: the number of labeled
partial orders on `n` elements is asymptotically equal to `normalizer n`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ => (partialOrderCount n : ℝ) / (normalizer n : ℝ))
    Filter.atTop (nhds 1)

section

/-! ### Part 1: Stirling decomposition of finite preorders -/

private lemma card_partialOrder_congr {α β : Type*} (e : α ≃ β) :
    Nat.card {R : α → α → Bool //
      ((∀ x, R x x = true) ∧ ∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      ∀ x y, R x y = true → R y x = true → x = y} =
    Nat.card {R : β → β → Bool //
      ((∀ x, R x x = true) ∧ ∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      ∀ x y, R x y = true → R y x = true → x = y} := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨R, hR⟩ => ⟨fun x y => R (e.symm x) (e.symm y),
        ⟨⟨fun x => hR.1.1 _, fun x y z hxy hyz => hR.1.2 _ _ _ hxy hyz⟩,
         fun x y hxy hyx => by
           have := hR.2 _ _ hxy hyx
           exact e.symm.injective this⟩⟩
      invFun := fun ⟨R, hR⟩ => ⟨fun x y => R (e x) (e y),
        ⟨⟨fun x => hR.1.1 _, fun x y z hxy hyz => hR.1.2 _ _ _ hxy hyz⟩,
         fun x y hxy hyx => by
           have := hR.2 _ _ hxy hyx
           exact e.injective this⟩⟩
      left_inv := fun ⟨R, _⟩ => by
        ext x y
        simp
      right_inv := fun ⟨R, _⟩ => by
        ext x y
        simp }

private lemma finite_setoid (n : ℕ) : Finite (Setoid (Fin n)) :=
  Finite.of_injective (fun s : Setoid (Fin n) => s.r)
    (fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

private lemma card_preorder_fiber {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} =
    partialOrderCount (Nat.card (Quotient s)) := by
  classical
  have h1 :
      Nat.card {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} =
      Nat.card {P : Quotient s → Quotient s → Bool //
        ((∀ x, P x x = true) ∧ ∀ x y z, P x y = true → P y z = true → P x z = true) ∧
        ∀ x y, P x y = true → P y x = true → x = y} := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨R, hRpre, hRs⟩ =>
          ⟨fun a b => R a.out b.out,
            ⟨⟨fun a => hRpre.1 a.out, fun a b c hab hbc => hRpre.2 _ _ _ hab hbc⟩,
             fun a b hab hba => by
               have hs : s.r a.out b.out := (hRs _ _).mpr ⟨hab, hba⟩
               exact (Quotient.out_eq a).symm.trans ((Quotient.sound hs).trans (Quotient.out_eq b))⟩⟩
        invFun := fun ⟨P, hP⟩ =>
          ⟨fun x y => P (Quotient.mk s x) (Quotient.mk s y),
            ⟨⟨fun x => hP.1.1 _, fun x y z hxy hyz => hP.1.2 _ _ _ hxy hyz⟩,
             fun x y => by
               constructor
               · intro h
                 have hq : Quotient.mk s x = Quotient.mk s y := Quotient.sound h
                 dsimp only
                 rw [hq]
                 exact ⟨hP.1.1 _, hP.1.1 _⟩
               · rintro ⟨hxy, hyx⟩
                 exact Quotient.exact (hP.2 _ _ hxy hyx)⟩⟩
        left_inv := fun ⟨R, hRpre, hRs⟩ => by
          apply Subtype.ext
          funext x y
          have hx := (hRs _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s x)))
          have hy := (hRs _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s y)))
          apply Bool.eq_iff_iff.mpr
          exact ⟨fun h => hRpre.2 _ _ _ hx.2 (hRpre.2 _ _ _ h hy.1),
                 fun h => hRpre.2 _ _ _ hx.1 (hRpre.2 _ _ _ h hy.2)⟩
        right_inv := fun ⟨P, _⟩ => by
          apply Subtype.ext
          funext a b
          simp only [Quotient.out_eq] }
  rw [h1]
  have : Finite (Quotient s) := Quotient.finite s
  exact card_partialOrder_congr (Finite.equivFin (Quotient s))

private lemma card_setoid_quotient_eq (n k : ℕ) :
    Nat.card {s : Setoid (Fin n) // Nat.card (Quotient s) = k} = Nat.stirlingSecond n k := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_self]
      have : Unique {s : Setoid (Fin 0) // Nat.card (Quotient s) = 0} :=
        { default := ⟨⟨fun x _ => Fin.elim0 x, ⟨fun x => Fin.elim0 x, fun {x} _ => Fin.elim0 x,
            fun {x} _ _ => Fin.elim0 x⟩⟩, by
              have : IsEmpty (Quotient (⟨fun x _ => Fin.elim0 x, ⟨fun x => Fin.elim0 x,
                fun {x} _ => Fin.elim0 x, fun {x} _ _ => Fin.elim0 x⟩⟩ : Setoid (Fin 0))) :=
                ⟨fun q => q.inductionOn Fin.elim0⟩
              exact Nat.card_of_isEmpty⟩
          uniq := fun ⟨s, _⟩ => by
            apply Subtype.ext
            ext x
            exact Fin.elim0 x }
      exact Nat.card_unique
    | succ k =>
      simp only [Nat.stirlingSecond_zero_succ]
      have : IsEmpty {s : Setoid (Fin 0) // Nat.card (Quotient s) = k + 1} :=
        ⟨fun ⟨s, hs⟩ => by
          have : IsEmpty (Quotient s) := ⟨fun q => q.inductionOn Fin.elim0⟩
          rw [Nat.card_of_isEmpty] at hs
          omega⟩
      exact Nat.card_of_isEmpty
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_succ_zero]
      have : IsEmpty {s : Setoid (Fin (n + 1)) // Nat.card (Quotient s) = 0} :=
        ⟨fun ⟨s, hs⟩ => by
          have : Nonempty (Quotient s) := ⟨Quotient.mk s 0⟩
          have : Finite (Quotient s) := Quotient.finite s
          have hpos : 0 < Nat.card (Quotient s) := Nat.card_pos
          omega⟩
      exact Nat.card_of_isEmpty
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ, ← ih k, ← ih (k + 1)]
      have : Finite (Setoid (Fin n)) := finite_setoid n
      let T := {s : Setoid (Fin (n + 1)) // Nat.card (Quotient s) = k + 1}
      let A := {s : Setoid (Fin n) // Nat.card (Quotient s) = k}
      let B := Σ s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1}, Quotient s.1
      have hB : Nat.card B = (k + 1) * Nat.card {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1} := by
        have : Fintype {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1} := Fintype.ofFinite _
        have : ∀ s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1}, Fintype (Quotient s.1) :=
          fun s => Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hsum : ∑ s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1},
            Fintype.card (Quotient s.1) =
            ∑ _s : {s : Setoid (Fin n) // Nat.card (Quotient s) = k + 1}, (k + 1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Nat.card_eq_fintype_card, s.2]
        rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
      rw [← hB]
      have hsum_card : Nat.card (B ⊕ A) = Nat.card B + Nat.card A := by
        have : Fintype B := Fintype.ofFinite _
        have : Fintype A := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      rw [← hsum_card]
      refine Nat.card_congr ?_
      let restrict (s : Setoid (Fin (n + 1))) : Setoid (Fin n) :=
        { r := fun i j => s.r i.castSucc j.castSucc
          iseqv := ⟨fun i => s.refl _, fun h => s.symm h, fun h1 h2 => s.trans h1 h2⟩ }
      let rNew (s' : Setoid (Fin n)) (x y : Fin (n + 1)) : Prop :=
        Fin.lastCases
          (Fin.lastCases True (fun _ => False) y)
          (fun i => Fin.lastCases False (fun j => s'.r i j) y) x
      let extendNew (s' : Setoid (Fin n)) : Setoid (Fin (n + 1)) :=
        { r := rNew s'
          iseqv := ⟨fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp [rNew]
              · simp [rNew],
            fun {x y} h => by
              dsimp only [rNew] at h ⊢
              revert h
              refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
              · simp
              · simp
              · simp
              · simp only [Fin.lastCases_castSucc]; exact fun h => s'.symm h,
            fun {x y z} h1 h2 => by
              dsimp only [rNew] at h1 h2 ⊢
              revert h1 h2
              refine Fin.lastCases ?_ (fun i => ?_) x <;>
                refine Fin.lastCases ?_ (fun j => ?_) y <;>
                refine Fin.lastCases ?_ (fun l => ?_) z <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              · intro _ _; trivial
              · intro _ h; exact h
              · intro h _; exact False.elim h
              · intro h _; exact False.elim h
              · intro h _; exact False.elim h
              · intro h _; exact False.elim h
              · intro _ h; exact False.elim h
              · exact fun h1 h2 => s'.trans h1 h2⟩ }
      let rJoin (s' : Setoid (Fin n)) (c : Quotient s') (x y : Fin (n + 1)) : Prop :=
        Fin.lastCases
          (Fin.lastCases True (fun j => Quotient.mk s' j = c) y)
          (fun i => Fin.lastCases (Quotient.mk s' i = c) (fun j => s'.r i j) y) x
      let extendJoin (s' : Setoid (Fin n)) (c : Quotient s') : Setoid (Fin (n + 1)) :=
        { r := rJoin s' c
          iseqv := ⟨fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp [rJoin]
              · simp [rJoin],
            fun {x y} h => by
              dsimp only [rJoin] at h ⊢
              revert h
              refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              · exact id
              · exact id
              · exact id
              · exact fun h => s'.symm h,
            fun {x y z} h1 h2 => by
              dsimp only [rJoin] at h1 h2 ⊢
              revert h1 h2
              refine Fin.lastCases ?_ (fun i => ?_) x <;>
                refine Fin.lastCases ?_ (fun j => ?_) y <;>
                refine Fin.lastCases ?_ (fun l => ?_) z <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              · intro _ _; trivial
              · intro _ h; exact h
              · intro _ _; trivial
              · intro h1 h2; exact (Quotient.sound h2).symm.trans h1
              · intro h _; exact h
              · intro h1 h2; exact Quotient.exact (h1.trans h2.symm)
              · intro h1 h2; exact (Quotient.sound h1).trans h2
              · exact fun h1 h2 => s'.trans h1 h2⟩ }
      have hcard_new : ∀ s' : Setoid (Fin n),
          Nat.card (Quotient (extendNew s')) = Nat.card (Quotient s') + 1 := by
        intro s'
        have : Fintype (Quotient s') := Fintype.ofFinite _
        have : Fintype (Quotient (extendNew s')) := Fintype.ofFinite _
        have heq : Quotient (extendNew s') ≃ Option (Quotient s') :=
          { toFun := Quotient.lift
              (fun x => Fin.lastCases none (fun i => some (Quotient.mk s' i)) x)
              (fun x y h => by
                change rNew s' x y at h
                dsimp only [rNew] at h
                revert h
                refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
                  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
                · intro _; trivial
                · intro h; exact False.elim h
                · intro h; exact False.elim h
                · intro h; exact congrArg some (Quotient.sound h))
            invFun := fun o => o.elim (Quotient.mk (extendNew s') (Fin.last n))
              (Quotient.lift (fun i => Quotient.mk (extendNew s') i.castSucc)
                (fun i j h => Quotient.sound (by
                  change rNew s' i.castSucc j.castSucc
                  dsimp only [rNew]
                  simpa only [Fin.lastCases_castSucc] using h)))
            left_inv := fun q => Quotient.inductionOn q fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x <;> simp
            right_inv := fun o => by
              cases o with
              | none => simp
              | some q => exact Quotient.inductionOn q fun i => by simp }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
      have hcard_join : ∀ (s' : Setoid (Fin n)) (c : Quotient s'),
          Nat.card (Quotient (extendJoin s' c)) = Nat.card (Quotient s') := by
        intro s' c
        refine Nat.card_congr ?_
        exact
          { toFun := Quotient.lift
              (fun x => Fin.lastCases c (fun i => Quotient.mk s' i) x)
              (fun x y h => by
                change rJoin s' c x y at h
                dsimp only [rJoin] at h
                revert h
                refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
                  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
                · intro _; trivial
                · intro h; exact h.symm
                · intro h; exact h
                · intro h; exact Quotient.sound h)
            invFun := Quotient.lift (fun i => Quotient.mk (extendJoin s' c) i.castSucc)
              (fun i j h => Quotient.sound (by
                change rJoin s' c i.castSucc j.castSucc
                dsimp only [rJoin]
                simpa only [Fin.lastCases_castSucc] using h))
            left_inv := fun q => Quotient.inductionOn q fun x => by
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp only [Quotient.lift_mk, Fin.lastCases_last]
                refine Quotient.inductionOn c fun i => ?_
                exact Quotient.sound (by
                  change rJoin s' (Quotient.mk s' i) i.castSucc (Fin.last n)
                  dsimp only [rJoin]
                  simp only [Fin.lastCases_castSucc, Fin.lastCases_last])
              · simp
            right_inv := fun q => Quotient.inductionOn q fun i => by simp }
      have hrec_new : ∀ (s : Setoid (Fin (n + 1))),
          (¬ ∃ i : Fin n, s.r i.castSucc (Fin.last n)) → extendNew (restrict s) = s := by
        intro s hno
        ext x y
        change rNew (restrict s) x y ↔ s.r x y
        dsimp only [rNew]
        refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        · exact ⟨fun _ => s.refl _, fun _ => trivial⟩
        · exact ⟨False.elim, fun h => hno ⟨j, s.symm h⟩⟩
        · exact ⟨False.elim, fun h => hno ⟨i, h⟩⟩
        · exact Iff.rfl
      have hrec_join : ∀ (s : Setoid (Fin (n + 1))) (i₀ : Fin n),
          s.r i₀.castSucc (Fin.last n) →
          extendJoin (restrict s) (Quotient.mk (restrict s) i₀) = s := by
        intro s i₀ hi₀
        ext x y
        change rJoin (restrict s) (Quotient.mk (restrict s) i₀) x y ↔ s.r x y
        dsimp only [rJoin]
        refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        · exact ⟨fun _ => s.refl _, fun _ => trivial⟩
        · constructor
          · intro h
            have h1 : (restrict s).r j i₀ := Quotient.exact h
            exact s.symm (s.trans h1 hi₀)
          · intro h
            exact Quotient.sound (show (restrict s).r j i₀ from s.trans (s.symm h) (s.symm hi₀))
        · constructor
          · intro h
            have h1 : (restrict s).r i i₀ := Quotient.exact h
            exact s.trans h1 hi₀
          · intro h
            exact Quotient.sound (show (restrict s).r i i₀ from s.trans h (s.symm hi₀))
        · exact Iff.rfl
      exact
        { toFun := fun ⟨s, hs⟩ =>
            if h : ∃ i : Fin n, s.r i.castSucc (Fin.last n) then
              let i₀ := Classical.choose h
              have hi₀ : s.r i₀.castSucc (Fin.last n) := Classical.choose_spec h
              have heq : extendJoin (restrict s) (Quotient.mk (restrict s) i₀) = s :=
                hrec_join s i₀ hi₀
              Sum.inl ⟨⟨restrict s, by rw [← hcard_join (restrict s) (Quotient.mk (restrict s) i₀), heq, hs]⟩,
                Quotient.mk (restrict s) i₀⟩
            else
              have heq : extendNew (restrict s) = s := hrec_new s h
              Sum.inr ⟨restrict s, by
                have hc := hcard_new (restrict s)
                rw [heq, hs] at hc
                omega⟩
          invFun := fun z =>
            match z with
            | Sum.inl ⟨⟨s', hs'⟩, c⟩ => ⟨extendJoin s' c, by rw [hcard_join, hs']⟩
            | Sum.inr ⟨s', hs'⟩ => ⟨extendNew s', by rw [hcard_new, hs']⟩
          left_inv := fun ⟨s, hs⟩ => by
            by_cases h : ∃ i : Fin n, s.r i.castSucc (Fin.last n)
            · simp only [dif_pos h]
              apply Subtype.ext
              exact hrec_join s (Classical.choose h) (Classical.choose_spec h)
            · simp only [dif_neg h]
              apply Subtype.ext
              exact hrec_new s h
          right_inv := fun z => by
            cases z with
            | inl p =>
              rcases p with ⟨⟨s', hs'⟩, c⟩
              have hex : ∃ i : Fin n, (extendJoin s' c).r i.castSucc (Fin.last n) := by
                refine Quotient.inductionOn c fun i => ⟨i, by
                  change rJoin s' (Quotient.mk s' i) i.castSucc (Fin.last n)
                  dsimp only [rJoin]
                  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]⟩
              simp only [dif_pos hex]
              have hres : restrict (extendJoin s' c) = s' := by
                ext i j
                change rJoin s' c i.castSucc j.castSucc ↔ s'.r i j
                dsimp only [rJoin]
                simp only [Fin.lastCases_castSucc]
              have hspec : (extendJoin s' c).r (Classical.choose hex).castSucc (Fin.last n) :=
                Classical.choose_spec hex
              have hmk : Quotient.mk s' (Classical.choose hex) = c := by
                change rJoin s' c (Classical.choose hex).castSucc (Fin.last n) at hspec
                dsimp only [rJoin] at hspec
                simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using hspec
              congr 1
              refine Sigma.ext (Subtype.ext hres) ?_
              have hq : HEq (Quotient.mk (restrict (extendJoin s' c)) (Classical.choose hex))
                  (Quotient.mk s' (Classical.choose hex)) := by
                congr
              exact hq.trans (heq_of_eq hmk)
            | inr p =>
              rcases p with ⟨s', hs'⟩
              have hno : ¬ ∃ i : Fin n, (extendNew s').r i.castSucc (Fin.last n) := by
                rintro ⟨i, hi⟩
                change rNew s' i.castSucc (Fin.last n) at hi
                dsimp only [rNew] at hi
                simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hi
              simp only [dif_neg hno]
              congr 1
              apply Subtype.ext
              ext i j
              change rNew s' i.castSucc j.castSucc ↔ s'.r i j
              dsimp only [rNew]
              simp only [Fin.lastCases_castSucc] }

private lemma preorderCount_eq_sum (n : ℕ) :
    preorderCount n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * partialOrderCount k := by
  classical
  have : Finite (Setoid (Fin n)) := finite_setoid n
  have : Fintype (Setoid (Fin n)) := Fintype.ofFinite _
  let toSetoid (R : {R : Rel n // IsPreorder R}) : Setoid (Fin n) :=
    { r := fun x y => R.1 x y = true ∧ R.1 y x = true
      iseqv := ⟨fun x => ⟨R.2.1 x, R.2.1 x⟩,
        fun h => ⟨h.2, h.1⟩,
        fun h1 h2 => ⟨R.2.2 _ _ _ h1.1 h2.1, R.2.2 _ _ _ h2.2 h1.2⟩⟩ }
  have h1 : preorderCount n =
      ∑ s : Setoid (Fin n),
        Nat.card {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} := by
    unfold preorderCount
    have heq : {R : Rel n // IsPreorder R} ≃
        Σ s : Setoid (Fin n),
          {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} :=
      { toFun := fun R => ⟨toSetoid R, ⟨R.1, R.2, fun _ _ => Iff.rfl⟩⟩
        invFun := fun ⟨_, R, hR, _⟩ => ⟨R, hR⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, R, hR, hs⟩ => by
          have hseq : toSetoid ⟨R, hR⟩ = s := by
            ext x y
            exact (hs x y).symm
          exact Sigma.ext hseq (by cases hseq; rfl) }
    rw [Nat.card_congr heq]
    have : ∀ s : Setoid (Fin n),
        Fintype {R : Rel n // IsPreorder R ∧ ∀ x y, s.r x y ↔ R x y = true ∧ R y x = true} :=
      fun _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.card_eq_fintype_card]
  have h2 : preorderCount n = ∑ s : Setoid (Fin n), partialOrderCount (Nat.card (Quotient s)) := by
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => card_preorder_fiber s
  rw [h2]
  have hle : ∀ s : Setoid (Fin n), Nat.card (Quotient s) ∈ Finset.range (n + 1) := by
    intro s
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hsurj : Function.Surjective (Quotient.mk s) := Quotient.mk_surjective
    have hcard := Nat.card_le_card_of_surjective (Quotient.mk s) hsurj
    simpa [Nat.card_fin] using hcard
  rw [← Finset.sum_fiberwise_of_maps_to (fun s _ => hle s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ s ∈ Finset.univ.filter (fun s : Setoid (Fin n) => Nat.card (Quotient s) = k),
      partialOrderCount (Nat.card (Quotient s)) =
      ∑ _s ∈ Finset.univ.filter (fun s : Setoid (Fin n) => Nat.card (Quotient s) = k),
      partialOrderCount k := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← card_setoid_quotient_eq n k, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Part 2: Normalization of `samplingMass` -/

private lemma optionalPairs_card {n : ℕ} (L : Layering n) :
    (optionalPairs L).card =
      (Finset.univ.filter fun x : Fin n => L x = 1).card *
      (n - (Finset.univ.filter fun x : Fin n => L x = 1).card) := by
  let A := Finset.univ.filter (fun x : Fin n => L x = 0)
  let M := Finset.univ.filter (fun x : Fin n => L x = 1)
  let C := Finset.univ.filter (fun x : Fin n => L x = 2)
  have hopt : optionalPairs L = A ×ˢ M ∪ M ×ˢ C := by
    ext ⟨x, y⟩
    simp only [optionalPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, A, M, C]
    constructor
    · intro h
      have hx : (L x).val < 3 := (L x).isLt
      have hy : (L y).val < 3 := (L y).isLt
      have h01 : (L x).val = 0 ∨ (L x).val = 1 := by omega
      rcases h01 with hx0 | hx1
      · left
        exact ⟨Fin.ext hx0, Fin.ext (by omega)⟩
      · right
        exact ⟨Fin.ext hx1, Fin.ext (by omega)⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy]
  have hdisj : Disjoint (A ×ˢ M) (M ×ˢ C) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, M] at h1 h2
    have : (0 : Fin 3) = 1 := h1.1.symm.trans h2.1
    exact absurd this (by decide)
  have hpart : A.card + M.card + C.card = n := by
    have hu : A ∪ M ∪ C = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, M, C]
      have hx := (L x).isLt
      have : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
      rcases this with h0 | h1 | h2
      · left; left; exact Fin.ext h0
      · left; right; exact Fin.ext h1
      · right; exact Fin.ext h2
    have hAM : Disjoint A M := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, M] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    have hAMC : Disjoint (A ∪ M) C := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, M, C] at h1 h2
      rcases h1 with h0 | h1
      · exact absurd (h0.symm.trans h2) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
    have hcard := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hAMC, Finset.card_union_of_disjoint hAM,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  rw [hopt, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  have hAC : A.card + C.card = n - M.card := by omega
  calc A.card * M.card + M.card * C.card
      = M.card * (A.card + C.card) := by ring
    _ = M.card * (n - M.card) := by rw [hAC]

private lemma sum_powerset_card_eq_normalizer (n : ℕ) :
    (∑ L : Layering n, ((optionalPairs L).powerset).card) = normalizer n := by
  classical
  have h1 : ∀ L : Layering n, ((optionalPairs L).powerset).card =
      2 ^ ((Finset.univ.filter fun x : Fin n => L x = 1).card *
           (n - (Finset.univ.filter fun x : Fin n => L x = 1).card)) := by
    intro L
    rw [Finset.card_powerset, optionalPairs_card]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun L : Layering n => Finset.univ.filter fun x : Fin n => L x = 1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ M : Finset (Fin n),
      (∑ L ∈ Finset.univ.filter (fun L : Layering n =>
          (Finset.univ.filter fun x : Fin n => L x = 1) = M),
        2 ^ ((Finset.univ.filter fun x : Fin n => L x = 1).card *
             (n - (Finset.univ.filter fun x : Fin n => L x = 1).card))) =
      2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) := by
    intro M
    have hconst :
        (∑ L ∈ Finset.univ.filter (fun L : Layering n =>
            (Finset.univ.filter fun x : Fin n => L x = 1) = M),
          2 ^ ((Finset.univ.filter fun x : Fin n => L x = 1).card *
               (n - (Finset.univ.filter fun x : Fin n => L x = 1).card))) =
        (Finset.univ.filter (fun L : Layering n =>
            (Finset.univ.filter fun x : Fin n => L x = 1) = M)).card *
        2 ^ (M.card * (n - M.card)) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [(Finset.mem_filter.mp hL).2]
    rw [hconst]
    congr 1
    have heq : {L : Layering n // (Finset.univ.filter fun x : Fin n => L x = 1) = M} ≃
        ({x : Fin n // x ∉ M} → Bool) :=
      { toFun := fun ⟨L, _⟩ ⟨x, _⟩ => decide (L x = 2)
        invFun := fun f =>
          ⟨fun x => if hx : x ∈ M then 1 else if f ⟨x, hx⟩ then 2 else 0, by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x ∈ M
            · simp [hx]
            · simp only [dif_neg hx]
              cases f ⟨x, hx⟩ <;> simp [hx]⟩
        left_inv := fun ⟨L, hL⟩ => by
          apply Subtype.ext
          funext x
          by_cases hx : x ∈ M
          · simp only [dif_pos hx]
            have hmem : x ∈ Finset.univ.filter (fun x : Fin n => L x = 1) := by rwa [hL]
            exact (Finset.mem_filter.mp hmem).2.symm
          · simp only [dif_neg hx]
            have hnot : L x ≠ 1 := by
              intro h1
              have hmem : x ∈ Finset.univ.filter (fun x : Fin n => L x = 1) := by simp [h1]
              rw [hL] at hmem
              exact hx hmem
            by_cases h2 : L x = 2
            · simp [h2]
            · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
              have hlt := (L x).isLt
              have hne1 : (L x).val ≠ 1 := fun hv => hnot (Fin.ext hv)
              have hne2 : (L x).val ≠ 2 := fun hv => h2 (Fin.ext hv)
              exact (Fin.ext (by omega)).symm
        right_inv := fun f => by
          funext ⟨x, hx⟩
          simp only [dif_neg hx]
          cases f ⟨x, hx⟩ <;> simp }
    have hcard := Fintype.card_congr heq
    rw [Fintype.card_subtype] at hcard
    rw [hcard, Fintype.card_fun, Fintype.card_bool]
    have hcompl : Fintype.card {x : Fin n // x ∉ M} = n - M.card := by
      have hc := Fintype.card_subtype_compl (fun x : Fin n => x ∈ M)
      simp only [Fintype.card_fin, Fintype.card_coe] at hc
      exact hc
    rw [hcompl]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun M : Finset (Fin n) => M.card)
    (t := Finset.range (n + 1))
    (fun M _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using M.card_le_univ)))]
  unfold normalizer
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = b),
        2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
      (Finset.univ.filter (fun M : Finset (Fin n) => M.card = b)).card *
        (2 ^ (n - b) * 2 ^ (b * (n - b))) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(Finset.mem_filter.mp hM).2]
  rw [hconst, ← mul_assoc]
  congr 1
  congr 1
  have hpc : Finset.univ.filter (fun M : Finset (Fin n) => M.card = b) =
      Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by
    ext M
    simp [Finset.mem_powersetCard]
  rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma normalizer_pos (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) h0
  have hpos : 0 < n.choose 0 * 2 ^ (n - 0) * 2 ^ (0 * (n - 0)) := by
    simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, pow_zero, one_mul, mul_one]
    positivity
  omega

private lemma sum_samplingMass (n : ℕ) : (∑ R : Rel n, samplingMass R) = 1 := by
  classical
  have hpos : (normalizer n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normalizer_pos n).ne'
  simp only [samplingMass, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ L : Layering n,
      (∑ R : Rel n, (((optionalPairs L).powerset.filter fun S => relationFromLayers L S = R).card : ℝ)) =
      (((optionalPairs L).powerset).card : ℝ) := by
    intro L
    norm_cast
    exact (Finset.card_eq_sum_card_fiberwise (f := fun S => relationFromLayers L S)
      (fun _ _ => Finset.mem_univ _)).symm
  simp_rw [hinner]
  rw [← Nat.cast_sum, sum_powerset_card_eq_normalizer, div_self hpos]

/-! ### Part 3: Reduction of `totalVariation → 0` to `H1` and `H2` -/

private lemma relationFromLayers_isPreorder {n : ℕ} (L : Layering n)
    (S : Finset (Fin n × Fin n)) (hS : S ⊆ optionalPairs L) :
    IsPreorder (relationFromLayers L S) := by
  constructor
  · intro x
    simp [relationFromLayers]
  · intro x y z hxy hyz
    simp only [relationFromLayers, decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with rfl | ⟨hx0, hy2⟩ | hxyS
    · exact hyz
    · rcases hyz with rfl | ⟨hy0, _⟩ | hyzS
      · right; left; exact ⟨hx0, hy2⟩
      · omega
      · have h1 := (Finset.mem_filter.mp (hS hyzS)).2
        dsimp only at h1
        have := (L z).isLt
        omega
    · rcases hyz with rfl | ⟨hy0, hz2⟩ | hyzS
      · right; right; exact hxyS
      · have h1 := (Finset.mem_filter.mp (hS hxyS)).2
        dsimp only at h1
        omega
      · have h1 := (Finset.mem_filter.mp (hS hxyS)).2
        have h2 := (Finset.mem_filter.mp (hS hyzS)).2
        dsimp only at h1 h2
        have hzlt := (L z).isLt
        right; left; omega

private lemma preorderCount_pos (n : ℕ) : 0 < preorderCount n := by
  unfold preorderCount
  have : Nonempty {R : Rel n // IsPreorder R} :=
    ⟨⟨fun _ _ => true, ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩⟩⟩
  have : Finite {R : Rel n // IsPreorder R} := Subtype.finite
  exact Nat.card_pos

private lemma sum_uniformMass (n : ℕ) : (∑ R : Rel n, uniformMass R) = 1 := by
  classical
  simp only [uniformMass]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun R : Rel n => IsPreorder R)).card = preorderCount n := by
    unfold preorderCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (preorderCount_pos n).ne')

private lemma totalVariation_eq_one_sub_min (n : ℕ) :
    totalVariation n = 1 - ∑ R : Rel n, min (samplingMass R) (uniformMass R) := by
  have hpoint : ∀ R : Rel n,
      |samplingMass R - uniformMass R| =
      samplingMass R + uniformMass R - 2 * min (samplingMass R) (uniformMass R) := by
    intro R
    rcases le_total (samplingMass R) (uniformMass R) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  unfold totalVariation
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_samplingMass, sum_uniformMass]
  ring

private lemma totalVariation_nonneg (n : ℕ) : 0 ≤ totalVariation n := by
  unfold totalVariation
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma totalVariation_le_one_sub_min_ratios (n : ℕ) :
    totalVariation n ≤
      1 - min
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (normalizer n : ℝ))
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (preorderCount n : ℝ)) := by
  classical
  rw [totalVariation_eq_one_sub_min]
  apply sub_le_sub_left
  let img : Finset (Rel n) :=
    Finset.univ.filter (fun R : Rel n => ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R)
  have hnonneg : ∀ R : Rel n, 0 ≤ min (samplingMass R) (uniformMass R) := by
    intro R
    refine le_min ?_ ?_
    · unfold samplingMass
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · unfold uniformMass
      split_ifs <;> positivity
  have hsub : ∑ R ∈ img, min (samplingMass R) (uniformMass R) ≤
      ∑ R : Rel n, min (samplingMass R) (uniformMass R) :=
    Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hlower : ∀ R ∈ img,
      min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) ≤
      min (samplingMass R) (uniformMass R) := by
    intro R hR
    obtain ⟨L, S, hS, rfl⟩ := (Finset.mem_filter.mp hR).2
    refine min_le_min ?_ ?_
    · unfold samplingMass
      rw [inv_eq_one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hterm : (1 : ℝ) ≤
          (((optionalPairs L).powerset.filter fun S' =>
            relationFromLayers L S' = relationFromLayers L S).card : ℝ) := by
        norm_cast
        exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, rfl⟩⟩
      exact hterm.trans (Finset.single_le_sum
        (f := fun L' : Layering n =>
          (((optionalPairs L').powerset.filter fun S' =>
            relationFromLayers L' S' = relationFromLayers L S).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ L))
    · unfold uniformMass
      rw [if_pos (relationFromLayers_isPreorder L S hS)]
  have hsum :
      (img.card : ℝ) * min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) ≤
      ∑ R ∈ img, min (samplingMass R) (uniformMass R) := by
    calc (img.card : ℝ) * min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹)
        = ∑ _R ∈ img, min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ R ∈ img, min (samplingMass R) (uniformMass R) := Finset.sum_le_sum hlower
  have hcard_eq : (img.card : ℝ) =
      (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) := by
    norm_cast
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc min
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (normalizer n : ℝ))
        ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (preorderCount n : ℝ))
      = (img.card : ℝ) * min ((normalizer n : ℝ)⁻¹) ((preorderCount n : ℝ)⁻¹) := by
          rw [← hcard_eq, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), div_eq_mul_inv, div_eq_mul_inv]
    _ ≤ ∑ R : Rel n, min (samplingMass R) (uniformMass R) := hsum.trans hsub

private lemma stirlingSecond_le_pow (n k : ℕ) :
    Nat.stirlingSecond n k ≤ n ^ (2 * (n - k)) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      by_cases hk : k < n
      · have h1 : Nat.stirlingSecond n (k + 1) ≤ n ^ (2 * (n - (k + 1))) := ih (k + 1)
        have h2 : Nat.stirlingSecond n k ≤ n ^ (2 * (n - k)) := ih k
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        have hexp : 2 * (n - k) = 2 * (n - (k + 1)) + 2 := by omega
        have hexp1 : 2 * (n - k) = (2 * (n - (k + 1)) + 1) + 1 := by omega
        have hle1 : (k + 1) * Nat.stirlingSecond n (k + 1) ≤ (n + 1) ^ (2 * (n - (k + 1)) + 1) := by
          calc (k + 1) * Nat.stirlingSecond n (k + 1)
              ≤ (n + 1) * n ^ (2 * (n - (k + 1))) :=
                Nat.mul_le_mul (by omega) h1
            _ ≤ (n + 1) * (n + 1) ^ (2 * (n - (k + 1))) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
            _ = (n + 1) ^ (2 * (n - (k + 1)) + 1) := by rw [pow_succ']
        have hle2 : Nat.stirlingSecond n k ≤ n * (n + 1) ^ (2 * (n - (k + 1)) + 1) := by
          calc Nat.stirlingSecond n k
              ≤ n ^ (2 * (n - k)) := h2
            _ = n * n ^ (2 * (n - (k + 1)) + 1) := by rw [hexp1, pow_succ']
            _ ≤ n * (n + 1) ^ (2 * (n - (k + 1)) + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
        calc (k + 1) * Nat.stirlingSecond n (k + 1) + Nat.stirlingSecond n k
            ≤ (n + 1) ^ (2 * (n - (k + 1)) + 1) + n * (n + 1) ^ (2 * (n - (k + 1)) + 1) :=
              Nat.add_le_add hle1 hle2
          _ = (n + 1) * (n + 1) ^ (2 * (n - (k + 1)) + 1) := by ring
          _ = (n + 1) ^ (2 * (n - k)) := by rw [← pow_succ', ← hexp1]
      · by_cases hkn : k = n
        · subst hkn
          simp [Nat.stirlingSecond_eq_zero_of_lt, Nat.stirlingSecond_self]
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k + 1),
              Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]
          simp

private lemma normalizer_lower (n : ℕ) :
    2 ^ (n ^ 2 + 6 * n) ≤ ((n + 1) * normalizer n) ^ 4 := by
  let b := n / 2
  have hb_mem : b ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)) ≤ normalizer n :=
    Finset.single_le_sum (f := fun j => n.choose j * 2 ^ (n - j) * 2 ^ (j * (n - j)))
      (fun _ _ => Nat.zero_le _) hb_mem
  have hchoose : 2 ^ n ≤ (n + 1) * n.choose b := by
    rw [← Nat.sum_range_choose n]
    calc ∑ j ∈ Finset.range (n + 1), n.choose j
        ≤ ∑ _j ∈ Finset.range (n + 1), n.choose b :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
      _ = (n + 1) * n.choose b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hbase : 2 ^ (n + (n - b) + b * (n - b)) ≤ (n + 1) * normalizer n := by
    calc 2 ^ (n + (n - b) + b * (n - b))
        = 2 ^ n * 2 ^ (n - b) * 2 ^ (b * (n - b)) := by rw [pow_add, pow_add]
      _ ≤ ((n + 1) * n.choose b) * 2 ^ (n - b) * 2 ^ (b * (n - b)) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = (n + 1) * (n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b))) := by ring
      _ ≤ (n + 1) * normalizer n := Nat.mul_le_mul_left _ hterm
  have hexp : n ^ 2 + 6 * n ≤ 4 * (n + (n - b) + b * (n - b)) := by
    have hdiv : n = 2 * b + n % 2 := (Nat.div_add_mod n 2).symm
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hn : n = 2 * b := by omega
      have hsub : n - b = b := by omega
      rw [hsub, hn]
      nlinarith
    · have hn : n = 2 * b + 1 := by omega
      have hsub : n - b = b + 1 := by omega
      rw [hsub, hn]
      nlinarith
  calc 2 ^ (n ^ 2 + 6 * n)
      ≤ 2 ^ (4 * (n + (n - b) + b * (n - b))) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 ^ (n + (n - b) + b * (n - b))) ^ 4 := by rw [mul_comm, pow_mul]
    _ ≤ ((n + 1) * normalizer n) ^ 4 := Nat.pow_le_pow_left hbase 4

private lemma normalizer_upper (k : ℕ) :
    (normalizer k) ^ 4 ≤ (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) := by
  let f : ℕ → ℕ := fun b => k.choose b * 2 ^ (k - b) * 2 ^ (b * (k - b))
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := Finset.exists_max_image (Finset.range (k + 1)) f hne
  have hsum : normalizer k ≤ (k + 1) * f b₀ := by
    calc normalizer k
        = ∑ b ∈ Finset.range (k + 1), f b := rfl
      _ ≤ ∑ _b ∈ Finset.range (k + 1), f b₀ := Finset.sum_le_sum fun b hb => hb₀_max b hb
      _ = (k + 1) * f b₀ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hb₀_le : b₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₀_mem)
  have hchoose : k.choose b₀ ≤ 2 ^ k := by
    rw [← Nat.sum_range_choose k]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb₀_mem
  have hf_le : f b₀ ≤ 2 ^ (k + (k - b₀) + b₀ * (k - b₀)) := by
    calc f b₀
        = k.choose b₀ * 2 ^ (k - b₀) * 2 ^ (b₀ * (k - b₀)) := rfl
      _ ≤ 2 ^ k * 2 ^ (k - b₀) * 2 ^ (b₀ * (k - b₀)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = 2 ^ (k + (k - b₀) + b₀ * (k - b₀)) := by rw [pow_add, pow_add]
  have hexp : 4 * (k + (k - b₀) + b₀ * (k - b₀)) ≤ k ^ 2 + 6 * k + 1 := by
    zify [hb₀_le]
    nlinarith [sq_nonneg ((2 : ℤ) * (b₀ : ℤ) - ((k : ℤ) - 1))]
  calc (normalizer k) ^ 4
      ≤ ((k + 1) * f b₀) ^ 4 := Nat.pow_le_pow_left hsum 4
    _ = (k + 1) ^ 4 * (f b₀) ^ 4 := mul_pow _ _ _
    _ ≤ (k + 1) ^ 4 * (2 ^ (k + (k - b₀) + b₀ * (k - b₀))) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf_le 4)
    _ = (k + 1) ^ 4 * 2 ^ (4 * (k + (k - b₀) + b₀ * (k - b₀))) := by rw [← pow_mul, mul_comm _ 4]
    _ ≤ (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)

private lemma stirling_normalizer_tail_tendsto_zero :
    Filter.Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
          (normalizer n : ℝ))
      Filter.atTop (nhds 0) := by
  have ht8 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 8 / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)
  have ht20 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 20 / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 20 (by norm_num : (1 : ℝ) < 2)
    have hshift := h0.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 20 / (2 : ℝ) ^ (n + 1)))
        Filter.atTop (nhds (2 * 0)) := tendsto_const_nhds.mul hshift
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [pow_succ]
    ring
  have hbound_pow4 :
      Filter.Tendsto
        (fun n : ℕ =>
          ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
            (normalizer n : ℝ)) ^ 4)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ht20)
    · exact Filter.Eventually.of_forall fun n => by positivity
    · filter_upwards [ht8.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn8
      have hn8_le : (n : ℝ) ^ 8 / (2 : ℝ) ^ n ≤ 1 := le_of_lt hn8
      have hnorm_pos : (0 : ℝ) < (normalizer n : ℝ) := Nat.cast_pos.mpr (normalizer_pos n)
      have hterm : ∀ k ∈ Finset.range n,
          ((Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4 ≤
            2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hdiff_ge : (n - k) * n ≤ (n ^ 2 + 6 * n) - (k ^ 2 + 6 * k) := by
          have hk_le : k ≤ n := le_of_lt hkn
          have h1 : k ^ 2 + 6 * k ≤ n ^ 2 + 6 * n := by nlinarith
          zify [hk_le, h1]
          nlinarith
        have hnat :
            2 ^ ((n - k) * n) * (normalizer k) ^ 4 ≤
              2 * (n + 1) ^ 8 * (normalizer n) ^ 4 := by
          have h1 := normalizer_upper k
          have h2 := normalizer_lower n
          have h3 : (normalizer k) ^ 4 * 2 ^ (n ^ 2 + 6 * n) ≤
              (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) * ((n + 1) * normalizer n) ^ 4 :=
            Nat.mul_le_mul h1 h2
          have hpow_split : 2 ^ (n ^ 2 + 6 * n) =
              2 ^ (k ^ 2 + 6 * k) * 2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) := by
            rw [← pow_add, Nat.add_sub_of_le (by nlinarith : k ^ 2 + 6 * k ≤ n ^ 2 + 6 * n)]
          have hpow_cancel :
              2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4 ≤
                2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4 := by
            have h4 : 2 ^ (k ^ 2 + 6 * k) * (2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4) ≤
                2 ^ (k ^ 2 + 6 * k) * (2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4) := by
              calc 2 ^ (k ^ 2 + 6 * k) * (2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4)
                  = (normalizer k) ^ 4 * 2 ^ (n ^ 2 + 6 * n) := by rw [hpow_split]; ring
                _ ≤ (k + 1) ^ 4 * 2 ^ (k ^ 2 + 6 * k + 1) * ((n + 1) * normalizer n) ^ 4 := h3
                _ = 2 ^ (k ^ 2 + 6 * k) * (2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4) := by
                    rw [pow_succ]; ring
            exact Nat.le_of_mul_le_mul_left h4 (by positivity)
          calc 2 ^ ((n - k) * n) * (normalizer k) ^ 4
              ≤ 2 ^ ((n ^ 2 + 6 * n) - (k ^ 2 + 6 * k)) * (normalizer k) ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdiff_ge)
            _ ≤ 2 * (k + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4 := hpow_cancel
            _ ≤ 2 * (n + 1) ^ 4 * ((n + 1) * normalizer n) ^ 4 := by
                apply Nat.mul_le_mul_right
                apply Nat.mul_le_mul_left
                exact Nat.pow_le_pow_left (by omega) 4
            _ = 2 * (n + 1) ^ 8 * (normalizer n) ^ 4 := by ring
        have hnat_real :
            ((2 : ℝ) ^ n) ^ (n - k) * (normalizer k : ℝ) ^ 4 ≤
              2 * ((n + 1 : ℕ) : ℝ) ^ 8 * (normalizer n : ℝ) ^ 4 := by
          have hcast : ((2 ^ ((n - k) * n) * (normalizer k) ^ 4 : ℕ) : ℝ) ≤
              ((2 * (n + 1) ^ 8 * (normalizer n) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [Nat.cast_mul, Nat.cast_pow, mul_comm (n - k) n, pow_mul] using hcast
        have hratio_norm :
            ((normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4 ≤
              2 * ((n + 1 : ℕ) : ℝ) ^ 8 / ((2 : ℝ) ^ n) ^ (n - k) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [hnat_real]
        have hstirl : ((Nat.stirlingSecond n k : ℝ)) ^ 4 ≤ ((n : ℝ) ^ 8) ^ (n - k) := by
          have hs := Nat.pow_le_pow_left (stirlingSecond_le_pow n k) 4
          have hcast : (((Nat.stirlingSecond n k) ^ 4 : ℕ) : ℝ) ≤ (((n ^ (2 * (n - k))) ^ 4 : ℕ) : ℝ) := by
            exact_mod_cast hs
          push_cast at hcast
          calc (Nat.stirlingSecond n k : ℝ) ^ 4
              ≤ ((n : ℝ) ^ (2 * (n - k))) ^ 4 := hcast
            _ = ((n : ℝ) ^ 8) ^ (n - k) := by
                rw [← pow_mul, ← pow_mul]
                congr 1; ring
        have hpow_le : ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) ^ (n - k) ≤ (n : ℝ) ^ 8 / (2 : ℝ) ^ n := by
          have hge1 : 1 ≤ n - k := by omega
          exact pow_le_of_le_one (by positivity) hn8_le (by omega)
        calc ((Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4
            = (Nat.stirlingSecond n k : ℝ) ^ 4 * ((normalizer k : ℝ) / (normalizer n : ℝ)) ^ 4 := by
              rw [mul_div_assoc, mul_pow]
          _ ≤ ((n : ℝ) ^ 8) ^ (n - k) * (2 * ((n + 1 : ℕ) : ℝ) ^ 8 / ((2 : ℝ) ^ n) ^ (n - k)) :=
              mul_le_mul hstirl hratio_norm (by positivity) (by positivity)
          _ = 2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) ^ (n - k) := by
              rw [div_pow]; ring
          _ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)⟩
        let g : ℕ → ℝ := fun k => (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ) / (normalizer n : ℝ)
        obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range n) g hne
        have hsum_le :
            (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) / (normalizer n : ℝ) ≤
              (n : ℝ) * g k₀ := by
          rw [Finset.sum_div]
          calc ∑ k ∈ Finset.range n, g k
              ≤ ∑ _k ∈ Finset.range n, g k₀ := Finset.sum_le_sum fun k hk => hk₀_max k hk
            _ = (n : ℝ) * g k₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsum_nonneg : 0 ≤ (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
            (normalizer n : ℝ) := by positivity
        have hle_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        calc ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
                (normalizer n : ℝ)) ^ 4
            ≤ ((n : ℝ) * g k₀) ^ 4 := pow_le_pow_left₀ hsum_nonneg hsum_le 4
          _ = (n : ℝ) ^ 4 * (g k₀) ^ 4 := mul_pow _ _ _
          _ ≤ (n : ℝ) ^ 4 * (2 * ((n + 1 : ℕ) : ℝ) ^ 8 * ((n : ℝ) ^ 8 / (2 : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left (hterm k₀ hk₀_mem) (by positivity)
          _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 8 * (n : ℝ) ^ 12) / (2 : ℝ) ^ n := by ring
          _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 8 * ((n + 1 : ℕ) : ℝ) ^ 12) / (2 : ℝ) ^ n := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ (Nat.cast_nonneg n) hle_n1 12
          _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 20 / (2 : ℝ) ^ n) := by ring
          _ ≤ 2 * ((((n : ℝ) + 1) ^ 20) / (2 : ℝ) ^ n) := by
              simp [Nat.cast_add, Nat.cast_one]
  rw [Metric.tendsto_atTop] at hbound_pow4 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbound_pow4 (ε ^ 4) (pow_pos hε 4)
  refine ⟨N, fun n hn => ?_⟩
  have hnn : 0 ≤ (∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
      (normalizer n : ℝ) := by positivity
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn 4)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  by_contra hge
  push Not at hge
  have hpow : ε ^ 4 ≤
      ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
        (normalizer n : ℝ)) ^ 4 := pow_le_pow_left₀ hε.le hge 4
  linarith

private lemma preorderCount_div_normalizer_tendsto_one (h2 : H2) :
    Filter.Tendsto
      (fun n : ℕ => (preorderCount n : ℝ) / (normalizer n : ℝ))
      Filter.atTop (nhds 1) := by
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (partialOrderCount k : ℝ) ≤ C * (normalizer k : ℝ) := by
    have hev := h2.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let C : ℝ := max 2 (∑ k ∈ Finset.range N, (partialOrderCount k : ℝ) / (normalizer k : ℝ))
    refine ⟨C, le_trans (by norm_num) (le_max_left _ _), fun k => ?_⟩
    have hnorm_pos : (0 : ℝ) < (normalizer k : ℝ) := Nat.cast_pos.mpr (normalizer_pos k)
    by_cases hk : N ≤ k
    · have hlt : (partialOrderCount k : ℝ) / (normalizer k : ℝ) < 2 := hN k hk
      have hleC : (partialOrderCount k : ℝ) / (normalizer k : ℝ) ≤ C :=
        le_trans hlt.le (le_max_left _ _)
      exact (div_le_iff₀ hnorm_pos).mp hleC
    · have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle_sum : (partialOrderCount k : ℝ) / (normalizer k : ℝ) ≤
          ∑ j ∈ Finset.range N, (partialOrderCount j : ℝ) / (normalizer j : ℝ) :=
        Finset.single_le_sum (f := fun j => (partialOrderCount j : ℝ) / (normalizer j : ℝ))
          (fun _ _ => by positivity) hk_mem
      have hleC : (partialOrderCount k : ℝ) / (normalizer k : ℝ) ≤ C :=
        le_trans hle_sum (le_max_right _ _)
      exact (div_le_iff₀ hnorm_pos).mp hleC
  obtain ⟨C, hC_nonneg, hC⟩ := hbdd
  have hupper_tend :
      Filter.Tendsto
        (fun n : ℕ =>
          (partialOrderCount n : ℝ) / (normalizer n : ℝ) +
            C * ((∑ k ∈ Finset.range n, (Nat.stirlingSecond n k : ℝ) * (normalizer k : ℝ)) /
              (normalizer n : ℝ)))
        Filter.atTop (nhds 1) := by
    have h := h2.add ((tendsto_const_nhds (x := C)).mul stirling_normalizer_tail_tendsto_zero)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 hupper_tend ?_ ?_
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [preorderCount_eq_sum n, Finset.sum_range_succ, Nat.stirlingSecond_self, one_mul]
    push_cast
    linarith [show (0 : ℝ) ≤ ∑ k ∈ Finset.range n,
      (Nat.stirlingSecond n k : ℝ) * (partialOrderCount k : ℝ) by positivity]
  · intro n
    dsimp only
    rw [preorderCount_eq_sum n, Finset.sum_range_succ, Nat.stirlingSecond_self, one_mul]
    push_cast
    rw [add_div, add_comm]
    apply add_le_add le_rfl
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hCk := hC k
    have hs_nn : (0 : ℝ) ≤ (Nat.stirlingSecond n k : ℝ) := Nat.cast_nonneg _
    nlinarith

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_491212.main := by
  intro h1 h2
  refine ⟨preorderCount_eq_sum, sum_samplingMass, ?_⟩
  have hpre : Filter.Tendsto (fun n : ℕ => (preorderCount n : ℝ) / (normalizer n : ℝ))
      Filter.atTop (nhds 1) := preorderCount_div_normalizer_tendsto_one h2
  have himg_pre : Filter.Tendsto
      (fun n : ℕ =>
        (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
          (preorderCount n : ℝ))
      Filter.atTop (nhds 1) := by
    have hdiv := h1.div hpre one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [Pi.div_apply]
    have hnorm : (normalizer n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normalizer_pos n).ne'
    have hpre_ne : (preorderCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (preorderCount_pos n).ne'
    field_simp [hnorm, hpre_ne]
  have hmin : Filter.Tendsto
      (fun n : ℕ =>
        1 - min
          ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
            (normalizer n : ℝ))
          ((Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) /
            (preorderCount n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.min himg_pre)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmin
    totalVariation_nonneg totalVariation_le_one_sub_min_ratios

end OMA.R_mo_491212_R1
