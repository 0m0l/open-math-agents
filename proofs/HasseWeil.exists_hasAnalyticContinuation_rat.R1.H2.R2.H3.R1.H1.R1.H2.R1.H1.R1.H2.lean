import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# From projective sign consistency to Dirichlet characters

For an arbitrary family of units, assigned signs extend to a quadratic
character if their product is positive on every square relation. A
separating character of an elementary two-group gives the extension.
-/

namespace QuadraticSigns

variable {G : Type} [CommGroup G] [Finite G]

lemma separate (H : Subgroup (G × ℤˣ)) (hs : ∀ x : G × ℤˣ, x ^ 2 ∈ H)
    (hn : ((1, -1) : G × ℤˣ) ∉ H) :
    ∃ χ : G →* ℤˣ, ∀ g s, (g,s) ∈ H → χ g = s := by
  classical
  have : Finite ℤˣ := Finite.of_surjective (fun b : Bool => if b then (1 : ℤˣ) else -1) (by
    intro u
    rcases Int.units_eq_one_or u with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩)
  let Q := (G × ℤˣ) ⧸ H
  let q := QuotientGroup.mk' H
  have he : Monoid.exponent Q ∣ 2 := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hs x)
  have : HasEnoughRootsOfUnity ℤ 2 :=
    ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩, rootsOfUnity.isCyclic ℤ 2⟩
  have : HasEnoughRootsOfUnity ℤ (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd ℤ he
  have hq : q (1,-1) ≠ 1 := fun h => hn ((QuotientGroup.eq_one_iff _).mp h)
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℤ hq
  let π := φ.comp q
  have sign (s : ℤˣ) : π (1,s) = s := by
    rcases Int.units_eq_one_or s with rfl|rfl
    · exact map_one π
    · exact (Int.units_eq_one_or _).resolve_left hφ
  refine ⟨π.comp (MonoidHom.inl G ℤˣ), ?_⟩
  intro g s h
  change π (g,1) = s
  have h1 : π (g,s) = 1 := by
    have hm : q (g,s) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    exact (congrArg φ hm).trans (map_one φ)
  have hx : (g,1) = (g,s) * (1,s) := by simp [Int.units_mul_self]
  rw [hx, map_mul, h1, one_mul, sign]

lemma extend {I : Type} (a : I → G) (ε : I → ℤˣ)
    (ok : ∀ l : List I, IsSquare (l.map a).prod → (l.map ε).prod = 1) :
    ∃ χ : G →* ℤˣ, ∀ i : I, χ (a i) = ε i := by
  let H : Subgroup (G × ℤˣ) := {
    carrier := {x | ∃ l : List I, IsSquare (x.1 * (l.map a).prod) ∧ x.2 = (l.map ε).prod}
    one_mem' := ⟨[],by simp⟩
    mul_mem' := by
      rintro x y ⟨l,hl,el⟩ ⟨r,hr,er⟩
      refine ⟨l ++ r, ?_, ?_⟩
      · simp only [Prod.fst_mul, List.map_append, List.prod_append]
        rw [mul_mul_mul_comm]
        exact hl.mul hr
      · simp only [Prod.snd_mul, List.map_append, List.prod_append, el, er]
    inv_mem' := by
      rintro x ⟨l,hl,el⟩
      refine ⟨l, ?_, ?_⟩
      · have aux : IsSquare (x.1⁻¹*x.1⁻¹) := ⟨_,rfl⟩
        simpa only [mul_assoc, inv_mul_cancel_left, Prod.fst_inv] using aux.mul hl
      · simp only [Prod.snd_inv, Int.units_inv_eq_self, el] }
  have hs (x : G × ℤˣ) : x ^ 2 ∈ H := by
    refine ⟨[], ?_, ?_⟩
    · simp only [sq, Prod.fst_mul, List.map_nil, List.prod_nil, mul_one]
      exact ⟨x.1,rfl⟩
    · simp [Int.units_sq]
  have hn : ((1,-1) : G × ℤˣ) ∉ H := by
    rintro ⟨l,hl,el⟩
    have he : (-1 : ℤˣ) = 1 := el.trans (ok l (by simpa using hl))
    exact (by decide : (-1 : ℤˣ) ≠ 1) he
  obtain ⟨χ,hχ⟩ := separate H hs hn
  refine ⟨χ, fun i => hχ _ _ ?_⟩
  refine ⟨[i], ?_, ?_⟩
  · exact ⟨a i, by simp⟩
  · simp

theorem quadratic {I : Type} {m : ℕ} [NeZero m] (a : I → ZMod m) (ha : ∀ i, IsUnit (a i))
    (ε : I → ℤˣ) (ok : ∀ l : List I, IsSquare (l.map a).prod → (l.map ε).prod = 1) :
    ∃ ψ : MulChar (ZMod m) ℤ, ψ.IsQuadratic ∧ ∀ i, ψ (a i) = (ε i : ℤ) := by
  let u := fun i => (ha i).unit
  have hu : ∀ l : List I, IsSquare (l.map u).prod → (l.map ε).prod = 1 := by
    intro l h
    apply ok
    have he : ((l.map u).prod : ZMod m) = (l.map a).prod := by
      clear h
      induction l with
      | nil => simp
      | cons i l ih => simp only [List.map_cons, List.prod_cons, Units.val_mul, ih]; rfl
    rw [← he]
    obtain ⟨x,hx⟩ := h
    exact ⟨x, by rw [hx, Units.val_mul]⟩
  obtain ⟨χ,hχ⟩ := extend u ε hu
  refine ⟨MulChar.ofUnitHom χ, ?_, ?_⟩
  · intro x
    by_cases h : IsUnit x
    · obtain ⟨v,rfl⟩ := h
      rw [MulChar.ofUnitHom_coe]
      rcases Int.units_eq_one_or (χ v) with e|e <;> simp [e]
    · exact Or.inl (MulChar.map_nonunit _ h)
  · intro i
    change MulChar.ofUnitHom χ (u i).val = _
    rw [MulChar.ofUnitHom_coe, hχ]

end QuadraticSigns

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro m hm I a hu ε h
  have : NeZero m := ⟨hm.ne'⟩
  exact QuadraticSigns.quadratic a hu ε h
