import OMAStatements.S_mo_413979
import Mathlib

namespace OMA_H_S

lemma rat (p : ℕ) (hp : p.Prime) (ζ : ℚ) (h1 : ζ ≠ 1) (h : ζ ^ p = 1) : p = 2 := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · exact h2
  · exact absurd ((Odd.strictMono_pow (R := ℚ) hodd).injective (a₁ := ζ) (a₂ := 1) (by simpa using h)) h1

lemma fixQ (x : OMA.S_mo_413979.Qbar) (h : ∀ σ : OMA.S_mo_413979.GQ, σ x = x) :
    ∃ q : ℚ, x = algebraMap ℚ OMA.S_mo_413979.Qbar q := by
  have : IsAlgClosure ℚ OMA.S_mo_413979.Qbar := by
    have h0 := AlgebraicClosure.isAlgebraic ℚ
    refine ⟨inferInstance, ?_⟩
    convert h0 using 1
    congr 1
    exact Subsingleton.elim (α := Algebra ℚ (AlgebraicClosure ℚ)) _ _
  have : Normal ℚ OMA.S_mo_413979.Qbar := IsAlgClosure.normal ℚ _
  have : IsGalois ℚ OMA.S_mo_413979.Qbar := ⟨⟩
  have := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (K := OMA.S_mo_413979.Qbar) x).2 h
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq.symm⟩

lemma fin (p : ℕ) (hp : p.Prime) {K : Type} [Field K] [CharZero K] (z : K) (q : ℚ) (hq : z = q)
    (h1 : z ≠ 1) (h : z ^ p = 1) : p = 2 := by
  subst hq
  refine rat p hp q ?_ ?_
  · rintro rfl; simp at h1
  · exact_mod_cast h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_413979.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · rintro ⟨ζ, h1, h⟩
      exact OMA_H_S.rat p hp ζ h1 h
    · rintro rfl
      exact ⟨-1, by norm_num, by norm_num⟩
  · intro Γ K T _ _ _ actK actT hfix p hp e he ⟨x, y, h1, h⟩ htriv
    have : ∀ σ : Γ, actK σ (e x y : K) = (e x y : K) := by
      intro σ
      have := he σ x y
      rw [htriv, htriv] at this
      exact (congrArg Units.val this).symm
    obtain ⟨q, hq⟩ := hfix _ this
    exact OMA_H_S.fin p hp _ q hq h1 h
  · intro T actT p hp e he ⟨x, y, h1, h⟩ htriv
    have : ∀ σ : OMA.S_mo_413979.GQ, σ (e x y : OMA.S_mo_413979.Qbar) = (e x y : OMA.S_mo_413979.Qbar) := by
      intro σ
      have := he σ x y
      rw [htriv, htriv] at this
      exact (congrArg Units.val this).symm
    obtain ⟨q, hq⟩ := OMA_H_S.fixQ _ this
    rw [eq_ratCast] at hq
    exact OMA_H_S.fin p hp _ q hq h1 h
  · have hm : (-1 : OMA.S_mo_413979.Qbarˣ) ≠ 1 := by
      intro h
      have h' := congrArg Units.val h
      simp at h'
      norm_num at h'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      unfold OMA.S_mo_413979.weilTwo
      rw [mul_comm x.2.val, ← two_mul, pow_mul]
      simp
    · intro x y
      unfold OMA.S_mo_413979.weilTwo
      congr 1; ring
    · rintro ⟨a, b⟩ h
      have h1 := h (0, 1)
      have h2 := h (1, 0)
      unfold OMA.S_mo_413979.weilTwo at h1 h2
      have key : ∀ c : ZMod 2, (-1 : OMA.S_mo_413979.Qbarˣ) ^ c.val = 1 → c = 0 := by
        intro c hc
        have two : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
        rcases two c with h | h
        · exact h
        · subst h
          rw [ZMod.val_one, pow_one] at hc
          exact absurd hc hm
      have ha : a = 0 := key a (by simpa [ZMod.val_one] using h1)
      have hb : b = 0 := key b (by simpa [ZMod.val_one] using h2)
      subst ha hb; rfl
    · intro σ x y
      unfold OMA.S_mo_413979.weilTwo
      rw [map_pow]
      congr 1
      ext; simp
    · unfold OMA.S_mo_413979.weilTwo
      simp [ZMod.val_one]
      norm_num
  · intro p d hp hd
    refine ⟨?_, ?_, ?_⟩
    · intro u
      unfold OMA.S_mo_413979.levelMat
      rw [Matrix.det_diagonal, Fintype.prod_sum_type]
      simp
    · rintro rfl u
      have : u = 1 := by revert u; decide
      subst this
      unfold OMA.S_mo_413979.levelMat
      rw [← Matrix.diagonal_one]
      congr 1; funext i; cases i <;> simp
    · intro h2
      have : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot OMA.S_mo_413979.Qbar p
      have h1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
      refine ⟨ζ, hζ.pow_eq_one, h1, ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨q, hq⟩ := OMA_H_S.fixQ ζ hc
      rw [eq_ratCast] at hq
      exact h2 (OMA_H_S.fin p hp ζ q hq h1 hζ.pow_eq_one)
