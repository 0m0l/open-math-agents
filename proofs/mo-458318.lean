import OMAStatements.S_mo_458318
import Mathlib

open OMA.S_mo_458318

namespace OMA.P_mo_458318

lemma charCriterion (K E : Type) [CommGroup K] [CommGroup E]
    (D : QuadExtCharData K E) (χ : E → Bool) (h : IsQuadChar χ) :
    ((∀ x, χ (D.iota x) = D.chiEK x) →
      (∃ y, χ y = false) ∧ (∀ y, χ (D.tau y) = χ y)) ∧
    ((∀ y, χ (D.tau y) = χ y) ↔
      (∀ x, χ (D.iota x) = true) ∨ (∀ x, χ (D.iota x) = D.chiEK x)) := by
  have aux (y : E) : χ (D.tau y) = χ y ↔ χ (D.iota (D.norm y)) = true := by
    rw [D.iota_norm, h.2]
    cases χ y <;> cases χ (D.tau y) <;> decide
  have kn (y : E) : D.chiEK (D.norm y) = true := (D.chiEK_ker _).2 ⟨y, rfl⟩
  constructor
  · intro hr
    obtain ⟨x, hx⟩ := D.chiEK_nontriv
    exact ⟨⟨D.iota x, (hr x).trans hx⟩, fun y => (aux y).2 ((hr _).trans (kn y))⟩
  constructor
  · intro hi
    have hk (x : K) (hx : D.chiEK x = true) : χ (D.iota x) = true := by
      obtain ⟨y, rfl⟩ := (D.chiEK_ker x).1 hx
      exact (aux y).1 (hi y)
    obtain ⟨z, hz⟩ := D.chiEK_nontriv
    have hs (x : K) (hx : D.chiEK x = false) : χ (D.iota x) = χ (D.iota z) := by
      have h1 : D.chiEK (x * z) = true := by rw [D.chiEK_char.2, hx, hz]; rfl
      have h2 := hk _ h1
      rw [D.iota_mul, h.2] at h2
      simpa [c2Mul] using h2
    cases hz' : χ (D.iota z)
    · right
      intro x
      cases hx : D.chiEK x
      · exact (hs x hx).trans hz'
      · exact hk x hx
    · left
      intro x
      cases hx : D.chiEK x
      · exact (hs x hx).trans hz'
      · exact hk x hx
  · rintro (hr | hr) y
    · exact (aux y).2 (hr _)
    · exact (aux y).2 ((hr _).trans (kn y))

variable {K : Type} [Field K] {d : K}

lemma coords {x y : QuadExt K d} (h : x.re = y.re) (h' : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

lemma massoc (x y z : QuadExt K d) :
    QuadExt.mul (QuadExt.mul x y) z = QuadExt.mul x (QuadExt.mul y z) := by
  apply coords <;> simp [QuadExt.mul] <;> ring

lemma mcomm (x y : QuadExt K d) : QuadExt.mul x y = QuadExt.mul y x := by
  apply coords <;> simp [QuadExt.mul] <;> ring

lemma moner (x : QuadExt K d) : QuadExt.mul x QuadExt.one = x := by
  apply coords <;> simp [QuadExt.mul, QuadExt.one]

lemma conjm (x y : QuadExt K d) :
    (QuadExt.mul x y).conj = QuadExt.mul x.conj y.conj := by
  apply coords <;> simp [QuadExt.mul, QuadExt.conj] <;> ring

lemma mulnorm (x : QuadExt K d) : QuadExt.mul x x.conj = ⟨x.norm, 0⟩ := by
  apply coords <;> simp [QuadExt.mul, QuadExt.conj, QuadExt.norm] <;> ring

lemma nnorm (hd : ∀ c : K, c*c ≠ d) (x : QuadExt K d) (hx : x ≠ QuadExt.zero) :
    x.norm ≠ 0 := by
  intro h
  change x.re * x.re - d * (x.im * x.im) = 0 at h
  by_cases hb : x.im = 0
  · apply hx
    apply coords
    · simp [hb] at h
      simpa [QuadExt.zero] using h
    · exact hb
  · apply hd (x.re / x.im)
    field_simp
    linear_combination h

def invq (x : QuadExt K d) : QuadExt K d := ⟨x.re / x.norm, -x.im / x.norm⟩

lemma invmul (x : QuadExt K d) (hn : x.norm ≠ 0) :
    QuadExt.mul x (invq x) = QuadExt.one := by
  apply coords <;> simp [QuadExt.mul, QuadExt.one, invq] <;> field_simp <;>
    simp [QuadExt.norm] <;> ring

lemma mcancel (x y z : QuadExt K d) (hn : x.norm ≠ 0)
    (h : QuadExt.mul x y = QuadExt.mul x z) : y = z := by
  have hh := congrArg (QuadExt.mul (invq x)) h
  rw [← massoc, ← massoc, mcomm (invq x) x, invmul x hn] at hh
  rw [mcomm QuadExt.one y, mcomm QuadExt.one z, moner, moner] at hh
  exact hh

lemma gammaSquare (α β : QuadExt K d) (h : α.conj = QuadExt.mul α (QuadExt.mul β β)) :
    QuadExt.mul (QuadExt.mul α β) (QuadExt.mul α β) = ⟨α.norm, 0⟩ := by
  rw [← mulnorm, h, ← massoc, mcomm (QuadExt.mul α β) α]
  apply coords <;> simp [QuadExt.mul] <;> ring

lemma gammaConj (α β s : QuadExt K d)
    (h : α.conj = QuadExt.mul α (QuadExt.mul β β))
    (hs : QuadExt.mul β β.conj = s) :
    (QuadExt.mul α β).conj = QuadExt.mul (QuadExt.mul α β) s := by
  rw [conjm, h, ← hs]
  apply coords <;> simp [QuadExt.mul] <;> ring

lemma backwardQ (α γ s : QuadExt K d) (hn : α.norm ≠ 0)
    (hγ : QuadExt.mul γ γ = ⟨α.norm, 0⟩)
    (hs : γ.conj = QuadExt.mul γ s)
    (hsn : s.re ≠ 0) :
    ∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
      α.conj = QuadExt.mul α (QuadExt.mul β β) ∧ QuadExt.mul β β.conj = s := by
  let β := QuadExt.mul (invq α) γ
  have he : QuadExt.mul α β = γ := by
    change QuadExt.mul α (QuadExt.mul (invq α) γ) = γ
    rw [← massoc, invmul _ hn, mcomm QuadExt.one γ, moner]
  have hsq : QuadExt.mul (QuadExt.mul α β) (QuadExt.mul α β) = QuadExt.mul α α.conj := by
    rw [he, hγ, mulnorm]
  have h : α.conj = QuadExt.mul α (QuadExt.mul β β) := by
    apply mcancel α _ _ hn
    rw [← hsq]
    apply coords <;> simp [QuadExt.mul] <;> ring
  have hγn : γ.norm ≠ 0 := by
    have hh := congrArg QuadExt.re hγ
    have hi := congrArg QuadExt.im hγ
    change γ.re * γ.re + d * (γ.im * γ.im) = α.norm at hh
    change γ.re * γ.im + γ.im * γ.re = 0 at hi
    have he2 : γ.norm = α.norm * s.re := by
      have hn1 := congrArg QuadExt.re hs
      have hn2 := congrArg QuadExt.im hs
      simp [QuadExt.conj, QuadExt.mul] at hn1 hn2
      change γ.re * γ.re - d * (γ.im * γ.im) = α.norm * s.re
      linear_combination s.re * hh + γ.re * hn1 + d * γ.im * hn2 + d * s.im * hi
    rw [he2]
    exact mul_ne_zero hn hsn
  have hb := gammaConj α β (QuadExt.mul β β.conj) h rfl
  rw [he, hs] at hb
  have hbs := mcancel γ _ _ hγn hb
  refine ⟨β, ?_, h, hbs.symm⟩
  intro hz
  rw [hz] at hbs
  have hh := congrArg QuadExt.re hbs
  simp [QuadExt.mul, QuadExt.zero] at hh
  exact hsn hh

end OMA.P_mo_458318

open OMA.P_mo_458318

theorem OMA.solution : type_of% @OMA.S_mo_458318.main := by
  refine ⟨charCriterion, ?_, ?_, ?_⟩
  · intro K E _ _ D d H α
    have hr : (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔
        ∃ c : K, D.norm α = d * (c*c) := by
      have h (x : K) : H.symE (D.iota x) α = D.chiEK x ↔
          H.symK x (D.norm α * d) = true := by
        have hm := (H.symK_right x).2 (D.norm α) d
        change H.symK x (D.norm α * d) = c2Mul (H.symK x (D.norm α)) (H.symK x d) at hm
        rw [H.proj_formula, H.chiEK_eq_symK, hm]
        cases H.symK x (D.norm α) <;> cases H.symK x d <;> decide
      simp only [h, H.symK_nondeg]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c * d⁻¹, ?_⟩
        have hh := congrArg (fun z => z * d⁻¹) hc
        calc
          D.norm α = c * c * d⁻¹ := by simpa [mul_assoc] using hh
          _ = c * c * (d * (d⁻¹ * d⁻¹)) := by simp [← mul_assoc]
          _ = d * ((c * d⁻¹) * (c * d⁻¹)) := by ac_rfl
      · rintro ⟨c, hc⟩
        refine ⟨d*c, ?_⟩
        rw [hc]
        ac_rfl
    have ht : (∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : K, D.norm α = c*c := by
      simp only [H.proj_formula, H.symK_nondeg]
    exact ⟨hr, ht, by rw [(charCriterion K E D (fun y => H.symE y α) (H.symE_left α)).2, hr, ht]⟩
  · intro K _ d h2 hd α hα
    have hn := nnorm hd α hα
    constructor
    · constructor
      · rintro ⟨β, _, h, hs⟩
        let γ := QuadExt.mul α β
        have hγ := gammaSquare α β h
        have hconj := gammaConj α β _ h hs
        have hp := congrArg QuadExt.re hconj
        change γ.re = γ.re * (-1) + d * (γ.im * 0) at hp
        have hzero : γ.re = 0 := by
          have hz : 2 * γ.re = 0 := by linear_combination hp
          exact (mul_eq_zero.mp hz).resolve_left h2
        have he := congrArg QuadExt.re hγ
        change γ.re * γ.re + d * (γ.im * γ.im) = α.norm at he
        rw [hzero, zero_mul, zero_add] at he
        exact ⟨γ.im, by intro hz; simp [hz] at he; exact hn he.symm, he.symm⟩
      · rintro ⟨c, hc, he⟩
        apply backwardQ α (⟨0,c⟩ : QuadExt K d) QuadExt.negOne hn
        · apply coords <;> simp [QuadExt.mul, he]
        · apply coords <;> simp [QuadExt.mul, QuadExt.conj, QuadExt.negOne]
        · simp [QuadExt.negOne]
    · constructor
      · rintro ⟨β, _, h, hs⟩
        let γ := QuadExt.mul α β
        have hγ := gammaSquare α β h
        have hconj := gammaConj α β _ h hs
        have hp := congrArg QuadExt.im hconj
        change -γ.im = γ.re * 0 + γ.im * 1 at hp
        have hzero : γ.im = 0 := by
          have hz : 2 * γ.im = 0 := by linear_combination -hp
          exact (mul_eq_zero.mp hz).resolve_left h2
        have he := congrArg QuadExt.re hγ
        change γ.re * γ.re + d * (γ.im * γ.im) = α.norm at he
        rw [hzero, zero_mul, mul_zero, add_zero] at he
        exact ⟨γ.re, by intro hz; simp [hz] at he; exact hn he.symm, he.symm⟩
      · rintro ⟨c, hc, he⟩
        apply backwardQ α (⟨c,0⟩ : QuadExt K d) QuadExt.one hn
        · apply coords <;> simp [QuadExt.mul, he]
        · apply coords <;> simp [QuadExt.mul, QuadExt.conj, QuadExt.one]
        · simp [QuadExt.one]
  · intro K _ h2 hd
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (apply coords <;> simp [QuadExt.mul, QuadExt.conj, QuadExt.one, QuadExt.negOne] <;> ring) | (simp [QuadExt.norm] <;> ring)
