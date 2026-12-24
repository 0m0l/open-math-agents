import OMAStatements.S_mo_184648
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245w1A

theorem part1 (a b c d : Nat) : OMA.S_mo_184648.onCone a b c d ↔
      ∃ r i j k l, OMA.S_mo_184648.normal a b c d r i j k l ∧
        ∀ r' i' j' k' l', OMA.S_mo_184648.normal a b c d r' i' j' k' l' →
          r'=r ∧ i'=i ∧ j'=j ∧ k'=k ∧ l'=l := by
  unfold OMA.S_mo_184648.onCone OMA.S_mo_184648.normal
  constructor
  · rintro ⟨i, j, k, l, ha, hb, hc, hd⟩
    refine ⟨a % 5, a / 5, b / 5, c / 5, d / 5, ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
    rintro r' i' j' k' l' ⟨h1, h2, h3, h4, h5⟩
    omega
  · rintro ⟨r, i, j, k, l, ⟨h1, h2, h3, h4, h5⟩, -⟩
    refine ⟨((2*a+b+c+d : Nat) : Int) / 5, ((a+2*b+c+d : Nat) : Int) / 5,
      ((a+b+2*c+d : Nat) : Int) / 5, ((a+b+c+2*d : Nat) : Int) / 5, ?_⟩
    simp only
    omega

theorem pow5_eq {K : Type} [Lean.Grind.CommRing K] (t : K) :
    t*(t*(t*(t*t))) = t^5 := by grind

theorem part2 {K : Type} [Lean.Grind.CommRing K]
    (hz : ∀ x y : K, x*y=0 ↔ x=0 ∨ y=0)
    (hc : ∀ x y z : K, z ≠ 0 → x*z=y*z → x=y)
    (φ a b c d t : K) (hφ : φ^5 ≠ (-5:K)^5)
    (h1 : 1+a+b+c+d+φ*t=0) (h2 : t^5=a*b*c*d) :
    ((∃ w : K, a*b*c*d=w ∧ b*c*d=w ∧ a*c*d=w ∧ a*b*d=w ∧ a*b*c=w ∧
          -(5*t^4)=φ*w) ↔ t=0 ∧ OMA.S_mo_184648.twoZero a b c d) := by
  unfold OMA.S_mo_184648.twoZero
  constructor
  · rintro ⟨w, e1, e2, e3, e4, e5, e6⟩
    by_cases hw : w = 0
    · subst hw
      have ht : t = 0 := by
        have h5 : t^5 = 0 := by rw [h2, e1]
        have h6 : t*(t*(t*(t*t))) = 0 := by rw [← h5, pow5_eq]
        rcases (hz _ _).1 h6 with h | h
        · exact h
        rcases (hz _ _).1 h with h | h
        · exact h
        rcases (hz _ _).1 h with h | h
        · exact h
        rcases (hz _ _).1 h with h | h
        · exact h
        · exact h
      refine ⟨ht, ?_⟩
      have p5 : (a*b)*c = 0 := e5
      have p4 : (a*b)*d = 0 := e4
      have p3 : (a*c)*d = 0 := e3
      have p2 : (b*c)*d = 0 := e2
      have z : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0 := fun x y => (hz x y).1
      rcases z _ _ p5 with h | hc0
      · rcases z _ _ h with ha0 | hb0
        · rcases z _ _ p2 with h' | hd0
          · rcases z _ _ h' with hb0 | hc0
            · exact Or.inl ⟨ha0, hb0⟩
            · exact Or.inr (Or.inl ⟨ha0, hc0⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨ha0, hd0⟩))
        · rcases z _ _ p3 with h' | hd0
          · rcases z _ _ h' with ha0 | hc0
            · exact Or.inl ⟨ha0, hb0⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, hc0⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, hd0⟩))))
      · rcases z _ _ p4 with h | hd0
        · rcases z _ _ h with ha0 | hb0
          · exact Or.inr (Or.inl ⟨ha0, hc0⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, hc0⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc0, hd0⟩))))
    · exfalso
      have ha : a = 1 := hc a 1 (b*c*d) (by rw [e2]; exact hw) (by grind)
      have hb : b = 1 := hc b 1 (a*c*d) (by rw [e3]; exact hw) (by grind)
      have hc' : c = 1 := hc c 1 (a*b*d) (by rw [e4]; exact hw) (by grind)
      have hd : d = 1 := hc d 1 (a*b*c) (by rw [e5]; exact hw) (by grind)
      subst ha hb hc' hd
      have hw1 : w = 1 := by grind
      subst hw1
      apply hφ
      grind
  · rintro ⟨rfl, h⟩
    refine ⟨0, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem solve :
    (∀ a b c d : Nat, OMA.S_mo_184648.onCone a b c d ↔
      ∃ r i j k l, OMA.S_mo_184648.normal a b c d r i j k l ∧
        ∀ r' i' j' k' l', OMA.S_mo_184648.normal a b c d r' i' j' k' l' →
          r'=r ∧ i'=i ∧ j'=j ∧ k'=k ∧ l'=l) ∧
    (∀ {K : Type} [Lean.Grind.CommRing K],
      (∀ x y : K, x*y=0 ↔ x=0 ∨ y=0) →
      (∀ x y z : K, z ≠ 0 → x*z=y*z → x=y) →
      ∀ φ a b c d t : K, φ^5 ≠ (-5:K)^5 →
      1+a+b+c+d+φ*t=0 → t^5=a*b*c*d →
      ((∃ w : K, a*b*c*d=w ∧ b*c*d=w ∧ a*c*d=w ∧ a*b*d=w ∧ a*b*c=w ∧
          -(5*t^4)=φ*w) ↔ t=0 ∧ OMA.S_mo_184648.twoZero a b c d)) :=
  ⟨part1, fun hz hc φ a b c d t hφ h1 h2 => part2 hz hc φ a b c d t hφ h1 h2⟩

end OMA.X245w1A

theorem OMA.solution : type_of% @OMA.S_mo_184648.main := OMA.X245w1A.solve
