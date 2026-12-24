import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R3.H2: hypothesis H2 of reduction Oppermann.oppermann_conjecture.ferreira_large_x.R3
-- Credit: @magnusbjorklof
-- H2 := ∀ h : ℕ,   ((Ico (2*h) (4*h)).filter (fun x =>       ¬ ((∃ p ∈ Ioo (x*(x-1)) (x^2), Nat.Prime p) ∧          (∃ p ∈ Ioo (x^2) (x*(x+1)), Nat.Prime p)))).card * h ≤     ((Ico (2*h*(2*h-1)) ((4*h)^2)).filter (fun a => ¬ ∃ p ∈ Ioc a (a+h), Nat.Prime p)).card

open Finset


namespace OMA

lemma cell_order {x y : ℕ} (h : x < y) : x*(x+1) ≤ y*(y-1) := by
  rw [Nat.mul_comm y]
  exact Nat.mul_le_mul (by omega) h

lemma square_split (x : ℕ) : x*(x-1) + x = x^2 := by
  cases x with
  | zero => rfl
  | succ x => simp only [Nat.succ_sub_one]; ring

theorem counting (h : ℕ) :
    ((Ico (2*h) (4*h)).filter (fun x =>
      ¬ ((∃ p ∈ Ioo (x*(x-1)) (x^2), Nat.Prime p) ∧
         (∃ p ∈ Ioo (x^2) (x*(x+1)), Nat.Prime p)))).card * h ≤
    ((Ico (2*h*(2*h-1)) ((4*h)^2)).filter (fun a =>
      ¬ ∃ p ∈ Ioc a (a+h), Nat.Prime p)).card := by
  classical
  let L (x : ℕ) := ∃ p ∈ Ioo (x*(x-1)) (x^2), Nat.Prime p
  let R (x : ℕ) := ∃ p ∈ Ioo (x^2) (x*(x+1)), Nat.Prime p
  let failures := (Ico (2*h) (4*h)).filter (fun x => ¬ (L x ∧ R x))
  let emptyWindows := (Ico (2*h*(2*h-1)) ((4*h)^2)).filter
    (fun a => ¬ ∃ p ∈ Ioc a (a+h), Nat.Prime p)
  let base (x : ℕ) := if L x then x^2 else x*(x-1)
  let start (u : ℕ × ℕ) := base u.1 + u.2
  have limits (x k : ℕ) (hx : 2*h ≤ x) (hk : k < h) :
      x*(x-1) ≤ start (x,k) ∧ start (x,k) < x*(x+1) := by
    have := square_split x
    have : x*(x+1) = x^2 + x := by ring
    dsimp [start, base]
    split <;> omega
  change failures.card * h ≤ emptyWindows.card
  rw [← card_range h, ← card_product]
  apply card_le_card_of_injOn start
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx, hk⟩ := mem_product.mp hu
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    change ¬ (L x ∧ R x) at hbad
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
    have hk := mem_range.mp hk
    obtain ⟨lb, ub⟩ := limits x k hlo hk
    apply mem_filter.mpr
    constructor
    · apply mem_Ico.mpr
      exact ⟨(Nat.mul_le_mul hlo (by omega)).trans lb,
        ub.trans_le (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))⟩
    · rintro ⟨p,hp,hprime⟩
      obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hp
      dsimp [start,base] at hp₁ hp₂
      by_cases hl : L x
      · simp only [if_pos hl] at hp₁ hp₂
        have edge : x*(x+1) = x^2+x := by ring
        exact hbad ⟨hl, p, mem_Ioo.mpr ⟨by omega, by omega⟩, hprime⟩
      · simp only [if_neg hl] at hp₁ hp₂
        have := square_split x
        exact hl ⟨p, mem_Ioo.mpr ⟨by omega, by omega⟩, hprime⟩
  · rintro ⟨x,k⟩ hx ⟨y,l⟩ hy heq
    obtain ⟨hxf,hk⟩ := mem_product.mp hx
    obtain ⟨hyf,hl⟩ := mem_product.mp hy
    obtain ⟨xl,xu⟩ := limits x k (mem_Ico.mp (mem_filter.mp hxf).1).1 (mem_range.mp hk)
    obtain ⟨yl,yu⟩ := limits y l (mem_Ico.mp (mem_filter.mp hyf).1).1 (mem_range.mp hl)
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | eq | hgt
      · have := cell_order hlt
        omega
      · exact eq
      · have := cell_order hgt
        omega
    subst y
    have : k = l := Nat.add_left_cancel heq
    subst l
    rfl

end OMA

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3.H2 := by
  exact OMA.counting
