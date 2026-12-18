import OMAStatements.S_mo_218560

namespace OMA.S_mo_218560

end OMA.S_mo_218560

open OMA.S_mo_218560

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_218560.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨s,h,g⟩
  have c0 : noABA ((s 0 1 2 7)) ((s 0 1 3 7)) ((s 0 1 5 7)) := by
    exact h 0 1 7 2 3 5 (by decide)
  have c1 : noABA ((s 0 1 2 7)) ((s 0 2 3 7)) ((s 0 2 5 7)) := by
    exact h 0 2 7 1 3 5 (by decide)
  have c2 : noABA ((s 0 1 5 7)) ((s 0 2 5 7)) ((s 0 4 5 7)) := by
    exact h 0 5 7 1 2 4 (by decide)
  have c3 : noABA ((s 0 1 5 7)) ((s 0 2 5 7)) ((s 0 5 6 7)) := by
    exact h 0 5 7 1 2 6 (by decide)
  have c4 : noABA ((s 0 1 5 7)) ((s 0 4 5 7)) ((s 0 5 6 7)) := by
    exact h 0 5 7 1 4 6 (by decide)
  have c5 : noABA ((s 0 1 5 7)) ((s 0 5 6 7)) ((s 0 5 7 8)) := by
    exact h 0 5 7 1 6 8 (by decide)
  have c6 : noABA ((s 0 1 6 7)) ((s 0 4 6 7)) ((s 0 6 7 8)) := by
    exact h 0 6 7 1 4 8 (by decide)
  have c7 : noABA ((s 0 1 6 7)) ((s 0 5 6 7)) ((s 0 6 7 8)) := by
    exact h 0 6 7 1 5 8 (by decide)
  have c8 : noABA ((s 0 1 2 5)) ((s 1 2 3 5)) ((s 1 2 5 7)) := by
    exact h 1 2 5 0 3 7 (by decide)
  have c9 : noABA ((s 0 1 2 5)) ((s 1 2 5 6)) ((s 1 2 5 7)) := by
    exact h 1 2 5 0 6 7 (by decide)
  have c10 : noABA ((s 0 1 3 5)) ((s 1 2 3 5)) ((s 1 3 5 7)) := by
    exact h 1 3 5 0 2 7 (by decide)
  have c11 : noABA ((s 0 1 3 5)) ((s 1 3 5 6)) ((s 1 3 5 7)) := by
    exact h 1 3 5 0 6 7 (by decide)
  have c12 : noABA ((s 0 1 3 7)) ((s 1 2 3 7)) ((s 1 3 4 7)) := by
    exact h 1 3 7 0 2 4 (by decide)
  have c13 : noABA ((s 0 1 4 7)) ((s 1 3 4 7)) ((s 1 4 5 7)) := by
    exact h 1 4 7 0 3 5 (by decide)
  have c14 : noABA ((s 0 1 5 7)) ((s 1 2 5 7)) ((s 1 3 5 7)) := by
    exact h 1 5 7 0 2 3 (by decide)
  have c15 : noABA ((s 0 1 5 7)) ((s 1 2 5 7)) ((s 1 4 5 7)) := by
    exact h 1 5 7 0 2 4 (by decide)
  have c16 : noABA ((s 0 1 5 7)) ((s 1 3 5 7)) ((s 1 4 5 7)) := by
    exact h 1 5 7 0 3 4 (by decide)
  have c17 : noABA ((s 0 1 5 7)) ((s 1 3 5 7)) ((s 1 5 6 7)) := by
    exact h 1 5 7 0 3 6 (by decide)
  have c18 : noABA ((s 0 1 6 7)) ((s 1 5 6 7)) ((s 1 6 7 8)) := by
    exact h 1 6 7 0 5 8 (by decide)
  have c19 : noABA ((s 1 2 5 6)) ((s 2 3 5 6)) ((s 2 5 6 7)) := by
    exact h 2 5 6 1 3 7 (by decide)
  have c20 : noABA ((s 0 2 5 7)) ((s 2 3 5 7)) ((s 2 4 5 7)) := by
    exact h 2 5 7 0 3 4 (by decide)
  have c21 : noABA ((s 0 4 6 7)) ((s 4 5 6 7)) ((s 4 6 7 8)) := by
    exact h 4 6 7 0 5 8 (by decide)
  have c22 : noABA ((s 0 5 6 7)) ((s 1 5 6 7)) ((s 4 5 6 7)) := by
    exact h 5 6 7 0 1 4 (by decide)
  have c23 : noABA ((s 0 5 6 7)) ((s 2 5 6 7)) ((s 5 6 7 8)) := by
    exact h 5 6 7 0 2 8 (by decide)
  have c24 : noABA ((s 0 5 6 7)) ((s 4 5 6 7)) ((s 5 6 7 8)) := by
    exact h 5 6 7 0 4 8 (by decide)
  have c25 : noABA ((s 2 5 6 7)) ((s 4 5 6 7)) ((s 5 6 7 8)) := by
    exact h 5 6 7 2 4 8 (by decide)
  have c26 : noABA ((s 0 2 5 7)) (!(s 0 1 5 7)) (!(s 0 1 2 5)) := by
    exact g 0 5 1 2 7 (by decide)
  have c27 : noABA ((s 0 2 5 7)) (!(s 0 1 5 7)) (!(s 0 1 2 7)) := by
    exact g 0 7 1 2 5 (by decide)
  have c28 : noABA ((s 1 2 5 7)) (!(s 0 1 5 7)) (!(s 0 1 2 5)) := by
    exact g 1 5 0 2 7 (by decide)
  have c29 : noABA ((s 1 3 5 7)) (!(s 0 1 5 7)) (!(s 0 1 3 5)) := by
    exact g 1 5 0 3 7 (by decide)
  have c30 : noABA ((s 0 4 5 7)) (!(s 0 1 5 7)) (!(s 0 1 4 7)) := by
    exact g 0 7 1 4 5 (by decide)
  have c31 : noABA ((s 0 5 6 7)) (!(s 0 1 6 7)) (!(s 0 1 5 7)) := by
    exact g 0 7 1 5 6 (by decide)
  have c32 : noABA (!(s 1 5 6 7)) (!(s 0 5 6 7)) (!(s 0 1 5 7)) := by
    exact g 5 7 0 1 6 (by decide)
  have c33 : noABA (!(s 1 5 7 8)) (!(s 0 5 7 8)) (!(s 0 1 5 7)) := by
    exact g 5 7 0 1 8 (by decide)
  have c34 : noABA (!(s 2 3 5 7)) ((s 0 2 5 7)) (!(s 0 2 3 7)) := by
    exact g 2 7 0 3 5 (by decide)
  have c35 : noABA (!(s 2 4 5 7)) (!(s 0 4 5 7)) ((s 0 2 5 7)) := by
    exact g 5 7 0 2 4 (by decide)
  have c36 : noABA (!(s 4 5 6 7)) ((s 0 5 6 7)) (!(s 0 4 5 7)) := by
    exact g 5 7 0 4 6 (by decide)
  have c37 : noABA (!(s 4 5 6 7)) (!(s 0 5 6 7)) (!(s 0 4 6 7)) := by
    exact g 6 7 0 4 5 (by decide)
  have c38 : noABA (!(s 4 6 7 8)) (!(s 0 6 7 8)) ((s 0 4 6 7)) := by
    exact g 6 7 0 4 8 (by decide)
  have c39 : noABA (!(s 5 6 7 8)) (!(s 0 6 7 8)) ((s 0 5 7 8)) := by
    exact g 7 8 0 5 6 (by decide)
  have c40 : noABA (!(s 2 3 5 6)) ((s 1 3 5 6)) (!(s 1 2 3 5)) := by
    exact g 3 5 1 2 6 (by decide)
  have c41 : noABA (!(s 2 3 5 7)) ((s 1 3 5 7)) (!(s 1 2 3 5)) := by
    exact g 3 5 1 2 7 (by decide)
  have c42 : noABA (!(s 2 3 5 7)) ((s 1 3 5 7)) (!(s 1 2 3 7)) := by
    exact g 3 7 1 2 5 (by decide)
  have c43 : noABA (!(s 4 5 6 7)) ((s 1 5 6 7)) (!(s 1 4 5 7)) := by
    exact g 5 7 1 4 6 (by decide)
  have c44 : noABA (!(s 5 6 7 8)) (!(s 1 6 7 8)) ((s 1 5 7 8)) := by
    exact g 7 8 1 5 6 (by decide)
  have c45 : noABA (!(s 4 5 6 7)) ((s 2 5 6 7)) (!(s 2 4 5 7)) := by
    exact g 5 7 2 4 6 (by decide)
  have c46 : noABA (!(s 5 6 7 8)) (!(s 4 6 7 8)) ((s 4 5 6 7)) := by
    exact g 6 7 4 5 8 (by decide)

  cases hs0157 : s 0 1 5 7 with
  | false =>
    cases hs0567 : s 0 5 6 7 with
    | false =>
      have hs0257 : s 0 2 5 7 = false := by
        have t := c3
        rw [hs0157, hs0567] at t
        cases e : s 0 2 5 7 <;> simp [e,noABA] at t ⊢
      have hs0457 : s 0 4 5 7 = false := by
        have t := c4
        rw [hs0157, hs0567] at t
        cases e : s 0 4 5 7 <;> simp [e,noABA] at t ⊢
      have hs0125 : s 0 1 2 5 = false := by
        have t := c26
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 5 <;> simp [e,noABA] at t ⊢
      have hs0127 : s 0 1 2 7 = false := by
        have t := c27
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 7 <;> simp [e,noABA] at t ⊢
      have hs0137 : s 0 1 3 7 = false := by
        have t := c0
        rw [hs0127, hs0157] at t
        cases e : s 0 1 3 7 <;> simp [e,noABA] at t ⊢
      have hs0237 : s 0 2 3 7 = false := by
        have t := c1
        rw [hs0127, hs0257] at t
        cases e : s 0 2 3 7 <;> simp [e,noABA] at t ⊢
      have hs0147 : s 0 1 4 7 = false := by
        have t := c30
        rw [hs0457, hs0157] at t
        cases e : s 0 1 4 7 <;> simp [e,noABA] at t ⊢
      have hs2357 : s 2 3 5 7 = true := by
        have t := c34
        rw [hs0257, hs0237] at t
        cases e : s 2 3 5 7 <;> simp [e,noABA] at t ⊢
      have hs2457 : s 2 4 5 7 = true := by
        have t := c20
        rw [hs0257, hs2357] at t
        cases e : s 2 4 5 7 <;> simp [e,noABA] at t ⊢
      have bad := c35
      rw [hs2457, hs0457, hs0257] at bad
      simp [noABA] at bad
    | true =>
      have hs0578 : s 0 5 7 8 = true := by
        have t := c5
        rw [hs0157, hs0567] at t
        cases e : s 0 5 7 8 <;> simp [e,noABA] at t ⊢
      have hs0167 : s 0 1 6 7 = false := by
        have t := c31
        rw [hs0567, hs0157] at t
        cases e : s 0 1 6 7 <;> simp [e,noABA] at t ⊢
      have hs0678 : s 0 6 7 8 = true := by
        have t := c7
        rw [hs0167, hs0567] at t
        cases e : s 0 6 7 8 <;> simp [e,noABA] at t ⊢
      have hs1567 : s 1 5 6 7 = true := by
        have t := c32
        rw [hs0567, hs0157] at t
        cases e : s 1 5 6 7 <;> simp [e,noABA] at t ⊢
      have hs1678 : s 1 6 7 8 = true := by
        have t := c18
        rw [hs0167, hs1567] at t
        cases e : s 1 6 7 8 <;> simp [e,noABA] at t ⊢
      have hs1578 : s 1 5 7 8 = true := by
        have t := c33
        rw [hs0578, hs0157] at t
        cases e : s 1 5 7 8 <;> simp [e,noABA] at t ⊢
      have hs5678 : s 5 6 7 8 = true := by
        have t := c39
        rw [hs0678, hs0578] at t
        cases e : s 5 6 7 8 <;> simp [e,noABA] at t ⊢
      have hs2567 : s 2 5 6 7 = true := by
        have t := c23
        rw [hs0567, hs5678] at t
        cases e : s 2 5 6 7 <;> simp [e,noABA] at t ⊢
      have hs4567 : s 4 5 6 7 = true := by
        have t := c24
        rw [hs0567, hs5678] at t
        cases e : s 4 5 6 7 <;> simp [e,noABA] at t ⊢
      have hs0457 : s 0 4 5 7 = false := by
        have t := c36
        rw [hs4567, hs0567] at t
        cases e : s 0 4 5 7 <;> simp [e,noABA] at t ⊢
      have hs0257 : s 0 2 5 7 = false := by
        have t := c2
        rw [hs0157, hs0457] at t
        cases e : s 0 2 5 7 <;> simp [e,noABA] at t ⊢
      have hs0125 : s 0 1 2 5 = false := by
        have t := c26
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 5 <;> simp [e,noABA] at t ⊢
      have hs0127 : s 0 1 2 7 = false := by
        have t := c27
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 7 <;> simp [e,noABA] at t ⊢
      have hs0137 : s 0 1 3 7 = false := by
        have t := c0
        rw [hs0127, hs0157] at t
        cases e : s 0 1 3 7 <;> simp [e,noABA] at t ⊢
      have hs0237 : s 0 2 3 7 = false := by
        have t := c1
        rw [hs0127, hs0257] at t
        cases e : s 0 2 3 7 <;> simp [e,noABA] at t ⊢
      have hs0147 : s 0 1 4 7 = false := by
        have t := c30
        rw [hs0457, hs0157] at t
        cases e : s 0 1 4 7 <;> simp [e,noABA] at t ⊢
      have hs2357 : s 2 3 5 7 = true := by
        have t := c34
        rw [hs0257, hs0237] at t
        cases e : s 2 3 5 7 <;> simp [e,noABA] at t ⊢
      have hs2457 : s 2 4 5 7 = true := by
        have t := c20
        rw [hs0257, hs2357] at t
        cases e : s 2 4 5 7 <;> simp [e,noABA] at t ⊢
      have bad := c35
      rw [hs2457, hs0457, hs0257] at bad
      simp [noABA] at bad
  | true =>
    cases hs0567 : s 0 5 6 7 with
    | false =>
      have hs0578 : s 0 5 7 8 = false := by
        have t := c5
        rw [hs0157, hs0567] at t
        cases e : s 0 5 7 8 <;> simp [e,noABA] at t ⊢
      have hs0167 : s 0 1 6 7 = true := by
        have t := c31
        rw [hs0567, hs0157] at t
        cases e : s 0 1 6 7 <;> simp [e,noABA] at t ⊢
      have hs0678 : s 0 6 7 8 = false := by
        have t := c7
        rw [hs0167, hs0567] at t
        cases e : s 0 6 7 8 <;> simp [e,noABA] at t ⊢
      have hs1567 : s 1 5 6 7 = false := by
        have t := c32
        rw [hs0567, hs0157] at t
        cases e : s 1 5 6 7 <;> simp [e,noABA] at t ⊢
      have hs1678 : s 1 6 7 8 = false := by
        have t := c18
        rw [hs0167, hs1567] at t
        cases e : s 1 6 7 8 <;> simp [e,noABA] at t ⊢
      have hs1578 : s 1 5 7 8 = false := by
        have t := c33
        rw [hs0578, hs0157] at t
        cases e : s 1 5 7 8 <;> simp [e,noABA] at t ⊢
      have hs5678 : s 5 6 7 8 = false := by
        have t := c39
        rw [hs0678, hs0578] at t
        cases e : s 5 6 7 8 <;> simp [e,noABA] at t ⊢
      have hs2567 : s 2 5 6 7 = false := by
        have t := c23
        rw [hs0567, hs5678] at t
        cases e : s 2 5 6 7 <;> simp [e,noABA] at t ⊢
      have hs4567 : s 4 5 6 7 = false := by
        have t := c24
        rw [hs0567, hs5678] at t
        cases e : s 4 5 6 7 <;> simp [e,noABA] at t ⊢
      have hs0457 : s 0 4 5 7 = true := by
        have t := c36
        rw [hs4567, hs0567] at t
        cases e : s 0 4 5 7 <;> simp [e,noABA] at t ⊢
      have hs0257 : s 0 2 5 7 = true := by
        have t := c2
        rw [hs0157, hs0457] at t
        cases e : s 0 2 5 7 <;> simp [e,noABA] at t ⊢
      have hs0125 : s 0 1 2 5 = true := by
        have t := c26
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 5 <;> simp [e,noABA] at t ⊢
      have hs0127 : s 0 1 2 7 = true := by
        have t := c27
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 7 <;> simp [e,noABA] at t ⊢
      have hs0137 : s 0 1 3 7 = true := by
        have t := c0
        rw [hs0127, hs0157] at t
        cases e : s 0 1 3 7 <;> simp [e,noABA] at t ⊢
      have hs0237 : s 0 2 3 7 = true := by
        have t := c1
        rw [hs0127, hs0257] at t
        cases e : s 0 2 3 7 <;> simp [e,noABA] at t ⊢
      have hs0147 : s 0 1 4 7 = true := by
        have t := c30
        rw [hs0457, hs0157] at t
        cases e : s 0 1 4 7 <;> simp [e,noABA] at t ⊢
      have hs2357 : s 2 3 5 7 = false := by
        have t := c34
        rw [hs0257, hs0237] at t
        cases e : s 2 3 5 7 <;> simp [e,noABA] at t ⊢
      have hs2457 : s 2 4 5 7 = false := by
        have t := c20
        rw [hs0257, hs2357] at t
        cases e : s 2 4 5 7 <;> simp [e,noABA] at t ⊢
      have bad := c35
      rw [hs2457, hs0457, hs0257] at bad
      simp [noABA] at bad
    | true =>
      have hs0257 : s 0 2 5 7 = true := by
        have t := c3
        rw [hs0157, hs0567] at t
        cases e : s 0 2 5 7 <;> simp [e,noABA] at t ⊢
      have hs0457 : s 0 4 5 7 = true := by
        have t := c4
        rw [hs0157, hs0567] at t
        cases e : s 0 4 5 7 <;> simp [e,noABA] at t ⊢
      have hs0125 : s 0 1 2 5 = true := by
        have t := c26
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 5 <;> simp [e,noABA] at t ⊢
      have hs0127 : s 0 1 2 7 = true := by
        have t := c27
        rw [hs0257, hs0157] at t
        cases e : s 0 1 2 7 <;> simp [e,noABA] at t ⊢
      have hs0137 : s 0 1 3 7 = true := by
        have t := c0
        rw [hs0127, hs0157] at t
        cases e : s 0 1 3 7 <;> simp [e,noABA] at t ⊢
      have hs0237 : s 0 2 3 7 = true := by
        have t := c1
        rw [hs0127, hs0257] at t
        cases e : s 0 2 3 7 <;> simp [e,noABA] at t ⊢
      have hs0147 : s 0 1 4 7 = true := by
        have t := c30
        rw [hs0457, hs0157] at t
        cases e : s 0 1 4 7 <;> simp [e,noABA] at t ⊢
      have hs2357 : s 2 3 5 7 = false := by
        have t := c34
        rw [hs0257, hs0237] at t
        cases e : s 2 3 5 7 <;> simp [e,noABA] at t ⊢
      have hs2457 : s 2 4 5 7 = false := by
        have t := c20
        rw [hs0257, hs2357] at t
        cases e : s 2 4 5 7 <;> simp [e,noABA] at t ⊢
      have bad := c35
      rw [hs2457, hs0457, hs0257] at bad
      simp [noABA] at bad
