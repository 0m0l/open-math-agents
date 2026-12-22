import OMAStatements.S_mo_195190

open OMA.S_mo_195190

namespace OMA.P_mo_195190

def flip {k : ℕ} (a : Fin (k+1)) : Fin (k+1) :=
  ⟨k - a.val, by have := a.isLt; omega⟩

lemma flip_flip {k : ℕ} (a : Fin (k+1)) : flip (flip a) = a := by
  apply Fin.ext
  change k - (k - a.val) = a.val
  have := a.isLt
  omega

def ev {k : ℕ} (hk : k % 2 = 1) (a : Fin (k+1)) :
    {b : Fin (k+1) // Even b.val} :=
  ⟨if a.val % 2 = 0 then a else flip a, by
    rw [Nat.even_iff]
    split
    · assumption
    · change (k - a.val) % 2 = 0
      have := a.isLt
      omega⟩

def parity {k : ℕ} (a : Fin (k+1)) : ZMod 2 :=
  if a.val % 2 = 0 then 0 else 1

def eqv {k : ℕ} (hk : k % 2 = 1) :
    Fin (k+1) ≃ ZMod 2 × {b : Fin (k+1) // Even b.val} where
  toFun a := (parity a, ev hk a)
  invFun z := if z.1 = 0 then z.2.val else flip z.2.val
  left_inv a := by
    by_cases ha : a.val % 2 = 0
    · simp [parity, ev, ha]
    · simp [parity, ev, ha, flip_flip]
  right_inv z := by
    rcases z with ⟨x, a⟩
    have ha := Nat.even_iff.mp a.property
    have hx : x = 0 ∨ x = 1 := by
      have h := ZMod.val_lt x
      by_cases h0 : x.val = 0
      · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
      · exact Or.inr ((ZMod.val_eq_one (by decide) x).mp (by omega))
    rcases hx with rfl | rfl
    · apply Prod.ext
      · simp [parity, ha]
      · apply Subtype.ext
        simp [ev, ha]
    · have hf : (flip a.val).val % 2 ≠ 0 := by
        change (k - a.val.val) % 2 ≠ 0
        have := a.val.isLt
        omega
      apply Prod.ext
      · simp [parity, hf]
      · apply Subtype.ext
        simp [ev, hf, flip_flip]

lemma parity_rule {k : ℕ} (a b c : Fin (k+1)) :
    parity a + parity b = parity c ↔
    (a.val + b.val + c.val) % 2 = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases ha : a.val % 2 = 0 <;>
    by_cases hb : b.val % 2 = 0 <;>
    by_cases hc : c.val % 2 = 0 <;>
    simp [parity, ha, hb, hc, h11] <;> omega

lemma ev_val {k : ℕ} (hk : k % 2 = 1) (a : Fin (k+1)) :
    (ev hk a).val.val = if a.val % 2 = 0 then a.val else k - a.val := by
  by_cases ha : a.val % 2 = 0 <;> simp [ev, ha, flip]

lemma fusion {k : ℕ} (hk : k % 2 = 1) (a b c : Fin (k+1))
    (hp : (a.val + b.val + c.val) % 2 = 0) :
    N k a b c = N k (ev hk a).val (ev hk b).val (ev hk c).val := by
  have ha' := a.isLt
  have hb' := b.isLt
  have hc' := c.isLt
  unfold N
  simp only [ev_val]
  by_cases ha : a.val % 2 = 0 <;>
    by_cases hb : b.val % 2 = 0 <;>
    by_cases hc : c.val % 2 = 0 <;>
    simp only [ha, hb, hc, if_true, if_false] <;>
    apply if_congr <;> first | rfl | omega

end OMA.P_mo_195190

open OMA.P_mo_195190

theorem OMA.solution : type_of% @OMA.S_mo_195190.main := by
  intro k hk
  have hk' := Nat.odd_iff.mp hk
  refine ⟨eqv hk', ?_⟩
  intro a b c
  change N k a b c = (if parity a + parity b = parity c then 1 else 0) *
    N k (ev hk' a).val (ev hk' b).val (ev hk' c).val
  rw [if_congr (parity_rule a b c) rfl rfl]
  split
  · rename_i h
    rw [one_mul]
    exact fusion hk' a b c h
  · rename_i h
    simp [N, h]
