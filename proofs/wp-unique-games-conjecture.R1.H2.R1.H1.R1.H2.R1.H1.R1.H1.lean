import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of `wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1`

Constructs the canonical binary equivalence `Fin (2^s) ≃ (Fin s → ZMod 2)` via `Nat.testBit`
and recursive binary reconstruction `bitsToNat`, and proves that a permutation `π` of `Fin (2^s)`
is a bitwise-XOR shift if and only if it is an additive translation in `(Fin s → ZMod 2)`.
-/

namespace OMA.UGCBinaryXorH1

private def bitsToNat : ∀ {s : ℕ}, (Fin s → ZMod 2) → ℕ
  | 0, _ => 0
  | _ + 1, v => (v 0).val + 2 * bitsToNat (fun j => v j.succ)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma bitsToNat_lt : ∀ (s : ℕ) (v : Fin s → ZMod 2), bitsToNat v < 2 ^ s
  | 0, _ => by simp [bitsToNat]
  | s + 1, v => by
    have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    have ih := bitsToNat_lt s (fun j => v j.succ)
    dsimp [bitsToNat]
    rw [pow_succ']
    omega

private lemma testBit_bitsToNat :
    ∀ (s : ℕ) (v : Fin s → ZMod 2) (j : Fin s),
      (bitsToNat v).testBit j.val = decide (v j = 1)
  | 0, _, j => Fin.elim0 j
  | s + 1, v, j => by
    refine Fin.cases ?_ ?_ j
    · dsimp [bitsToNat]
      rw [Nat.testBit_zero]
      rcases zmod2_cases (v 0) with h | h <;> simp [h, ZMod.val_one]
    · intro j'
      dsimp [bitsToNat]
      rw [Nat.testBit_succ]
      have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
      have hdiv : ((v 0).val + 2 * bitsToNat (fun k => v k.succ)) / 2 =
          bitsToNat (fun k => v k.succ) := by omega
      rw [hdiv]
      exact testBit_bitsToNat s (fun k => v k.succ) j'

private lemma bitsToNat_of_testBit :
    ∀ (s n : ℕ), n < 2 ^ s →
      bitsToNat (fun j : Fin s => if n.testBit j.val then (1 : ZMod 2) else 0) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    dsimp [bitsToNat]
    omega
  | s + 1, n, hn => by
    have hlt : n / 2 < 2 ^ s := by
      rw [pow_succ'] at hn
      omega
    have ih := bitsToNat_of_testBit s (n / 2) hlt
    dsimp [bitsToNat]
    have htail :
        (fun j : Fin s => if n.testBit (j.val + 1) then (1 : ZMod 2) else 0) =
        (fun j : Fin s => if (n / 2).testBit j.val then (1 : ZMod 2) else 0) := by
      funext j
      rw [Nat.testBit_succ]
    rw [htail, ih]
    change (if n.testBit 0 then (1 : ZMod 2) else 0).val + 2 * (n / 2) = n
    rw [Nat.testBit_zero]
    by_cases hmod : n % 2 = 1
    · rw [if_pos (by simp [hmod]), ZMod.val_one]
      omega
    · rw [if_neg (by simp [hmod]), ZMod.val_zero]
      omega

private def binEquiv (s : ℕ) : Fin (2 ^ s) ≃ (Fin s → ZMod 2) where
  toFun i j := if i.val.testBit j.val then 1 else 0
  invFun v := ⟨bitsToNat v, bitsToNat_lt s v⟩
  left_inv i := Fin.ext (bitsToNat_of_testBit s i.val i.isLt)
  right_inv v := by
    funext j
    simp only [testBit_bitsToNat]
    rcases zmod2_cases (v j) with h | h <;> simp [h]

private lemma bool_to_zmod2_xor (a b : Bool) :
    (if (a ^^ b) then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

private lemma bool_to_zmod2_inj {a b : Bool}
    (h : (if a then (1 : ZMod 2) else 0) = (if b then (1 : ZMod 2) else 0)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end OMA.UGCBinaryXorH1

open OMA.UGCBinaryXorH1 in
theorem OMA.solution :
    OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro s hs
  refine ⟨?_, binEquiv s, fun π => ⟨?_, ?_⟩⟩
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  · rintro ⟨w, hw⟩
    refine ⟨binEquiv s w, fun i => ?_⟩
    funext j
    change (if (π i).val.testBit j.val then (1 : ZMod 2) else 0) =
      (if i.val.testBit j.val then (1 : ZMod 2) else 0) +
        (if w.val.testBit j.val then (1 : ZMod 2) else 0)
    rw [hw i, Nat.testBit_xor]
    exact bool_to_zmod2_xor (i.val.testBit j.val) (w.val.testBit j.val)
  · rintro ⟨v, hv⟩
    let w : Fin (2 ^ s) := (binEquiv s).symm v
    have hcw : binEquiv s w = v := (binEquiv s).apply_symm_apply v
    refine ⟨w, fun i => Nat.eq_of_testBit_eq fun k => ?_⟩
    by_cases hk : k < s
    · have hj := congrFun (hv i) ⟨k, hk⟩
      rw [← hcw] at hj
      change (if (π i).val.testBit k then (1 : ZMod 2) else 0) =
        (if i.val.testBit k then (1 : ZMod 2) else 0) +
          (if w.val.testBit k then (1 : ZMod 2) else 0) at hj
      rw [← bool_to_zmod2_xor, ← Nat.testBit_xor] at hj
      exact bool_to_zmod2_inj hj
    · have hpow : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : (π i).val.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (π i).isLt hpow)
      have h2 : i.val.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i.isLt hpow)
      have h3 : w.val.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.isLt hpow)
      rw [h1, Nat.testBit_xor, h2, h3]
      rfl
