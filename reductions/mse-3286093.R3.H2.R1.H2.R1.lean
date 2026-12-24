import OMAReductions.R_mse_3286093_R3_H2_R1

namespace OMA.R_mse_3286093_R3_H2_R1_H2_R1

open OMA.S_mse_3286093 (L)

private lemma self_pow_strictMono {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : x ^ x < y ^ y := by
  calc x ^ x < y ^ x := Nat.pow_lt_pow_left hxy (by omega)
    _ < y ^ y := Nat.pow_lt_pow_right (by omega) hxy

private lemma leyland_symm (m n : ℕ) : L m n = L n m := by
  unfold L
  omega

private lemma leyland_diag (a : ℕ) : L a a = 2 * a ^ a := by
  unfold L
  omega

private lemma leyland_strict_ordered {a b m n : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hm : 2 ≤ m) (hmn : m < n) (heq : L a b = L m n) :
    (a = m ∧ b = n) ∨ (a < m ∧ m < b) ∨ (m < a ∧ a < n) := by
  rcases lt_trichotomy a m with hlt | rfl | hgt
  · right; left
    refine ⟨hlt, ?_⟩
    by_contra h
    have hbm : b ≤ m := by omega
    have h1 : a ^ b < m ^ n := by
      calc a ^ b < m ^ b := Nat.pow_lt_pow_left hlt (by omega)
        _ < m ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : b ^ a < n ^ m := by
      calc b ^ a ≤ m ^ a := Nat.pow_le_pow_left hbm a
        _ < n ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
        _ < n ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    unfold L at heq
    omega
  · left
    refine ⟨rfl, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hbn | hnb
    · have h1 : a ^ b < a ^ n := Nat.pow_lt_pow_right (by omega) hbn
      have h2 : b ^ a < n ^ a := Nat.pow_lt_pow_left hbn (by omega)
      unfold L at heq
      omega
    · have h1 : a ^ n < a ^ b := Nat.pow_lt_pow_right (by omega) hnb
      have h2 : n ^ a < b ^ a := Nat.pow_lt_pow_left hnb (by omega)
      unfold L at heq
      omega
  · right; right
    refine ⟨hgt, ?_⟩
    by_contra h
    have hna : n ≤ a := by omega
    have h1 : m ^ n < a ^ b := by
      calc m ^ n < a ^ n := Nat.pow_lt_pow_left hgt (by omega)
        _ < a ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : n ^ m < b ^ a := by
      calc n ^ m ≤ a ^ m := Nat.pow_le_pow_left hna m
        _ < b ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
        _ < b ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
    unfold L at heq
    omega

/-- Off-diagonal Leyland with diagonal RHS (`m = n`): `a^b + b^a = 2*m^m` with `a < b`. -/
def H1 : Prop :=
  ∀ a b m : ℕ, 2 ≤ a → a < b → 2 ≤ m → 2 ^ 30 ≤ L a b → L a b ≠ L m m

/-- Strictly interleaved off-diagonal Leyland: `2 ≤ a < m < b` and `m < n`, `a^b + b^a = m^n + n^m`. -/
def H2 : Prop :=
  ∀ a b m n : ℕ, 2 ≤ a → a < m → m < b → m < n → 2 ^ 30 ≤ L a b → L a b ≠ L m n

theorem main : H1 → H2 → OMA.R_mse_3286093_R3_H2_R1.H2 := by
  intro h1 h2 a b m n ha hb hm hn hab hbig heq
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rcases lt_trichotomy m n with hmn | rfl | hnm
    · rcases leyland_strict_ordered ha hlt hm hmn heq with heq' | hinter | hinter
      · exact Or.inl heq'
      · exact absurd heq (h2 a b m n ha hinter.1 hinter.2 hmn hbig)
      · exact absurd heq.symm (h2 m n a b hm hinter.1 hinter.2 hlt (by rwa [← heq]))
    · exact absurd heq (h1 a b m ha hlt hm hbig)
    · have heq' : L a b = L n m := heq.trans (leyland_symm m n)
      rcases leyland_strict_ordered ha hlt hn hnm heq' with heq'' | hinter | hinter
      · exact Or.inr heq''
      · exact absurd heq' (h2 a b n m ha hinter.1 hinter.2 hnm hbig)
      · exact absurd heq'.symm (h2 n m a b hn hinter.1 hinter.2 hlt (by rwa [← heq']))
  · have heq_ab : L b a = L m n := (leyland_symm b a).trans heq
    have hbig_ab : 2 ^ 30 ≤ L b a := by rwa [leyland_symm b a]
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · rcases leyland_strict_ordered hb hgt hm hmn heq_ab with ⟨hbm, han⟩ | hinter | hinter
      · exact Or.inr ⟨han, hbm⟩
      · exact absurd heq_ab (h2 b a m n hb hinter.1 hinter.2 hmn hbig_ab)
      · exact absurd heq_ab.symm (h2 m n b a hm hinter.1 hinter.2 hgt (by rwa [← heq_ab]))
    · exact absurd heq_ab (h1 b a m hb hgt hm hbig_ab)
    · have heq' : L b a = L n m := heq_ab.trans (leyland_symm m n)
      rcases leyland_strict_ordered hb hgt hn hnm heq' with ⟨hbn, ham⟩ | hinter | hinter
      · exact Or.inl ⟨ham, hbn⟩
      · exact absurd heq' (h2 b a n m hb hinter.1 hinter.2 hnm hbig_ab)
      · exact absurd heq'.symm (h2 n m b a hn hinter.1 hinter.2 hgt (by rwa [← heq']))

end OMA.R_mse_3286093_R3_H2_R1_H2_R1
