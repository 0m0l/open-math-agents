import OMAReductions.R_Erdos938_erdos_938_R1
import Mathlib

/-!
A progression of three consecutive powerful numbers cannot have its last
two entries square: the preceding square would be an omitted powerful
entry. The endpoints cannot both be squares either. Thus if two entries
are squares, the progression is exactly the family
`(t-2)^2, (t-1)^2, t^2-2` studied by Wouter van Doorn
(https://arxiv.org/abs/2605.06697). The argument keeps the absence of
intervening powerful numbers as a hypothesis.

The parameter `t` is odd. The final entry can be written `u^2*v^3`
with `v` squarefree, `v ≡ 7 (mod 8)`, and `3 ∤ v`.
-/

namespace OMA.R_Erdos938_erdos_938_R1_H2_R2

private def golomb (a : ℕ) : Prop := ∃ u v : ℕ, u^2*v^3 = a

private def squareNumber (a : ℕ) : Prop := ∃ u : ℕ, u^2 = a

private def noIntervening (a b c : ℕ) : Prop :=
  ∀ m : ℕ, a < m → m < c → m ≠ b → ∀ u v : ℕ, u^2*v^3 ≠ m

private theorem consecutive_roots {x y : ℕ} (h : x^2 < y^2)
    (hgap : ∀ z : ℕ, x^2 < z^2 → z^2 < y^2 → False) :
    y = x+1 := by
  have hxy : x < y := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.pow_le_pow_left hle 2)) h
  by_contra hne
  exact hgap (x+1) (Nat.pow_lt_pow_left (by omega) (by decide))
    (Nat.pow_lt_pow_left (by omega) (by decide))

private theorem last_squares_impossible {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hap : a+c = 2*b) (hgap : ∀ t : ℕ, a < t^2 → t^2 < c → t^2 = b) :
    ¬ (squareNumber b ∧ squareNumber c) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have hxy : y = x+1 := by
    apply consecutive_roots (show x^2 < y^2 by rwa [hx,hy])
    intro z h₁ h₂
    rw [hx] at h₁
    rw [hy] at h₂
    exact (ne_of_gt h₁) (hgap z (hab.trans h₁) h₂)
  have hxpos : 1 ≤ x := by
    by_contra! hz
    have hzero : x = 0 := by omega
    rw [hzero] at hx
    norm_num at hx
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hxpos
  have hpoly : (x+1)^2+z^2 = 2*x^2+2 := by rw [hz]; ring
  have hap' : a+(x+1)^2 = 2*x^2 := by rwa [← hx, ← hy, hxy] at hap
  have hleft : a+2 = z^2 := by omega
  have hlt : z^2 < b := by
    rw [← hx]
    exact Nat.pow_lt_pow_left (by omega : z < x) (by decide : 2 ≠ 0)
  exact (ne_of_lt hlt) (hgap z (by omega) (hlt.trans hbc))

private theorem end_squares_impossible {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hap : a+c = 2*b) (hgap : ∀ t : ℕ, a < t^2 → t^2 < c → t^2 = b) :
    ¬ (squareNumber a ∧ squareNumber c) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have hlt : x < y := by
    by_contra! hle
    have hsq := Nat.pow_le_pow_left hle 2
    rw [hx,hy] at hsq
    omega
  by_cases hadj : y = x+1
  · have hpoly : x^2+(x+1)^2 = 2*(x^2+x)+1 := by ring
    rw [← hx,← hy,hadj,hpoly] at hap
    omega
  · have h₁ : a < (x+1)^2 := by
      rw [← hx]
      exact Nat.pow_lt_pow_left (by omega : x < x+1) (by decide : 2 ≠ 0)
    have h₂ : (x+1)^2 < c := by
      rw [← hy]
      exact Nat.pow_lt_pow_left (by omega : x+1 < y) (by decide : 2 ≠ 0)
    exact last_squares_impossible hab hbc hap hgap ⟨⟨x+1,hgap _ h₁ h₂⟩,⟨y,hy⟩⟩

private theorem form_ne_two_mod_four {c : ℕ} (hc : golomb c) : c % 4 ≠ 2 := by
  intro h4
  have hZ : (c : ZMod 4) = (2 : ZMod 4) :=
    (ZMod.natCast_eq_natCast_iff' c 2 4).mpr (by simpa using h4)
  obtain ⟨u,v,h⟩ := hc
  have he := congrArg (fun n : ℕ => (n : ZMod 4)) h
  push_cast at he
  rw [hZ] at he
  exact (by decide : ∀ a b : ZMod 4, a^2*b^3 ≠ 2) _ _ he

private theorem last_square_offset {c t : ℕ} (hc : golomb c) (ht : c+2 = t^2) :
    Odd t := by
  rcases Nat.even_or_odd t with he | ho
  · obtain ⟨v,hv⟩ := he
    have hh : t^2 = 4*v^2 := by rw [hv]; ring
    exact False.elim (form_ne_two_mod_four hc (by omega))
  · exact ho

private theorem cube_kernel_restrictions {c t u v : ℕ} (ht : Odd t) (h : u^2*v^3 = c)
    (heq : c+2 = t^2) : v % 8 = 7 ∧ ¬ 3 ∣ v := by
  have hs : (t : ZMod 8)^2 = 1 := by
    obtain ⟨d,hd⟩ := ht
    rw [hd]
    push_cast
    exact (by decide : ∀ q : ZMod 8, (2*q+1)^2 = 1) _
  have hZ8 := congrArg (fun n : ℕ => (n : ZMod 8)) heq
  push_cast at hZ8
  rw [hs] at hZ8
  have hc : (c : ZMod 8) = 7 := by
    calc
      (c : ZMod 8) = (c : ZMod 8)+2-2 := by ring
      _ = 1-2 := by rw [hZ8]
      _ = 7 := by decide
  have hZ := congrArg (fun n : ℕ => (n : ZMod 8)) h
  push_cast at hZ
  rw [hc] at hZ
  have hv : (v : ZMod 8) = 7 := (by decide : ∀ a b : ZMod 8, a^2*b^3 = 7 → b = 7) _ _ hZ
  constructor
  · simpa using (ZMod.natCast_eq_natCast_iff' v 7 8).mp (by simpa using hv)
  · intro hd
    have hdc : 3 ∣ c := by
      rw [← h]
      exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self v (by decide : 3 ≠ 0))) _
    have hc3 := (ZMod.natCast_eq_zero_iff c 3).mpr hdc
    have hZ3 := congrArg (fun n : ℕ => (n : ZMod 3)) heq
    push_cast at hZ3
    rw [hc3,zero_add] at hZ3
    exact (by decide : ∀ q : ZMod 3, (2 : ZMod 3) ≠ q^2) _ hZ3

/-- Progressions with at most one square entry. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a b c : ℕ, a < b → b < c → a+c = 2*b →
    golomb a → golomb b → golomb c → noIntervening a b c →
    ¬ (squareNumber a ∧ squareNumber b) → ¬ (squareNumber a ∧ squareNumber c) →
    ¬ (squareNumber b ∧ squareNumber c) → c ≤ B

/-- The two-square progressions in the indicated residue classes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ t u v : ℕ, 2 ≤ t → Odd t → Squarefree v → v % 8 = 7 → ¬ 3 ∣ v →
    u^2*v^3+2 = t^2 →
    noIntervening ((t-2)^2) ((t-1)^2) (t^2-2) → t^2-2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos938_erdos_938_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro a b c hab hbc hap ha hb hc hfree
  change golomb c at hc
  change noIntervening a b c at hfree
  have hgap (t : ℕ) (h₁ : a < t^2) (h₂ : t^2 < c) : t^2 = b := by
    by_contra hn
    exact hfree _ h₁ h₂ hn t 1 (by simp)
  by_cases h : squareNumber a ∧ squareNumber b
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
    have hy' : y = x+1 := by
      apply consecutive_roots (show x^2 < y^2 by rwa [hx,hy])
      intro z h₁ h₂
      rw [hx] at h₁
      rw [hy] at h₂
      exact (ne_of_lt h₂) (hgap z h₁ (h₂.trans hbc))
    let t := x+2
    have htx : t-2 = x := by dsimp only [t]; omega
    have hty : t-1 = y := by dsimp only [t]; omega
    have hpoly : x^2+t^2 = 2*(x+1)^2+2 := by dsimp only [t]; ring
    have hap' : x^2+c = 2*(x+1)^2 := by rwa [← hx,← hy,hy'] at hap
    have heq : c+2 = t^2 := by omega
    have hc' : c = t^2-2 := by omega
    have htodd := last_square_offset hc heq
    obtain ⟨u₀,v₀,hform₀⟩ := hc
    obtain ⟨v,w,hw,hv⟩ := Nat.sq_mul_squarefree v₀
    let u := u₀*w^3
    have hform : u^2*v^3 = c := by
      dsimp only [u]
      rw [← hform₀,← hw]
      ring
    obtain ⟨hv8,hv3⟩ := cube_kernel_restrictions htodd hform heq
    have hrest : noIntervening ((t-2)^2) ((t-1)^2) (t^2-2) := by
      rwa [htx,hty,hx,hy,← hc']
    have hbound := hB t u v (by dsimp only [t]; omega) htodd hv hv8 hv3
      (by rw [hform]; exact heq) hrest
    rw [hc']
    exact hbound.trans (le_max_right _ _)
  · have hbnd := hA a b c hab hbc hap ha hb hc hfree h
      (end_squares_impossible hab hbc hap hgap) (last_squares_impossible hab hbc hap hgap)
    exact hbnd.trans (le_max_left _ _)

end OMA.R_Erdos938_erdos_938_R1_H2_R2
