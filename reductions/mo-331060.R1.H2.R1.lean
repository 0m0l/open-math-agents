import OMAReductions.R_mo_331060_R1

/-!
A gap principle for D(-1) quadruples. For x < y < z write r² = xy-1,
s² = xz-1 and t² = yz-1. The integer u = st-rz satisfies
u²-1 = z(z-x-y-2ru). Thus either u = 1 or u ≥ 2r+1.
Applying this twice with the same largest pair rules out a regular
last triple. We split according to regularity of the first triple.
-/
namespace OMA.R_mo_331060_R1_H2_R1
open OMA.S_mo_331060

private lemma gap (x y z r s t : ℤ) (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr2 : x*y = r^2+1) (hs2 : x*z = s^2+1) (ht2 : y*z = t^2+1) :
    z = x+y+2*r ∨ 4*x*y < z := by
  let u := s*t-r*z
  have ident : u^2-1 = z*(z-x-y-2*r*u) := by
    dsimp [u]
    linear_combination -(t^2)*hs2 - (x*z-1)*ht2 + z^2*hr2
  have xr : x ≤ r := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hx.le,
      mul_nonneg (show 0 ≤ x-1-r by omega) (show 0 ≤ x-1+r by omega)]
  have hp : 1 ≤ u := by
    by_contra! h
    by_cases h0 : u = 0
    · rw [h0] at ident
      rcases le_or_gt 0 (z-x-y-2*r*0) with h' | h'
      · nlinarith
      · nlinarith
    have h1 : -u ≤ r*z := by dsimp [u]; nlinarith
    have h2 : u^2 ≤ (-u)*(r*z) := by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ -u by omega)]
    have h3 : 0 < z-x-y-r*u := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ -u by omega) hr]
    nlinarith [mul_pos (show 0 < z by omega) h3]
  by_cases he : u = 1
  · rw [he] at ident
    left
    have hh : z*(z-x-y-2*r*1) = 0 := by linarith
    rcases mul_eq_zero.mp hh with e | e <;> omega
  right
  have hu2 : 2 ≤ u := by omega
  have pos : 0 < z-x-y-2*r*u := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z by omega) h]
  have hu : 2*r < u := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ u by omega),
      mul_le_mul_of_nonneg_left (show 1 ≤ z-x-y-2*r*u by omega) (show 0 ≤ z by omega)]
  nlinarith [mul_le_mul_of_nonneg_left (show 2*r+1 ≤ u by omega) hr]

private lemma gapNat {x y z r : ℕ} (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hr : x*y = r^2+1) (hs : IsSquare (x*z-1)) (ht : IsSquare (y*z-1)) :
    z = x+y+2*r ∨ 4*x*y < z := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  have es : x*z = s^2+1 := by
    have : 0 < x*z := Nat.mul_pos (by omega) (by omega)
    rw [sq]; omega
  have et : y*z = t^2+1 := by
    have : 0 < y*z := Nat.mul_pos (by omega) (by omega)
    rw [sq]; omega
  exact_mod_cast gap x y z r s t (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by exact_mod_cast hr)
    (by exact_mod_cast es) (by exact_mod_cast et)

private lemma root {x y : ℕ} (hx : 0 < x) (hy : x < y) (h : IsSquare (x*y-1)) :
    ∃ r : ℕ, x*y = r^2+1 := by
  obtain ⟨r, hr⟩ := h
  have : 0 < x*y := Nat.mul_pos (by omega) (by omega)
  exact ⟨r, by rw [sq]; omega⟩

def H1 : Prop :=
  ∀ a b c d r : ℕ, 0 < a → a < b → b < c → c < d →
    a*b = r^2+1 → c = a+b+2*r → 4*b*c < d →
    IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (a*d-1) → IsSquare (b*d-1) → IsSquare (c*d-1) → False

def H2 : Prop :=
  ∀ a b c d r : ℕ, 0 < a → a < b → b < c → c < d →
    a*b = r^2+1 → 4*a*b < c → 4*b*c < d →
    IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (a*d-1) → IsSquare (b*d-1) → IsSquare (c*d-1) → False

theorem main : H1 → H2 → OMA.R_mo_331060_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨S, rfl, hS⟩ := hn
  by_contra! h
  let f := S.orderEmbOfFin (Eq.refl S.card)
  let a := f ⟨0, by omega⟩
  let b := f ⟨1, by omega⟩
  let c := f ⟨2, by omega⟩
  let d := f ⟨3, by omega⟩
  have ab : a < b := f.strictMono (by exact Nat.lt_succ_self _)
  have bc : b < c := f.strictMono (by exact Nat.lt_succ_self _)
  have cd : c < d := f.strictMono (by exact Nat.lt_succ_self _)
  have ha : 0 < a := hS.1 a (S.orderEmbOfFin_mem rfl _)
  have hb : 0 < b := by omega
  have pair (i j : Fin S.card) (hij : f i < f j) : IsSquare (f i * f j - 1) :=
    hS.2 _ (S.orderEmbOfFin_mem rfl i) _ (S.orderEmbOfFin_mem rfl j) hij.ne
  have ac := pair _ _ (ab.trans bc)
  have ad := pair _ _ (ab.trans (bc.trans cd))
  have bd := pair _ _ (bc.trans cd)
  have cc := pair _ _ cd
  have bc' := pair _ _ bc
  obtain ⟨r, hr⟩ := root ha ab (pair _ _ ab)
  obtain ⟨s, hs⟩ := root ha (ab.trans bc) ac
  obtain ⟨t, ht⟩ := root hb bc bc'
  have large : 4*b*c < d := by
    rcases gapNat hb bc cd ht bd cc with e | e
    · have tc : t < c := by nlinarith
      have st : s < t := by nlinarith
      rcases gapNat ha (ab.trans bc) cd hs ad cc with e' | e'
      · omega
      · nlinarith
    · exact e
  rcases gapNat ha ab bc hr ac bc' with e | e
  · exact h1 a b c d r ha ab bc cd hr e large ac bc' ad bd cc
  · exact h2 a b c d r ha ab bc cd hr e large ac bc' ad bd cc

end OMA.R_mo_331060_R1_H2_R1
