import OMAReductions.R_oeis_a224241_R2
import Mathlib

private theorem closeCoefficients (B a b d t : ℤ)
    (hb : 64 ≤ B)
    (hd : 4*(b-a) = B*(2*d+1)) (ht : a+b=2*(2*t+1))
    (small : |(2+B*b)^2-(1+B*a)^2| < B^3) :
    (8*a = B+8 ∧ 8*b = 8-B) ∨ (8*a = 8-B ∧ 8*b = B+8) ∨
    (8*a = B-8 ∧ 8*b = -8-B) ∨ (8*a = -8-B ∧ 8*b = B-8) := by
  let D := 2*d+1
  let T := 2*t+1
  have prod : |B^2*D+4| * |2*B*T+3| < 4*B^3 := by
    rw [← abs_mul,show (B^2*D+4)*(2*B*T+3)=4*((2+B*b)^2-(1+B*a)^2) by
      have e : B^2*D+4 = 4*((2+B*b)-(1+B*a)) := by
        unfold D
        linarith only [congrArg (fun z => B*z) hd]
      have f : 2*B*T+3 = (2+B*b)+(1+B*a) := by
        unfold T
        linarith only [congrArg (fun z => B*z) ht]
      rw [e,f]; ring, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 4)]
    linarith
  have hD (c : ℤ) (hc : c ≤ |D|) : B^2*c-4 ≤ |B^2*D+4| := by
    have H := mul_le_mul_of_nonneg_left hc (sq_nonneg B)
    have hu : B^2*|D| = |B^2*D| := by rw [abs_mul,abs_of_nonneg (sq_nonneg B)]
    have he : |B^2*D| ≤ |B^2*D+4|+4 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (B^2*D+4),neg_le_abs (B^2*D+4)]
    linarith
  have hT (c : ℤ) (hc : c ≤ |T|) : 2*B*c-3 ≤ |2*B*T+3| := by
    have H := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 2*B)
    have hu : 2*B*|T| = |2*B*T| := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*B)]
    have he : |2*B*T| ≤ |2*B*T+3|+3 := by
      simpa using abs_sub_le (2*B*T+3) (0:ℤ) 3
    linarith
  have D1 : 1 ≤ |D| := by rw [le_abs]; unfold D; omega
  have T1 : 1 ≤ |T| := by rw [le_abs]; unfold T; omega
  have e : |D| < 3 := by
    by_contra! h
    have hh := mul_le_mul (hD 3 h) (hT 1 T1) (by linarith) (abs_nonneg _)
    nlinarith only [hh,prod,hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B),show B ≤ B^2 by nlinarith]
  have f : |T| < 3 := by
    by_contra! h
    have hh := mul_le_mul (hD 1 D1) (hT 3 h) (by linarith) (abs_nonneg _)
    nlinarith only [hh,prod,hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B),show B ≤ B^2 by nlinarith]
  rw [abs_lt] at e f
  unfold D at e
  unfold T at f
  rcases (show 2*d+1=1 ∨ 2*d+1= -1 by omega) with ed|ed <;>
    rw [ed] at hd <;> simp only [mul_one,mul_neg] at hd <;> omega

private theorem straddle (B a b s t : ℤ)
    (hb : 64 ≤ B) (hs : 1 ≤ s) (hs' : s ≤ 2) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (ha : 8*a = B+8 ∨ 8*a = -8-B)
    (hc : 8*b = B-8 ∨ 8*b = 8-B) :
    B^4 < 64*(s+B*a)^2 ∧ 64*(t+B*b)^2 < B^4 := by
  have large : B^2 < |8*(s+B*a)| := by
    rcases ha with h|h
    · exact lt_of_lt_of_le (by linarith only [hb,hs,congrArg (fun z => B*z) h]) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith only [hb,hs',congrArg (fun z => B*z) h]) (neg_le_abs _)
  have small : |8*(t+B*b)| < B^2 := by
    have hh : 10*B < B^2 := by nlinarith
    rcases hc with h|h <;> rw [abs_lt] <;> constructor <;>
      linarith only [hh,hb,ht,ht',congrArg (fun z => B*z) h]
  have h1 := sq_lt_sq' (by linarith [sq_nonneg B,abs_nonneg (8*(s+B*a))] : -|8*(s+B*a)| < B^2) large
  have h2 := sq_lt_sq' (by linarith [abs_nonneg (8*(t+B*b))] : -(B^2) < |8*(t+B*b)|) small
  rw [sq_abs] at h1 h2
  constructor <;> linarith only [h1,h2]

theorem OMA.solution : OMA.R_oeis_a224241_R2.H3 := by
  rintro B x y a b ⟨m,hm⟩ hb hx hy ⟨d,hd⟩ ⟨t,ht⟩ h
  let r := x^2 / (B^3)
  have hp : 0 < B^3 := by positivity
  have xx : r*B^3 ≤ x^2 := Nat.div_mul_le_self _ _
  have yy : r*B^3 ≤ y^2 := by unfold r; rw [h]; exact Nat.div_mul_le_self _ _
  have next (z : ℕ) (hz : z / (B^3) = r) : z < (r+1)*B^3 := by
    rw [← hz,add_mul,one_mul,mul_comm (z/B^3)]
    have := Nat.mod_add_div z (B^3)
    have := Nat.mod_lt z hp
    omega
  have X := next (x^2) rfl
  have Y := next (y^2) h.symm
  have diff : |(2+B*b)^2-(1+B*a)^2| < (B:ℤ)^3 := by
    rw [← hx,← hy,abs_lt]
    constructor
    · have h' : x^2 < y^2+B^3 := by linarith
      have hh : (x:ℤ)^2 < (y:ℤ)^2+B^3 := by exact_mod_cast h'
      linarith
    · have h' : y^2 < x^2+B^3 := by linarith
      have hh : (y:ℤ)^2 < (x:ℤ)^2+B^3 := by exact_mod_cast h'
      linarith
  have hb' : (64:ℤ) ≤ B := by exact_mod_cast hb
  have cross : ((B:ℤ)^4 < 64*(x:ℤ)^2 ∧ 64*(y:ℤ)^2 < (B:ℤ)^4) ∨
      ((B:ℤ)^4 < 64*(y:ℤ)^2 ∧ 64*(x:ℤ)^2 < (B:ℤ)^4) := by
    rw [hx,hy]
    rcases closeCoefficients _ _ _ _ _ hb' hd ht diff with p|p|p|p
    · exact .inl (straddle _ _ _ 1 2 hb' le_rfl (by decide) (by decide) le_rfl (.inl p.1) (.inr p.2))
    · exact .inr (straddle _ _ _ 2 1 hb' (by decide) le_rfl le_rfl (by decide) (.inl p.2) (.inr p.1))
    · exact .inr (straddle _ _ _ 2 1 hb' (by decide) le_rfl le_rfl (by decide) (.inr p.2) (.inl p.1))
    · exact .inl (straddle _ _ _ 1 2 hb' le_rfl (by decide) (by decide) le_rfl (.inr p.1) (.inl p.2))
  have cn : (B^4 < 64*x^2 ∧ 64*y^2 < B^4) ∨
      (B^4 < 64*y^2 ∧ 64*x^2 < B^4) := by exact_mod_cast cross
  have ident : B^4 = 64*(m*B^3) := by rw [hm]; ring
  rcases le_or_gt m r with hmr|hmr
  · have := Nat.mul_le_mul_right (B^3) hmr
    rcases cn with p|p <;> linarith
  · have := Nat.mul_le_mul_right (B^3) (show r+1 ≤ m by omega)
    rcases cn with p|p <;> linarith
