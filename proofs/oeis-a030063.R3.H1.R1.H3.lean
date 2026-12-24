import OMAReductions.R_oeis_a030063_R3_H1_R1
import Mathlib

/-!
Integer comparison for the three plus-sign sequences, after the gap
estimate for a Diophantine quadruple. See Lemma 12 of He, Togbé and
Ziegler (arXiv 1610.04020) for the corresponding index constraints.
The product bound f(5)² > g(4) h(3) excludes the final small case.
-/

private structure PellCoord (a d : ℤ) (f : ℕ → ℤ) : Prop where
  pos : 0 < a
  lt : a < d
  zero : f 0 = 0
  first : a < f 1
  bound : f 1 < 2*d
  rel : (f 1 - a)^2 = a*d+1
  recu : ∀ i : ℕ, f (i+2) = (4*a*d+2)*f (i+1)-f i+2*a

private lemma mkPellCoord {a d u : ℤ} {f : ℕ → ℤ} (ha : 0 < a) (had : a < d)
    (hu : 0 < u) (hs : u*u = a*d+1) (h0 : f 0 = 0) (h1 : f 1 = u+a)
    (hr : ∀ i : ℕ, f (i+2) = (4*a*d+2)*f (i+1)-f i+2*a) : PellCoord a d f := by
  have hud : u < d := by
    nlinarith only [hs,hu,show 2 ≤ d by omega,
      mul_nonneg (show 0 ≤ d-a-1 by omega) (show 0 ≤ d by omega)]
  exact ⟨ha,had,h0,by omega,by omega,by rw [h1,add_sub_cancel_right,sq,hs],hr⟩

namespace PellCoord

variable {a b c d : ℤ} {f g h : ℕ → ℤ}

private lemma growth (F : PellCoord a d f) (j : ℕ) :
    0 ≤ f j ∧ f j < f (j+1) := by
  have ha := F.pos
  have hd := ha.trans F.lt
  induction j with
  | zero => simp only [zero_add,F.zero]; exact ⟨le_rfl,ha.trans F.first⟩
  | succ j ih =>
    have hp : 0 < f (j+1) := ih.1.trans_lt ih.2
    refine ⟨hp.le,?_⟩
    rw [F.recu]
    nlinarith only [ha,ih.2,mul_pos (mul_pos ha hd) hp]

private lemma mono (F : PellCoord a d f) : StrictMono f :=
  strictMono_nat_of_lt_succ fun i => (F.growth i).2

private lemma bounds (F : PellCoord a d f) {i : ℕ} (hi : 0 < i) :
    4*d*f i ≤ f (i+1) ∧ f (i+1) ≤ 8*a*d*f i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have ha := F.pos
  have hd := ha.trans F.lt
  have hf := F.growth j
  have hp : 0 < f (j+1) := hf.1.trans_lt hf.2
  have hd' := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hp.le
  have ha' := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (mul_pos hd hp).le
  have ha₁ := mul_le_mul_of_nonneg_left (show 1 ≤ d*f (j+1) from mul_pos hd hp) ha.le
  rw [F.recu]
  constructor <;> linarith only [hf.1,hf.2,ha,ha',ha₁,hd']

private lemma order (F : PellCoord a d f) (G : PellCoord b d g) (hab : a < b) (j : ℕ) :
    f j ≤ g j ∧ g j - f j < g (j+1) - f (j+1) := by
  have ha := F.pos
  have hb := G.pos
  have hd := ha.trans F.lt
  induction j with
  | zero =>
    have hfg : f 1 < g 1 := by
      nlinarith only [F.first,G.first,F.rel,G.rel,hab,mul_pos (sub_pos.mpr hab) hd]
    simp only [zero_add,F.zero,G.zero]; omega
  | succ j ih =>
    have hle : f (j+1) ≤ g (j+1) := by omega
    refine ⟨hle,?_⟩
    rw [F.recu,G.recu]
    linarith only [hab,ih.2,mul_nonneg (mul_pos hb hd).le (sub_nonneg.mpr hle),
      mul_nonneg (mul_pos (sub_pos.mpr hab) hd).le (F.growth (j+1)).1]

private lemma double (F : PellCoord a d f) (G : PellCoord b d g) (n : ℕ) (hn : 0 < n) :
    g n < f (2*n) := by
  have ha := F.pos
  have hb := G.pos
  have hbd := G.lt
  have hd := hb.trans hbd
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := F.first
    have h2 := (F.bounds (i:=1) (by decide)).1
    change g 1 < f 2
    nlinarith only [ha,hd,h1,h2,G.bound]
  | succ n hn ih =>
    have hn' : 0 < 2*n := by omega
    have h1 := (G.bounds hn).2
    have h2 := (F.bounds hn').1
    have h3 := (F.bounds (show 0 < 2*n+1 by omega)).1
    have h4 : 8*b*d ≤ (4*d)*(4*d) := by nlinarith
    rw [Nat.mul_succ]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (mul_lt_mul_of_pos_left ih (by positivity))
      ((mul_le_mul_of_nonneg_right h4 (F.growth (2*n)).1).trans
        (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)))

private lemma interval (F : PellCoord a d f) (G : PellCoord b d g) (hab : a < b)
    {m n : ℕ} (hn : 0 < n) (he : f m = g n) : n < m ∧ m < 2*n := by
  have hlt : f n < g n := by
    cases n with
    | zero => omega
    | succ i => have := F.order G hab i; omega
  constructor <;> apply F.mono.lt_iff_lt.mp <;> rw [he]
  · exact hlt
  · exact F.double G n hn

private lemma product (F : PellCoord a d f) (G : PellCoord b d g) (H : PellCoord c d h)
    (hbc : b < c) (hgap : 4*b*c < d) : g 4 * h 3 < f 5 * f 5 := by
  have ha := F.pos
  have hb := G.pos
  have hc := H.pos
  have hd := hc.trans H.lt
  have hF := F.first
  have hH := H.first
  have hG := G.first
  have hf1 : d ≤ f 1 ^ 2 := by
    nlinarith only [F.rel,hF,ha,mul_nonneg (show 0 ≤ a-1 by omega) hd.le]
  have hh1 : h 1 ^ 2 ≤ 8*c*d := by
    have hcc : c < h 1-c := by nlinarith only [hH,H.rel,H.lt,hc]
    nlinarith only [H.rel,hcc,mul_nonneg (show 0 ≤ h 1-2*c by omega)
      (show 0 ≤ 3*h 1-2*c by omega),show 1 ≤ c*d from mul_pos hc hd]
  have hgh := (G.order H hbc 1).1
  have hprod : b*(g 1*h 1) ≤ 2*d^2 := by
    have hh := mul_le_mul_of_nonneg_right hgh (show 0 ≤ h 1 by omega)
    rw [sq] at hh1
    nlinarith only [mul_le_mul_of_nonneg_left (hh.trans hh1) hb.le,
      mul_le_mul_of_nonneg_right hgap.le hd.le]
  have lower : (4*d)^4*f 1 ≤ f 5 := by
    linarith only [(F.bounds (i:=4) (by decide)).1,
      mul_le_mul_of_nonneg_left (F.bounds (i:=3) (by decide)).1 (show 0 ≤ 4*d by positivity),
      mul_le_mul_of_nonneg_left (F.bounds (i:=2) (by decide)).1 (show 0 ≤ (4*d)^2 by positivity),
      mul_le_mul_of_nonneg_left (F.bounds (i:=1) (by decide)).1 (show 0 ≤ (4*d)^3 by positivity)]
  have up1 : g 4 ≤ (8*b*d)^3*g 1 := by
    linarith only [(G.bounds (i:=3) (by decide)).2,
      mul_le_mul_of_nonneg_left (G.bounds (i:=2) (by decide)).2 (show 0 ≤ 8*b*d by positivity),
      mul_le_mul_of_nonneg_left (G.bounds (i:=1) (by decide)).2 (show 0 ≤ (8*b*d)^2 by positivity)]
  have up2 : h 3 ≤ (8*c*d)^2*h 1 := by
    linarith only [(H.bounds (i:=2) (by decide)).2,
      mul_le_mul_of_nonneg_left (H.bounds (i:=1) (by decide)).2 (show 0 ≤ 8*c*d by positivity)]
  have gg : 0 < g 1 := hb.trans hG
  have ff : 0 < f 1 := ha.trans hF
  have hh : 0 < h 1 := hc.trans hH
  have hmax := mul_le_mul (mul_self_le_mul_self (by positivity) hgap.le) hprod
    (by positivity) (by positivity)
  have hlo := mul_self_le_mul_self (by positivity) lower
  have hup := mul_le_mul up1 up2 (H.growth 3).1 (by positivity)
  linarith only [hlo,hup,mul_le_mul_of_nonneg_left hmax (show 0 ≤ d^5 by positivity),
    mul_le_mul_of_nonneg_left hf1 (show 0 ≤ d^8 by positivity),show 0 < d^9 by positivity]

end PellCoord

theorem OMA.solution : OMA.R_oeis_a030063_R3_H1_R1.H3 := by
  intro a b c d u v w ha hab hbc hcd hgap hu hv hw hu' hv' hw'
    f g h f0 f1 fr g0 g1 gr h0 h1 hr m n k hm hn hk hfg hfh
  have F := mkPellCoord ha (show a < d by omega) hu hu' f0 f1 fr
  have G := mkPellCoord (show 0 < b by omega) (show b < d by omega) hv hv' g0 g1 gr
  have H := mkPellCoord (show 0 < c by omega) hcd hw hw' h0 h1 hr
  have hmn := F.interval G hab hn hfg
  have hnk := G.interval H hbc hk (hfg.symm.trans hfh)
  have hmk := F.interval H (by omega) hk hfh
  refine ⟨?_,hnk.1,hmn.1,hmk.2⟩
  by_contra! hsmall
  have := F.product G H hbc hgap
  rw [show 5 = m by omega,show 4 = n by omega,show 3 = k by omega,← hfg,← hfh] at this
  exact lt_irrefl _ this
