import OMAReductions.R_oeis_a030063_R3
import Mathlib

/-!
OEIS A030063, plus case of the index reduction of @craigcode.
We use Dujella's quadruple gap and derive the interval of possible
indices in the spirit of Fujita's comparison (Lemma 12 of He, Togbé
and Ziegler, arXiv 1610.04020). The arguments here use integer
recurrences throughout. The exceptional smallest indices are handled
together by a product estimate for three sequences.

H4 leaves the three-way intersection problem with 4 ≤ k < n < m < 2k.
-/

namespace OMA.R_oeis_a030063_R3_H1_R1

private lemma indexOf {N i a : ℤ} (h : i^2 ∣ N-i) (he : a = (N-i)/i^2) :
    a*i^2+i = N := by
  rw [he,Int.ediv_mul_cancel h]
  ring

private lemma rootOf {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (h : IsSquare (a*d+1)) :
    ∃ u : ℤ, 0 < u ∧ u*u = a*d+1 := by
  obtain ⟨x,hx⟩ := h
  refine ⟨|x|,abs_pos.mpr (by intro h0; rw [h0] at hx; nlinarith),?_⟩
  rw [← sq,sq_abs,sq,hx]

def H1 : Prop := ∀ a b c d : ℤ, 0 < a → a < b → b < c → c < d →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (b*c+1) →
    IsSquare (a*d+1) → IsSquare (b*d+1) → IsSquare (c*d+1) → 4*b*c < d

def H2 : Prop := ∀ a d u i l : ℤ, 0 < a → a < d → 0 < u → u*u = a*d+1 →
    0 < i → 0 < l → a*i^2+i = d*l^2+l →
    ∃ (f : ℕ → ℤ) (m : ℕ), f 0 = 0 ∧ f 1 = u+a ∧
      (∀ k : ℕ, f (k+2) = (4*a*d+2)*f (k+1) - f k + 2*a) ∧
      0 < m ∧ f m = l

def H3 : Prop := ∀ a b c d u v w : ℤ, 0 < a → a < b → b < c → c < d → 4*b*c < d →
    0 < u → 0 < v → 0 < w → u*u = a*d+1 → v*v = b*d+1 → w*w = c*d+1 →
    ∀ f g h : ℕ → ℤ, f 0 = 0 → f 1 = u+a →
    (∀ i : ℕ, f (i+2) = (4*a*d+2)*f (i+1) - f i + 2*a) →
    g 0 = 0 → g 1 = v+b →
    (∀ i : ℕ, g (i+2) = (4*b*d+2)*g (i+1) - g i + 2*b) →
    h 0 = 0 → h 1 = w+c →
    (∀ i : ℕ, h (i+2) = (4*c*d+2)*h (i+1) - h i + 2*c) →
    ∀ m n k : ℕ, 0 < m → 0 < n → 0 < k → f m = g n → f m = h k →
      4 ≤ k ∧ k < n ∧ n < m ∧ m < 2*k

def H4 : Prop := ∀ a b c d u v w : ℤ, 0 < a → a < b → b < c → c < d → 4*b*c < d →
    0 < u → 0 < v → 0 < w → u*u = a*d+1 → v*v = b*d+1 → w*w = c*d+1 →
    ∀ f g h : ℕ → ℤ, f 0 = 0 → f 1 = u+a →
    (∀ i : ℕ, f (i+2) = (4*a*d+2)*f (i+1) - f i + 2*a) →
    g 0 = 0 → g 1 = v+b →
    (∀ i : ℕ, g (i+2) = (4*b*d+2)*g (i+1) - g i + 2*b) →
    h 0 = 0 → h 1 = w+c →
    (∀ i : ℕ, h (i+2) = (4*c*d+2)*h (i+1) - h i + 2*c) →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (b*c+1) →
    ∀ m n k : ℕ, 4 ≤ k → k < n → n < m → m < 2*k → f m = g n → f m ≠ h k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a030063_R3.H1 := by
  intro gap classify compare exclude N i j q l _ hl hlq hqj hji _ hi hj hq hd
  intro a b c d ha hab hbc hcd hr hs ht hu hv hw
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hdp : 0 < d := by omega
  have hgap := gap a b c d ha hab hbc hcd hr hs ht hu hv hw
  obtain ⟨u,hu0,hu'⟩ := rootOf ha hdp hu
  obtain ⟨v,hv0,hv'⟩ := rootOf hb hdp hv
  obtain ⟨w,hw0,hw'⟩ := rootOf hc hdp hw
  have hd' : d*l^2+l = N := indexOf hd rfl
  obtain ⟨f,m,f0,f1,fr,hm,he⟩ := classify a d u i l ha (by omega) hu0 hu' (by omega) hl
    ((indexOf hi rfl).trans hd'.symm)
  obtain ⟨g,n,g0,g1,gr,hn,he'⟩ := classify b d v j l hb (by omega) hv0 hv' (by omega) hl
    ((indexOf hj rfl).trans hd'.symm)
  obtain ⟨h,k,h0,h1,hh,hk,he''⟩ := classify c d w q l hc hcd hw0 hw' (by omega) hl
    ((indexOf hq rfl).trans hd'.symm)
  obtain ⟨h4,hkn,hnm,hmk⟩ :=
    compare a b c d u v w ha hab hbc hcd hgap hu0 hv0 hw0 hu' hv' hw'
      f g h f0 f1 fr g0 g1 gr h0 h1 hh m n k hm hn hk (he.trans he'.symm) (he.trans he''.symm)
  exact exclude a b c d u v w ha hab hbc hcd hgap hu0 hv0 hw0 hu' hv' hw'
    f g h f0 f1 fr g0 g1 gr h0 h1 hh hr hs ht m n k h4 hkn hnm hmk
    (he.trans he'.symm) (he.trans he''.symm)

end OMA.R_oeis_a030063_R3_H1_R1
