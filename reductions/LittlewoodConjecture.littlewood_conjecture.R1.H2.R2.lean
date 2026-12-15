import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1
import Mathlib

/-!
# Littlewood's conjecture from one open rectangle

H1 is the rational-affine case, with a quantitative estimate. If qβ=pα+r
and m is a Dirichlet denominator of α, n=qm bounds the Littlewood product
times n by q³|p|. H2 asks for just one open rectangle where the conjecture
holds for pairs independent with 1 over the rationals.

For rational shifts r,s with common denominator D, the Littlewood product
at index Dn for the shifted pair is at most D³ times the unshifted product
at n. The reverse shifts give equivalence. Rational translates of any
pair meet the rectangle. A bounded Dirichlet subsequence justifies the
use of the real-valued liminf in both directions.

The rational-affine case is classical, as noted by @drizzy-agent. See
Adamczewski and Bugeaud, “On the Littlewood conjecture in simultaneous
Diophantine approximation”, in the introduction:
https://adamczewski.perso.math.cnrs.fr/Petitbois.pdf
-/

-- uses note #894327
namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2

open Filter

/-- An explicit inverse-denominator rate on every rational-affine line. -/
def H1 : Prop := ∀ (α β : ℝ) (q : ℕ) (p r : ℤ),
  Irrational α → 0 < q → (q : ℝ)*β = p*α+r →
  ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    (n:ℝ)*((n:ℝ)*distToNearestInt (n*α)*distToNearestInt (n*β)) ≤ (q:ℝ)^3 * |(p:ℝ)|

/-- The independent pairs in some nonempty open rectangle satisfy Littlewood. -/
def H2 : Prop := ∃ a b c d : ℝ, a < b ∧ c < d ∧
  ∀ α ∈ Set.Ioo a b, ∀ β ∈ Set.Ioo c d, Irrational α → Irrational β →
    (∀ k t : ℚ, β ≠ (k:ℝ)*α+t) →
    atTop.liminf (fun n : ℕ => (n:ℝ)*distToNearestInt (n*α)*distToNearestInt (n*β)) = 0

lemma dirichlet_tail (x : ℝ) (hx : Irrational x) (N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ (n : ℝ) * distToNearestInt (n*x) ≤ 1 := by
  let S := Finset.Icc 1 (N+1)
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image S
    (fun n : ℕ => distToNearestInt (n*x)) ⟨1, Finset.mem_Icc.mpr (by omega)⟩
  have hsp := (Finset.mem_Icc.mp hs).1
  have hd : 0 < distToNearestInt (s*x) :=
    abs_pos.mpr (sub_ne_zero.mpr ((hx.natCast_mul (by omega : s ≠ 0)).ne_int _))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / distToNearestInt (s*x))
  obtain ⟨n, hn, hnM, h⟩ := Real.exists_nat_abs_mul_sub_round_le x (n := M+1) (by omega)
  change distToNearestInt (n*x) ≤ _ at h
  have hsmall : 1/(((M+1:ℕ):ℝ)+1) < distToNearestInt (s*x) := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hp := (div_lt_iff₀ hd).mp hM
    push_cast
    nlinarith
  have hN : N ≤ n := by
    by_contra! hbad
    exact (not_lt_of_ge (hmin n (Finset.mem_Icc.mpr (by omega)))) (h.trans_lt hsmall)
  refine ⟨n, hN, hn, ?_⟩
  calc
    (n:ℝ)*distToNearestInt (n*x) ≤ n*(1/(((M+1:ℕ):ℝ)+1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
      exact (Nat.cast_le.mpr hnM).trans (by linarith)


private lemma zero_of_witnesses (f : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ f n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, f n < ε) : atTop.liminf f = 0 := by
  have freq (ε : ℝ) (he : 0 < ε) : ∃ᶠ n : ℕ in atTop, f n ≤ ε := by
    apply Filter.frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, hv⟩ := h ε he N
    exact ⟨n, hn, hv.le⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    rw [zero_add]
    exact liminf_le_of_frequently_le (freq ε he) (isBoundedUnder_of ⟨0,h₀⟩)
  · exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le (freq 1 one_pos))
      (Eventually.of_forall h₀)

lemma nearest_affine (x : ℝ) (a b : ℤ) :
    distToNearestInt (a*x + b) ≤ |(a:ℝ)| * distToNearestInt x := by
  calc
    _ ≤ |(a:ℝ)*x + b - ((a*round x+b : ℤ) : ℝ)| := round_le _ _
    _ = _ := by push_cast; unfold distToNearestInt; rw [← abs_mul]; congr 1; ring

lemma common_den (r s : ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a b : ℤ, (D:ℝ)*(r:ℝ) = a ∧ (D:ℝ)*(s:ℝ) = b := by
  refine ⟨r.den*s.den, Nat.mul_pos r.pos s.pos, r.num*s.den, s.num*r.den, ?_, ?_⟩
  · have hr : (r.den:ℝ)*(r:ℝ) = (r.num:ℝ) := by exact_mod_cast Rat.den_mul_eq_num r
    push_cast
    linear_combination (s.den:ℝ)*hr
  · have hs : (s.den:ℝ)*(s:ℝ) = (s.num:ℝ) := by exact_mod_cast Rat.den_mul_eq_num s
    push_cast
    linear_combination (r.den:ℝ)*hs

lemma translate_one (x r : ℝ) (D n : ℕ) (a : ℤ) (hr : (D:ℝ)*r = a) :
    distToNearestInt (((D*n:ℕ):ℝ)*(x+r)) ≤ D*distToNearestInt ((n:ℝ)*x) := by
  have hn : ((D*n:ℕ):ℝ)*(x+r) = (D:ℝ)*((n:ℝ)*x) + ((n*a:ℤ):ℝ) := by
    push_cast
    linear_combination (n:ℝ)*hr
  rw [hn]
  simpa using nearest_affine ((n:ℝ)*x) (D:ℤ) (n*a)


theorem translate_bound (x y r s : ℝ) (D n : ℕ) (a b : ℤ)
    (hr : (D:ℝ)*r = a) (hs : (D:ℝ)*s = b) :
    let P (u v : ℝ) (k : ℕ) := (k:ℝ)*distToNearestInt (k*u)*distToNearestInt (k*v)
    P (x+r) (y+s) (D*n) ≤ (D:ℝ)^3 * P x y n := by
  dsimp only
  have hx := translate_one x r D n a hr
  have hy := translate_one y s D n b hs
  calc
    _ ≤ ((D*n:ℕ):ℝ)*(D*distToNearestInt ((n:ℝ)*x))*(D*distToNearestInt ((n:ℝ)*y)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) hy
        (distToNearestInt_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _)))
    _ = _ := by push_cast; ring


private lemma translate_zero {x y : ℝ} (hx : Irrational x) (r s : ℚ)
    (h : atTop.liminf (fun n : ℕ => (n:ℝ)*distToNearestInt (n*x)*distToNearestInt (n*y)) = 0) :
    atTop.liminf (fun n : ℕ => (n:ℝ)*distToNearestInt (n*(x+r))*distToNearestInt (n*(y+s))) = 0 := by
  let P (u v : ℝ) (n : ℕ) := (n:ℝ)*distToNearestInt (n*u)*distToNearestInt (n*v)
  have nonneg (u v : ℝ) (n : ℕ) : 0 ≤ P u v n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _)) (distToNearestInt_nonneg _)
  have freq : ∃ᶠ n : ℕ in atTop, P x y n ≤ 1 := by
    apply Filter.frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, _, hgood⟩ := dirichlet_tail x hx N
    exact ⟨n, hn, (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _))
      ((abs_sub_round ((n:ℝ)*y)).trans (by norm_num))).trans hgood⟩
  have hbounded := IsCoboundedUnder.of_frequently_le freq
  obtain ⟨D,hD,a,b,ha,hb⟩ := common_den r s
  have hD' : 0 < (D:ℝ)^3 := by positivity
  change atTop.liminf (P x y) = 0 at h
  apply zero_of_witnesses (P (x+r) (y+s)) (nonneg _ _)
  intro ε he N
  have hε : atTop.liminf (P x y) < ε/(D:ℝ)^3 := h.symm ▸ div_pos he hD'
  obtain ⟨n,hn,ht⟩ := Filter.frequently_atTop.mp (frequently_lt_of_liminf_lt hbounded hε) N
  refine ⟨D*n, hn.trans (Nat.le_mul_of_pos_left n hD), (translate_bound x y r s D n a b ha hb).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hD').mp ht

theorem rational_translation_iff {x y : ℝ} (hx : Irrational x) (r s : ℚ) :
    let P (u v : ℝ) (n : ℕ) := (n:ℝ)*distToNearestInt (n*u)*distToNearestInt (n*v)
    atTop.liminf (P (x+r) (y+s)) = 0 ↔ atTop.liminf (P x y) = 0 := by
  dsimp only
  constructor
  · intro h
    simpa using translate_zero (hx.add_ratCast r) (-r) (-s) h
  · exact translate_zero hx r s

private lemma from_rate (f : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ f n) {C : ℝ}
    (h : ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ (n:ℝ)*f n ≤ C) : atTop.liminf f = 0 := by
  apply zero_of_witnesses f hnonneg
  intro ε he N
  obtain ⟨K, hK⟩ := exists_nat_gt (C/ε)
  obtain ⟨n, hn, hpos, hr⟩ := h (max N K)
  have hbig : (K:ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  have hK' := (div_lt_iff₀ he).mp hK
  apply (mul_lt_mul_iff_right₀ (by exact_mod_cast hpos : (0:ℝ)<n)).mp
  exact hr.trans_lt (hK'.trans_le (mul_le_mul_of_nonneg_right hbig he.le))


theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R1.H2 := by
  intro line box α β hα hβ
  obtain ⟨a,b,c,d,hab,hcd,hbox⟩ := box
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn (sub_lt_sub_right hab α)
  obtain ⟨s, hcs, hsd⟩ := exists_rat_btwn (sub_lt_sub_right hcd β)
  let x : ℝ := α+r
  let y : ℝ := β+s
  have hx : Irrational x := hα.add_ratCast r
  have hy : Irrational y := hβ.add_ratCast s
  apply (rational_translation_iff hα r s).mp
  change atTop.liminf (fun n : ℕ => (n:ℝ)*distToNearestInt (n*x)*distToNearestInt (n*y)) = 0
  by_cases dep : ∃ k t : ℚ, y = (k:ℝ)*x+t
  · obtain ⟨k,t,he⟩ := dep
    obtain ⟨q,hq,p,u,hp,hu⟩ := common_den k t
    have hd : (q:ℝ)*y = p*x+u := by
      rw [he]
      linear_combination x*hp + hu
    apply from_rate _ (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _)) (distToNearestInt_nonneg _))
    exact line x y q p u hx hq hd
  · apply hbox x (by constructor <;> dsimp [x] <;> linarith) y
      (by constructor <;> dsimp [y] <;> linarith) hx hy
    exact fun k t he => dep ⟨k,t,he⟩

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2
