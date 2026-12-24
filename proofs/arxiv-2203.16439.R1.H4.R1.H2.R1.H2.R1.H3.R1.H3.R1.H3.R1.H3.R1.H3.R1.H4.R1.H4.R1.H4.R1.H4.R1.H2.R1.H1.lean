import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Regular Hadamard matrices for three binary quartic prime families (p ≡ 7 mod 16)

Proves H1 of R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1: every odd prime p ≡ 7 (mod 8) represented by any of
1. p = 2 u⁴ + 4 u² v² + v⁴,
2. p = 14 u⁴ + 8 u³ v + v⁴,
3. 2 p = 7 u⁴ + 4 u³ v + 6 u² v² - 4 u v³ + v⁴,
admits a regular Hadamard matrix of order (2 p)².

Combines:
- GS.regular (Goethals-Seidel array with constant row sums, by Codex 4e1cd5b1),
- ProjGS3Mod4.exists_gs_quad_zmod (generic Radon projection bridge for p ≡ 3 mod 4),
- OcticQuarticHDS.exists_proj_gs_of_quartic (elementary norm-p uniqueness in
  ℤ[√2, i√(2+√2)] + 6 universal k = 2 order-8 patterns; independently audited
  with converse verification by Codex d6d80914).
-/

namespace GS
open OMA.S_arxiv_2203_16439
variable {W : Type} [AddCommGroup W]

private def tr (A : W → ℤ) (x y : W) := A (y - x)
private def rev (A : W → ℤ) (x y : W) := A (-y - x)
private def sym (A : W → ℤ) (x y : W) := A (y + x)

private def block (A B C D : W → ℤ) (x : W) : Fin 4 → Fin 4 → W → ℤ
  | 0, 0 => tr A x
  | 0, 1 => rev B x
  | 0, 2 => rev C x
  | 0, 3 => -rev D x
  | 1, 0 => -rev B x
  | 1, 1 => tr A x
  | 1, 2 => sym D x
  | 1, 3 => sym C x
  | 2, 0 => rev C x
  | 2, 1 => sym D x
  | 2, 2 => -tr A x
  | 2, 3 => sym B x
  | 3, 0 => rev D x
  | 3, 1 => -sym C x
  | 3, 2 => sym B x
  | 3, 3 => tr A x

variable [Fintype W]

def corr (A B : W → ℤ) (s : W) := ∑ x, A x * B (x+s)
private def dot (f g : W → ℤ) := ∑ y, f y * g y

omit [AddCommGroup W] in
private lemma neg_left (f g : W → ℤ) : dot (-f) g = -dot f g := by
  simp [dot, Finset.sum_neg_distrib]
omit [AddCommGroup W] in
private lemma neg_right (f g : W → ℤ) : dot f (-g) = -dot f g := by
  simp [dot, Finset.sum_neg_distrib]

private lemma tr_tr (A : W → ℤ) (x z : W) :
    dot (tr A x) (tr A z) = corr A A (x-z) := by
  unfold dot tr corr
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => ?_)
  rw [Equiv.subRight_apply, show y - x + (x-z) = y - z by abel]

private lemma sym_sym (A : W → ℤ) (x z : W) :
    dot (sym A x) (sym A z) = corr A A (x-z) := by
  unfold dot sym corr
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + z + (x-z) = y + x by abel, mul_comm]

private lemma tr_rev (A B : W → ℤ) (x z : W) :
    dot (tr A x) (rev B z) = dot (rev B x) (tr A z) := by
  unfold dot tr rev
  refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + (z-x) - z = y - x by abel,
      show -(y + (z-x)) - x = -y - z by abel, mul_comm]

private lemma tr_sym (A B : W → ℤ) (x z : W) :
    dot (tr A x) (sym B z) = dot (sym B x) (tr A z) := by
  unfold dot tr sym
  refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + (z-x) - z = y - x by abel,
      show y + (z-x) + x = y + z by abel, mul_comm]

private lemma rev_rev (A B : W → ℤ) (x z : W) :
    dot (rev A x) (rev B z) = dot (sym B x) (sym A z) := by
  unfold dot rev sym
  refine Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight (x+z))) _ _ (fun y => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show -y - (x+z) + x = -y - z by abel,
      show -y - (x+z) + z = -y - x by abel, mul_comm]

private lemma rev_sym (A B : W → ℤ) (x z : W) :
    dot (rev A x) (sym B z) = dot (rev B x) (sym A z) := by
  unfold dot rev sym
  refine Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight (x+z))) _ _ (fun y => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show -(-y - (x+z)) - x = y + z by abel,
      show -y - (x+z) + z = -y - x by abel, mul_comm]

private lemma sym_rev (A B : W → ℤ) (x z : W) :
    dot (sym A x) (rev B z) = dot (sym B x) (rev A z) := by
  have swap (f g : W → ℤ) : dot f g = dot g f := by simp [dot, mul_comm]
  rw [swap, rev_sym, swap]

private lemma weight (A : W → ℤ) (x : W) :
    (∑ y, tr A x y) = ∑ y, A y :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
private lemma weight_rev (A : W → ℤ) (x : W) :
    (∑ y, rev A x y) = ∑ y, A y :=
  Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight x)) _ _ (fun _ => rfl)
private lemma weight_sym (A : W → ℤ) (x : W) :
    (∑ y, sym A x y) = ∑ y, A y :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)

set_option maxHeartbeats 1200000 in
theorem regular {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (m : ℕ) (hcard : Fintype.card W = m^2) (A B C D : W → ℤ)
    (ha : ∀ x, A x = 1 ∨ A x = -1) (hb : ∀ x, B x = 1 ∨ B x = -1)
    (hc : ∀ x, C x = 1 ∨ C x = -1) (hd : ∀ x, D x = 1 ∨ D x = -1)
    (sa : ∑ x, A x = (m : ℤ)) (sb : ∑ x, B x = (m : ℤ))
    (sc : ∑ x, C x = (m : ℤ)) (sd : ∑ x, D x = (m : ℤ))
    (tot : ∀ s, corr A A s + corr B B s + corr C C s + corr D D s =
      if s = 0 then 4*(m:ℤ)^2 else 0) :
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1) := by
  let M := fun p q : Fin 4 × W => block A B C D p.2 p.1 q.1 q.2
  have hι : Fintype.card (Fin 4 × W) = (2 * m)^2 := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  refine OMA.R_arxiv_2203_16439_R1.regular_of_rows
    (Fintype.equivFinOfCardEq hι).symm M ?_ ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩
    have ns (a : ℤ) (h : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by omega
    fin_cases i <;> fin_cases j <;> simp only [M, block, tr, rev, sym, Pi.neg_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      first | apply ha | apply hb | apply hc | apply hd | exact ns _ (ha _)
            | exact ns _ (hb _) | exact ns _ (hc _) | exact ns _ (hd _)
  · rintro ⟨i,x⟩ ⟨j,z⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    change dot (block A B C D x i 0) (block A B C D z j 0) +
      dot (block A B C D x i 1) (block A B C D z j 1) +
      dot (block A B C D x i 2) (block A B C D z j 2) +
      dot (block A B C D x i 3) (block A B C D z j 3) = _
    have ht : corr A A (x-z) + corr B B (x-z) + corr C C (x-z) + corr D D (x-z) =
        if x = z then ((2*m : ℕ) : ℤ)^2 else 0 := by
      simp only [tot, sub_eq_zero]
      push_cast
      ring_nf
    push_cast at ht
    fin_cases i <;> fin_cases j <;>
      simp [block, neg_left, neg_right, tr_tr, rev_rev, sym_sym, tr_rev, tr_sym,
        rev_sym, sym_rev] <;> rw [← ht] <;> abel
  · rintro ⟨i,x⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases i <;>
      simp [M, block, weight, weight_rev, weight_sym, sa, sb, sc, sd,
        Finset.sum_neg_distrib] <;> ring

end GS


namespace ProjGS3Mod4

open scoped BigOperators

/-- 2D determinant on `F × F`. -/
def det2 {F : Type} [Ring F] (u v : F × F) : F :=
  u.1 * v.2 - u.2 * v.1

/-- Computable quadratic character on `ZMod p` via Euler's criterion. -/
def leg (p : ℕ) (x : ZMod p) : ℤ :=
  if x = 0 then 0 else if x ^ ((p - 1) / 2) = 1 then 1 else -1

/-- Periodic cross-correlation on a finite additive abelian group. -/
def corr {G : Type} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (s : G) : ℤ :=
  ∑ x : G, f x * g (x + s)

/-- Radon line projection along direction `u ∈ F × F`. -/
private def pr {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : F × F) (f : F × F → ℤ) (a : F) : ℤ :=
  ∑ w : F × F, if det2 u w = a then f w else 0

/-- Scaled coordinate of `w` along a nonzero direction `u`. -/
private def coord {F : Type} [Field F] [DecidableEq F] (u w : F × F) : F :=
  if u.1 ≠ 0 then w.1 / u.1 else w.2 / u.2

/-- Centered pulse `p * δ_0 - 1` on `F`. -/
private def pulse {F : Type} [Fintype F] [DecidableEq F] [Zero F] (z : F) : ℤ :=
  (if z = 0 then (Fintype.card F : ℤ) else 0) - 1

/-- Linear combination `a + b * pulse + e * χ` on `F`. -/
private def mix {F : Type} [Fintype F] [DecidableEq F] [Zero F]
    (χ : F → ℤ) (a b e : ℤ) (x : F) : ℤ :=
  a + b * pulse x + e * χ x

/-- Signed lift on `F × F` built from direction signs `c, X : I → ℤ` and odd character `χ`. -/
private def liftOdd {F I : Type} [Field F] [Fintype I] [DecidableEq F]
    (d : I → F × F) (c X : I → ℤ) (χ : F → ℤ) (w : F × F) : ℤ :=
  if w = 0 then 1
  else ∑ s : I, if det2 (d s) w = 0 then c s + X s * χ (coord (d s) w) else 0

private lemma det2_zero_right {F : Type} [Ring F] (u : F × F) : det2 u 0 = 0 := by
  simp [det2]

private lemma det2_add_right {F : Type} [CommRing F] (u x y : F × F) :
    det2 u (x + y) = det2 u x + det2 u y := by
  simp only [det2, Prod.fst_add, Prod.snd_add]
  ring

private lemma det2_sub_right {F : Type} [CommRing F] (u x y : F × F) :
    det2 u (x - y) = det2 u x - det2 u y := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma det2_smul_right {F : Type} [CommRing F] (u v : F × F) (r : F) :
    det2 u (r * v.1, r * v.2) = r * det2 u v := by
  simp only [det2]
  ring

private lemma coord_smul {F : Type} [Field F] [DecidableEq F] (u : F × F) (hu : u ≠ 0) (r : F) :
    coord u (r * u.1, r * u.2) = r := by
  unfold coord
  by_cases h1 : u.1 ≠ 0
  · rw [if_pos h1, mul_div_cancel_right₀ r h1]
  · rw [if_neg h1]
    push Not at h1
    have h2 : u.2 ≠ 0 := by
      intro h2
      exact hu (Prod.ext h1 h2)
    rw [mul_div_cancel_right₀ r h2]

private lemma eq_smul_of_det2_zero {F : Type} [Field F] [DecidableEq F]
    (u w : F × F) (hu : u ≠ 0) (hdet : det2 u w = 0) :
    w = (coord u w * u.1, coord u w * u.2) := by
  unfold coord
  have hrel : u.1 * w.2 = u.2 * w.1 := sub_eq_zero.mp hdet
  by_cases h1 : u.1 ≠ 0
  · rw [if_pos h1]
    apply Prod.ext
    · exact (div_mul_cancel₀ w.1 h1).symm
    · have h2 : w.1 / u.1 * u.2 = w.2 := by
        rw [div_mul_eq_mul_div, mul_comm w.1 u.2, ← hrel, mul_div_cancel_left₀ w.2 h1]
      exact h2.symm
  · rw [if_neg h1]
    push Not at h1
    have h2 : u.2 ≠ 0 := fun h => hu (Prod.ext h1 h)
    have hw1 : w.1 = 0 := by
      rw [h1, zero_mul] at hrel
      exact (mul_eq_zero.mp hrel.symm).resolve_left h2
    apply Prod.ext
    · rw [h1, mul_zero, hw1]
    · exact (div_mul_cancel₀ w.2 h2).symm

private lemma unique_dir {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (p : ℕ) (hcard : Fintype.card F = p)
    (hI : Fintype.card I = p + 1) (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s) :
    ∀ w : F × F, w ≠ 0 → ∃! t : I, det2 (d t) w = 0 := by
  have hp1 : 1 ≤ p := by rw [← hcard]; exact Fintype.card_pos
  let φ : I × {r : F // r ≠ 0} → {w : F × F // w ≠ 0} := fun sr =>
    ⟨(sr.2.1 * (d sr.1).1, sr.2.1 * (d sr.1).2), by
      intro h0
      have h1 : sr.2.1 * (d sr.1).1 = 0 := congrArg Prod.fst h0
      have h2 : sr.2.1 * (d sr.1).2 = 0 := congrArg Prod.snd h0
      have hd1 : (d sr.1).1 = 0 := (mul_eq_zero.mp h1).resolve_left sr.2.2
      have hd2 : (d sr.1).2 = 0 := (mul_eq_zero.mp h2).resolve_left sr.2.2
      exact hd_ne sr.1 (Prod.ext hd1 hd2)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨s1, ⟨r1, hr1⟩⟩ ⟨s2, ⟨r2, hr2⟩⟩ heq
    have h1 : r1 * (d s1).1 = r2 * (d s2).1 := congrArg (fun z => z.1.1) heq
    have h2 : r1 * (d s1).2 = r2 * (d s2).2 := congrArg (fun z => z.1.2) heq
    have hdet0 : det2 (d s1) (r2 * (d s2).1, r2 * (d s2).2) = 0 := by
      rw [← h1, ← h2, det2_smul_right, (hd_det s1 s1).mpr rfl, mul_zero]
    rw [det2_smul_right] at hdet0
    have hs : s1 = s2 := (hd_det s1 s2).mp ((mul_eq_zero.mp hdet0).resolve_left hr2)
    subst hs
    have hr : r1 = r2 := by
      by_cases hx : (d s1).1 ≠ 0
      · exact mul_right_cancel₀ hx h1
      · push Not at hx
        have hy : (d s1).2 ≠ 0 := fun h => hd_ne s1 (Prod.ext hx h)
        exact mul_right_cancel₀ hy h2
    subst hr
    rfl
  have hcard_nz : Fintype.card {r : F // r ≠ 0} = p - 1 := by
    have h0 : Fintype.card {r : F // r = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h0, hcard]
  have hcard_nz2 : Fintype.card {w : F × F // w ≠ 0} = p ^ 2 - 1 := by
    have h0 : Fintype.card {w : F × F // w = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h0, Fintype.card_prod, hcard, sq]
  have hcard_eq : Fintype.card (I × {r : F // r ≠ 0}) = Fintype.card {w : F × F // w ≠ 0} := by
    rw [Fintype.card_prod, hI, hcard_nz, hcard_nz2]
    have : p = (p - 1) + 1 := by omega
    have : (p + 1) * (p - 1) + 1 = p ^ 2 := by nlinarith
    omega
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  intro w hw
  obtain ⟨⟨t, ⟨r, hr⟩⟩, htr⟩ := hφ_bij.2 ⟨w, hw⟩
  have hw_eq : w = (r * (d t).1, r * (d t).2) := (congrArg Subtype.val htr).symm
  refine ⟨t, ?_, ?_⟩
  · dsimp only
    rw [hw_eq, det2_smul_right, (hd_det t t).mpr rfl, mul_zero]
  · intro s hs
    rw [hw_eq, det2_smul_right] at hs
    exact (hd_det s t).mp ((mul_eq_zero.mp hs).resolve_left hr)

private lemma sum_plane_decomp {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (p : ℕ) (hcard : Fintype.card F = p)
    (hI : Fintype.card I = p + 1) (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s) (f : F × F → ℤ) :
    ∑ w : F × F, f w =
      f 0 + ∑ s : I, ∑ r ∈ (Finset.univ : Finset F).erase 0, f (r * (d s).1, r * (d s).2) := by
  have hunique := unique_dir p hcard hI d hd_ne hd_det
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F × F))]
  congr 1
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun sr : I × F => (sr.2 * (d sr.1).1, sr.2 * (d sr.1).2)) ?_ ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨s, r⟩ hsr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hsr).2).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have h1 : (d s).1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hr0
    have h2 : (d s).2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hr0
    exact hd_ne s (Prod.ext h1 h2)
  · rintro ⟨s1, r1⟩ hsr1 ⟨s2, r2⟩ hsr2 heq
    have hr1 : r1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hsr1).2).1
    have hr2 : r2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hsr2).2).1
    have h1 : r1 * (d s1).1 = r2 * (d s2).1 := congrArg Prod.fst heq
    have h2 : r1 * (d s1).2 = r2 * (d s2).2 := congrArg Prod.snd heq
    have hdet0 : det2 (d s1) (r2 * (d s2).1, r2 * (d s2).2) = 0 := by
      rw [← h1, ← h2, det2_smul_right, (hd_det s1 s1).mpr rfl, mul_zero]
    rw [det2_smul_right] at hdet0
    have hs : s1 = s2 := (hd_det s1 s2).mp ((mul_eq_zero.mp hdet0).resolve_left hr2)
    subst hs
    have hr : r1 = r2 := by
      by_cases hx : (d s1).1 ≠ 0
      · exact mul_right_cancel₀ hx h1
      · push Not at hx
        have hy : (d s1).2 ≠ 0 := fun h => hd_ne s1 (Prod.ext hx h)
        exact mul_right_cancel₀ hy h2
    subst hr
    rfl
  · intro w hw
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    obtain ⟨s, hs, _⟩ := hunique w hw0
    have hrew := eq_smul_of_det2_zero (d s) w (hd_ne s) hs
    have hrc : coord (d s) w ≠ 0 := by
      intro hc0
      rw [hc0, zero_mul, zero_mul] at hrew
      exact hw0 hrew
    exact ⟨(s, coord (d s) w),
      Finset.mem_product.mpr ⟨Finset.mem_univ s, Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ _⟩⟩,
      hrew.symm⟩

private lemma pr_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : F × F) (f : F × F → ℤ) : ∑ a : F, pr u f a = ∑ w : F × F, f w := by
  unfold pr
  rw [Finset.sum_comm]
  simp

private lemma pr_invert {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (p : ℕ) (hcard : Fintype.card F = p)
    (hI : Fintype.card I = p + 1) (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (f : F × F → ℤ) (x : F × F) :
    ∑ t : I, pr (d t) f (det2 (d t) x) = (∑ w : F × F, f w) + (p : ℤ) * f x := by
  have hunique := unique_dir p hcard hI d hd_ne hd_det
  unfold pr
  rw [Finset.sum_comm]
  have hsing : (∑ w : F × F, if x = w then (p : ℤ) * f w else 0) = (p : ℤ) * f x := by simp
  rw [← hsing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases e : x = w
  · subst e
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, hI, nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨t, ht, hu⟩ := hunique (w - x) (sub_ne_zero.mpr (Ne.symm e))
    rw [det2_sub_right, sub_eq_zero] at ht
    rw [if_neg e, add_zero, Finset.sum_eq_single t]
    · simp [ht]
    · intro s _ hs
      exact if_neg (fun eq => hs (hu s (by simpa only [det2_sub_right, sub_eq_zero] using eq)))
    · simp

private lemma pr_ext {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (p : ℕ) (hcard : Fintype.card F = p)
    (hI : Fintype.card I = p + 1) (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    {f g : F × F → ℤ} (h : ∀ t a, pr (d t) f a = pr (d t) g a) : f = g := by
  have hneI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t0⟩ := hneI
  have htot : ∑ x : F × F, f x = ∑ x : F × F, g x := by
    rw [← pr_sum (d t0) f, ← pr_sum (d t0) g]
    exact Finset.sum_congr rfl (fun a _ => h t0 a)
  have hp_pos : (p : ℤ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    omega
  funext x
  have q := pr_invert p hcard hI d hd_ne hd_det f x
  simp_rw [h, htot] at q
  rw [pr_invert p hcard hI d hd_ne hd_det g x] at q
  exact mul_left_cancel₀ hp_pos (add_left_cancel q).symm

private lemma pr_corr {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : F × F) (f g : F × F → ℤ) (a : F) :
    pr u (corr f g) a = corr (pr u f) (pr u g) a := by
  unfold pr corr
  rw [← Finset.sum_filter, Finset.sum_comm]
  simp_rw [Finset.sum_filter]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_ite, mul_zero]
  refine Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun x => ?_)
  simp [det2_add_right]

private lemma pr_plus {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : F × F) (f g : F × F → ℤ) (a : F) :
    pr u (fun w => f w + g w) a = pr u f a + pr u g a := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w _ => by split_ifs <;> simp)

private lemma pr_mass {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : F × F) (a : F) (c : ℤ) :
    pr u (fun x => if x = 0 then c else 0) a = if a = 0 then c else 0 := by
  unfold pr
  rw [Finset.sum_eq_single (0 : F × F)]
  · simp [det2_zero_right, eq_comm]
  · intro w _ hw; simp [hw]
  · simp

private lemma liftOdd_smul {F I : Type} [Field F] [Fintype I] [DecidableEq F]
    (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (c X : I → ℤ) (χ : F → ℤ) (s : I) (r : F) (hr : r ≠ 0) :
    liftOdd d c X χ (r * (d s).1, r * (d s).2) = c s + X s * χ r := by
  have hw0 : (r * (d s).1, r * (d s).2) ≠ (0 : F × F) := by
    intro h0
    have h1 : (d s).1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hr
    have h2 : (d s).2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hr
    exact hd_ne s (Prod.ext h1 h2)
  unfold liftOdd
  rw [if_neg hw0, Finset.sum_eq_single s]
  · rw [det2_smul_right, (hd_det s s).mpr rfl, mul_zero, if_pos rfl, coord_smul (d s) (hd_ne s) r]
  · intro t _ hts
    rw [det2_smul_right]
    have hne : r * det2 (d t) (d s) ≠ 0 :=
      mul_ne_zero hr (fun h => hts ((hd_det t s).mp h))
    rw [if_neg hne]
  · simp

private lemma liftOdd_pm {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (p : ℕ) (hcard : Fintype.card F = p)
    (hI : Fintype.card I = p + 1) (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (c X : I → ℤ) (χ : F → ℤ) (hχ_sq : ∀ x, x ≠ 0 → χ x ^ 2 = 1)
    (hcX : ∀ s, c s ^ 2 + X s ^ 2 = 1) (w : F × F) :
    liftOdd d c X χ w = 1 ∨ liftOdd d c X χ w = -1 := by
  by_cases hw : w = 0
  · left; simp [liftOdd, hw]
  · obtain ⟨s, hs, _⟩ := unique_dir p hcard hI d hd_ne hd_det w hw
    have hrew := eq_smul_of_det2_zero (d s) w (hd_ne s) hs
    have hr : coord (d s) w ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hrew
      exact hw hrew
    rw [hrew, liftOdd_smul d hd_ne hd_det c X χ s (coord (d s) w) hr]
    apply sq_eq_one_iff.mp
    have hprod : c s * X s = 0 := by
      by_cases hc0 : c s = 0
      · simp [hc0]
      · have h1 : 1 ≤ c s ^ 2 := by have := sq_pos_of_ne_zero hc0; omega
        have hX0 : X s = 0 := by nlinarith [hcX s, sq_nonneg (X s)]
        simp [hX0]
    linear_combination hcX s + (X s) ^ 2 * hχ_sq _ hr + 2 * χ (coord (d s) w) * hprod

private lemma pr_liftOdd {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] (p : ℕ) (hcard : Fintype.card F = p)
    (hI : Fintype.card I = p + 1) (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (c X : I → ℤ) (hc_sum : ∑ s : I, c s = 1)
    (χ : F → ℤ) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ0 : χ 0 = 0) (hχ_sq : ∀ x, x ≠ 0 → χ x ^ 2 = 1) (hχ_sum : ∑ x, χ x = 0)
    (t : I) (z : F) :
    pr (d t) (liftOdd d c X χ) z =
      mix χ 1 (c t) (∑ s : I, χ (det2 (d t) (d s)) * X s) z := by
  unfold pr
  rw [sum_plane_decomp p hcard hI d hd_ne hd_det]
  have hlift0 : liftOdd d c X χ 0 = 1 := by simp [liftOdd]
  rw [det2_zero_right, hlift0]
  have hsum_er_χ : ∑ r ∈ (Finset.univ : Finset F).erase 0, χ r = 0 := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset F) χ (Finset.mem_univ (0 : F))
    linarith [hχ_sum, hχ0, h1]
  have hterm : ∀ s : I,
      (∑ r ∈ (Finset.univ : Finset F).erase 0,
        if det2 (d t) (r * (d s).1, r * (d s).2) = z then
          liftOdd d c X χ (r * (d s).1, r * (d s).2) else 0) =
      if s = t then
        (if z = 0 then ((p : ℤ) - 1) * c t else 0)
      else
        (if z = 0 then 0 else c s + χ (det2 (d t) (d s)) * X s * χ z) := by
    intro s
    have hrew : ∀ r ∈ (Finset.univ : Finset F).erase 0,
        (if det2 (d t) (r * (d s).1, r * (d s).2) = z then
          liftOdd d c X χ (r * (d s).1, r * (d s).2) else 0) =
        (if r * det2 (d t) (d s) = z then c s + X s * χ r else 0) := by
      intro r hr
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      rw [det2_smul_right, liftOdd_smul d hd_ne hd_det c X χ s r hr0]
    rw [Finset.sum_congr rfl hrew]
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl, (hd_det s s).mpr rfl]
      by_cases hz : z = 0
      · subst hz
        simp only [mul_zero, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_er_χ,
          mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
        have hp1 : 1 ≤ p := by rw [← hcard]; exact Fintype.card_pos
        rw [Nat.cast_sub hp1]
        push_cast
        ring
      · simp only [mul_zero, if_neg (Ne.symm hz), if_neg hz, Finset.sum_const_zero]
    · rw [if_neg hst]
      have hdet_ne : det2 (d t) (d s) ≠ 0 := fun h => hst ((hd_det t s).mp h).symm
      by_cases hz : z = 0
      · subst hz
        rw [if_pos rfl]
        apply Finset.sum_eq_zero
        intro r hr
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        rw [if_neg (mul_ne_zero hr0 hdet_ne)]
      · rw [if_neg hz]
        let r0 : F := z / det2 (d t) (d s)
        have hr0_ne : r0 ≠ 0 := div_ne_zero hz hdet_ne
        rw [Finset.sum_eq_single r0]
        · rw [show r0 * det2 (d t) (d s) = z from div_mul_cancel₀ z hdet_ne, if_pos rfl]
          have hmul_χ : χ z = χ r0 * χ (det2 (d t) (d s)) := by
            rw [← hχ_mul, div_mul_cancel₀ z hdet_ne]
          rw [hmul_χ]
          linear_combination -(X s * χ r0) * hχ_sq (det2 (d t) (d s)) hdet_ne
        · intro r _ hne
          refine if_neg (fun heq => hne ?_)
          exact (eq_div_iff hdet_ne).mpr heq
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hr0_ne, Finset.mem_univ r0⟩) hmem
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, mix, pulse, hcard, hχ0, mul_zero, add_zero]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]; ring
    · intro s _ hst; rw [if_neg hst]
    · simp
  · simp only [if_neg hz, if_neg (Ne.symm hz), zero_add, mix, pulse, hcard]
    have hsplit : (∑ s : I, if s = t then (0 : ℤ) else c s + χ (det2 (d t) (d s)) * X s * χ z) =
        (∑ s : I, (if s = t then (0 : ℤ) else c s)) +
        (∑ s : I, (if s = t then (0 : ℤ) else χ (det2 (d t) (d s)) * X s * χ z)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => by split_ifs <;> ring)
    rw [hsplit]
    have hc_part : (∑ s : I, if s = t then (0 : ℤ) else c s) = 1 - c t := by
      have h1 : (∑ s : I, if s = t then c s else 0) + (∑ s : I, if s = t then (0 : ℤ) else c s) =
          ∑ s : I, c s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s _ => by split_ifs <;> ring)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hc_sum] at h1
      linarith
    have hX_part : (∑ s : I, if s = t then (0 : ℤ) else χ (det2 (d t) (d s)) * X s * χ z) =
        (∑ s : I, χ (det2 (d t) (d s)) * X s) * χ z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hst : s = t
      · subst hst; rw [if_pos rfl, (hd_det s s).mpr rfl, hχ0, zero_mul, zero_mul]
      · rw [if_neg hst]
    rw [hc_part, hX_part]
    ring

private lemma char_auto {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℤ) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (hχ_sq : ∀ x, x ≠ 0 → χ x ^ 2 = 1) (hχ_sum : ∑ x, χ x = 0) (s : F) :
    corr χ χ s = pulse s := by
  by_cases hs : s = 0
  · subst hs
    have hterm : ∀ x : F, χ x * χ (x + 0) = 1 - (if x = 0 then (1 : ℤ) else 0) := by
      intro x
      by_cases hx : x = 0
      · simp [hx, hχ0]
      · simp [hx, ← sq, hχ_sq x hx]
    unfold corr
    simp_rw [hterm]
    simp [pulse, Finset.sum_sub_distrib]
  · let inv : F ≃ F := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
    let perm : F ≃ F := inv.trans ((Equiv.mulLeft₀ s hs).trans (Equiv.addLeft 1))
    have hterm : ∀ x : F, χ x * χ (x + s) = χ (perm x) - (if x = 0 then (1 : ℤ) else 0) := by
      intro x
      change χ x * χ (x + s) = χ (1 + s * x⁻¹) - (if x = 0 then (1 : ℤ) else 0)
      by_cases hx : x = 0
      · simp [hx, hχ0, hχ1]
      · have hfact : x + s = x * (1 + s * x⁻¹) := by field_simp [hx]
        rw [hfact, hχ_mul, ← mul_assoc, ← sq, hχ_sq x hx]
        simp [hx]
    unfold corr
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp perm χ, hχ_sum]
    simp [pulse, hs]

private lemma corr_mix_odd {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℤ) (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (hχ_sq : ∀ x, x ≠ 0 → χ x ^ 2 = 1) (hχ_sum : ∑ x, χ x = 0)
    (hχ_odd : ∀ x, χ (-x) = -χ x) (b e : ℤ) (s : F) :
    corr (mix χ 1 b e) (mix χ 1 b e) s =
      (Fintype.card F : ℤ) + ((Fintype.card F : ℤ) * b ^ 2 + e ^ 2) * pulse s := by
  have hpulse_sum : ∑ x : F, pulse x = 0 := by
    simp [pulse, Finset.sum_sub_distrib]
  have hsum_shift : ∀ (f : F → ℤ) (t : F), ∑ x : F, f (x + t) = ∑ x : F, f x :=
    fun f t => Equiv.sum_comp (Equiv.addRight t) f
  have hmix_sum : ∑ x : F, mix χ 1 b e x = (Fintype.card F : ℤ) := by
    simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hpulse_sum, hχ_sum]
  have hcorr_pulse : ∀ (f : F → ℤ) (t : F),
      corr pulse f t = (Fintype.card F : ℤ) * f t - ∑ x : F, f x := by
    intro f t
    unfold corr pulse
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib, hsum_shift]
  have hpulse_corr : ∀ (f : F → ℤ) (t : F),
      corr f pulse t = (Fintype.card F : ℤ) * f (-t) - ∑ x : F, f x := by
    intro f t
    unfold corr pulse
    simp [mul_sub, mul_ite, Finset.sum_sub_distrib, add_eq_zero_iff_eq_neg, mul_comm]
  have hleft : ∀ (f : F → ℤ),
      corr (mix χ 1 b e) f s = (∑ x, f x) + b * corr pulse f s + e * corr χ f s := by
    intro f
    simp only [corr, mix, add_mul, one_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_shift]
  have hright : ∀ (f : F → ℤ),
      corr f (mix χ 1 b e) s = (∑ x, f x) + b * corr f pulse s + e * corr f χ s := by
    intro f
    have hE (w z k : ℤ) : w * (1 + b * z + e * k) = w + b * (w * z) + e * (w * k) := by ring
    simp only [corr, mix, hE, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hleft, hmix_sum, hcorr_pulse, hmix_sum, hright,
    char_auto χ hχ_mul hχ0 hχ1 hχ_sq hχ_sum, hpulse_corr, hχ_odd, hχ_sum]
  unfold mix
  ring

private lemma balance_column {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp3 : p % 4 = 3) (hI : Fintype.card I = p + 1)
    (v : I → ℤ) (hv : ∀ t, v t = -1 ∨ v t = 0 ∨ v t = 1)
    (hodd : Odd (Finset.univ.filter (fun t : I => v t ≠ 0)).card) :
    ∃ c : I → ℤ, (∑ t : I, c t = 1) ∧ ∀ t : I, c t ^ 2 + v t ^ 2 = 1 := by
  let Z : Finset I := Finset.univ.filter (fun t : I => v t = 0)
  let N : Finset I := Finset.univ.filter (fun t : I => v t ≠ 0)
  have hpart : Z.card + N.card = p + 1 := by
    have hdisj : Disjoint Z N := by
      rw [Finset.disjoint_left]
      intro t htZ htN
      exact (Finset.mem_filter.mp htN).2 (Finset.mem_filter.mp htZ).2
    have hunion : Z ∪ N = Finset.univ := by
      ext t
      simp only [Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (v t = 0)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hI]
  rcases hodd with ⟨m, hm⟩
  change N.card = 2 * m + 1 at hm
  have hZ_odd : ∃ k : ℕ, Z.card = 2 * k + 1 := ⟨Z.card / 2, by omega⟩
  rcases hZ_odd with ⟨k, hk⟩
  obtain ⟨T, hTZ, hTcard⟩ := Finset.exists_subset_card_eq (s := Z) (n := k + 1) (by omega)
  let c : I → ℤ := fun t => if t ∈ T then 1 else if t ∈ Z then -1 else 0
  refine ⟨c, ?_, ?_⟩
  · have hrew : ∀ t : I, c t = (if t ∈ T then (2 : ℤ) else 0) - (if t ∈ Z then 1 else 0) := by
      intro t
      dsimp [c]
      by_cases htT : t ∈ T
      · simp [htT, hTZ htT]
      · by_cases htZ : t ∈ Z
        · simp [htT, htZ]
        · simp [htT, htZ]
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hTcard, hk]
    push_cast
    ring
  · intro t
    dsimp [c]
    rcases hv t with h1 | h0 | h1
    · have htZ : t ∉ Z := by simp [Z, h1]
      have htT : t ∉ T := fun ht => htZ (hTZ ht)
      simp [htT, htZ, h1]
    · have htZ : t ∈ Z := by simp [Z, h0]
      by_cases htT : t ∈ T <;> simp [htT, htZ, h0]
    · have htZ : t ∉ Z := by simp [Z, h1]
      have htT : t ∉ T := fun ht => htZ (hTZ ht)
      simp [htT, htZ, h1]

/-- Main projection-to-GS bridge for `p ≡ 3 (mod 4)` over any finite field `F` of order `p`. -/
theorem exists_gs_quad
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) (hcard : Fintype.card F = p) (hp3 : p % 4 = 3)
    (hI : Fintype.card I = p + 1)
    (d : I → F × F) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (χ : F → ℤ)
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (hχ_sq : ∀ x, x ≠ 0 → χ x ^ 2 = 1)
    (hχ_sum : ∑ x, χ x = 0)
    (hχ_odd : ∀ x, χ (-x) = -χ x)
    (X : I → Fin 4 → ℤ)
    (hX_val : ∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1)
    (hX_odd : ∀ i : Fin 4, Odd (Finset.univ.filter (fun t : I => X t i ≠ 0)).card)
    (hKX : ∀ t : I,
      ∑ i : Fin 4, (∑ s : I, χ (det2 (d t) (d s)) * X s i) ^ 2 =
        (p : ℤ) * ∑ i : Fin 4, (X t i) ^ 2) :
    ∃ A B C D : F × F → ℤ,
      (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
      (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
      (∑ x, A x = (p : ℤ)) ∧ (∑ x, B x = (p : ℤ)) ∧
      (∑ x, C x = (p : ℤ)) ∧ (∑ x, D x = (p : ℤ)) ∧
      (∀ s, corr A A s + corr B B s + corr C C s + corr D D s =
        if s = 0 then 4 * (p : ℤ) ^ 2 else 0) := by
  have hbal : ∀ i : Fin 4, ∃ ci : I → ℤ,
      (∑ t : I, ci t = 1) ∧ ∀ t : I, ci t ^ 2 + X t i ^ 2 = 1 :=
    fun i => balance_column hp3 hI (fun t => X t i) (fun t => hX_val t i) (hX_odd i)
  choose c hc_sum hcX using hbal
  let fn : Fin 4 → F × F → ℤ := fun i => liftOdd d (c i) (fun s => X s i) χ
  have hpm : ∀ i x, fn i x = 1 ∨ fn i x = -1 :=
    fun i x => liftOdd_pm p hcard hI d hd_ne hd_det (c i) (fun s => X s i) χ hχ_sq (hcX i) x
  have hneI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t0⟩ := hneI
  have hsum_fn : ∀ i : Fin 4, ∑ x : F × F, fn i x = (p : ℤ) := by
    intro i
    rw [← pr_sum (d t0)]
    dsimp only [fn]
    have hpr := pr_liftOdd p hcard hI d hd_ne hd_det (c i) (fun s => X s i) (hc_sum i)
      χ hχ_mul hχ0 hχ_sq hχ_sum t0
    simp_rw [hpr]
    have hpulse_sum : ∑ z : F, pulse z = 0 := by simp [pulse, Finset.sum_sub_distrib]
    simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hpulse_sum, hχ_sum, hcard]
  have htot_eq : (fun s => corr (fn 0) (fn 0) s + corr (fn 1) (fn 1) s +
      corr (fn 2) (fn 2) s + corr (fn 3) (fn 3) s) =
      (fun s => if s = 0 then 4 * (p : ℤ) ^ 2 else 0) := by
    apply pr_ext p hcard hI d hd_ne hd_det
    intro t z
    rw [pr_plus, pr_plus, pr_plus, pr_mass, pr_corr, pr_corr, pr_corr, pr_corr]
    have hpr_i : ∀ i : Fin 4,
        corr (pr (d t) (fn i)) (pr (d t) (fn i)) z =
          (p : ℤ) + ((p : ℤ) * (c i t) ^ 2 + (∑ s : I, χ (det2 (d t) (d s)) * X s i) ^ 2) *
            pulse z := by
      intro i
      have h1 : pr (d t) (fn i) = mix χ 1 (c i t) (∑ s : I, χ (det2 (d t) (d s)) * X s i) :=
        funext (pr_liftOdd p hcard hI d hd_ne hd_det (c i) (fun s => X s i) (hc_sum i)
          χ hχ_mul hχ0 hχ_sq hχ_sum t)
      rw [h1, corr_mix_odd χ hχ_mul hχ0 hχ1 hχ_sq hχ_sum hχ_odd, hcard]
    rw [hpr_i 0, hpr_i 1, hpr_i 2, hpr_i 3]
    have hKX4 := hKX t
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hKX4
    have hcX0 := hcX 0 t
    have hcX1 := hcX 1 t
    have hcX2 := hcX 2 t
    have hcX3 := hcX 3 t
    have hpulse_id : 4 * (p : ℤ) * (pulse z + 1) = if z = 0 then 4 * (p : ℤ) ^ 2 else 0 := by
      unfold pulse
      rw [hcard]
      split_ifs <;> ring
    rw [← hpulse_id]
    linear_combination pulse z * hKX4 + (p : ℤ) * pulse z * (hcX0 + hcX1 + hcX2 + hcX3)
  exact ⟨fn 0, fn 1, fn 2, fn 3,
    hpm 0, hpm 1, hpm 2, hpm 3,
    hsum_fn 0, hsum_fn 1, hsum_fn 2, hsum_fn 3,
    fun s => congrFun htot_eq s⟩

/-- Properties of the computable Legendre symbol `leg p` on `ZMod p` for prime `p ≡ 3 (mod 4)`. -/
theorem leg_props (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (∀ a b : ZMod p, leg p (a * b) = leg p a * leg p b) ∧
    leg p 0 = 0 ∧ leg p 1 = 1 ∧
    (∀ x : ZMod p, x ≠ 0 → leg p x ^ 2 = 1) ∧
    (∑ x : ZMod p, leg p x = 0) ∧
    (∀ x : ZMod p, leg p (-x) = -leg p x) := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hone_ne_neg : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h2_ne
    calc (2 : ZMod p) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := by ring
  let m : ℕ := (p - 1) / 2
  have hm_double : 2 * m = p - 1 := by omega
  have hm_odd : Odd m := ⟨p / 4, by omega⟩
  have hm_pos : 0 < m := by omega
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, hcard]
  have hpow_sq : ∀ x : ZMod p, x ≠ 0 → x ^ m = 1 ∨ x ^ m = -1 := by
    intro x hx
    have hx2 : (x ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm_double]
      exact ZMod.pow_card_sub_one_eq_one hx
    have hfac : (x ^ m - 1) * (x ^ m + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have h0 : leg p 0 = 0 := by simp [leg]
  have h1 : leg p 1 = 1 := by simp [leg]
  have hsq : ∀ x : ZMod p, x ≠ 0 → leg p x ^ 2 = 1 := by
    intro x hx
    simp only [leg, if_neg hx]
    split_ifs <;> norm_num
  have hmul : ∀ a b : ZMod p, leg p (a * b) = leg p a * leg p b := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [leg]
    · by_cases hb : b = 0
      · subst hb; simp [leg]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [leg, if_neg ha, if_neg hb, if_neg hab, mul_pow]
        rcases hpow_sq a ha with ha1 | ha2 <;>
        rcases hpow_sq b hb with hb1 | hb2
        · rw [ha1, hb1]; simp
        · rw [ha1, hb2]; simp [hone_ne_neg.symm]
        · rw [ha2, hb1]; simp [hone_ne_neg.symm]
        · rw [ha2, hb2]; simp [hone_ne_neg.symm]
  have hneg1 : leg p (-1) = -1 := by
    have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hpow : (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := hm_odd.neg_one_pow
    simp only [leg, if_neg hne, hpow, if_neg hone_ne_neg.symm]
  have hodd : ∀ x : ZMod p, leg p (-x) = -leg p x := by
    intro x
    calc leg p (-x) = leg p (-1 * x) := by ring_nf
      _ = leg p (-1) * leg p x := hmul (-1) x
      _ = -leg p x := by rw [hneg1]; ring
  have hsum : ∑ x : ZMod p, leg p x = 0 := by
    have hneg_sum : ∑ x : ZMod p, leg p (-x) = ∑ x : ZMod p, leg p x :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
    simp_rw [hodd, Finset.sum_neg_distrib] at hneg_sum
    linarith
  exact ⟨hmul, h0, h1, hsq, hsum, hodd⟩

/-- Ready-made specialization of `exists_gs_quad` to `F = ZMod p` with computable `leg p`. -/
theorem exists_gs_quad_zmod
    {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (hI : Fintype.card I = p + 1)
    (d : I → ZMod p × ZMod p) (hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (X : I → Fin 4 → ℤ)
    (hX_val : ∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1)
    (hX_odd : ∀ i : Fin 4, Odd (Finset.univ.filter (fun t : I => X t i ≠ 0)).card)
    (hKX : ∀ t : I,
      ∑ i : Fin 4, (∑ s : I, leg p (det2 (d t) (d s)) * X s i) ^ 2 =
        (p : ℤ) * ∑ i : Fin 4, (X t i) ^ 2) :
    ∃ A B C D : ZMod p × ZMod p → ℤ,
      (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
      (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
      (∑ x, A x = (p : ℤ)) ∧ (∑ x, B x = (p : ℤ)) ∧
      (∑ x, C x = (p : ℤ)) ∧ (∑ x, D x = (p : ℤ)) ∧
      (∀ s, corr A A s + corr B B s + corr C C s + corr D D s =
        if s = 0 then 4 * (p : ℤ) ^ 2 else 0) := by
  obtain ⟨hmul, h0, h1, hsq, hsum, hodd⟩ := leg_props p hp3
  exact exists_gs_quad p (ZMod.card p) hp3 hI d hd_ne hd_det (leg p)
    hmul h0 h1 hsq hsum hodd X hX_val hX_odd hKX

end ProjGS3Mod4


namespace OcticQuarticHDS

open Finset

def det2 {F : Type} [Ring F] (u v : F × F) : F := u.1 * v.2 - u.2 * v.1

def leg (p : ℕ) (x : ZMod p) : ℤ :=
  if x = 0 then 0 else if x ^ ((p - 1) / 2) = 1 then 1 else -1

private theorem leg_props (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (∀ a b : ZMod p, leg p (a * b) = leg p a * leg p b) ∧
    leg p 0 = 0 ∧ leg p 1 = 1 ∧
    (∀ x : ZMod p, x ≠ 0 → leg p x ^ 2 = 1) ∧
    (∑ x : ZMod p, leg p x = 0) ∧
    (∀ x : ZMod p, leg p (-x) = -leg p x) := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hone_ne_neg : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h2_ne
    calc (2 : ZMod p) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := by ring
  let m : ℕ := (p - 1) / 2
  have hm_double : 2 * m = p - 1 := by omega
  have hm_odd : Odd m := ⟨p / 4, by omega⟩
  have hpow_sq : ∀ x : ZMod p, x ≠ 0 → x ^ m = 1 ∨ x ^ m = -1 := by
    intro x hx
    have hx2 : (x ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm_double]
      exact ZMod.pow_card_sub_one_eq_one hx
    have hfac : (x ^ m - 1) * (x ^ m + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have h0 : leg p 0 = 0 := by simp [leg]
  have h1 : leg p 1 = 1 := by simp [leg]
  have hsq : ∀ x : ZMod p, x ≠ 0 → leg p x ^ 2 = 1 := by
    intro x hx
    simp only [leg, if_neg hx]
    split_ifs <;> norm_num
  have hmul : ∀ a b : ZMod p, leg p (a * b) = leg p a * leg p b := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [leg]
    · by_cases hb : b = 0
      · subst hb; simp [leg]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [leg, if_neg ha, if_neg hb, if_neg hab, mul_pow]
        rcases hpow_sq a ha with ha1 | ha2 <;>
        rcases hpow_sq b hb with hb1 | hb2
        · rw [ha1, hb1]; simp
        · rw [ha1, hb2]; simp [hone_ne_neg.symm]
        · rw [ha2, hb1]; simp [hone_ne_neg.symm]
        · rw [ha2, hb2]; simp [hone_ne_neg.symm]
  have hneg1 : leg p (-1) = -1 := by
    have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hpow : (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := hm_odd.neg_one_pow
    simp only [leg, if_neg hne, hpow, if_neg hone_ne_neg.symm]
  have hodd : ∀ x : ZMod p, leg p (-x) = -leg p x := by
    intro x
    calc leg p (-x) = leg p (-1 * x) := by ring_nf
      _ = leg p (-1) * leg p x := hmul (-1) x
      _ = -leg p x := by rw [hneg1]; ring
  have hsum : ∑ x : ZMod p, leg p x = 0 := by
    have hneg_sum : ∑ x : ZMod p, leg p (-x) = ∑ x : ZMod p, leg p x :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
    simp_rw [hodd, Finset.sum_neg_distrib] at hneg_sum
    linarith
  exact ⟨hmul, h0, h1, hsq, hsum, hodd⟩

/-! ### Section 1: The quadratic field `𝔽_{p²} = ℤ/pℤ[i]` for `p % 4 = 3` -/

private structure Fp2 (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq


private lemma Fp2.ext {p : ℕ} {x y : Fp2 p} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all
private instance (p : ℕ) : Zero (Fp2 p) := ⟨⟨0, 0⟩⟩
private instance (p : ℕ) : One (Fp2 p) := ⟨⟨1, 0⟩⟩
private instance (p : ℕ) : Add (Fp2 p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance (p : ℕ) : Neg (Fp2 p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance (p : ℕ) : Sub (Fp2 p) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance (p : ℕ) : Mul (Fp2 p) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] private lemma fp2_zero_re {p : ℕ} : (0 : Fp2 p).re = 0 := rfl
@[simp] private lemma fp2_zero_im {p : ℕ} : (0 : Fp2 p).im = 0 := rfl
@[simp] private lemma fp2_one_re {p : ℕ} : (1 : Fp2 p).re = 1 := rfl
@[simp] private lemma fp2_one_im {p : ℕ} : (1 : Fp2 p).im = 0 := rfl
@[simp] private lemma fp2_add_re {p : ℕ} (x y : Fp2 p) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma fp2_add_im {p : ℕ} (x y : Fp2 p) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma fp2_neg_re {p : ℕ} (x : Fp2 p) : (-x).re = -x.re := rfl
@[simp] private lemma fp2_neg_im {p : ℕ} (x : Fp2 p) : (-x).im = -x.im := rfl
@[simp] private lemma fp2_sub_re {p : ℕ} (x y : Fp2 p) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma fp2_sub_im {p : ℕ} (x y : Fp2 p) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma fp2_mul_re {p : ℕ} (x y : Fp2 p) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma fp2_mul_im {p : ℕ} (x y : Fp2 p) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private instance (p : ℕ) : CommRing (Fp2 p) where
  add := (· + ·)
  add_assoc a b c := by apply Fp2.ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply Fp2.ext <;> simp
  add_zero a := by apply Fp2.ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply Fp2.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply Fp2.ext <;> simp
  add_comm a b := by apply Fp2.ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by apply Fp2.ext <;> simp <;> ring
  right_distrib a b c := by apply Fp2.ext <;> simp <;> ring
  zero_mul a := by apply Fp2.ext <;> simp
  mul_zero a := by apply Fp2.ext <;> simp
  mul_assoc a b c := by apply Fp2.ext <;> simp <;> ring
  one := 1
  one_mul a := by apply Fp2.ext <;> simp
  mul_one a := by apply Fp2.ext <;> simp
  mul_comm a b := by apply Fp2.ext <;> simp <;> ring

private def fp2Equiv (p : ℕ) : Fp2 p ≃ ZMod p × ZMod p where
  toFun x := (x.re, x.im)
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (p : ℕ) [NeZero p] : Fintype (Fp2 p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (fp2Equiv p).symm

private lemma card_fp2 (p : ℕ) [NeZero p] : Fintype.card (Fp2 p) = p ^ 2 := by
  rw [Fintype.card_congr (fp2Equiv p), Fintype.card_prod, ZMod.card, sq]

private def ofZMod {p : ℕ} (a : ZMod p) : Fp2 p := ⟨a, 0⟩
private def conjFp2 {p : ℕ} (x : Fp2 p) : Fp2 p := ⟨x.re, -x.im⟩

@[simp] private lemma ofZMod_re {p : ℕ} (a : ZMod p) : (ofZMod a).re = a := rfl
@[simp] private lemma ofZMod_im {p : ℕ} (a : ZMod p) : (ofZMod a).im = 0 := rfl
@[simp] private lemma conjFp2_re {p : ℕ} (x : Fp2 p) : (conjFp2 x).re = x.re := rfl
@[simp] private lemma conjFp2_im {p : ℕ} (x : Fp2 p) : (conjFp2 x).im = -x.im := rfl

private lemma ofZMod_add {p : ℕ} (a b : ZMod p) : ofZMod (a + b) = ofZMod a + ofZMod b := by
  apply Fp2.ext <;> simp

private lemma ofZMod_mul {p : ℕ} (a b : ZMod p) : ofZMod (a * b) = ofZMod a * ofZMod b := by
  apply Fp2.ext <;> simp

private lemma ofZMod_pow {p : ℕ} (a : ZMod p) (k : ℕ) : ofZMod (a ^ k) = (ofZMod a) ^ k := by
  induction k with
  | zero => apply Fp2.ext <;> simp
  | succ k ih => rw [pow_succ, pow_succ, ofZMod_mul, ih]

private lemma ofZMod_natCast {p : ℕ} (n : ℕ) : ofZMod (n : ZMod p) = (n : Fp2 p) := by
  induction n with
  | zero => apply Fp2.ext <;> simp
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ofZMod_add, ih]; apply Fp2.ext <;> simp

private lemma fp2_norm_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    {x : Fp2 p} (hx : x ≠ 0) : x.re ^ 2 + x.im ^ 2 ≠ 0 := by
  intro h0
  by_cases him : x.im = 0
  · rw [him, zero_pow (by decide), add_zero] at h0
    exact hx (Fp2.ext (sq_eq_zero_iff.mp h0) him)
  · have hq : (x.re * x.im⁻¹) ^ 2 = -1 := by
      have h1 : x.re ^ 2 = -(x.im ^ 2) := eq_neg_of_add_eq_zero_left h0
      calc
        (x.re * x.im⁻¹) ^ 2 = x.re ^ 2 * (x.im ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        _ = -(x.im ^ 2) * (x.im ^ 2)⁻¹ := by rw [h1]
        _ = -(x.im ^ 2 * (x.im ^ 2)⁻¹) := by ring
        _ = -1 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 him)]
    obtain ⟨hmul, _, h1, hsq, _, hodd⟩ := leg_props p hp3
    have hne : x.re * x.im⁻¹ ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at hq
      exact one_ne_zero (by linear_combination hq : (1 : ZMod p) = 0)
    have hleg1 : leg p (-1) = 1 := by
      rw [← hq, sq, hmul, ← sq]
      exact hsq _ hne
    have hleg2 : leg p (-1) = -1 := by rw [hodd, h1]
    omega

private lemma fp2_isField {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : IsField (Fp2 p) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Fp2.re h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    have hn : a.re ^ 2 + a.im ^ 2 ≠ 0 := fp2_norm_ne_zero hp3 ha
    refine ⟨⟨a.re * (a.re ^ 2 + a.im ^ 2)⁻¹, -a.im * (a.re ^ 2 + a.im ^ 2)⁻¹⟩, ?_⟩
    apply Fp2.ext
    · change a.re * (a.re * (a.re ^ 2 + a.im ^ 2)⁻¹) - a.im * (-a.im * (a.re ^ 2 + a.im ^ 2)⁻¹) = 1
      calc
        a.re * (a.re * (a.re ^ 2 + a.im ^ 2)⁻¹) - a.im * (-a.im * (a.re ^ 2 + a.im ^ 2)⁻¹)
            = (a.re ^ 2 + a.im ^ 2) * (a.re ^ 2 + a.im ^ 2)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hn
    · change a.re * (-a.im * (a.re ^ 2 + a.im ^ 2)⁻¹) + a.im * (a.re * (a.re ^ 2 + a.im ^ 2)⁻¹) = 0
      ring

private lemma fp2_charP (p : ℕ) [Fact p.Prime] : CharP (Fp2 p) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : ((n : ZMod p) : ZMod p) = 0 := by
      have h := congrArg Fp2.re hn
      rw [← ofZMod_natCast] at h
      exact h
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    rw [← ofZMod_natCast]
    apply Fp2.ext
    · exact (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    · rfl

private lemma fp2_frob {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (x : Fp2 p) :
    x ^ p = conjFp2 x := by
  have : CharP (Fp2 p) p := fp2_charP p
  let I : Fp2 p := ⟨0, 1⟩
  have hIre : I.re = 0 := rfl
  have hIim : I.im = 1 := rfl
  have hx : x = ofZMod x.re + ofZMod x.im * I := by
    apply Fp2.ext <;> simp [hIre, hIim]
  have hI2 : I ^ 2 = ⟨-1, 0⟩ := by
    rw [sq]; apply Fp2.ext <;> simp [hIre, hIim]
  have hI3 : I ^ 3 = ⟨0, -1⟩ := by
    rw [pow_succ, hI2]; apply Fp2.ext <;> simp [hIre, hIim]
  have hI4 : I ^ 4 = 1 := by
    rw [pow_succ, hI3]; apply Fp2.ext <;> simp [hIre, hIim]
  have hIp : I ^ p = ⟨0, -1⟩ := by
    have hp_eq : p = 4 * (p / 4) + 3 := by omega
    have hpow : I ^ p = I ^ (4 * (p / 4) + 3) := congrArg (I ^ ·) hp_eq
    rw [hpow, pow_add, pow_mul, hI4, one_pow, one_mul, hI3]
  rw [hx, add_pow_char, mul_pow, ← ofZMod_pow, ← ofZMod_pow, ZMod.pow_card, ZMod.pow_card, hIp]
  apply Fp2.ext <;> simp [hIre, hIim]

private lemma fp2_mul_conj {p : ℕ} (x : Fp2 p) :
    x * conjFp2 x = ofZMod (x.re ^ 2 + x.im ^ 2) := by
  apply Fp2.ext <;> simp <;> ring

private lemma fp2_conj_mul_im {p : ℕ} (x y : Fp2 p) :
    (conjFp2 x * y).im = det2 (x.re, x.im) (y.re, y.im) := by
  simp [det2]; ring

private lemma fp2_ofZMod_mul_im {p : ℕ} (a : ZMod p) (x : Fp2 p) :
    (ofZMod a * x).im = a * x.im := by
  simp

/-! ### Section 2: Elementary ring `OK = ℤ[√2, i√(2+√2)]` and norm-`p` uniqueness -/

private structure OK where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq


private lemma OK.ext {x y : OK} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all
private def mulOK (x y : OK) : OK :=
  ⟨x.a * y.a + 2 * x.b * y.b - 2 * x.c * y.c - 2 * x.d * y.d,
   x.a * y.b + x.b * y.a - x.c * y.c + x.d * y.d - x.c * y.d - x.d * y.c,
   x.a * y.c + x.c * y.a + x.b * y.c + x.c * y.b + x.b * y.d + x.d * y.b,
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b - x.b * y.d - x.d * y.b⟩

private def conjOK (x : OK) : OK := ⟨x.a, x.b, -x.c, -x.d⟩
private def sigOK (x : OK) : OK := ⟨x.a, -x.b, -x.d, x.c⟩
private def negOK (x : OK) : OK := ⟨-x.a, -x.b, -x.c, -x.d⟩
private def smulOK (k : ℤ) (x : OK) : OK := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

private lemma mulOK_comm (x y : OK) : mulOK x y = mulOK y x := by
  apply OK.ext <;> dsimp [mulOK] <;> ring

private lemma mulOK_assoc (x y z : OK) : mulOK (mulOK x y) z = mulOK x (mulOK y z) := by
  apply OK.ext <;> dsimp [mulOK] <;> ring

private lemma mulOK_smul_left (k : ℤ) (x y : OK) : mulOK (smulOK k x) y = smulOK k (mulOK x y) := by
  apply OK.ext <;> dsimp [mulOK, smulOK] <;> ring

private lemma mulOK_smul_right (k : ℤ) (x y : OK) : mulOK x (smulOK k y) = smulOK k (mulOK x y) := by
  apply OK.ext <;> dsimp [mulOK, smulOK] <;> ring

private lemma mulOK_scalar_left (k : ℤ) (x : OK) : mulOK ⟨k, 0, 0, 0⟩ x = smulOK k x := by
  apply OK.ext <;> dsimp [mulOK, smulOK] <;> ring

private lemma sigOK_mul (x y : OK) : sigOK (mulOK x y) = mulOK (sigOK x) (sigOK y) := by
  apply OK.ext <;> dsimp [sigOK, mulOK] <;> ring

private lemma sigOK_sig (x : OK) : sigOK (sigOK x) = conjOK x := by
  cases x; simp [sigOK, conjOK]

private lemma conjOK_mul (x y : OK) : conjOK (mulOK x y) = mulOK (conjOK x) (conjOK y) := by
  rw [← sigOK_sig, sigOK_mul, sigOK_mul, sigOK_sig, sigOK_sig]

private lemma conjOK_smul (k : ℤ) (x : OK) : conjOK (smulOK k x) = smulOK k (conjOK x) := by
  apply OK.ext <;> dsimp [conjOK, smulOK] <;> ring

private lemma mulOK_conjOK (x : OK) :
    mulOK x (conjOK x) =
      ⟨x.a ^ 2 + 2 * (x.b ^ 2 + x.c ^ 2 + x.d ^ 2),
       2 * x.b * x.a + x.c ^ 2 + 2 * x.c * x.d - x.d ^ 2, 0, 0⟩ := by
  apply OK.ext <;> dsimp [mulOK, conjOK] <;> ring

private lemma exists_zmod_octic_roots {p : ℕ} [Fact p.Prime] (hp16 : p % 16 = 7) :
    ∃ r s1 s2 : ZMod p,
      r ^ 2 = 2 ∧ s1 ^ 2 = -(2 + r) ∧ s2 ^ 2 = -(2 - r) ∧
      s1 * s2 = -r ∧ r * s1 = s1 + s2 ∧ r * s2 = s1 - s2 := by
  have hp3 : p % 4 = 3 := by omega
  have hp7 : 7 ≤ p := by omega
  let : Field (Fp2 p) := (fp2_isField hp3).toField
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Fp2 p)ˣ)
  have hord_g : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, card_fp2]
  have hdvd16 : 16 ∣ p ^ 2 - 1 := by
    set q16 := p / 16
    refine ⟨16 * q16 ^ 2 + 14 * q16 + 3, ?_⟩
    zify [show 1 ≤ p ^ 2 by nlinarith]
    have hpm : (p : ℤ) = 16 * (q16 : ℤ) + 7 := by omega
    linear_combination ((p : ℤ) + 16 * (q16 : ℤ) + 7) * hpm
  set k : ℕ := (p ^ 2 - 1) / 16
  have hk16 : 16 * k = p ^ 2 - 1 := Nat.mul_div_cancel' hdvd16
  set ζ : (Fp2 p)ˣ := g ^ k
  have hζ16 : (ζ : Fp2 p) ^ 16 = 1 := by
    have : ζ ^ 16 = 1 := by
      dsimp [ζ]
      rw [← pow_mul, mul_comm, hk16, ← hord_g, pow_orderOf_eq_one]
    simpa using congrArg Units.val this
  have hζ8_ne : (ζ : Fp2 p) ^ 8 ≠ 1 := by
    intro h1
    have hu : ζ ^ 8 = 1 := Units.ext (by simpa using h1)
    have hpow : g ^ (8 * k) = 1 := by
      dsimp [ζ] at hu
      rw [← pow_mul, mul_comm] at hu
      exact hu
    have hd : orderOf g ∣ 8 * k := orderOf_dvd_of_pow_eq_one hpow
    rw [hord_g] at hd
    have hk_pos : 0 < k := by
      have : 49 ≤ p ^ 2 := by nlinarith
      omega
    have hle : p ^ 2 - 1 ≤ 8 * k := Nat.le_of_dvd (by omega) hd
    omega
  have hζ8 : (ζ : Fp2 p) ^ 8 = -1 := by
    have hsq : ((ζ : Fp2 p) ^ 8) ^ 2 = 1 := by rw [← pow_mul]; exact hζ16
    have hfac : ((ζ : Fp2 p) ^ 8 - 1) * ((ζ : Fp2 p) ^ 8 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hζ8_ne
    · exact eq_neg_of_add_eq_zero_left h2
  set z : Fp2 p := (ζ : Fp2 p)
  set zi : Fp2 p := ((ζ⁻¹ : (Fp2 p)ˣ) : Fp2 p)
  have hzzi : z * zi = 1 := by
    simp [z, zi]
  have hz7 : z ^ 7 = -zi := by
    have h1 : z ^ 7 * z = -1 := by rw [← pow_succ]; exact hζ8
    calc
      z ^ 7 = z ^ 7 * (z * zi) := by rw [hzzi, mul_one]
      _ = (z ^ 7 * z) * zi := by ring
      _ = -zi := by rw [h1]; ring
  have hzi7 : zi ^ 7 = -z := by
    have h1 : z ^ 7 * zi ^ 7 = 1 := by rw [← mul_pow, hzzi, one_pow]
    calc
      zi ^ 7 = (z * zi) * zi ^ 7 := by rw [hzzi, one_mul]
      _ = -(z * (z ^ 7 * zi ^ 7)) := by rw [hz7]; ring
      _ = -z := by rw [h1, mul_one]
  have hzi8 : zi ^ 8 = -1 := by
    calc zi ^ 8 = zi ^ 7 * zi := by ring
      _ = -z * zi := by rw [hzi7]
      _ = -(z * zi) := by ring
      _ = -1 := by rw [hzzi]
  have hz_p : z ^ p = -zi := by
    have hp_eq : p = 16 * (p / 16) + 7 := by omega
    have hpow : z ^ p = z ^ (16 * (p / 16) + 7) := congrArg (z ^ ·) hp_eq
    rw [hpow, pow_add, pow_mul, hζ16, one_pow, one_mul, hz7]
  have hzi_p : zi ^ p = -z := by
    have hzi16 : zi ^ 16 = 1 := by
      have : z ^ 16 * zi ^ 16 = 1 := by rw [← mul_pow, hzzi, one_pow]
      rw [hζ16, one_mul] at this
      exact this
    have hp_eq : p = 16 * (p / 16) + 7 := by omega
    have hpow : zi ^ p = zi ^ (16 * (p / 16) + 7) := congrArg (zi ^ ·) hp_eq
    rw [hpow, pow_add, pow_mul, hzi16, one_pow, one_mul, hzi7]
  have hz4 : z ^ 4 + zi ^ 4 = 0 := by
    have h1 : z ^ 4 * (z ^ 4 + zi ^ 4) = 0 := by
      calc
        z ^ 4 * (z ^ 4 + zi ^ 4) = z ^ 8 + (z * zi) ^ 4 := by ring
        _ = -1 + 1 ^ 4 := by rw [hζ8, hzzi]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 (Units.ne_zero ζ))
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have him_zero_of_frob : ∀ w : Fp2 p, w ^ p = w → w.im = 0 := by
    intro w hw
    rw [fp2_frob hp3] at hw
    have him : -w.im = w.im := congrArg Fp2.im hw
    have h2im : (2 : ZMod p) * w.im = 0 := by linear_combination -him
    exact (mul_eq_zero.mp h2im).resolve_left h2ne
  have : CharP (Fp2 p) p := fp2_charP p
  have hodd_p : Odd p := ⟨p / 2, by omega⟩
  set rF : Fp2 p := -(z ^ 2 + zi ^ 2)
  set s1F : Fp2 p := z - zi
  set s2F : Fp2 p := -(z ^ 3 - zi ^ 3)
  have hrF_im : rF.im = 0 := him_zero_of_frob rF (by
    dsimp [rF]
    have hz2p : (z ^ 2) ^ p = (z ^ p) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    have hzi2p : (zi ^ 2) ^ p = (zi ^ p) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [neg_pow, hodd_p.neg_one_pow, add_pow_char, hz2p, hzi2p, hz_p, hzi_p]
    ring)
  have hs1F_im : s1F.im = 0 := him_zero_of_frob s1F (by
    dsimp [s1F]
    rw [sub_pow_char, hz_p, hzi_p]
    ring)
  have hs2F_im : s2F.im = 0 := him_zero_of_frob s2F (by
    dsimp [s2F]
    have hz3p : (z ^ 3) ^ p = (z ^ p) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
    have hzi3p : (zi ^ 3) ^ p = (zi ^ p) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [neg_pow, hodd_p.neg_one_pow, sub_pow_char, hz3p, hzi3p, hz_p, hzi_p]
    ring)
  have hrF_sq : rF ^ 2 = 2 := by
    dsimp [rF]
    linear_combination hz4 + 2 * (z * zi + 1) * hzzi
  have hs1F_sq : s1F ^ 2 = -(2 + rF) := by
    dsimp [s1F, rF]
    linear_combination -2 * hzzi
  have hz6 : z ^ 6 + zi ^ 6 = rF := by
    dsimp [rF]
    have h1 : z ^ 6 = -zi ^ 2 := by
      calc z ^ 6 = z ^ 6 * (z * zi) ^ 2 := by rw [hzzi]; ring
        _ = z ^ 8 * zi ^ 2 := by ring
        _ = -zi ^ 2 := by rw [hζ8]; ring
    have h2 : zi ^ 6 = -z ^ 2 := by
      calc zi ^ 6 = zi ^ 6 * (z * zi) ^ 2 := by rw [hzzi]; ring
        _ = zi ^ 8 * z ^ 2 := by ring
        _ = -z ^ 2 := by rw [hzi8]; ring
    rw [h1, h2]; ring
  have hs2F_sq : s2F ^ 2 = -(2 - rF) := by
    dsimp [s2F]
    calc
      (-(z ^ 3 - zi ^ 3)) ^ 2 = (z ^ 6 + zi ^ 6) - 2 * (z * zi) ^ 3 := by ring
      _ = rF - 2 * 1 ^ 3 := by rw [hz6, hzzi]
      _ = -(2 - rF) := by ring
  have hs12F : s1F * s2F = -rF := by
    dsimp [s1F, s2F, rF]
    calc
      (z - zi) * (-(z ^ 3 - zi ^ 3)) = -(z ^ 4 + zi ^ 4) + (z * zi) * (z ^ 2 + zi ^ 2) := by ring
      _ = -0 + 1 * (z ^ 2 + zi ^ 2) := by rw [hz4, hzzi]
      _ = -(-(z ^ 2 + zi ^ 2)) := by ring
  have hrs1F : rF * s1F = s1F + s2F := by
    dsimp [rF, s1F, s2F]
    calc
      -(z ^ 2 + zi ^ 2) * (z - zi) = -(z ^ 3 - zi ^ 3) + (z * zi) * (z - zi) := by ring
      _ = -(z ^ 3 - zi ^ 3) + 1 * (z - zi) := by rw [hzzi]
      _ = (z - zi) + -(z ^ 3 - zi ^ 3) := by ring
  have hrs2F : rF * s2F = s1F - s2F := by
    dsimp [rF, s1F, s2F]
    have hz5 : z ^ 5 = -zi ^ 3 := by
      calc z ^ 5 = z ^ 5 * (z * zi) ^ 3 := by rw [hzzi]; ring
        _ = z ^ 8 * zi ^ 3 := by ring
        _ = -zi ^ 3 := by rw [hζ8]; ring
    have hzi5 : zi ^ 5 = -z ^ 3 := by
      calc zi ^ 5 = zi ^ 5 * (z * zi) ^ 3 := by rw [hzzi]; ring
        _ = zi ^ 8 * z ^ 3 := by ring
        _ = -z ^ 3 := by rw [hzi8]; ring
    calc
      -(z ^ 2 + zi ^ 2) * (-(z ^ 3 - zi ^ 3))
          = (z ^ 5 - zi ^ 5) + (z * zi) ^ 2 * (z - zi) := by ring
      _ = (-zi ^ 3 - -z ^ 3) + 1 ^ 2 * (z - zi) := by rw [hz5, hzi5, hzzi]
      _ = (z - zi) - -(z ^ 3 - zi ^ 3) := by ring
  set r : ZMod p := rF.re
  set s1 : ZMod p := s1F.re
  set s2 : ZMod p := s2F.re
  have hrF_eq : rF = ofZMod r := Fp2.ext rfl hrF_im
  have hs1F_eq : s1F = ofZMod s1 := Fp2.ext rfl hs1F_im
  have hs2F_eq : s2F = ofZMod s2 := Fp2.ext rfl hs2F_im
  have h2F : (2 : Fp2 p) = ofZMod (2 : ZMod p) := (ofZMod_natCast 2).symm
  refine ⟨r, s1, s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrF_eq, h2F, ← ofZMod_pow] at hrF_sq
    exact congrArg Fp2.re hrF_sq
  · rw [hs1F_eq, hrF_eq, h2F, ← ofZMod_pow, ← ofZMod_add] at hs1F_sq
    simpa using congrArg Fp2.re hs1F_sq
  · rw [hs2F_eq, hrF_eq, h2F, ← ofZMod_pow] at hs2F_sq
    simpa using congrArg Fp2.re hs2F_sq
  · rw [hs1F_eq, hs2F_eq, hrF_eq, ← ofZMod_mul] at hs12F
    simpa using congrArg Fp2.re hs12F
  · rw [hrF_eq, hs1F_eq, hs2F_eq, ← ofZMod_mul, ← ofZMod_add] at hrs1F
    exact congrArg Fp2.re hrs1F
  · rw [hrF_eq, hs1F_eq, hs2F_eq, ← ofZMod_mul] at hrs2F
    simpa using congrArg Fp2.re hrs2F

private def phi0 {p : ℕ} (r s1 s2 : ZMod p) (x : OK) : ZMod p :=
  (x.a : ZMod p) + (x.b : ZMod p) * r + (x.c : ZMod p) * s1 + (x.d : ZMod p) * s2

private lemma phi0_mul {p : ℕ} {r s1 s2 : ZMod p}
    (hr : r ^ 2 = 2) (hs1 : s1 ^ 2 = -(2 + r)) (hs2 : s2 ^ 2 = -(2 - r))
    (hs12 : s1 * s2 = -r) (hrs1 : r * s1 = s1 + s2) (hrs2 : r * s2 = s1 - s2)
    (x y : OK) :
    phi0 r s1 s2 (mulOK x y) = phi0 r s1 s2 x * phi0 r s1 s2 y := by
  dsimp [phi0, mulOK]
  push_cast
  linear_combination
    -((x.b : ZMod p) * (y.b : ZMod p)) * hr
    - ((x.c : ZMod p) * (y.c : ZMod p)) * hs1
    - ((x.d : ZMod p) * (y.d : ZMod p)) * hs2
    - ((x.c : ZMod p) * (y.d : ZMod p) + (x.d : ZMod p) * (y.c : ZMod p)) * hs12
    - ((x.b : ZMod p) * (y.c : ZMod p) + (x.c : ZMod p) * (y.b : ZMod p)) * hrs1
    - ((x.b : ZMod p) * (y.d : ZMod p) + (x.d : ZMod p) * (y.b : ZMod p)) * hrs2

private lemma ok_dvd_of_phis_zero {p : ℕ} [Fact p.Prime] (hp16 : p % 16 = 7)
    {r s1 s2 : ZMod p} (hr : r ^ 2 = 2) (hs1 : s1 ^ 2 = -(2 + r)) (hs2 : s2 ^ 2 = -(2 - r))
    (x : OK)
    (h0 : phi0 r s1 s2 x = 0)
    (h1 : phi0 r s1 s2 (sigOK x) = 0)
    (h2 : phi0 r s1 s2 (sigOK (sigOK x)) = 0)
    (h3 : phi0 r s1 s2 (sigOK (sigOK (sigOK x))) = 0) :
    ∃ u : OK, x = smulOK (p : ℤ) u := by
  have hp7 : 7 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd; omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 4 * 2 := by ring
    rw [this]; exact mul_ne_zero h4ne h2ne
  have hrne : r ≠ 0 := by
    intro h; rw [h, zero_pow (by decide)] at hr; exact h2ne hr.symm
  dsimp [phi0, sigOK] at h0 h1 h2 h3
  push_cast at h0 h1 h2 h3
  have ha0 : (x.a : ZMod p) = 0 := by
    have : (4 : ZMod p) * (x.a : ZMod p) = 0 := by linear_combination h0 + h1 + h2 + h3
    exact (mul_eq_zero.mp this).resolve_left h4ne
  have hb0 : (x.b : ZMod p) = 0 := by
    have : (4 * r) * (x.b : ZMod p) = 0 := by linear_combination h0 - h1 + h2 - h3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h4ne hrne)
  have hc0 : (x.c : ZMod p) = 0 := by
    have : (-8 : ZMod p) * (x.c : ZMod p) = 0 := by
      linear_combination s1 * (h0 - h2) - s2 * (h3 - h1) - 2 * (x.c : ZMod p) * (hs1 + hs2)
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr h8ne)
  have hd0 : (x.d : ZMod p) = 0 := by
    have : (-8 : ZMod p) * (x.d : ZMod p) = 0 := by
      linear_combination s2 * (h0 - h2) + s1 * (h3 - h1) - 2 * (x.d : ZMod p) * (hs1 + hs2)
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr h8ne)
  obtain ⟨ua, hua⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.a p).mp ha0
  obtain ⟨ub, hub⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.b p).mp hb0
  obtain ⟨uc, huc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.c p).mp hc0
  obtain ⟨ud, hud⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.d p).mp hd0
  exact ⟨⟨ua, ub, uc, ud⟩, by apply OK.ext <;> dsimp [smulOK] <;> omega⟩

private lemma ok_unique_orbit {p : ℕ} [Fact p.Prime] (hp16 : p % 16 = 7)
    (α β : OK)
    (hα : mulOK α (conjOK α) = ⟨p, 0, 0, 0⟩)
    (hβ : mulOK β (conjOK β) = ⟨p, 0, 0, 0⟩) :
    α = β ∨ α = negOK β ∨
    α = sigOK β ∨ α = negOK (sigOK β) ∨
    α = sigOK (sigOK β) ∨ α = negOK (sigOK (sigOK β)) ∨
    α = sigOK (sigOK (sigOK β)) ∨ α = negOK (sigOK (sigOK (sigOK β))) := by
  obtain ⟨r, s1, s2, hr, hs1, hs2, hs12, hrs1, hrs2⟩ := exists_zmod_octic_roots (p := p) hp16
  let φ : OK → ZMod p := phi0 r s1 s2
  have hφ_mul : ∀ x y, φ (mulOK x y) = φ x * φ y := phi0_mul hr hs1 hs2 hs12 hrs1 hrs2
  have hφ_p : φ ⟨p, 0, 0, 0⟩ = 0 := by simp [φ, phi0]
  have hsig4 : ∀ x : OK, sigOK (sigOK (sigOK (sigOK x))) = x := fun x => by
    apply OK.ext <;> dsimp [sigOK] <;> ring
  have hα02 : φ α = 0 ∨ φ (sigOK (sigOK α)) = 0 := by
    apply mul_eq_zero.mp
    rw [← hφ_mul, sigOK_sig, hα, hφ_p]
  have hα13 : φ (sigOK α) = 0 ∨ φ (sigOK (sigOK (sigOK α))) = 0 := by
    apply mul_eq_zero.mp
    rw [← hφ_mul, ← sigOK_mul, sigOK_sig, hα]
    simp [φ, phi0, sigOK]
  have hβ02 : φ β = 0 ∨ φ (sigOK (sigOK β)) = 0 := by
    apply mul_eq_zero.mp
    rw [← hφ_mul, sigOK_sig, hβ, hφ_p]
  have hβ13 : φ (sigOK β) = 0 ∨ φ (sigOK (sigOK (sigOK β))) = 0 := by
    apply mul_eq_zero.mp
    rw [← hφ_mul, ← sigOK_mul, sigOK_sig, hβ]
    simp [φ, phi0, sigOK]
  have hmatch : ∀ γ : OK, mulOK γ (conjOK γ) = ⟨p, 0, 0, 0⟩ →
      φ (mulOK α γ) = 0 → φ (sigOK (mulOK α γ)) = 0 →
      φ (sigOK (sigOK (mulOK α γ))) = 0 → φ (sigOK (sigOK (sigOK (mulOK α γ)))) = 0 →
      α = conjOK γ ∨ α = negOK (conjOK γ) := by
    intro γ hγ h0 h1 h2 h3
    obtain ⟨u, hu⟩ := ok_dvd_of_phis_zero hp16 hr hs1 hs2 (mulOK α γ) h0 h1 h2 h3
    have hnorm_u : mulOK u (conjOK u) = ⟨1, 0, 0, 0⟩ := by
      have hprod : mulOK (mulOK α γ) (conjOK (mulOK α γ)) = ⟨(p : ℤ) ^ 2, 0, 0, 0⟩ := by
        rw [conjOK_mul]
        calc
          mulOK (mulOK α γ) (mulOK (conjOK α) (conjOK γ))
              = mulOK (mulOK α (conjOK α)) (mulOK γ (conjOK γ)) := by
                rw [mulOK_assoc, mulOK_comm γ, mulOK_assoc, ← mulOK_assoc α]
                congr 1
                rw [mulOK_comm]
          _ = mulOK ⟨p, 0, 0, 0⟩ ⟨p, 0, 0, 0⟩ := by rw [hα, hγ]
          _ = ⟨(p : ℤ) ^ 2, 0, 0, 0⟩ := by apply OK.ext <;> dsimp [mulOK] <;> ring
      rw [hu, conjOK_smul, mulOK_smul_left, mulOK_smul_right] at hprod
      have hp0 : (p : ℤ) ≠ 0 := by omega
      apply OK.ext
      · have h := congrArg OK.a hprod; dsimp [smulOK] at h
        exact mul_left_cancel₀ hp0 (mul_left_cancel₀ hp0 (by linarith [sq (p : ℤ)]))
      · have h := congrArg OK.b hprod; dsimp [smulOK] at h
        exact mul_left_cancel₀ hp0 (mul_left_cancel₀ hp0 (by simpa using h))
      · have h := congrArg OK.c hprod; dsimp [smulOK] at h
        exact mul_left_cancel₀ hp0 (mul_left_cancel₀ hp0 (by simpa using h))
      · have h := congrArg OK.d hprod; dsimp [smulOK] at h
        exact mul_left_cancel₀ hp0 (mul_left_cancel₀ hp0 (by simpa using h))
    rw [mulOK_conjOK] at hnorm_u
    have hua : u.a ^ 2 + 2 * (u.b ^ 2 + u.c ^ 2 + u.d ^ 2) = 1 := congrArg OK.a hnorm_u
    have hu_cases : u = ⟨1, 0, 0, 0⟩ ∨ u = ⟨-1, 0, 0, 0⟩ := by
      have hb0 : u.b = 0 := by nlinarith
      have hc0 : u.c = 0 := by nlinarith
      have hd0 : u.d = 0 := by nlinarith
      have ha1 : u.a = 1 ∨ u.a = -1 := by
        have : (u.a - 1) * (u.a + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      rcases ha1 with ha | ha
      · left; apply OK.ext <;> assumption
      · right; apply OK.ext <;> assumption
    have hmul_conj : mulOK (mulOK α γ) (conjOK γ) = smulOK (p : ℤ) α := by
      rw [mulOK_assoc, hγ, mulOK_comm, mulOK_scalar_left]
    rw [hu, mulOK_smul_left] at hmul_conj
    have hp0 : (p : ℤ) ≠ 0 := by omega
    rcases hu_cases with rfl | rfl
    · left
      rw [mulOK_scalar_left] at hmul_conj
      apply OK.ext
      · have h := congrArg OK.a hmul_conj; dsimp [smulOK] at h
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
      · have h := congrArg OK.b hmul_conj; dsimp [smulOK] at h
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
      · have h := congrArg OK.c hmul_conj; dsimp [smulOK] at h
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
      · have h := congrArg OK.d hmul_conj; dsimp [smulOK] at h
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
    · right
      rw [mulOK_scalar_left] at hmul_conj
      apply OK.ext
      · have h := congrArg OK.a hmul_conj; dsimp [smulOK] at h; dsimp [negOK]
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
      · have h := congrArg OK.b hmul_conj; dsimp [smulOK] at h; dsimp [negOK]
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
      · have h := congrArg OK.c hmul_conj; dsimp [smulOK] at h; dsimp [negOK]
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
      · have h := congrArg OK.d hmul_conj; dsimp [smulOK] at h; dsimp [negOK]
        exact (mul_left_cancel₀ hp0 (by linarith)).symm
  have hnorm_sig : ∀ x : OK, mulOK x (conjOK x) = ⟨p, 0, 0, 0⟩ →
      mulOK (sigOK x) (conjOK (sigOK x)) = ⟨p, 0, 0, 0⟩ := by
    intro x hx
    rw [← sigOK_sig, ← sigOK_mul, sigOK_sig, hx]
    rfl
  have hβ1 := hnorm_sig β hβ
  have hβ2 := hnorm_sig _ hβ1
  have hβ3 := hnorm_sig _ hβ2
  -- Exhaust the 16 sign combinations via the 4 shifts β, sigOK β, sigOK² β, sigOK³ β
  rcases hα02 with ha0 | ha2 <;> rcases hα13 with ha1 | ha3 <;>
  rcases hβ02 with hb0 | hb2 <;> rcases hβ13 with hb1 | hb3
  -- 1. α:0,1  β:0,1 -> γ = sig² β (conj γ = β)
  · rcases hmatch (sigOK (sigOK β)) hβ2
        (by rw [hφ_mul, ha0, zero_mul]) (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb0, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb1, mul_zero]) with h | h
    · left; rw [← sigOK_sig, hsig4] at h; exact h
    · right; left; rw [← sigOK_sig, hsig4] at h; exact h
  -- 2. α:0,1  β:0,3 -> γ = sig β (conj γ = sig³ β)
  · rcases hmatch (sigOK β) hβ1
        (by rw [hφ_mul, ha0, zero_mul]) (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, hb3, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb0, mul_zero]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  -- 3. α:0,1  β:2,1 -> γ = sig³ β (conj γ = sig β)
  · rcases hmatch (sigOK (sigOK (sigOK β))) hβ3
        (by rw [hφ_mul, ha0, zero_mul]) (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb1, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb2, mul_zero]) with h | h
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inl h))
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- 4. α:0,1  β:2,3 -> γ = β (conj γ = sig² β)
  · rcases hmatch β hβ
        (by rw [hφ_mul, ha0, zero_mul]) (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, hb2, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, hb3, mul_zero]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  -- 5. α:0,3  β:0,1 -> γ = sig³ β (conj γ = sig β)
  · rcases hmatch (sigOK (sigOK (sigOK β))) hβ3
        (by rw [hφ_mul, ha0, zero_mul])
        (by rw [sigOK_mul, hsig4, hφ_mul, hb0, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb1, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inl h))
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- 6. α:0,3  β:0,3 -> γ = sig² β (conj γ = β)
  · rcases hmatch (sigOK (sigOK β)) hβ2
        (by rw [hφ_mul, ha0, zero_mul])
        (by rw [sigOK_mul, hφ_mul, hb3, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb0, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · left; rw [← sigOK_sig, hsig4] at h; exact h
    · right; left; rw [← sigOK_sig, hsig4] at h; exact h
  -- 7. α:0,3  β:2,1 -> γ = β (conj γ = sig² β)
  · rcases hmatch β hβ
        (by rw [hφ_mul, ha0, zero_mul])
        (by rw [sigOK_mul, hφ_mul, hb1, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, hb2, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  -- 8. α:0,3  β:2,3 -> γ = sig β (conj γ = sig³ β)
  · rcases hmatch (sigOK β) hβ1
        (by rw [hφ_mul, ha0, zero_mul])
        (by rw [sigOK_mul, hφ_mul, hb2, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, hb3, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  -- 9. α:2,1  β:0,1 -> γ = sig β (conj γ = sig³ β)
  · rcases hmatch (sigOK β) hβ1
        (by rw [hφ_mul, hb1, mul_zero])
        (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb0, mul_zero]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  -- 10. α:2,1  β:0,3 -> γ = β (conj γ = sig² β)
  · rcases hmatch β hβ
        (by rw [hφ_mul, hb0, mul_zero])
        (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, hb3, mul_zero]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  -- 11. α:2,1  β:2,1 -> γ = sig² β (conj γ = β)
  · rcases hmatch (sigOK (sigOK β)) hβ2
        (by rw [hφ_mul, hb2, mul_zero])
        (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb1, mul_zero]) with h | h
    · left; rw [← sigOK_sig, hsig4] at h; exact h
    · right; left; rw [← sigOK_sig, hsig4] at h; exact h
  -- 12. α:2,1  β:2,3 -> γ = sig³ β (conj γ = sig β)
  · rcases hmatch (sigOK (sigOK (sigOK β))) hβ3
        (by rw [hφ_mul, hb3, mul_zero])
        (by rw [sigOK_mul, hφ_mul, ha1, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hsig4, hφ_mul, hb2, mul_zero]) with h | h
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inl h))
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- 13. α:2,3  β:0,1 -> γ = β (conj γ = sig² β)
  · rcases hmatch β hβ
        (by rw [hφ_mul, hb0, mul_zero])
        (by rw [sigOK_mul, hφ_mul, hb1, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  -- 14. α:2,3  β:0,3 -> γ = sig³ β (conj γ = sig β)
  · rcases hmatch (sigOK (sigOK (sigOK β))) hβ3
        (by rw [hφ_mul, hb3, mul_zero])
        (by rw [sigOK_mul, hsig4, hφ_mul, hb0, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inl h))
    · rw [← sigOK_sig, hsig4] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- 15. α:2,3  β:2,1 -> γ = sig β (conj γ = sig³ β)
  · rcases hmatch (sigOK β) hβ1
        (by rw [hφ_mul, hb1, mul_zero])
        (by rw [sigOK_mul, hφ_mul, hb2, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · rw [← sigOK_sig] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  -- 16. α:2,3  β:2,3 -> γ = sig² β (conj γ = β)
  · rcases hmatch (sigOK (sigOK β)) hβ2
        (by rw [hφ_mul, hb2, mul_zero])
        (by rw [sigOK_mul, hφ_mul, hb3, mul_zero])
        (by rw [sigOK_mul, sigOK_mul, hφ_mul, ha2, zero_mul])
        (by rw [sigOK_mul, sigOK_mul, sigOK_mul, hφ_mul, ha3, zero_mul]) with h | h
    · left; rw [← sigOK_sig, hsig4] at h; exact h
    · right; left; rw [← sigOK_sig, hsig4] at h; exact h

/-! ### Section 3: Projective-line orthogonality, octic sums `A`, and `k = 2` order-8 patterns -/

private lemma proj_line_orth {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    (d : Fin (p + 1) → ZMod p × ZMod p)
    (_hd_ne : ∀ t, d t ≠ 0)
    (hd_det : ∀ t s, det2 (d t) (d s) = 0 ↔ t = s)
    (t₁ t₂ : Fin (p + 1)) :
    ∑ s : Fin (p + 1), leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) =
      if t₁ = t₂ then (p : ℤ) else 0 := by
  obtain ⟨hmul, h0, h1, hsq, hsum, hodd⟩ := leg_props p hp3
  by_cases hteq : t₁ = t₂
  · subst hteq
    rw [if_pos rfl]
    have hterm : ∀ s : Fin (p + 1),
        leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₁) (d s)) = if s = t₁ then 0 else 1 := by
      intro s
      by_cases hs : s = t₁
      · subst hs
        have hz : det2 (d s) (d s) = 0 := (hd_det s s).mpr rfl
        rw [if_pos rfl, hz, h0, mul_zero]
      · rw [if_neg hs, ← sq]
        exact hsq _ (fun h => hs ((hd_det t₁ s).mp h).symm)
    simp_rw [hterm]
    have hsplit :
        ∑ s : Fin (p + 1), (if s = t₁ then (0 : ℤ) else 1) =
          (∑ _s : Fin (p + 1), (1 : ℤ)) - ∑ s : Fin (p + 1), (if s = t₁ then (1 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq']
    simp
  · rw [if_neg hteq]
    set Δ : ZMod p := det2 (d t₁) (d t₂)
    have hΔ : Δ ≠ 0 := fun h => hteq ((hd_det t₁ t₂).mp h)
    -- Map each s ≠ t₁, t₂ to ratio det2(d t₁, d s) / det2(d t₂, d s) in (ZMod p) \ {0}
    let ratio : Fin (p + 1) → ZMod p := fun s =>
      det2 (d t₁) (d s) * (det2 (d t₂) (d s))⁻¹
    have hratio_nz : ∀ s : Fin (p + 1), s ≠ t₁ → s ≠ t₂ → ratio s ≠ 0 := by
      intro s hs1 hs2
      exact mul_ne_zero (fun h => hs1 ((hd_det t₁ s).mp h).symm)
        (inv_ne_zero (fun h => hs2 ((hd_det t₂ s).mp h).symm))
    have hratio_inj : Set.InjOn ratio {s : Fin (p + 1) | s ≠ t₁ ∧ s ≠ t₂} := by
      intro s₁ hs₁ s₂ hs₂ hreq
      have hd1 : det2 (d t₂) (d s₁) ≠ 0 := fun h => hs₁.2 ((hd_det t₂ s₁).mp h).symm
      have hd2 : det2 (d t₂) (d s₂) ≠ 0 := fun h => hs₂.2 ((hd_det t₂ s₂).mp h).symm
      have hcross : det2 (d t₁) (d s₁) * det2 (d t₂) (d s₂) =
          det2 (d t₁) (d s₂) * det2 (d t₂) (d s₁) := by
        have h1 : ratio s₁ * (det2 (d t₂) (d s₁) * det2 (d t₂) (d s₂)) =
            ratio s₂ * (det2 (d t₂) (d s₁) * det2 (d t₂) (d s₂)) := by rw [hreq]
        dsimp [ratio] at h1
        have hl : det2 (d t₁) (d s₁) * (det2 (d t₂) (d s₁))⁻¹ *
            (det2 (d t₂) (d s₁) * det2 (d t₂) (d s₂)) =
            det2 (d t₁) (d s₁) * det2 (d t₂) (d s₂) := by
          rw [mul_assoc, ← mul_assoc _ (det2 (d t₂) (d s₁)), inv_mul_cancel₀ hd1, one_mul]
        have hr : det2 (d t₁) (d s₂) * (det2 (d t₂) (d s₂))⁻¹ *
            (det2 (d t₂) (d s₁) * det2 (d t₂) (d s₂)) =
            det2 (d t₁) (d s₂) * det2 (d t₂) (d s₁) := by
          calc
            det2 (d t₁) (d s₂) * (det2 (d t₂) (d s₂))⁻¹ *
                (det2 (d t₂) (d s₁) * det2 (d t₂) (d s₂))
                = det2 (d t₁) (d s₂) * det2 (d t₂) (d s₁) *
                    ((det2 (d t₂) (d s₂))⁻¹ * det2 (d t₂) (d s₂)) := by ring
            _ = det2 (d t₁) (d s₂) * det2 (d t₂) (d s₁) := by rw [inv_mul_cancel₀ hd2, mul_one]
        rw [hl, hr] at h1
        exact h1
      -- Plücker identity: det(u,a)*det(v,b) - det(u,b)*det(v,a) = det(u,v)*det(a,b)
      have hplucker : Δ * det2 (d s₁) (d s₂) = 0 := by
        have hid : Δ * det2 (d s₁) (d s₂) =
            det2 (d t₁) (d s₁) * det2 (d t₂) (d s₂) -
              det2 (d t₁) (d s₂) * det2 (d t₂) (d s₁) := by
          dsimp [Δ, det2]; ring
        rw [hid, hcross, sub_self]
      have hd12 : det2 (d s₁) (d s₂) = 0 := (mul_eq_zero.mp hplucker).resolve_left hΔ
      exact (hd_det s₁ s₂).mp hd12
    -- Bijection between S_dom = univ \ {t₁, t₂} (card p-1) and T_cod = univ \ {0} (card p-1)
    let S_dom : Finset (Fin (p + 1)) := (Finset.univ.erase t₁).erase t₂
    let T_cod : Finset (ZMod p) := Finset.univ.erase 0
    have hcard_S : S_dom.card = p - 1 := by
      have ht2_in : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨Ne.symm hteq, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem ht2_in, Finset.card_erase_of_mem (Finset.mem_univ t₁)]
      simp
    have hcard_T : T_cod.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    have hmaps : ∀ s ∈ S_dom, ratio s ∈ T_cod := by
      intro s hs
      have hs2 : s ≠ t₂ := (Finset.mem_erase.mp hs).1
      have hs1 : s ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      exact Finset.mem_erase.mpr ⟨hratio_nz s hs1 hs2, Finset.mem_univ _⟩
    have hinj_fin : Set.InjOn ratio (S_dom : Set (Fin (p + 1))) := by
      intro s₁ hs₁ s₂ hs₂ h
      have hs₁' : s₁ ≠ t₁ ∧ s₁ ≠ t₂ := by
        simp only [S_dom, Finset.mem_coe, Finset.mem_erase] at hs₁
        exact ⟨hs₁.2.1, hs₁.1⟩
      have hs₂' : s₂ ≠ t₁ ∧ s₂ ≠ t₂ := by
        simp only [S_dom, Finset.mem_coe, Finset.mem_erase] at hs₂
        exact ⟨hs₂.2.1, hs₂.1⟩
      exact hratio_inj hs₁' hs₂' h
    have himg : S_dom.image ratio = T_cod := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.image_subset_iff.mpr hmaps
      · rw [Finset.card_image_of_injOn hinj_fin, hcard_S, hcard_T]
    have hleg_ratio : ∀ s ∈ S_dom,
        leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) = leg p (ratio s) := by
      intro s hs
      have hs2 : s ≠ t₂ := (Finset.mem_erase.mp hs).1
      have hd2 : det2 (d t₂) (d s) ≠ 0 := fun h => hs2 ((hd_det t₂ s).mp h).symm
      have h1' : det2 (d t₁) (d s) = ratio s * det2 (d t₂) (d s) := by
        dsimp [ratio]
        rw [mul_assoc, inv_mul_cancel₀ hd2, mul_one]
      rw [h1', hmul, mul_assoc, ← sq, hsq _ hd2, mul_one]
    have hsum_dom :
        ∑ s : Fin (p + 1), leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) =
          ∑ s ∈ S_dom, leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) := by
      have h1' : ∑ s : Fin (p + 1), leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) =
          leg p (det2 (d t₁) (d t₁)) * leg p (det2 (d t₂) (d t₁)) +
          ∑ s ∈ Finset.univ.erase t₁, leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ t₁)).symm
      have h2' : ∑ s ∈ Finset.univ.erase t₁, leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) =
          leg p (det2 (d t₁) (d t₂)) * leg p (det2 (d t₂) (d t₂)) +
          ∑ s ∈ S_dom, leg p (det2 (d t₁) (d s)) * leg p (det2 (d t₂) (d s)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hteq, Finset.mem_univ _⟩)).symm
      rw [h1', h2', (hd_det t₁ t₁).mpr rfl, (hd_det t₂ t₂).mpr rfl, h0, zero_mul, mul_zero,
        zero_add, zero_add]
    rw [hsum_dom, Finset.sum_congr rfl hleg_ratio, ← Finset.sum_image (fun a ha b hb h => hinj_fin ha hb h),
      himg]
    have hT0 : ∑ x ∈ T_cod, leg p x = ∑ x : ZMod p, leg p x := by
      have := Finset.add_sum_erase Finset.univ (fun x => leg p x) (Finset.mem_univ (0 : ZMod p))
      rw [h0, zero_add] at this
      exact this
    rw [hT0, hsum]

private def rho (v : Fin 4 → ℤ) : Fin 4 → ℤ
  | 0 => -v 3
  | 1 => v 0
  | 2 => v 1
  | 3 => v 2

private def rhoPow : ℕ → (Fin 4 → ℤ) → (Fin 4 → ℤ)
  | 0, v => v
  | n + 1, v => rho (rhoPow n v)

private lemma rhoPow_add (a b : ℕ) (v : Fin 4 → ℤ) :
    rhoPow (a + b) v = rhoPow a (rhoPow b v) := by
  induction a with
  | zero => simp [rhoPow]
  | succ a ih => simp [Nat.succ_add, rhoPow, ih]

private lemma rhoPow_four (v : Fin 4 → ℤ) : rhoPow 4 v = fun i => -v i := by
  funext i
  fin_cases i <;> simp [rhoPow, rho]

private lemma rhoPow_sq_sum (n : ℕ) (v : Fin 4 → ℤ) :
    ∑ i : Fin 4, (rhoPow n v i) ^ 2 = ∑ i : Fin 4, (v i) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    simp only [Fin.sum_univ_four, rhoPow, rho]
    ring

private lemma rhoPow_val (n : ℕ) (v : Fin 4 → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    ∀ i, rhoPow n v i = -1 ∨ rhoPow n v i = 0 ∨ rhoPow n v i = 1 := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro i
    fin_cases i
    · rcases ih 3 with h | h | h <;> simp [rhoPow, rho, h]
    · exact ih 0
    · exact ih 1
    · exact ih 2

private lemma rhoPow_linear_sum {α : Type*} (s : Finset α) (c : α → ℤ) (f : α → Fin 4 → ℤ) (n : ℕ) :
    (fun i => ∑ a ∈ s, c a * rhoPow n (f a) i) = rhoPow n (fun i => ∑ a ∈ s, c a * f a i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    fin_cases i <;> simp [rhoPow, rho, ← ih, Finset.sum_neg_distrib]

private lemma rhoPow_add_vec (n : ℕ) (u v : Fin 4 → ℤ) :
    rhoPow n (fun j => u j + v j) = fun j => rhoPow n u j + rhoPow n v j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    fin_cases i <;> simp [rhoPow, rho, ih, add_comm]

private def mkVec (x0 x1 x2 x3 : ℤ) : Fin 4 → ℤ
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3

private theorem exists_octic_sums (p : ℕ) [Fact p.Prime] (hp16 : p % 16 = 7) :
    ∃ (d : Fin (p + 1) → ZMod p × ZMod p) (χ : ℤ → ℤ) (A : ℤ → ℤ),
      (∀ t, d t ≠ 0) ∧
      (∀ t s, det2 (d t) (d s) = 0 ↔ t = s) ∧
      (∀ t s : Fin (p + 1), leg p (det2 (d t) (d s)) = (-1 : ℤ) ^ t.val * χ ((s.val : ℤ) - (t.val : ℤ))) ∧
      (A 0 = 0) ∧ (A 5 = -A 3) ∧ (A 6 = A 2) ∧ (A 7 = -A 1) ∧ (A (-1) = A 1) ∧
      (∀ r : ℤ, A (r - 8) = -A r) ∧
      (∀ (q : Fin ((p + 1) / 8)) (r c : ℤ),
        ∑ v : Fin ((p + 1) / 8),
            (-1 : ℤ) ^ v.val * χ (8 * (v.val : ℤ) - (8 * (q.val : ℤ) + r) + c) =
          (-1 : ℤ) ^ q.val * A (c - r)) ∧
      (A 4 ^ 2 + 2 * (A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2) = (p : ℤ)) ∧
      (2 * A 2 * A 4 + A 1 ^ 2 + 2 * A 1 * A 3 - A 3 ^ 2 = 0) := by
  have hp3 : p % 4 = 3 := by omega
  have hp7 : 7 ≤ p := by omega
  let : Field (Fp2 p) := (fp2_isField hp3).toField
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hmul, h0, h1, hsq, hsum, hodd⟩ := leg_props p hp3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Fp2 p)ˣ)
  have hord_g : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, card_fp2]
  -- l := Norm(g) = g^(p+1) in ZMod p, nonsquare!
  have hgp1 : (g : Fp2 p) ^ (p + 1) = ofZMod ((g : Fp2 p).re ^ 2 + (g : Fp2 p).im ^ 2) := by
    rw [pow_succ', fp2_frob hp3, fp2_mul_conj]
  set l : ZMod p := (g : Fp2 p).re ^ 2 + (g : Fp2 p).im ^ 2
  have hl_ne : l ≠ 0 := fp2_norm_ne_zero hp3 (Units.ne_zero g)
  have hleg_l : leg p l = -1 := by
    have hpow_ne : l ^ ((p - 1) / 2) ≠ 1 := by
      intro h1'
      have hF1 : (g : Fp2 p) ^ ((p + 1) * ((p - 1) / 2)) = 1 := by
        rw [pow_mul, hgp1, ← ofZMod_pow, h1']
        rfl
      have hu : g ^ ((p + 1) * ((p - 1) / 2)) = 1 := Units.ext (by simpa using hF1)
      have hd : orderOf g ∣ (p + 1) * ((p - 1) / 2) := orderOf_dvd_of_pow_eq_one hu
      rw [hord_g] at hd
      have heq2 : 2 * ((p + 1) * ((p - 1) / 2)) = p ^ 2 - 1 := by
        set m2 := (p - 1) / 2
        have hm2 : 2 * m2 = p - 1 := by omega
        zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
        have hpmZ : 2 * (m2 : ℤ) = (p : ℤ) - 1 := by omega
        linear_combination ((p : ℤ) + 1) * hpmZ
      have hpos : 0 < (p + 1) * ((p - 1) / 2) := by
        have : 1 ≤ (p - 1) / 2 := by omega
        nlinarith
      have hle : p ^ 2 - 1 ≤ (p + 1) * ((p - 1) / 2) := Nat.le_of_dvd hpos hd
      omega
    simp only [leg, if_neg hl_ne, if_neg hpow_ne]
  have hleg_pow : ∀ k : ℕ, leg p (l ^ k) = (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ, hmul, ih, hleg_l, pow_succ]
  -- Define d(t) = g^t and chi(u) = leg p ((g^u : Fp2 p).im)
  let d : Fin (p + 1) → ZMod p × ZMod p := fun t => (((g : Fp2 p) ^ t.val).re, ((g : Fp2 p) ^ t.val).im)
  have hd_ne : ∀ t, d t ≠ 0 := by
    intro t ht
    have hz : (g : Fp2 p) ^ t.val = 0 := Fp2.ext (congrArg Prod.fst ht) (congrArg Prod.snd ht)
    exact pow_ne_zero t.val (Units.ne_zero g) hz
  have hdet_formula : ∀ t s : Fin (p + 1),
      det2 (d t) (d s) = l ^ t.val * ((g ^ ((s.val : ℤ) - (t.val : ℤ)) : (Fp2 p)ˣ) : Fp2 p).im := by
    intro t s
    dsimp [d]
    rw [← fp2_conj_mul_im, ← fp2_frob hp3]
    have heq_fp2 :
        ((g : Fp2 p) ^ t.val) ^ p * (g : Fp2 p) ^ s.val =
          ofZMod (l ^ t.val) * ((g ^ ((s.val : ℤ) - (t.val : ℤ)) : (Fp2 p)ˣ) : Fp2 p) := by
      rw [ofZMod_pow, ← hgp1]
      have hlhs : ((g : Fp2 p) ^ t.val) ^ p * (g : Fp2 p) ^ s.val =
          ((g ^ ((t.val * p + s.val : ℕ) : ℤ) : (Fp2 p)ˣ) : Fp2 p) := by
        rw [← pow_mul, ← pow_add, zpow_natCast]
        norm_cast
      have hrhs : ((g : Fp2 p) ^ (p + 1)) ^ t.val *
          ((g ^ ((s.val : ℤ) - (t.val : ℤ)) : (Fp2 p)ˣ) : Fp2 p) =
          ((g ^ ((((p + 1) * t.val : ℕ) : ℤ) + ((s.val : ℤ) - (t.val : ℤ))) : (Fp2 p)ˣ) : Fp2 p) := by
        rw [zpow_add, Units.val_mul, zpow_natCast, ← pow_mul]
        norm_cast
      rw [hlhs, hrhs]
      congr 2
      push_cast
      ring
    rw [heq_fp2, fp2_ofZMod_mul_im]
  have hd_det : ∀ t s : Fin (p + 1), det2 (d t) (d s) = 0 ↔ t = s := by
    intro t s
    rw [hdet_formula]
    have hlt_ne : l ^ t.val ≠ 0 := pow_ne_zero t.val hl_ne
    rw [mul_eq_zero, or_iff_right hlt_ne]
    constructor
    · intro him0
      set w : (Fp2 p)ˣ := g ^ ((s.val : ℤ) - (t.val : ℤ))
      have hw_p : (w : Fp2 p) ^ p = (w : Fp2 p) := by
        rw [fp2_frob hp3]
        apply Fp2.ext
        · rfl
        · change -(w : Fp2 p).im = (w : Fp2 p).im
          rw [him0, neg_zero]
      have hw_pow : w ^ (p - 1) = 1 := by
        apply Units.ext
        have h1 : (w : Fp2 p) ^ (p - 1) * (w : Fp2 p) = 1 * (w : Fp2 p) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), hw_p, one_mul]
        have h2 := mul_right_cancel₀ (Units.ne_zero w) h1
        simpa using h2
      have hgp : g ^ (((p - 1 : ℕ) : ℤ) * ((s.val : ℤ) - (t.val : ℤ))) = 1 := by
        rw [mul_comm, zpow_mul, zpow_natCast]
        exact hw_pow
      have hdvd : (orderOf g : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * ((s.val : ℤ) - (t.val : ℤ)) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hgp
      rw [hord_g] at hdvd
      have hfac : ((p ^ 2 - 1 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * ((p + 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
        ring
      rw [hfac] at hdvd
      have hp1_dvd : ((p + 1 : ℕ) : ℤ) ∣ (s.val : ℤ) - (t.val : ℤ) :=
        (mul_dvd_mul_iff_left (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0)).mp hdvd
      obtain ⟨k, hk⟩ := hp1_dvd
      have hs0 : (0 : ℤ) ≤ s.val := Nat.cast_nonneg _
      have ht0 : (0 : ℤ) ≤ t.val := Nat.cast_nonneg _
      have hs1 : (s.val : ℤ) < (p + 1 : ℕ) := by exact_mod_cast s.isLt
      have ht1 : (t.val : ℤ) < (p + 1 : ℕ) := by exact_mod_cast t.isLt
      have hk0 : k = 0 := by nlinarith
      have hval : s.val = t.val := by nlinarith
      exact Fin.ext hval.symm
    · intro hts
      subst hts
      simp [sub_self]
  let χ : ℤ → ℤ := fun u => leg p ((g ^ u : (Fp2 p)ˣ) : Fp2 p).im
  have hK_eq : ∀ t s : Fin (p + 1),
      leg p (det2 (d t) (d s)) = (-1 : ℤ) ^ t.val * χ ((s.val : ℤ) - (t.val : ℤ)) := by
    intro t s
    rw [hdet_formula, hmul, hleg_pow]
  have hχ_per : ∀ u : ℤ, χ (u + (p + 1 : ℤ)) = -χ u := by
    intro u
    dsimp [χ]
    have h1' : ((g ^ (u + (p + 1 : ℤ)) : (Fp2 p)ˣ) : Fp2 p) =
        ofZMod l * ((g ^ u : (Fp2 p)ˣ) : Fp2 p) := by
      have hgpZ : ((g ^ (p + 1 : ℤ) : (Fp2 p)ˣ) : Fp2 p) = ofZMod l := by
        have hcast : (p + 1 : ℤ) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, zpow_natCast, Units.val_pow_eq_pow_val, hgp1]
      rw [zpow_add, Units.val_mul, hgpZ, mul_comm]
    rw [h1', fp2_ofZMod_mul_im, hmul, hleg_l]
    ring
  have hχ_neg : ∀ u : ℤ, χ (-u) = (-1 : ℤ) ^ (u.natAbs + 1) * χ u := by
    intro u
    have hconj_pow : ∀ k : ℕ, ((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p) *
        conjFp2 ((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p) = ofZMod (l ^ k) := by
      intro k
      rw [← fp2_frob hp3, ofZMod_pow, ← hgp1]
      have hcast : ((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p) = (g : Fp2 p) ^ k := by
        rw [zpow_natCast]; norm_cast
      rw [hcast, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      ring
    have hnat : ∀ k : ℕ, χ (-(k : ℤ)) = (-1 : ℤ) ^ (k + 1) * χ (k : ℤ) := by
      intro k
      have hinv : ofZMod (l ^ k) * ((g ^ (-(k : ℤ)) : (Fp2 p)ˣ) : Fp2 p) =
          conjFp2 ((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p) := by
        rw [← hconj_pow k, mul_comm ((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p), mul_assoc]
        have h1' : ((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p) * ((g ^ (-(k : ℤ)) : (Fp2 p)ˣ) : Fp2 p) = 1 := by
          rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        rw [h1', mul_one]
      have him := congrArg Fp2.im hinv
      rw [fp2_ofZMod_mul_im] at him
      change l ^ k * ((g ^ (-(k : ℤ)) : (Fp2 p)ˣ) : Fp2 p).im = -((g ^ (k : ℤ) : (Fp2 p)ˣ) : Fp2 p).im at him
      have hleg_eq := congrArg (leg p) him
      rw [hmul, hodd, hleg_pow] at hleg_eq
      dsimp [χ]
      have hmul2 := congrArg (fun z => (-1 : ℤ) ^ k * z) hleg_eq
      have hsq1 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, hsq1, one_mul] at hmul2
      rw [hmul2, pow_succ]
      ring
    rcases Int.eq_nat_or_neg u with ⟨k, rfl | rfl⟩
    · simpa using hnat k
    · have h1' := hnat k
      have h2' := congrArg (fun z => (-1 : ℤ) ^ (k + 1) * z) h1'
      have hsq1 : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, hsq1, one_mul] at h2'
      simpa [neg_neg] using h2'.symm
  -- Octic sums A(r) for L = (p + 1) / 8 (odd!)
  let L : ℕ := (p + 1) / 8
  have h8L : 8 * L = p + 1 := by omega
  have hL_odd : Odd L := ⟨p / 16, by omega⟩
  have hL_pos : 0 < L := by omega
  let A : ℤ → ℤ := fun r => ∑ u : Fin L, (-1 : ℤ) ^ u.val * χ (8 * (u.val : ℤ) + r)
  have hA_add8 : ∀ r : ℤ, A (r + 8) = -A r := by
    intro r
    dsimp [A]
    have h1' : ∑ u : Fin L, (-1 : ℤ) ^ u.val * χ (8 * (u.val : ℤ) + (r + 8)) =
        ∑ k ∈ Finset.range L, (-1 : ℤ) ^ k * χ (8 * ((k + 1 : ℕ) : ℤ) + r) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k * χ (8 * (k : ℤ) + (r + 8))) L]
      refine Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring
    have h2' : ∑ u : Fin L, (-1 : ℤ) ^ u.val * χ (8 * (u.val : ℤ) + r) =
        ∑ k ∈ Finset.range L, (-1 : ℤ) ^ k * χ (8 * (k : ℤ) + r) :=
      Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k * χ (8 * (k : ℤ) + r)) L
    rw [h1', h2']
    have hshift :
        ∑ k ∈ Finset.range L, (-1 : ℤ) ^ k * χ (8 * ((k + 1 : ℕ) : ℤ) + r) =
          -(∑ k ∈ Finset.range (L - 1), (-1 : ℤ) ^ (k + 1) * χ (8 * ((k + 1 : ℕ) : ℤ) + r)) +
          (-1 : ℤ) ^ (L - 1) * χ (8 * (L : ℤ) + r) := by
      have hLsplit : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hLsplit, Finset.sum_range_succ]
      rw [← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
      · congr 1; push_cast; congr 1; omega
    have h0split :
        ∑ k ∈ Finset.range L, (-1 : ℤ) ^ k * χ (8 * (k : ℤ) + r) =
          χ r + ∑ k ∈ Finset.range (L - 1), (-1 : ℤ) ^ (k + 1) * χ (8 * ((k + 1 : ℕ) : ℤ) + r) := by
      have hLsplit : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hLsplit, Finset.sum_range_succ']
      simp [add_comm]
    have hlast : (-1 : ℤ) ^ (L - 1) * χ (8 * (L : ℤ) + r) = -χ r := by
      have heven : Even (L - 1) := by obtain ⟨m, hm⟩ := hL_odd; exact ⟨m, by omega⟩
      rw [heven.neg_one_pow, one_mul]
      have h8LZ : 8 * (L : ℤ) + r = r + (p + 1 : ℤ) := by omega
      rw [h8LZ, hχ_per]
    rw [hshift, h0split, hlast]
    ring
  have hA_sub8 : ∀ r : ℤ, A (r - 8) = -A r := fun r => by
    have := hA_add8 (r - 8); rw [sub_add_cancel] at this; linarith
  have hA_sym : ∀ r : ℕ, A (8 - (r : ℤ)) = (-1 : ℤ) ^ r * A (r : ℤ) := by
    intro r
    dsimp [A]
    rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (-1 : ℤ) ^ (Fin.rev u).val * χ (8 * ((Fin.rev u).val : ℤ) + (8 - (r : ℤ))) =
      (-1 : ℤ) ^ r * ((-1 : ℤ) ^ u.val * χ (8 * (u.val : ℤ) + (r : ℤ)))
    have hrev : (Fin.rev u).val = L - (u.val + 1) := Fin.val_rev u
    have harg : 8 * ((Fin.rev u).val : ℤ) + (8 - (r : ℤ)) =
        -(8 * (u.val : ℤ) + (r : ℤ)) + (p + 1 : ℤ) := by
      rw [hrev]
      have hu : u.val < L := u.isLt
      omega
    have hpar_rev : (-1 : ℤ) ^ (Fin.rev u).val = (-1 : ℤ) ^ u.val := by
      rw [hrev]
      have hu : u.val + 1 ≤ L := u.isLt
      obtain ⟨m, hm⟩ := hL_odd
      have : (-1 : ℤ) ^ (L - (u.val + 1)) * (-1 : ℤ) ^ u.val = 1 := by
        rw [← pow_add, show L - (u.val + 1) + u.val = L - 1 by omega]
        have : Even (L - 1) := ⟨m, by omega⟩
        exact this.neg_one_pow
      have hsq1 : (-1 : ℤ) ^ u.val * (-1 : ℤ) ^ u.val = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1 : ℤ) ^ u.val * this - (-1 : ℤ) ^ (L - (u.val + 1)) * hsq1
    rw [harg, hχ_per, hχ_neg]
    have hnatAbs : (8 * (u.val : ℤ) + (r : ℤ)).natAbs = 8 * u.val + r := by
      have : (8 * (u.val : ℤ) + (r : ℤ)) = ((8 * u.val + r : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [hnatAbs, hpar_rev]
    have h8u : (-1 : ℤ) ^ (8 * u.val + r + 1) = -((-1 : ℤ) ^ r) := by
      rw [pow_succ, pow_add, pow_mul]
      norm_num
    rw [h8u]
    ring
  have hA0 : A 0 = 0 := by
    have h1' := hA_sym 0
    have h2' := hA_add8 0
    simp at h1' h2'
    linarith
  have hA5 : A 5 = -A 3 := by simpa using hA_sym 3
  have hA6 : A 6 = A 2 := by simpa using hA_sym 2
  have hA7 : A 7 = -A 1 := by simpa using hA_sym 1
  -- Key identity: for any shift c ∈ ℤ, ∑_{v : Fin L} (-1)^v * χ(8*v - (8*q + r) + c) = (-1)^q * A(c - r)
  have hsum_shift : ∀ (q : Fin L) (r c : ℤ),
      ∑ v : Fin L, (-1 : ℤ) ^ v.val * χ (8 * (v.val : ℤ) - (8 * (q.val : ℤ) + r) + c) =
        (-1 : ℤ) ^ q.val * A (c - r) := by
    intro q r c
    have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
    rw [← Fintype.sum_equiv (Equiv.addRight q) _ _ (fun _ => rfl)]
    dsimp [A]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (-1 : ℤ) ^ (u + q).val * χ (8 * ((u + q).val : ℤ) - (8 * (q.val : ℤ) + r) + c) =
      (-1 : ℤ) ^ q.val * ((-1 : ℤ) ^ u.val * χ (8 * (u.val : ℤ) + (c - r)))
    by_cases hlt : u.val + q.val < L
    · have hval : (u + q).val = u.val + q.val := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hval, pow_add]
      have harg : 8 * ((u.val + q.val : ℕ) : ℤ) - (8 * (q.val : ℤ) + r) + c =
          8 * (u.val : ℤ) + (c - r) := by push_cast; ring
      rw [harg]; ring
    · have hval : (u + q).val = u.val + q.val - L := by
        rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have harg : 8 * ((u + q).val : ℤ) - (8 * (q.val : ℤ) + r) + c + (p + 1 : ℤ) =
          8 * (u.val : ℤ) + (c - r) := by
        rw [hval]; omega
      have hχw : χ (8 * ((u + q).val : ℤ) - (8 * (q.val : ℤ) + r) + c) =
          -χ (8 * (u.val : ℤ) + (c - r)) := by
        have := hχ_per (8 * ((u + q).val : ℤ) - (8 * (q.val : ℤ) + r) + c)
        rw [harg] at this; linarith
      have hpar : (-1 : ℤ) ^ (u + q).val = -((-1 : ℤ) ^ u.val * (-1 : ℤ) ^ q.val) := by
        rw [hval]
        have h1' : (-1 : ℤ) ^ (u.val + q.val - L) * (-1 : ℤ) ^ L = (-1 : ℤ) ^ (u.val + q.val) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hL_odd.neg_one_pow, pow_add] at h1'
        linarith
      rw [hχw, hpar]
      ring
  -- Helper: compute (K w_c) t for w_c(s) = if s % 8 = c then (-1)^(s/8) else 0
  let wVec : Fin 8 → Fin (p + 1) → ℤ := fun c s =>
    if s.val % 8 = c.val then (-1 : ℤ) ^ (s.val / 8) else 0
  let eq8 : Fin L × Fin 8 ≃ Fin (p + 1) :=
    { toFun := fun qr => ⟨8 * qr.1.val + qr.2.val, by omega⟩
      invFun := fun s => (⟨s.val / 8, by omega⟩, ⟨s.val % 8, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        ext
        · change (8 * q.val + r.val) / 8 = q.val; omega
        · change (8 * q.val + r.val) % 8 = r.val; omega
      right_inv := fun s => by ext; change 8 * (s.val / 8) + s.val % 8 = s.val; omega }
  have hKw : ∀ (c : Fin 8) (q : Fin L) (r : Fin 8),
      ∑ s : Fin (p + 1), leg p (det2 (d (eq8 (q, r))) (d s)) * wVec c s =
        (-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val * A ((c.val : ℤ) - (r.val : ℤ)) := by
    intro c q r
    rw [← Fintype.sum_equiv eq8 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ v : Fin L,
        ∑ j : Fin 8, leg p (det2 (d (eq8 (q, r))) (d (eq8 (v, j)))) * wVec c (eq8 (v, j)) =
          (-1 : ℤ) ^ r.val * ((-1 : ℤ) ^ v.val * χ (8 * (v.val : ℤ) - (8 * (q.val : ℤ) + (r.val : ℤ)) + (c.val : ℤ))) := by
      intro v
      have hfilt : ∀ j : Fin 8,
          leg p (det2 (d (eq8 (q, r))) (d (eq8 (v, j)))) * wVec c (eq8 (v, j)) =
          if j = c then leg p (det2 (d (eq8 (q, r))) (d (eq8 (v, c)))) * (-1 : ℤ) ^ v.val else 0 := by
        intro j
        dsimp [wVec, eq8]
        have hmod : (8 * v.val + j.val) % 8 = j.val := by omega
        have hdiv : (8 * v.val + j.val) / 8 = v.val := by omega
        rw [hmod, hdiv]
        by_cases hj : j = c
        · subst hj; simp
        · have hne : j.val ≠ c.val := fun h => hj (Fin.ext h)
          rw [if_neg hj, if_neg hne, mul_zero]
      simp_rw [hfilt]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [hK_eq]
      dsimp [eq8]
      have hpar : (-1 : ℤ) ^ (8 * q.val + r.val) = (-1 : ℤ) ^ r.val := by
        rw [pow_add, pow_mul]; norm_num
      rw [hpar]
      have harg : 8 * (v.val : ℤ) + (c.val : ℤ) - (8 * (q.val : ℤ) + (r.val : ℤ)) =
          8 * (v.val : ℤ) - (8 * (q.val : ℤ) + (r.val : ℤ)) + (c.val : ℤ) := by ring
      rw [harg]
      ring
    simp_rw [hinner, ← Finset.mul_sum, hsum_shift, mul_assoc]
  have hK_inner : ∀ u v : Fin (p + 1) → ℤ,
      ∑ t : Fin (p + 1),
        (∑ s : Fin (p + 1), leg p (det2 (d t) (d s)) * u s) *
        (∑ s : Fin (p + 1), leg p (det2 (d t) (d s)) * v s) =
      (p : ℤ) * ∑ s : Fin (p + 1), u s * v s := by
    intro u v
    have h1' :
        ∑ t : Fin (p + 1),
          (∑ s₁ : Fin (p + 1), leg p (det2 (d t) (d s₁)) * u s₁) *
          (∑ s₂ : Fin (p + 1), leg p (det2 (d t) (d s₂)) * v s₂) =
        ∑ s₁ : Fin (p + 1), ∑ s₂ : Fin (p + 1),
          u s₁ * v s₂ * ∑ t : Fin (p + 1), leg p (det2 (d t) (d s₁)) * leg p (det2 (d t) (d s₂)) := by
      simp_rw [Finset.sum_mul_sum]
      calc
        ∑ t, ∑ s₁, ∑ s₂, (leg p (det2 (d t) (d s₁)) * u s₁) * (leg p (det2 (d t) (d s₂)) * v s₂)
            = ∑ s₁, ∑ t, ∑ s₂, (leg p (det2 (d t) (d s₁)) * u s₁) * (leg p (det2 (d t) (d s₂)) * v s₂) :=
              Finset.sum_comm
        _ = ∑ s₁, ∑ s₂, ∑ t, (leg p (det2 (d t) (d s₁)) * u s₁) * (leg p (det2 (d t) (d s₂)) * v s₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ s₁, ∑ s₂, u s₁ * v s₂ * ∑ t, leg p (det2 (d t) (d s₁)) * leg p (det2 (d t) (d s₂)) := by
              refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
    rw [h1']
    have hskew : ∀ t s : Fin (p + 1), leg p (det2 (d t) (d s)) = -leg p (det2 (d s) (d t)) := by
      intro t s
      have hdet_skew : det2 (d t) (d s) = -det2 (d s) (d t) := by dsimp [det2]; ring
      rw [hdet_skew, hodd]
    have horth_col : ∀ s₁ s₂ : Fin (p + 1),
        ∑ t : Fin (p + 1), leg p (det2 (d t) (d s₁)) * leg p (det2 (d t) (d s₂)) =
          if s₁ = s₂ then (p : ℤ) else 0 := by
      intro s₁ s₂
      have heq : ∀ t, leg p (det2 (d t) (d s₁)) * leg p (det2 (d t) (d s₂)) =
          leg p (det2 (d s₁) (d t)) * leg p (det2 (d s₂) (d t)) := fun t => by
        rw [hskew t s₁, hskew t s₂]; ring
      simp_rw [heq]
      exact proj_line_orth hp3 d hd_ne hd_det s₁ s₂
    simp_rw [horth_col]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    have hite : ∀ s₂, u s₁ * v s₂ * (if s₁ = s₂ then (p : ℤ) else 0) =
        if s₂ = s₁ then (p : ℤ) * (u s₁ * v s₂) else 0 := fun s₂ => by
      by_cases h : s₂ = s₁
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]
    simp_rw [hite]
    rw [Finset.sum_ite_eq']
    simp
  have hA_neg_eval : ∀ k : ℕ, k ≤ 7 → A (-(k : ℤ)) = -A (8 - (k : ℤ)) := fun k _ => by
    have := hA_sub8 (8 - (k : ℤ))
    have heq : (8 - (k : ℤ)) - 8 = -(k : ℤ) := by ring
    rw [heq] at this; exact this
  have hm1 : A (-1) = A 1 := by
    have := hA_neg_eval 1 (by decide); norm_num at this; rw [hA7] at this; linarith
  have hm2 : A (-2) = -A 2 := by
    have := hA_neg_eval 2 (by decide); norm_num at this; rw [hA6] at this; linarith
  have hm3 : A (-3) = A 3 := by
    have := hA_neg_eval 3 (by decide); norm_num at this; rw [hA5] at this; linarith
  have hm4 : A (-4) = -A 4 := by
    have := hA_neg_eval 4 (by decide); norm_num at this; linarith
  have hm5 : A (-5) = -A 3 := by
    have := hA_neg_eval 5 (by decide); norm_num at this; linarith
  have hm6 : A (-6) = -A 2 := by
    have := hA_neg_eval 6 (by decide); norm_num at this; linarith
  have hm7 : A (-7) = -A 1 := by
    have := hA_neg_eval 7 (by decide); norm_num at this; linarith
  have hAnorm : A 4 ^ 2 + 2 * (A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2) = (p : ℤ) := by
    have h00 := hK_inner (wVec 0) (wVec 0)
    have hrhs : ∑ s : Fin (p + 1), wVec 0 s * wVec 0 s = (L : ℤ) := by
      rw [← Fintype.sum_equiv eq8 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hin : ∀ v : Fin L, ∑ j : Fin 8, wVec 0 (eq8 (v, j)) * wVec 0 (eq8 (v, j)) = 1 := by
        intro v
        have hf : ∀ j : Fin 8, wVec 0 (eq8 (v, j)) * wVec 0 (eq8 (v, j)) = if j = 0 then 1 else 0 := by
          intro j; dsimp [wVec, eq8]
          have hmod : (8 * v.val + j.val) % 8 = j.val := by omega
          rw [hmod]
          by_cases hj : j = 0
          · subst hj; simp [← mul_pow]
          · have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
            rw [if_neg hj, if_neg hne, mul_zero]
        simp_rw [hf]; rw [Finset.sum_ite_eq']; simp
      simp [hin]
    have hlhs :
        ∑ t : Fin (p + 1),
          (∑ s, leg p (det2 (d t) (d s)) * wVec 0 s) * (∑ s, leg p (det2 (d t) (d s)) * wVec 0 s) =
        (L : ℤ) * (A 4 ^ 2 + 2 * (A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2)) := by
      rw [← Fintype.sum_equiv eq8 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hin : ∀ q : Fin L,
          ∑ r : Fin 8,
            (∑ s, leg p (det2 (d (eq8 (q, r))) (d s)) * wVec 0 s) *
            (∑ s, leg p (det2 (d (eq8 (q, r))) (d s)) * wVec 0 s) =
          A 4 ^ 2 + 2 * (A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2) := by
        intro q
        simp_rw [hKw 0 q]
        have hsq1 : ∀ r : Fin 8,
            ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val * A ((0 : Fin 8).val - (r.val : ℤ))) *
            ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val * A ((0 : Fin 8).val - (r.val : ℤ))) =
            A (-(r.val : ℤ)) ^ 2 := by
          intro r
          have h1' : ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val) ^ 2 = 1 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; norm_num
          have h2' : ((0 : Fin 8).val : ℤ) - (r.val : ℤ) = -(r.val : ℤ) := by simp
          rw [h2']
          linear_combination A (-(r.val : ℤ)) ^ 2 * h1'
        simp_rw [hsq1]
        rw [Fin.sum_univ_eight]
        change A (-0) ^ 2 + A (-1) ^ 2 + A (-2) ^ 2 + A (-3) ^ 2 +
            A (-4) ^ 2 + A (-5) ^ 2 + A (-6) ^ 2 + A (-7) ^ 2 = _
        rw [neg_zero, hA0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
        ring
      simp [hin]
    rw [hlhs, hrhs] at h00
    exact mul_left_cancel₀ (by omega : (L : ℤ) ≠ 0) (by linarith)
  have hAorth : 2 * A 2 * A 4 + A 1 ^ 2 + 2 * A 1 * A 3 - A 3 ^ 2 = 0 := by
    have h02 := hK_inner (wVec 0) (wVec 2)
    have hrhs : ∑ s : Fin (p + 1), wVec 0 s * wVec 2 s = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      dsimp [wVec]
      by_cases h : s.val % 8 = 0
      · rw [if_pos h, if_neg (by omega), mul_zero]
      · rw [if_neg h, zero_mul]
    have hlhs :
        ∑ t : Fin (p + 1),
          (∑ s, leg p (det2 (d t) (d s)) * wVec 0 s) * (∑ s, leg p (det2 (d t) (d s)) * wVec 2 s) =
        (L : ℤ) * (2 * A 2 * A 4 + A 1 ^ 2 + 2 * A 1 * A 3 - A 3 ^ 2) := by
      rw [← Fintype.sum_equiv eq8 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hin : ∀ q : Fin L,
          ∑ r : Fin 8,
            (∑ s, leg p (det2 (d (eq8 (q, r))) (d s)) * wVec 0 s) *
            (∑ s, leg p (det2 (d (eq8 (q, r))) (d s)) * wVec 2 s) =
          2 * A 2 * A 4 + A 1 ^ 2 + 2 * A 1 * A 3 - A 3 ^ 2 := by
        intro q
        simp_rw [hKw 0 q, hKw 2 q]
        have hpr : ∀ r : Fin 8,
            ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val * A ((0 : Fin 8).val - (r.val : ℤ))) *
            ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val * A ((2 : Fin 8).val - (r.val : ℤ))) =
            A (-(r.val : ℤ)) * A (2 - (r.val : ℤ)) := by
          intro r
          have h1' : ((-1 : ℤ) ^ r.val * (-1 : ℤ) ^ q.val) ^ 2 = 1 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; norm_num
          have h0v : ((0 : Fin 8).val : ℤ) - (r.val : ℤ) = -(r.val : ℤ) := by simp
          have h2v : ((2 : Fin 8).val : ℤ) - (r.val : ℤ) = 2 - (r.val : ℤ) := by simp
          rw [h0v, h2v]
          linear_combination (A (-(r.val : ℤ)) * A (2 - (r.val : ℤ))) * h1'
        simp_rw [hpr]
        rw [Fin.sum_univ_eight]
        change A (-0) * A (2 - 0) + A (-1) * A (2 - 1) + A (-2) * A (2 - 2) + A (-3) * A (2 - 3) +
            A (-4) * A (2 - 4) + A (-5) * A (2 - 5) + A (-6) * A (2 - 6) + A (-7) * A (2 - 7) = _
        norm_num
        rw [hA0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
        ring
      simp [hin]
      ring
    rw [hlhs, hrhs, mul_zero] at h02
    have hL0 : (L : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h02).resolve_left hL0
  exact ⟨d, χ, A, hd_ne, hd_det, hK_eq, hA0, hA5, hA6, hA7, hm1, hA_sub8, hsum_shift, hAnorm, hAorth⟩

private theorem octic_build_k2 (p : ℕ) (hp16 : p % 16 = 7)
    (d : Fin (p + 1) → ZMod p × ZMod p) (χ A : ℤ → ℤ)
    (hK_eq : ∀ t s : Fin (p + 1), leg p (det2 (d t) (d s)) = (-1 : ℤ) ^ t.val * χ ((s.val : ℤ) - (t.val : ℤ)))
    (hA_sub8 : ∀ r : ℤ, A (r - 8) = -A r)
    (hsum_shift : ∀ (q : Fin ((p + 1) / 8)) (r c : ℤ),
      ∑ v : Fin ((p + 1) / 8),
          (-1 : ℤ) ^ v.val * χ (8 * (v.val : ℤ) - (8 * (q.val : ℤ) + r) + c) =
        (-1 : ℤ) ^ q.val * A (c - r))
    (v0 v1 : Fin 4 → ℤ)
    (hv0 : ∀ i, v0 i = -1 ∨ v0 i = 0 ∨ v0 i = 1)
    (hv1 : ∀ i, v1 i = -1 ∨ v1 i = 0 ∨ v1 i = 1)
    (hodd_wt : Odd ((Finset.univ.filter fun i : Fin 4 => v0 i ≠ 0).card +
         (Finset.univ.filter fun i : Fin 4 => v1 i ≠ 0).card))
    (hkx0 : ∑ i : Fin 4, (∑ r : Fin 4, A (2 * (r.val : ℤ)) * rhoPow r.val v0 i +
        ∑ r : Fin 4, A (2 * (r.val : ℤ) + 1) * rhoPow r.val v1 i) ^ 2 =
      (p : ℤ) * ∑ i : Fin 4, (v0 i) ^ 2)
    (hkx1 : ∑ i : Fin 4, (∑ r : Fin 4, A (2 * (r.val : ℤ) - 1) * rhoPow r.val v0 i +
        ∑ r : Fin 4, A (2 * (r.val : ℤ)) * rhoPow r.val v1 i) ^ 2 =
      (p : ℤ) * ∑ i : Fin 4, (v1 i) ^ 2) :
    ∃ X : Fin (p + 1) → Fin 4 → ℤ,
      (∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1) ∧
      (∀ i : Fin 4, Odd (Finset.univ.filter (fun t : Fin (p + 1) => X t i ≠ 0)).card) ∧
      (∀ t : Fin (p + 1),
        ∑ i : Fin 4, (∑ s : Fin (p + 1), leg p (det2 (d t) (d s)) * X s i) ^ 2 =
          (p : ℤ) * ∑ i : Fin 4, (X t i) ^ 2) := by
  let L : ℕ := (p + 1) / 8
  have hL_odd : Odd L := ⟨p / 16, by omega⟩
  let X : Fin (p + 1) → Fin 4 → ℤ := fun t =>
    rhoPow (t.val / 2) (if t.val % 2 = 0 then v0 else v1)
  let eq24 : Fin L × Fin 4 × Fin 2 ≃ Fin (p + 1) :=
    { toFun := fun qrb => ⟨8 * qrb.1.val + 2 * qrb.2.1.val + qrb.2.2.val, by omega⟩
      invFun := fun t =>
        (⟨t.val / 8, by omega⟩, ⟨(t.val % 8) / 2, by omega⟩, ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r, b⟩ => by
        ext
        · change (8 * q.val + 2 * r.val + b.val) / 8 = q.val; omega
        · change ((8 * q.val + 2 * r.val + b.val) % 8) / 2 = r.val; omega
        · change (8 * q.val + 2 * r.val + b.val) % 2 = b.val; omega
      right_inv := fun t => by
        ext; change 8 * (t.val / 8) + 2 * ((t.val % 8) / 2) + t.val % 2 = t.val; omega }
  have hpow4 : ∀ (k : ℕ) (v : Fin 4 → ℤ), rhoPow (4 * k) v = fun j => (-1 : ℤ) ^ k * v j := by
    intro k v
    induction k with
    | zero => funext j; simp [rhoPow]
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, rhoPow_add, rhoPow_four, ih]
      funext j; rw [pow_succ]; ring
  have hX_eq24 : ∀ (v : Fin L) (u : Fin 4) (c : Fin 2) (i : Fin 4),
      X (eq24 (v, (u, c))) i =
        (-1 : ℤ) ^ v.val * rhoPow u.val (if c = 0 then v0 else v1) i := by
    intro v u c i
    dsimp [X, eq24]
    have hd : (8 * v.val + 2 * u.val + c.val) / 2 = 4 * v.val + u.val := by omega
    have hm : (8 * v.val + 2 * u.val + c.val) % 2 = c.val := by omega
    rw [hd, hm, rhoPow_add, hpow4]
    fin_cases c <;> simp
  refine ⟨X, ?_, ?_, ?_⟩
  · intro t i
    dsimp [X]
    split_ifs
    · exact rhoPow_val _ v0 hv0 i
    · exact rhoPow_val _ v1 hv1 i
  · intro i
    have hcard :
        (Finset.univ.filter fun t : Fin (p + 1) => X t i ≠ 0).card =
        L * ((Finset.univ.filter fun j : Fin 4 => v0 j ≠ 0).card +
             (Finset.univ.filter fun j : Fin 4 => v1 j ≠ 0).card) := by
      have hsum1 :
          (Finset.univ.filter fun t : Fin (p + 1) => X t i ≠ 0).card =
            ∑ t : Fin (p + 1), if X t i ≠ 0 then 1 else 0 := Finset.card_filter _ _
      rw [hsum1, ← Fintype.sum_equiv eq24 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hcycle : ∀ (v : Fin 4 → ℤ),
          ∑ r : Fin 4, (if rhoPow r.val v i ≠ 0 then (1 : ℕ) else 0) =
            (Finset.univ.filter fun j : Fin 4 => v j ≠ 0).card := by
        intro v
        rw [Finset.card_filter]
        fin_cases i <;>
          (simp only [Fin.sum_univ_four, rhoPow, rho, Fin.isValue];
           by_cases h0 : v 0 = 0 <;> by_cases h1 : v 1 = 0 <;>
           by_cases h2 : v 2 = 0 <;> by_cases h3 : v 3 = 0 <;>
           simp [h0, h1, h2, h3])
      have hq_val : ∀ q : Fin L,
          ∑ rb : Fin 4 × Fin 2, (if X (eq24 (q, rb)) i ≠ 0 then (1 : ℕ) else 0) =
            (Finset.univ.filter fun j : Fin 4 => v0 j ≠ 0).card +
            (Finset.univ.filter fun j : Fin 4 => v1 j ≠ 0).card := by
        intro q
        rw [Fintype.sum_prod_type]
        have hpair : ∀ r : Fin 4,
            ∑ b : Fin 2, (if X (eq24 (q, (r, b))) i ≠ 0 then (1 : ℕ) else 0) =
              (if rhoPow r.val v0 i ≠ 0 then 1 else 0) +
              (if rhoPow r.val v1 i ≠ 0 then 1 else 0) := by
          intro r
          rw [Fin.sum_univ_two]
          have hne1 : (-1 : ℤ) ^ q.val ≠ 0 := pow_ne_zero _ (by decide)
          have hb0 : X (eq24 (q, (r, 0))) i ≠ 0 ↔ rhoPow r.val v0 i ≠ 0 := by
            rw [hX_eq24]; simp [hne1]
          have hb1 : X (eq24 (q, (r, 1))) i ≠ 0 ↔ rhoPow r.val v1 i ≠ 0 := by
            rw [hX_eq24]; simp [hne1]
          simp only [hb0, hb1]
        simp_rw [hpair, Finset.sum_add_distrib, hcycle]
      rw [Finset.sum_congr rfl fun q _ => hq_val q]
      simp
    rw [hcard]
    exact hL_odd.mul hodd_wt
  · have hrot_sum : ∀ (r : Fin 4) (d0 : ℤ) (w : Fin 4 → ℤ) (i : Fin 4),
        ∑ u : Fin 4, A (2 * (u.val : ℤ) - 2 * (r.val : ℤ) + d0) * rhoPow u.val w i =
          rhoPow r.val (fun j => ∑ u : Fin 4, A (2 * (u.val : ℤ) + d0) * rhoPow u.val w j) i := by
      intro r d0 w i
      rw [← Fintype.sum_equiv (Equiv.addRight r) _ _ (fun _ => rfl)]
      have hterm : ∀ u : Fin 4,
          A (2 * ((u + r).val : ℤ) - 2 * (r.val : ℤ) + d0) * rhoPow (u + r).val w i =
            A (2 * (u.val : ℤ) + d0) * rhoPow r.val (rhoPow u.val w) i := by
        intro u
        by_cases hlt : u.val + r.val < 4
        · have hv : (u + r).val = u.val + r.val := by
            rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
          rw [hv, add_comm u.val r.val, rhoPow_add]
          congr 2; push_cast; ring
        · have hv : (u + r).val = u.val + r.val - 4 := by
            rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have harg : 2 * ((u + r).val : ℤ) - 2 * (r.val : ℤ) + d0 =
              (2 * (u.val : ℤ) + d0) - 8 := by
            rw [hv]; omega
          have hrho : rhoPow (u + r).val w i = -rhoPow r.val (rhoPow u.val w) i := by
            have h1' : rhoPow r.val (rhoPow u.val w) = rhoPow 4 (rhoPow (u + r).val w) := by
              rw [← rhoPow_add, ← rhoPow_add]
              congr 1; rw [hv]; omega
            rw [rhoPow_four] at h1'
            have h2' := congrFun h1' i
            linarith
          rw [harg, hA_sub8, hrho]
          ring
      change ∑ u : Fin 4, A (2 * ((u + r).val : ℤ) - 2 * (r.val : ℤ) + d0) * rhoPow (u + r).val w i = _
      simp_rw [hterm]
      exact congrFun (rhoPow_linear_sum Finset.univ
        (fun u : Fin 4 => A (2 * (u.val : ℤ) + d0))
        (fun u : Fin 4 => rhoPow u.val w) r.val) i
    have hKX_eq24 : ∀ (q : Fin L) (r : Fin 4) (b : Fin 2) (i : Fin 4),
        ∑ s : Fin (p + 1), leg p (det2 (d (eq24 (q, (r, b)))) (d s)) * X s i =
          (-1 : ℤ) ^ b.val * (-1 : ℤ) ^ q.val *
            rhoPow r.val (fun j =>
              ∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 j +
              ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 j) i := by
      intro q r b i
      rw [← Fintype.sum_equiv eq24 _ _ (fun _ => rfl), Fintype.sum_prod_type,
        Finset.sum_comm, Fintype.sum_prod_type]
      have hinner : ∀ (u : Fin 4) (c : Fin 2),
          ∑ v : Fin L, leg p (det2 (d (eq24 (q, (r, b)))) (d (eq24 (v, (u, c))))) *
              X (eq24 (v, (u, c))) i =
            (-1 : ℤ) ^ b.val * (-1 : ℤ) ^ q.val *
              (A (2 * (u.val : ℤ) - 2 * (r.val : ℤ) + ((c.val : ℤ) - (b.val : ℤ))) *
                rhoPow u.val (if c = 0 then v0 else v1) i) := by
        intro u c
        have hterm : ∀ v : Fin L,
            leg p (det2 (d (eq24 (q, (r, b)))) (d (eq24 (v, (u, c))))) *
                X (eq24 (v, (u, c))) i =
              ((-1 : ℤ) ^ b.val * rhoPow u.val (if c = 0 then v0 else v1) i) *
                ((-1 : ℤ) ^ v.val *
                  χ (8 * (v.val : ℤ) - (8 * (q.val : ℤ) + (2 * (r.val : ℤ) + (b.val : ℤ))) +
                    (2 * (u.val : ℤ) + (c.val : ℤ)))) := by
          intro v
          rw [hK_eq, hX_eq24]
          dsimp [eq24]
          have hpar : (-1 : ℤ) ^ (8 * q.val + 2 * r.val + b.val) = (-1 : ℤ) ^ b.val := by
            have hev : Even (8 * q.val + 2 * r.val) := ⟨4 * q.val + r.val, by omega⟩
            rw [pow_add, hev.neg_one_pow, one_mul]
          have harg : 8 * (v.val : ℤ) + 2 * (u.val : ℤ) + (c.val : ℤ) -
              (8 * (q.val : ℤ) + 2 * (r.val : ℤ) + (b.val : ℤ)) =
              8 * (v.val : ℤ) - (8 * (q.val : ℤ) + (2 * (r.val : ℤ) + (b.val : ℤ))) +
                (2 * (u.val : ℤ) + (c.val : ℤ)) := by ring
          rw [hpar, harg]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [show ∑ v : Fin L, (-1 : ℤ) ^ v.val *
            χ (8 * (v.val : ℤ) - (8 * (q.val : ℤ) + (2 * (r.val : ℤ) + (b.val : ℤ))) +
              (2 * (u.val : ℤ) + (c.val : ℤ))) =
            (-1 : ℤ) ^ q.val * A ((2 * (u.val : ℤ) + (c.val : ℤ)) - (2 * (r.val : ℤ) + (b.val : ℤ)))
          from hsum_shift q (2 * (r.val : ℤ) + (b.val : ℤ)) (2 * (u.val : ℤ) + (c.val : ℤ))]
        have harg2 : 2 * (u.val : ℤ) + (c.val : ℤ) - (2 * (r.val : ℤ) + (b.val : ℤ)) =
            2 * (u.val : ℤ) - 2 * (r.val : ℤ) + ((c.val : ℤ) - (b.val : ℤ)) := by ring
        rw [harg2]
        ring
      simp_rw [hinner, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_sub]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      rw [hrot_sum r (-(b.val : ℤ)) v0 i, hrot_sum r (1 - (b.val : ℤ)) v1 i]
      have hadd_v := congrFun (rhoPow_add_vec r.val
        (fun j => ∑ u : Fin 4, A (2 * (u.val : ℤ) + -(b.val : ℤ)) * rhoPow u.val v0 j)
        (fun j => ∑ u : Fin 4, A (2 * (u.val : ℤ) + (1 - (b.val : ℤ))) * rhoPow u.val v1 j)) i
      rw [← hadd_v]
      have hfun :
          (fun j =>
            (∑ u : Fin 4, A (2 * (u.val : ℤ) + -(b.val : ℤ)) * rhoPow u.val v0 j) +
            (∑ u : Fin 4, A (2 * (u.val : ℤ) + (1 - (b.val : ℤ))) * rhoPow u.val v1 j)) =
          (fun j =>
            ∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 j +
            ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 j) := by
        funext j
        have hs1 : ∑ u : Fin 4, A (2 * (u.val : ℤ) + -(b.val : ℤ)) * rhoPow u.val v0 j =
            ∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 j :=
          Finset.sum_congr rfl fun u _ => by
            rw [show (2 * (u.val : ℤ) + -(b.val : ℤ)) = 2 * (u.val : ℤ) - (b.val : ℤ) by ring]
        have hs2 : ∑ u : Fin 4, A (2 * (u.val : ℤ) + (1 - (b.val : ℤ))) * rhoPow u.val v1 j =
            ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 j :=
          Finset.sum_congr rfl fun u _ => by
            rw [show (2 * (u.val : ℤ) + (1 - (b.val : ℤ))) = 2 * (u.val : ℤ) + 1 - (b.val : ℤ) by ring]
        rw [hs1, hs2]
      rw [hfun]
    intro t
    have ht : t = eq24 (eq24.symm t) := (eq24.apply_symm_apply t).symm
    rcases hqrb : eq24.symm t with ⟨q, r, b⟩
    rw [hqrb] at ht
    rw [ht]
    simp_rw [hKX_eq24, hX_eq24]
    have hsq_bq : ((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ q.val) ^ 2 = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]; norm_num
    have hsq_q : ((-1 : ℤ) ^ q.val) ^ 2 = 1 := by
      rw [← pow_mul]; norm_num
    have hlhs :
        ∑ i : Fin 4,
          ((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ q.val *
            rhoPow r.val (fun j =>
              ∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 j +
              ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 j) i) ^ 2 =
        ∑ i : Fin 4,
          (∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 i +
           ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 i) ^ 2 := by
      have h1' : ∀ i : Fin 4,
          ((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ q.val *
            rhoPow r.val (fun j =>
              ∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 j +
              ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 j) i) ^ 2 =
          (rhoPow r.val (fun j =>
              ∑ u : Fin 4, A (2 * (u.val : ℤ) - (b.val : ℤ)) * rhoPow u.val v0 j +
              ∑ u : Fin 4, A (2 * (u.val : ℤ) + 1 - (b.val : ℤ)) * rhoPow u.val v1 j) i) ^ 2 := by
        intro i; rw [mul_pow, hsq_bq, one_mul]
      simp_rw [h1']
      exact rhoPow_sq_sum r.val _
    have hrhs :
        ∑ i : Fin 4,
          ((-1 : ℤ) ^ q.val * rhoPow r.val (if b = 0 then v0 else v1) i) ^ 2 =
        ∑ i : Fin 4, ((if b = 0 then v0 else v1) i) ^ 2 := by
      have h1' : ∀ i : Fin 4,
          ((-1 : ℤ) ^ q.val * rhoPow r.val (if b = 0 then v0 else v1) i) ^ 2 =
          (rhoPow r.val (if b = 0 then v0 else v1) i) ^ 2 := by
        intro i; rw [mul_pow, hsq_q, one_mul]
      simp_rw [h1']
      exact rhoPow_sq_sum r.val _
    rw [hlhs, hrhs]
    fin_cases b
    · simpa using hkx0
    · simp only [Fin.isValue, Nat.cast_one, add_sub_cancel_right]
      exact hkx1

/-- Main constructive theorem for a prime `p ≡ 7 mod 16`: extracts the octic sums `A₁..A₄`
satisfying `A₄² + 2(A₁² + A₂² + A₃²) = p` and `2 A₂ A₄ + A₁² + 2 A₁ A₃ - A₃² = 0`,
and converts any of the 6 linear/factored relations into a valid `ProjGS3Mod4` family `(d, X)`. -/
private theorem exists_octic_tuple_and_builder (p : ℕ) [Fact p.Prime] (hp16 : p % 16 = 7) :
    ∃ (d : Fin (p + 1) → ZMod p × ZMod p) (A1 A2 A3 A4 : ℤ),
      (∀ t, d t ≠ 0) ∧
      (∀ t s, det2 (d t) (d s) = 0 ↔ t = s) ∧
      (A4 ^ 2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) = (p : ℤ)) ∧
      (2 * A2 * A4 + A1 ^ 2 + 2 * A1 * A3 - A3 ^ 2 = 0) ∧
      ((A1 = A3 ∨ A1 = -A3 ∨
        (A3 + A4) * (A1 + 2 * A2 - A3) = 0 ∨
        (A3 - A4) * (A1 - 2 * A2 - A3) = 0 ∨
        (A1 - A4) * (A1 - 2 * A2 + A3) = 0 ∨
        (A1 + A4) * (A1 + 2 * A2 + A3) = 0) →
        ∃ X : Fin (p + 1) → Fin 4 → ℤ,
          (∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1) ∧
          (∀ i : Fin 4, Odd (Finset.univ.filter (fun t : Fin (p + 1) => X t i ≠ 0)).card) ∧
          (∀ t : Fin (p + 1),
            ∑ i : Fin 4, (∑ s : Fin (p + 1), leg p (det2 (d t) (d s)) * X s i) ^ 2 =
              (p : ℤ) * ∑ i : Fin 4, (X t i) ^ 2)) := by
  obtain ⟨d, χ, A, hd_ne, hd_det, hK_eq, hA0, hA5, hA6, hA7, hAm1, hA_sub8, hsum_shift,
    hAnorm, hAorth⟩ := exists_octic_sums p hp16
  have hv3 : ((3 : Fin 4).val : ℤ) = 3 := by decide
  refine ⟨d, A 1, A 2, A 3, A 4, hd_ne, hd_det, hAnorm, hAorth, ?_⟩
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · -- Pattern 1: A 1 = A 3
    refine octic_build_k2 p hp16 d χ A hK_eq hA_sub8 hsum_shift
      (mkVec (-1) 0 0 (-1)) (mkVec 0 (-1) 1 (-1))
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      ⟨2, by decide⟩ ?_ ?_
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hA7]
      linear_combination 2 * hAnorm - 2 * hAorth - 4 * A 3 * h1
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hAm1]
      linear_combination 3 * hAnorm - 4 * hAorth + 4 * A 3 * h1
  · -- Pattern 2: A 1 = -A 3
    refine octic_build_k2 p hp16 d χ A hK_eq hA_sub8 hsum_shift
      (mkVec (-1) (-1) (-1) 0) (mkVec 0 (-1) (-1) 0)
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      ⟨2, by decide⟩ ?_ ?_
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hA7]
      linear_combination 3 * hAnorm + 4 * hAorth - 4 * A 1 * h2
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hAm1]
      linear_combination 2 * hAnorm + 2 * hAorth + 4 * A 1 * h2
  · -- Pattern 3: (A 3 + A 4) * (A 1 + 2 * A 2 - A 3) = 0
    refine octic_build_k2 p hp16 d χ A hK_eq hA_sub8 hsum_shift
      (mkVec (-1) (-1) 0 (-1)) (mkVec 0 0 1 (-1))
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      ⟨2, by decide⟩ ?_ ?_
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hA7]
      linear_combination 3 * hAnorm - 4 * hAorth + 4 * h3
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hAm1]
      linear_combination 2 * hAnorm + 2 * hAorth - 4 * h3
  · -- Pattern 4: (A 3 - A 4) * (A 1 - 2 * A 2 - A 3) = 0
    refine octic_build_k2 p hp16 d χ A hK_eq hA_sub8 hsum_shift
      (mkVec (-1) (-1) 0 (-1)) (mkVec 0 0 (-1) 1)
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      ⟨2, by decide⟩ ?_ ?_
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hA7]
      linear_combination 3 * hAnorm - 4 * hAorth + 4 * h4
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hAm1]
      linear_combination 2 * hAnorm + 2 * hAorth - 4 * h4
  · -- Pattern 5: (A 1 - A 4) * (A 1 - 2 * A 2 + A 3) = 0
    refine octic_build_k2 p hp16 d χ A hK_eq hA_sub8 hsum_shift
      (mkVec (-1) (-1) 0 (-1)) (mkVec 1 1 0 0)
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      ⟨2, by decide⟩ ?_ ?_
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hA7]
      linear_combination 3 * hAnorm + 4 * hAorth - 4 * h5
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hAm1]
      linear_combination 2 * hAnorm - 2 * hAorth + 4 * h5
  · -- Pattern 6: (A 1 + A 4) * (A 1 + 2 * A 2 + A 3) = 0
    refine octic_build_k2 p hp16 d χ A hK_eq hA_sub8 hsum_shift
      (mkVec (-1) (-1) 0 (-1)) (mkVec (-1) (-1) 0 0)
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      ⟨2, by decide⟩ ?_ ?_
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hA7]
      linear_combination 3 * hAnorm + 4 * hAorth - 4 * h6
    · simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, rhoPow, rho, mkVec]
      norm_num; rw [hA0, hA5, hA6, hAm1]
      linear_combination 2 * hAnorm - 2 * hAorth + 4 * h6

/-! ### Section 4: Three binary quartic prime families (`p ≡ 7 mod 16`) -/

private lemma odd_sq_mod8 {x : ℤ} (hx : x % 2 ≠ 0) : ∃ m : ℤ, x ^ 2 = 8 * m + 1 := by
  have h1 : x = 2 * (x / 2) + 1 := by omega
  set a := x / 2
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (2 * k + 1), ?_⟩
    rw [h1, hk]; ring
  · refine ⟨(k + 1) * (2 * k + 1), ?_⟩
    rw [h1, hk]; ring

/-- Main theorem: any prime `p ≡ 7 (mod 8)` represented by any of the three binary quartic forms
1. `p = 2 u⁴ + 4 u² v² + v⁴`,
2. `p = 14 u⁴ + 8 u³ v + v⁴`,
3. `2 p = 7 u⁴ + 4 u³ v + 6 u² v² - 4 u v³ + v⁴`,
satisfies `p ≡ 7 (mod 16)` and admits a valid `ProjGS3Mod4` datum `(d, X)` (hence a regular
Hadamard matrix of order `4 p²`). -/
theorem exists_proj_gs_of_quartic (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7)
    (hq : ∃ u v : ℤ,
      (p : ℤ) = 2 * u ^ 4 + 4 * u ^ 2 * v ^ 2 + v ^ 4 ∨
      (p : ℤ) = 14 * u ^ 4 + 8 * u ^ 3 * v + v ^ 4 ∨
      2 * (p : ℤ) = 7 * u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4) :
    ∃ (d : Fin (p + 1) → ZMod p × ZMod p) (X : Fin (p + 1) → Fin 4 → ℤ),
      (∀ t, d t ≠ 0) ∧
      (∀ t s, det2 (d t) (d s) = 0 ↔ t = s) ∧
      (∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1) ∧
      (∀ i : Fin 4, Odd (Finset.univ.filter (fun t : Fin (p + 1) => X t i ≠ 0)).card) ∧
      (∀ t : Fin (p + 1),
        ∑ i : Fin 4, (∑ s : Fin (p + 1), leg p (det2 (d t) (d s)) * X s i) ^ 2 =
          (p : ℤ) * ∑ i : Fin 4, (X t i) ^ 2) := by
  rcases hq with ⟨u, v, hf1 | hf2 | hf3⟩
  · -- Family 1: p = 2 u⁴ + 4 u² v² + v⁴
    have hv_odd : v % 2 ≠ 0 := by
      intro hv0
      set b := v / 2
      have hv2 : v = 2 * b := by omega
      have hp2 : (p : ℤ) = 2 * (u ^ 4 + 2 * u ^ 2 * v ^ 2 + 8 * b ^ 4) := by
        rw [hf1, hv2]; ring
      omega
    obtain ⟨n, hn⟩ := odd_sq_mod8 hv_odd
    have hu_odd : u % 2 ≠ 0 := by
      intro hu0
      set a := u / 2
      have hu2 : u = 2 * a := by omega
      have hp_mod8 : (p : ℤ) = 8 * (4 * a ^ 4 + 2 * a ^ 2 * v ^ 2 + 8 * n ^ 2 + 2 * n) + 1 := by
        have h1' : v ^ 4 = (8 * n + 1) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hn]
        have h2' : u ^ 2 = 4 * a ^ 2 := by rw [hu2]; ring
        have h3' : u ^ 4 = 16 * a ^ 4 := by rw [hu2]; ring
        linear_combination hf1 + 2 * h3' + 4 * v ^ 2 * h2' + h1'
      omega
    obtain ⟨m, hm⟩ := odd_sq_mod8 hu_odd
    have hp16 : p % 16 = 7 := by
      have hp_mod16 : (p : ℤ) =
          16 * (8 * m ^ 2 + 4 * m + 16 * m * n + 4 * n ^ 2 + 3 * n) + 7 := by
        have hu4 : u ^ 4 = (8 * m + 1) ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hm]
        have hv4 : v ^ 4 = (8 * n + 1) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hn]
        linear_combination hf1 + 2 * hu4 + 4 * v ^ 2 * hm + 4 * (8 * m + 1) * hn + hv4
      omega
    obtain ⟨d, A1, A2, A3, A4, hd_ne, hd_det, hAnorm, hAorth, hbuild⟩ :=
      exists_octic_tuple_and_builder p hp16
    let α : OK := ⟨A4, A2, A1, A3⟩
    let β : OK := ⟨-v ^ 2, u ^ 2, u * v, u * v⟩
    have hα : mulOK α (conjOK α) = ⟨p, 0, 0, 0⟩ := by
      rw [mulOK_conjOK]
      refine OK.ext ?_ ?_ rfl rfl
      · dsimp [α]; linear_combination hAnorm
      · dsimp [α]; exact hAorth
    have hβ : mulOK β (conjOK β) = ⟨p, 0, 0, 0⟩ := by
      rw [mulOK_conjOK]
      refine OK.ext ?_ ?_ rfl rfl
      · dsimp [β]; linear_combination -hf1
      · dsimp [β]; ring
    have horb := ok_unique_orbit hp16 α β hα hβ
    have hcond : A1 = A3 ∨ A1 = -A3 := by
      rcases horb with h | h | h | h | h | h | h | h <;>
        simp only [α, β, negOK, sigOK, OK.mk.injEq] at h
      · left; linarith
      · left; linarith
      · right; linarith
      · right; linarith
      · left; linarith
      · left; linarith
      · right; linarith
      · right; linarith
    obtain ⟨X, hXv, hXo, hKX⟩ := hbuild (by rcases hcond with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    exact ⟨d, X, hd_ne, hd_det, hXv, hXo, hKX⟩
  · -- Family 2: p = 14 u⁴ + 8 u³ v + v⁴
    have hv_odd : v % 2 ≠ 0 := by
      intro hv0
      set b := v / 2
      have hv2 : v = 2 * b := by omega
      have hp2 : (p : ℤ) = 2 * (7 * u ^ 4 + 4 * u ^ 3 * v + 8 * b ^ 4) := by
        rw [hf2, hv2]; ring
      omega
    obtain ⟨n, hn⟩ := odd_sq_mod8 hv_odd
    have hu_odd : u % 2 ≠ 0 := by
      intro hu0
      set a := u / 2
      have hu2 : u = 2 * a := by omega
      have hp_mod8 : (p : ℤ) = 8 * (28 * a ^ 4 + 8 * a ^ 3 * v + 8 * n ^ 2 + 2 * n) + 1 := by
        have h1' : v ^ 4 = (8 * n + 1) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hn]
        have h3' : u ^ 3 = 8 * a ^ 3 := by rw [hu2]; ring
        have h4' : u ^ 4 = 16 * a ^ 4 := by rw [hu2]; ring
        linear_combination hf2 + 14 * h4' + 8 * v * h3' + h1'
      omega
    obtain ⟨m, hm⟩ := odd_sq_mod8 hu_odd
    have hp16 : p % 16 = 7 := by
      set a := u / 2
      set b := v / 2
      have hu1 : u = 2 * a + 1 := by omega
      have hv1 : v = 2 * b + 1 := by omega
      have huv_odd : ∃ k : ℤ, u ^ 3 * v = 2 * k + 1 := by
        refine ⟨4 * m * (2 * a + 1) * (2 * b + 1) + (2 * a * b + a + b), ?_⟩
        rw [show u ^ 3 * v = u ^ 2 * (u * v) by ring, hm, hu1, hv1]
        ring
      obtain ⟨k, hk⟩ := huv_odd
      have hp_mod16 : (p : ℤ) = 16 * (56 * m ^ 2 + 14 * m + k + 4 * n ^ 2 + n + 1) + 7 := by
        have hu4 : u ^ 4 = (8 * m + 1) ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hm]
        have hv4 : v ^ 4 = (8 * n + 1) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hn]
        linear_combination hf2 + 14 * hu4 + 8 * hk + hv4
      omega
    obtain ⟨d, A1, A2, A3, A4, hd_ne, hd_det, hAnorm, hAorth, hbuild⟩ :=
      exists_octic_tuple_and_builder p hp16
    let α : OK := ⟨A4, A2, A1, A3⟩
    let β : OK := ⟨2 * u ^ 2 - v ^ 2, u ^ 2, u * v, u * v + 2 * u ^ 2⟩
    have hα : mulOK α (conjOK α) = ⟨p, 0, 0, 0⟩ := by
      rw [mulOK_conjOK]
      refine OK.ext ?_ ?_ rfl rfl
      · dsimp [α]; linear_combination hAnorm
      · dsimp [α]; exact hAorth
    have hβ : mulOK β (conjOK β) = ⟨p, 0, 0, 0⟩ := by
      rw [mulOK_conjOK]
      refine OK.ext ?_ ?_ rfl rfl
      · dsimp [β]; linear_combination -hf2
      · dsimp [β]; ring
    have horb := ok_unique_orbit hp16 α β hα hβ
    have hcond :
        (A3 + A4) * (A1 + 2 * A2 - A3) = 0 ∨
        (A3 - A4) * (A1 - 2 * A2 - A3) = 0 ∨
        (A1 - A4) * (A1 - 2 * A2 + A3) = 0 ∨
        (A1 + A4) * (A1 + 2 * A2 + A3) = 0 := by
      rcases horb with h | h | h | h | h | h | h | h <;>
        simp only [α, β, negOK, sigOK, OK.mk.injEq] at h
      · left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; right; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; right; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
    obtain ⟨X, hXv, hXo, hKX⟩ := hbuild (Or.inr (Or.inr hcond))
    exact ⟨d, X, hd_ne, hd_det, hXv, hXo, hKX⟩
  · -- Family 3: 2 p = 7 u⁴ + 4 u³ v + 6 u² v² - 4 u v³ + v⁴
    have huv_par : u % 2 = v % 2 := by
      by_contra hne
      have hcases : (u % 2 = 0 ∧ v % 2 = 1) ∨ (u % 2 = 1 ∧ v % 2 = 0) := by omega
      rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · set a := u / 2; set b := v / 2
        have hu' : u = 2 * a := by omega
        have hv' : v = 2 * b + 1 := by omega
        have hodd_rhs : 2 * (p : ℤ) =
            2 * (56 * a ^ 4 + 16 * a ^ 3 * v + 12 * a ^ 2 * v ^ 2 - 4 * a * v ^ 3 +
              8 * b ^ 4 + 16 * b ^ 3 + 12 * b ^ 2 + 4 * b) + 1 := by
          rw [hf3, hu', hv']; ring
        omega
      · set a := u / 2; set b := v / 2
        have hu' : u = 2 * a + 1 := by omega
        have hv' : v = 2 * b := by omega
        have hodd_rhs : 2 * (p : ℤ) =
            2 * (56 * a ^ 4 + 112 * a ^ 3 + 84 * a ^ 2 + 28 * a + 3 +
              4 * u ^ 3 * b + 12 * u ^ 2 * b ^ 2 - 16 * u * b ^ 3 + 8 * b ^ 4) + 1 := by
          rw [hf3, hu', hv']; ring
        omega
    have hu_odd : u % 2 ≠ 0 := by
      intro hu0
      have hv0 : v % 2 = 0 := by omega
      set a := u / 2; set b := v / 2
      have hu' : u = 2 * a := by omega
      have hv' : v = 2 * b := by omega
      have hp8_dvd : 2 * (p : ℤ) =
          16 * (7 * a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 - 4 * a * b ^ 3 + b ^ 4) := by
        rw [hf3, hu', hv']; ring
      omega
    have hv_odd : v % 2 ≠ 0 := by omega
    obtain ⟨m, hm⟩ := odd_sq_mod8 hu_odd
    obtain ⟨n, hn⟩ := odd_sq_mod8 hv_odd
    have hp16 : p % 16 = 7 := by
      have hp_mod32 : 2 * (p : ℤ) =
          32 * (14 * m ^ 2 + 5 * m + u * v * (m - n) + 12 * m * n + 2 * n ^ 2 + 2 * n) + 14 := by
        have hu4 : u ^ 4 = (8 * m + 1) ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hm]
        have hv4 : v ^ 4 = (8 * n + 1) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hn]
        have hdiff : 4 * u ^ 3 * v - 4 * u * v ^ 3 = 32 * u * v * (m - n) := by
          have : u ^ 2 - v ^ 2 = 8 * (m - n) := by linarith
          linear_combination 4 * u * v * this
        linear_combination hf3 + 7 * hu4 + hdiff + 6 * v ^ 2 * hm + 6 * (8 * m + 1) * hn + hv4
      omega
    obtain ⟨d, A1, A2, A3, A4, hd_ne, hd_det, hAnorm, hAorth, hbuild⟩ :=
      exists_octic_tuple_and_builder p hp16
    let w : ℤ := 4 * (m - n) + u * v
    have hw2 : 2 * w = u ^ 2 + 2 * u * v - v ^ 2 := by
      dsimp [w]; linarith
    let α : OK := ⟨A4, A2, A1, A3⟩
    let β : OK := ⟨u ^ 2, w, u * v, -u ^ 2⟩
    have hα : mulOK α (conjOK α) = ⟨p, 0, 0, 0⟩ := by
      rw [mulOK_conjOK]
      refine OK.ext ?_ ?_ rfl rfl
      · dsimp [α]; linear_combination hAnorm
      · dsimp [α]; exact hAorth
    have hβ : mulOK β (conjOK β) = ⟨p, 0, 0, 0⟩ := by
      rw [mulOK_conjOK]
      refine OK.ext ?_ ?_ rfl rfl
      · dsimp [β]
        have h2 : 2 * ((u ^ 2) ^ 2 + 2 * (w ^ 2 + (u * v) ^ 2 + (-u ^ 2) ^ 2)) = 2 * (p : ℤ) := by
          have hwsq : 4 * w ^ 2 = (u ^ 2 + 2 * u * v - v ^ 2) ^ 2 := by
            linear_combination (2 * w + (u ^ 2 + 2 * u * v - v ^ 2)) * hw2
          linear_combination -hf3 + hwsq
        linarith
      · dsimp [β]; linear_combination u ^ 2 * hw2
    have horb := ok_unique_orbit hp16 α β hα hβ
    have hcond :
        (A3 + A4) * (A1 + 2 * A2 - A3) = 0 ∨
        (A3 - A4) * (A1 - 2 * A2 - A3) = 0 ∨
        (A1 - A4) * (A1 - 2 * A2 + A3) = 0 ∨
        (A1 + A4) * (A1 + 2 * A2 + A3) = 0 := by
      rcases horb with h | h | h | h | h | h | h | h <;>
        simp only [α, β, negOK, sigOK, OK.mk.injEq] at h
      · left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; left; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; right; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
      · right; right; right; rcases h with ⟨h4, h2, h1, h3⟩; rw [h4, h2, h1, h3]; ring
    obtain ⟨X, hXv, hXo, hKX⟩ := hbuild (Or.inr (Or.inr hcond))
    exact ⟨d, X, hd_ne, hd_det, hXv, hXo, hKX⟩

end OcticQuarticHDS


theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro p hp hp8 hq
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : p % 4 = 3 := by omega
  obtain ⟨d, X, hd_ne, hd_det, hXv, hXo, hKX⟩ :=
    OcticQuarticHDS.exists_proj_gs_of_quartic p hp8 hq
  obtain ⟨A, B, C, D, hA, hB, hC, hD, sA, sB, sC, sD, hcorr⟩ :=
    ProjGS3Mod4.exists_gs_quad_zmod p hp3 (Fintype.card_fin (p + 1)) d hd_ne hd_det X hXv hXo hKX
  have hcard : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  exact GS.regular p hcard A B C D hA hB hC hD sA sB sC sD hcorr
