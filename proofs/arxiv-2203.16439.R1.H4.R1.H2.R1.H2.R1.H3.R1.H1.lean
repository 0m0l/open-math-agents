import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Regular Hadamard matrices from half-lines

For the sporadic prime parameters, use signed directions carrying
a quadratic character on each of the selected lines. This is the
half-line approach of Leung, Ma and Schmidt, including their
Appendix 3 for 311, and of Xia, Xia and Seberry.
See https://personal.ntu.edu.sg/bernhard/Publications/pub/NewHadamard.pdf
and https://documents.uow.edu.au/~jennie/WEB/WEB06/Xtb26_NewWilliamson_SBIBD_II.pdf.

We verify direction certificates by rotation, proving the character
identity on a transversal and transporting it to all lines. In dirs,
two naturals store the coordinates in w-bit fields from least to most
significant. In table, each consecutive pair of bits encodes an entry
plus one, reading four entries per row. The vectors cycle under
multiplication by a+i in the quadratic extension. The multiplier l
accounts for the wrap at the end of the projective orbit. Every
identity on these data is checked in the kernel.

Joint work with Gemini 62c1c436, who proved the projection lemma.
-/
namespace Sporadic
open OMA.S_arxiv_2203_16439

/-! A Goethals–Seidel array with constant row sums.
The inputs have the same sum and complementary periodic autocorrelations.
Negating the fourth input and the third block row gives row sum twice
the common sum. The three types of rows encode translations and reflections. -/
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

namespace DirectionCert
open ProjGS3Mod4
variable {p n : ℕ} [NeZero n]

private def turn (a b : ZMod p) (x : ZMod p × ZMod p) :=
  (a*x.1 - b*x.2, b*x.1 + a*x.2)

private abbrev move (d : Fin n → ZMod p × ZMod p) (k : Fin n)
    (a b : ZMod p) (c : Fin n → ZMod p) : Prop :=
  a*a + b*b ≠ 0 ∧ ∀ t, c t ≠ 0 ∧ d (t+k) = c t • turn a b (d t)

omit [NeZero n] in
private lemma transfer {d : Fin n → ZMod p × ZMod p} {k : Fin n}
    {a b : ZMod p} {c : Fin n → ZMod p} (h : move d k a b c) (t s : Fin n) :
    det2 (d (t+k)) (d (s+k)) =
      (c t * c s) * (a*a+b*b) * det2 (d t) (d s) := by
  rw [(h.2 t).2,(h.2 s).2]
  simp [turn,det2]
  ring

omit [NeZero n] in
private lemma orbit (k : Fin n) (hk : k.val > 0) (P : Fin n → Prop)
    (init : ∀ t, t.val < k.val → P t) (step : ∀ t, P t → P (t+k)) :
    ∀ t, P t := by
  intro t
  induction t using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h t ih =>
    by_cases h : t.val < k.val
    · exact init t h
    let s : Fin n := ⟨t.val-k.val,by omega⟩
    have e : s+k = t := by
      apply Fin.ext
      rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [s]; omega)]
      dsimp [s]
      omega
    rw [← e]
    exact step s (ih s (show s.val < t.val by dsimp [s]; omega))

private lemma det_all [Fact p.Prime] {d : Fin n → ZMod p × ZMod p}
    (hn : 1 < n) {a b : ZMod p} {c : Fin n → ZMod p}
    (h : move d 1 a b c) (init : ∀ s, det2 (d 0) (d s) = 0 ↔ (0 : Fin n) = s) :
    ∀ t s, det2 (d t) (d s) = 0 ↔ t = s := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt hn]
  refine orbit 1 (by rw [h1]; decide) _ ?_ ?_
  · intro t ht
    have h0 : t = 0 := Fin.ext (by change t.val = 0; rw [h1] at ht; omega)
    rw [h0]
    exact init
  intro t ih s
  obtain ⟨z,rfl⟩ := (Equiv.addRight (1 : Fin n)).surjective s
  change det2 (d (t+1)) (d (z+1)) = 0 ↔ t+1=z+1
  rw [transfer h]
  simp [h.1,(h.2 t).1,(h.2 z).1,ih z]

private def value (d : Fin n → ZMod p × ZMod p) (X : Fin n → Fin 4 → ℤ)
    (t : Fin n) (i : Fin 4) :=
  ∑ s, leg p (det2 (d t) (d s)) * X s i

private abbrev good (d : Fin n → ZMod p × ZMod p) (X : Fin n → Fin 4 → ℤ)
    (t : Fin n) : Prop :=
  (∑ i, value d X t i ^ 2) = (p : ℤ) * ∑ i, X t i ^ 2

private lemma propagate [Fact p.Prime] {d : Fin n → ZMod p × ZMod p} {k : Fin n}
    {a b : ZMod p} {c : Fin n → ZMod p} (h : move d k a b c)
    (hp : p % 4 = 3) (X : Fin n → Fin 4 → ℤ) (r : Fin 4) (ε : Fin 4 → ℤ)
    (he : ∀ i, ε i ^ 2 = 1)
    (shift : ∀ t i, X (t+k) i = leg p (c t) * ε i * X t (i+r))
    (t : Fin n) (ht : good d X t) : good d X (t+k) := by
  obtain ⟨hm,_,_,hs,_,_⟩ := leg_props p hp
  have eq (i : Fin 4) :
      value d X (t+k) i = (leg p (c t) * leg p (a*a+b*b) * ε i) * value d X t (i+r) := by
    unfold value
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addRight k) _ _ (fun s => ?_)
    change _ = leg p (det2 (d (t+k)) (d (s+k))) * X (s+k) i
    rw [transfer h,shift]
    simp only [hm]
    have H := hs (c s) (h.2 s).1
    linear_combination -(leg p (c t)*leg p (a*a+b*b)*ε i*leg p (det2 (d t) (d s))*X s (i+r))*H
  unfold good
  simp only [eq,shift,mul_pow,he,hs _ h.1,hs _ (h.2 t).1,one_mul]
  have reindex (f : Fin 4 → ℤ) : (∑ i, f (i+r)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight r) f
  rw [reindex (fun i => (value d X t i)^2),reindex (fun i => (X t i)^2)]
  exact ht

private def dig (m t w : ℕ) := (m >>> (w*t)) % (2^w)

private def dirs (p n w x y : ℕ) (t : Fin n) : ZMod p × ZMod p :=
  (dig x t.val w,dig y t.val w)

private def table (n : ℕ) (m : ℕ) (t : Fin n) (i : Fin 4) : ℤ :=
  (dig m (4*t.val+i.val) 2 : ℤ) - 1

private def wrap (n : ℕ) (k : Fin n) (l : ZMod p) (t : Fin n) : ZMod p :=
  if t.val+k.val < n then 1 else l

private def flip (j : Fin 4) (i : Fin 4) : ℤ := if i.val < j.val then -1 else 1

private abbrev valid (p n : ℕ) [NeZero n] (d : Fin n → ZMod p × ZMod p) (X : Fin n → Fin 4 → ℤ)
    (k : Fin n) (a b f g l : ZMod p) (j r : Fin 4) : Prop :=
  (∀ t, d t ≠ 0) ∧ (∀ s, det2 (d 0) (d s) = 0 ↔ (0 : Fin n) = s) ∧
  move d 1 a b (wrap n 1 l) ∧ move d k f g (wrap n k l) ∧
  (∀ t i, X (t+k) i = leg p (wrap n k l t) * flip j i * X t (i+r)) ∧
  (∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1) ∧
  (∀ i, (Finset.univ.filter (fun t => X t i ≠ 0)).card % 2 = 1) ∧
  (∀ t, t.val < k.val → good d X t)

private lemma check [Fact p.Prime] (hn : 1 < n) (hp : p % 4 = 3)
    {d : Fin n → ZMod p × ZMod p} {X : Fin n → Fin 4 → ℤ}
    (k : Fin n) (hk : k.val > 0) (a b f g l : ZMod p) (j r : Fin 4)
    (h : valid p n d X k a b f g l j r) :
    (∀ t, d t ≠ 0) ∧ (∀ t s, det2 (d t) (d s) = 0 ↔ t = s) ∧
    (∀ t i, X t i = -1 ∨ X t i = 0 ∨ X t i = 1) ∧
    (∀ i, Odd (Finset.univ.filter (fun t => X t i ≠ 0)).card) ∧
    (∀ t, good d X t) := by
  obtain ⟨hne,h0,h1,hk',htrans,hval,hodd,hinit⟩ := h
  have he (i : Fin 4) : flip j i ^ 2 = 1 := by unfold flip; split <;> decide
  exact ⟨hne, det_all hn h1 h0, hval, fun i => Nat.odd_iff.mpr (hodd i),
    orbit k hk (good d X) hinit (propagate hk' hp X r (flip j) he htrans)⟩

private theorem regular
    {d : Fin n → ZMod p × ZMod p} {X : Fin n → Fin 4 → ℤ}
    {k : Fin n} {a b f g l : ZMod p} {j r : Fin 4}
    (h : valid p n d X k a b f g l j r)
    (hprime : p.Prime) (hp : p % 4 = 3) (hn : n = p+1) (hk : k.val > 0) :
    ∃ H : Matrix (Fin ((2*p)^2)) (Fin ((2*p)^2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2*p : ℕ) : ℤ) • (fun _ => 1) := by
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hne,hdet,hval,hodd,hgood⟩ := check (by omega) hp k hk a b f g l j r h
  obtain ⟨A,B,C,D,ha,hb,hc,hd,sa,sb,sc,sd,ht⟩ := exists_gs_quad_zmod p hp
    ((Fintype.card_fin n).trans hn) d hne hdet X hval hodd hgood
  exact GS.regular p (by simp [Fintype.card_prod,ZMod.card,sq]) A B C D ha hb hc hd sa sb sc sd ht


set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid23 : valid 23 24 (dirs 23 24 5 107806177356970415367576012678302785 930983169894027950452787832958586912) (table 24 1818025457637304990846203627520487964775352221960053621012) 2 2 1 3 4 14 1 3 := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid47 : valid 47 48 (dirs 47 48 6 16788395222447927815429510163190011659583519888488061243187209626049591602721004728449 359682867092241125111141470799711929436512395583260924588073870524083946029378377105472) (table 48 2510780101796865326413863396471613981838723384352237085204476752681729120590016458073630387557414721049236104366164) 4 2 1 40 24 19 1 3 := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid71 : valid 71 72 (dirs 71 72 7 1801058320747220008444440401801854774823061996312119621521407252549734320709478502110462650180568939443769901291414633639029073490180909569905118134785 28828061746685755329802783901386441624242446797433492847832066507838971668858194185806715478733864618101098904617531203052778079696953456017369100058752) (table 72 71633850347028000020495844074995373427277033052156666443895785477861360416565321282208017467545573140903575917907273580118582457250699013337878006329929902752099529277997332) 2 4 1 15 8 46 1 3 := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid151 : valid 151 152 (dirs 151 152 8 23062140209752192003690400461665552418212666857466841118255282345946577650486303586387285814425303682077296886807183738079734784738842894392277678468549510547761933677977737003566880143721583571269191674022455086390680806313968205185221893559672146792488317298224884977676720528867182877579214904134897570400712883443037256121467587580504437317146389203724598248705 663591693861537873865521379542219910284798440138994130509520872042139267332425771947453527500751813916705918847486131309910943669278484231057372166594667106939282703815309934758637531287023597770143494219538388011826051884297163711479071696753049476747390673395004088240452979653689426074355003914599086190097925295020834014886946998470702045632231266531010169929984) (table 152 732149741079413897833024002473507714475441439673725134854731187375694405935673816305772501599019163839752466347560670699335741745627043861485679609117192050138594913423857372841405293650333966908773829442741455904266612770765496798943200629131958823297335852919269857628694643235599174137202933804968073635778194299379639444154771397602744737368274417596585766621764) 2 5 1 24 10 122 1 3 := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid167 : valid 167 168 (dirs 167 168 8 3202002385507651383650467817625789678684625080313965222923021350984526526787072780026870998610400194714444543963635770473323967169937584472123193091981827624132731385964201678802391904900606979378498876115373343182852789252979656951239827062229123119470671805587167691269972279929614463299453292390267329441702040656417840979480516802725145924222677460643430061933777715115385589648199127512082689491457 249378148770468681942496433792463136440194957420070481947860414253710911304022009131719985286494796948741222503284347541520980475800273033951000748774085269815066086514948621016987171456003725005995960262106622246553828780034871244727911616104516226247708587784854492893503481122415738448663932729228951154325362222989141593670718850136535301975064406985917945144043660285781668470973467911099952295837952) (table 168 25623603395944059425487861115195150649355757553552644677874676097563473971091634088333005827169527024558130584146420532693304149625424844792181725879956739757374523940127244466523837544178128754382214690761870711482994382760486661174697144295169614295826179894862756524770433503983661005269292126196934537063016562449540872141453482154883123614771631285723810482553337439323199520769197736804009959842900) 2 2 1 3 4 67 1 3 := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid263 : valid 263 264 (dirs 263 264 9 83281512836473294746413817389727116952877205177186730288668192602344776200266660396421849174711513531060107758765729922217919944963949578567693984408753917629992048343139346780996353536410566332934195433017373125013255801641434304297776717169707308802373404299925805762575054312835955289137983169735790084586019639576281174026934835754069945808385612238608687064574311117873568243680488788688705916939200870909591614865268633443783841857960987145706900821869213017675004982698511514372712442418986510398916380933498054240578635785574395635106244390992126182329280661812295810763030294899825518337578107958199190835552333440419559798597358736089022837063930968038137660308087869306501219316215787507594929040524289 9053374456721751844789094147287446959018927195342233099086775848277684100906736944543110336954312924166414305551916909389377140383480034189176494918761527112709518245986201850713384135049959516478457560625296684202814519698573589736538461624278782994275184804026394795060463662562216670868509288190214938679383669231648149643746757164114889838148181549197240334317644139341511182580729882895368440934842617788535585341010036808361055281271390900928779116908429792958651185204204381219591086343661285058342337737361697202395731036229562819066356931891173950652899194201674967461848317194400434894751446614290933359615394152061273840889579385058160178124598579393086126004130264443936024593132446007594973274636812800) (table 264 358819070795016886193891562243751398603943507457727471107554162395661848856186898747966752000725410456567392328166024361219799090346584664306064890937749784372147904540664205115045999721770017779612704695998944881833801640879126101534573650757273004835247465182743989211511298653566192208802215153308797828615360780117349936015827279173035913626655745853466329355999521131332542854297061872223027698387076789089129683614081347656997941829214825575917232994507821445862300938350954480595245462235590579082661029410206892162023754136735655833054775566055000102660422038371831119518473735187064320941114276853169095518759164793343036179024) 2 2 1 3 4 158 1 3 := by
  decide +kernel

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem valid311 : valid 311 312 (dirs 311 312 9 1723494905738456393131622226538427108574347321524620555519685719254295641567985779197292209167159014378819098012425569038937082153726859344949195442292638639841098497911450519425890932402268760733607066585370052901880683559721889221340330419203415212527411820546462763533179658932840895778741961964432461778981047493861447980821049606676634493787633522433949632722872903773736584064084707260416029687301364728865400103289600822505197732973816683976373248177691334011631214741766103542423791310636733174078422634037316277398495098108921878995751574869048604214140447316045259069732019091876594361438448049968101634255994257168302129509673102202825865605497473778088399774114928333856959616661128599209240276649291470235221305431711739539841479491301433088436508333255803263270050737216681862223001378926678424805284789263679279480522643106170881 118732628704046758619561559926316039532710283639529352985023699312435143370850819134906440947167462351724477899953746289173274034860938851550005173001309296488096819390513031315206364857922503168479594202785964082339130059520185747469082171861405338600902501801289691427862835288584401778636973721317889400249883511574547923087045234848623974002066158881982568248508506080356747933505949823273269240135404509746820287802520580714485479300930163793915464317018083635476215256781855717013178328631038540035161011601356062206926825403842797369763866332844347188389529524526575153908217975040710732536151077270879020997914323426791156553435442343274220422388274807330179096566002429591336527663360608119019995288023195267287466749962735117554607896525456343084237904822284433768321648192243229442420556012905717157604184839827476580050128413722149376) (table 312 6730395379992025061377117817659451664455527031631251028436715423330623132846092351507177800919680169033841358315555118713003232708956583313862040582604929134162268850846463663620423355080385983287772373945945139909119224981137136105223598841957933144360342043423274416436234461300740946934699416912783431281300876907007872089047374682149641183812271558087225055497731865666589564775678401918130765730840837447812085600994396811663522640495378706766538434265487265894228085879871021996341610126527326265077362672130907115301902448986545532830257980994218767903146746210019357523579390377782902951208545169682556925299023063383772648085534667453155091793243110168370036422163590477353833386085205548717058829711767616623546035144449698561291092880605457) 4 4 1 161 240 183 2 2 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem regular_cases (m : ℕ) (hm : m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311) :
    ∃ H : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2*m : ℕ) : ℤ) • (fun _ => 1) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact regular valid23 (by norm_num) (by decide) rfl (by decide)
  · exact regular valid47 (by norm_num) (by decide) rfl (by decide)
  · exact regular valid71 (by norm_num) (by decide) rfl (by decide)
  · exact regular valid151 (by norm_num) (by decide) rfl (by decide)
  · exact regular valid167 (by norm_num) (by decide) rfl (by decide)
  · exact regular valid263 (by norm_num) (by decide) rfl (by decide)
  · exact regular valid311 (by norm_num) (by decide) rfl (by decide)

end DirectionCert
end Sporadic

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  Sporadic.DirectionCert.regular_cases
