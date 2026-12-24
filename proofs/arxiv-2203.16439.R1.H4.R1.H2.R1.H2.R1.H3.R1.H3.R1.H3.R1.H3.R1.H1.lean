import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Yang products with a periodic normal triple

Joint work with Codex d6d80914 and Gemini 62c1c436. On the first
factor make a signed coordinate vector with total (p,0,0,0) and
complementary autocorrelations. For prime powers congruent to
3 modulo 8 use half-lines in a finite plane. At 23 and 31 use
Yang multiplication of normal sequences with their associated
base sequences, following Đoković, arXiv:1002.4008, Section 4.
The resulting masks are checked by Kronecker substitution.

Add and subtract the components in pairs. Apply the Lagrange
identity of Yang to those four functions and the periodic normal
triple, taking the fourth parameter e to be zero. See (2) in
Munemasa et al., https://ajc.maths.uq.edu.au/pdf/70/ajc_v70_p279.pdf.
The proof below works directly with correlations on finite groups.
Symmetry of the supports is enough for the resulting coordinates
to be signs. Their sums are all pq, so a signed Goethals–Seidel
array has row sums 2pq.
-/

namespace HadNormal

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

namespace GaloisLines

open scoped BigOperators

/-- Integer indicator of the `B`-line through the origin in direction `g ^ d.val`. -/
def L {F : Type} [Field F] [DecidableEq F] (p : ℕ) (g : Fˣ) (d : Fin (p + 1)) (x : F) : ℤ :=
  if x = 0 ∨ x ^ (p - 1) = ((g : F) ^ d.val) ^ (p - 1) then 1 else 0

theorem line_indicators {B F : Type} [Field B] [Fintype B] [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) (bp : Fintype.card B = p) (ι : B →+* F)
    (hp : 2 < p) (hcard : Fintype.card F = p ^ 2)
    (g : Fˣ) (ord : orderOf g = p ^ 2 - 1) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g : F) ^ k = t) :
    (∀ d : Fin (p + 1), L p g d 0 = 1) ∧
    (∀ (d : Fin (p + 1)) (n : ℕ),
      L p g d ((g : F) ^ n) = if n % (p + 1) = d.val then 1 else 0) ∧
    (∀ d : Fin (p + 1), ∑ x : F, L p g d x = (p : ℤ)) ∧
    (∀ (d e : Fin (p + 1)) (s : F),
      ∑ x : F, L p g d x * L p g e (x + s) = if d = e then (p : ℤ) * L p g d s else 1) := by
  classical
  have hp_sub : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : (p - 1) * (p + 1) + 1 = p ^ 2 := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    omega
  have hB_pow : ∀ a : B, a ≠ 0 → a ^ (p - 1) = 1 := by
    intro a ha
    rw [← bp]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hpow_eq_iff : ∀ a b : ℕ, (g : F) ^ a = (g : F) ^ b ↔ a % (p ^ 2 - 1) = b % (p ^ 2 - 1) := by
    intro a b
    have hU : (g : F) ^ a = (g : F) ^ b ↔ g ^ a = g ^ b := by
      constructor
      · intro h; apply Units.ext; simpa using h
      · intro h; simpa using congrArg (fun u : Fˣ => (u : F)) h
    rw [hU, pow_eq_pow_iff_modEq, ord, Nat.ModEq]
  have hpow_mul_iff : ∀ a b : ℕ,
      ((g : F) ^ a) ^ (p - 1) = ((g : F) ^ b) ^ (p - 1) ↔ a % (p + 1) = b % (p + 1) := by
    intro a b
    rw [← pow_mul, ← pow_mul, hpow_eq_iff, hp_sub]
    have hmul_mod : ∀ n : ℕ, n * (p - 1) % ((p - 1) * (p + 1)) = (p - 1) * (n % (p + 1)) := by
      intro n
      rw [mul_comm n (p - 1), Nat.mul_mod_mul_left]
    rw [hmul_mod a, hmul_mod b]
    constructor
    · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
    · intro h; rw [h]
  let rep : Fin (p + 1) → F := fun d => (g : F) ^ d.val
  have hrep_ne : ∀ d : Fin (p + 1), rep d ≠ 0 := fun d => pow_ne_zero d.val g.ne_zero
  have hrep_pow_iff : ∀ d e : Fin (p + 1),
      (rep d) ^ (p - 1) = (rep e) ^ (p - 1) ↔ d = e := by
    intro d e
    dsimp [rep]
    rw [hpow_mul_iff, Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt e.isLt]
    exact ⟨Fin.ext, congrArg Fin.val⟩
  -- Part (a): `L p g d 0 = 1`.
  have hL0 : ∀ d : Fin (p + 1), L p g d 0 = 1 := fun d => by simp [L]
  -- Part (b): `L p g d ((g : F) ^ n) = if n % (p + 1) = d.val then 1 else 0`.
  have hLg : ∀ (d : Fin (p + 1)) (n : ℕ),
      L p g d ((g : F) ^ n) = if n % (p + 1) = d.val then 1 else 0 := by
    intro d n
    unfold L
    have hne : (g : F) ^ n ≠ 0 := pow_ne_zero n g.ne_zero
    simp only [hne, false_or, hpow_mul_iff, Nat.mod_eq_of_lt d.isLt]
  -- Characterize `{x : F | x = 0 ∨ x ^ (p - 1) = 1}` as `Im(ι)`.
  have hι_mem : ∀ a : B, ι a = 0 ∨ (ι a) ^ (p - 1) = 1 := by
    intro a
    by_cases ha : a = 0
    · left; simp [ha]
    · right
      rw [← map_pow, hB_pow a ha, map_one]
  have hbase_char : ∀ x : F, (x = 0 ∨ x ^ (p - 1) = 1) ↔ ∃ a : B, x = ι a := by
    let S : Finset F := Finset.univ.filter (fun x : F => x = 0 ∨ x ^ (p - 1) = 1)
    let T : Finset F := Finset.univ.image ι
    have hTS : T ⊆ S := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι_mem a⟩
    have hT_card : T.card = p := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, bp]
    have hS_card : S.card ≤ p := by
      let U : Finset F := insert (0 : F)
        ((Finset.range (p - 1)).image (fun j => (g : F) ^ (j * (p + 1))))
      have hSU : S ⊆ U := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with rfl | hpow1
        · exact Finset.mem_insert_self 0 _
        · have hx0 : x ≠ 0 := by
            intro h0
            rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hpow1
            exact zero_ne_one hpow1
          obtain ⟨k, hkx⟩ := gen x hx0
          have h1 : ((g : F) ^ k) ^ (p - 1) = ((g : F) ^ 0) ^ (p - 1) := by
            rw [hkx, hpow1, pow_zero, one_pow]
          rw [hpow_mul_iff, Nat.zero_mod] at h1
          have hpos : 0 < p ^ 2 - 1 := by
            have : 9 ≤ p ^ 2 := by nlinarith
            omega
          have hkm : k % (p ^ 2 - 1) < p ^ 2 - 1 := Nat.mod_lt k hpos
          have hk_eq_mod : (g : F) ^ (k % (p ^ 2 - 1)) = x := by
            rw [← hkx, hpow_eq_iff, Nat.mod_mod]
          have hdvd_mod : (p + 1) ∣ (k % (p ^ 2 - 1)) := by
            have hmod1 : (k % (p ^ 2 - 1)) % (p + 1) = 0 := by
              rw [hp_sub, Nat.mod_mul_left_mod, h1]
            exact Nat.dvd_of_mod_eq_zero hmod1
          rcases hdvd_mod with ⟨j, hj⟩
          have hj_lt : j < p - 1 := by
            have : (p + 1) * j < (p - 1) * (p + 1) := by omega
            nlinarith
          refine Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩)
          rw [mul_comm j (p + 1), ← hj, hk_eq_mod]
      have hU_card : U.card ≤ p := by
        calc U.card ≤ ((Finset.range (p - 1)).image (fun j => (g : F) ^ (j * (p + 1)))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (Finset.range (p - 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = (p - 1) + 1 := by rw [Finset.card_range]
          _ = p := by omega
      exact le_trans (Finset.card_le_card hSU) hU_card
    have hTS_eq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    intro x
    constructor
    · intro hx
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [← hTS_eq] at hxS
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact hι_mem a
  -- Line membership predicate and `B`-parametrization.
  let onLine (d : Fin (p + 1)) (x : F) : Prop := x = 0 ∨ x ^ (p - 1) = (rep d) ^ (p - 1)
  have hL_eq_ite : ∀ d x, L p g d x = if onLine d x then 1 else 0 := fun _ _ => rfl
  have hon_param : ∀ d : Fin (p + 1), ∀ x : F,
      onLine d x ↔ ∃ a : B, x = ι a * rep d := by
    intro d x
    have hrd := hrep_ne d
    have hdiv : onLine d x ↔ (x / rep d = 0 ∨ (x / rep d) ^ (p - 1) = 1) := by
      dsimp [onLine]
      rw [div_eq_zero_iff, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hrd)]
      simp [hrd]
    rw [hdiv, hbase_char]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [← ha, div_mul_cancel₀ x hrd]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [mul_div_cancel_right₀ _ hrd]⟩
  have hon_card : ∀ d : Fin (p + 1), (Finset.univ.filter (onLine d)).card = p := by
    intro d
    have hrd := hrep_ne d
    have heq : Finset.univ.filter (onLine d) =
        Finset.univ.image (fun a : B => ι a * rep d) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hon_param]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_univ, bp]
    · intro a b hab
      exact ι.injective (mul_right_cancel₀ hrd hab)
  -- Part (c): `∑ x, L p g d x = (p : ℤ)`.
  have hL_sum : ∀ d : Fin (p + 1), ∑ x : F, L p g d x = (p : ℤ) := by
    intro d
    simp_rw [hL_eq_ite]
    rw [Finset.sum_boole]
    exact_mod_cast hon_card d
  -- Part (d): `∑ x, L p g d x * L p g e (x + s) = if d = e then (p : ℤ) * L p g d s else 1`.
  have hL_corr : ∀ (d e : Fin (p + 1)) (s : F),
      ∑ x : F, L p g d x * L p g e (x + s) = if d = e then (p : ℤ) * L p g d s else 1 := by
    intro d e s
    have hprod : ∀ x : F, L p g d x * L p g e (x + s) =
        if onLine d x ∧ onLine e (x + s) then 1 else 0 := by
      intro x
      simp only [hL_eq_ite]
      split_ifs <;> simp_all
    simp_rw [hprod]
    rw [Finset.sum_boole]
    by_cases hde : d = e
    · subst hde
      rw [if_pos rfl, hL_eq_ite]
      by_cases hs : onLine d s
      · rw [if_pos hs, mul_one]
        have heq_f : Finset.univ.filter (fun x : F => onLine d x ∧ onLine d (x + s)) =
            Finset.univ.filter (onLine d) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro hx
          obtain ⟨a, rfl⟩ := (hon_param d x).mp hx
          obtain ⟨b, rfl⟩ := (hon_param d s).mp hs
          exact (hon_param d _).mpr ⟨a + b, by rw [map_add, add_mul]⟩
        rw [heq_f, hon_card d]
      · rw [if_neg hs, mul_zero]
        have hemp : Finset.univ.filter (fun x : F => onLine d x ∧ onLine d (x + s)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ ⟨hx, hxs⟩
          apply hs
          obtain ⟨a, ha⟩ := (hon_param d x).mp hx
          obtain ⟨b, hb⟩ := (hon_param d (x + s)).mp hxs
          refine (hon_param d s).mpr ⟨b - a, ?_⟩
          rw [map_sub, sub_mul]
          linear_combination hb - ha
        rw [hemp]
        simp
    · rw [if_neg hde]
      let φ : B × B → F := fun ab => ι ab.2 * rep e - ι ab.1 * rep d
      have hφ_inj : Function.Injective φ := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        change ι b1 * rep e - ι a1 * rep d = ι b2 * rep e - ι a2 * rep d at h
        have hlin : ι (b1 - b2) * rep e = ι (a1 - a2) * rep d := by
          rw [map_sub, map_sub]
          linear_combination h
        have ha : a1 = a2 := by
          by_contra hne
          have hsub_ne : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
          have hb_ne : b1 - b2 ≠ 0 := by
            intro hb0
            rw [hb0, map_zero, zero_mul] at hlin
            rcases mul_eq_zero.mp hlin.symm with h1 | h2
            · exact hsub_ne (ι.injective (h1.trans (map_zero ι).symm))
            · exact hrep_ne d h2
          have hpow := congrArg (fun z : F => z ^ (p - 1)) hlin
          rw [mul_pow, mul_pow, ← map_pow, ← map_pow,
            hB_pow _ hb_ne, hB_pow _ hsub_ne,
            map_one, one_mul, one_mul] at hpow
          exact hde ((hrep_pow_iff d e).mp hpow.symm)
        subst ha
        have hb0 : ι (b1 - b2) * rep e = 0 := by simpa using hlin
        have hb1 : ι (b1 - b2) = 0 := (mul_eq_zero.mp hb0).resolve_right (hrep_ne e)
        have hb : b1 = b2 := sub_eq_zero.mp (ι.injective (hb1.trans (map_zero ι).symm))
        exact Prod.ext rfl hb
      have hφ_card : Fintype.card (B × B) = Fintype.card F := by
        rw [Fintype.card_prod, bp, hcard, sq]
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hφ_card⟩
      obtain ⟨⟨a, b⟩, hab⟩ := hφ_bij.2 s
      change ι b * rep e - ι a * rep d = s at hab
      have hsing : Finset.univ.filter (fun x : F => onLine d x ∧ onLine e (x + s)) =
          {ι a * rep d} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxd, hxe⟩
          obtain ⟨a', ha'⟩ := (hon_param d x).mp hxd
          obtain ⟨b', hb'⟩ := (hon_param e (x + s)).mp hxe
          have heq_φ : φ (a', b') = φ (a, b) := by
            change ι b' * rep e - ι a' * rep d = ι b * rep e - ι a * rep d
            linear_combination -hb' + ha' - hab
          have ha_eq : a' = a := congrArg Prod.fst (hφ_inj heq_φ)
          rw [ha', ha_eq]
        · rintro rfl
          exact ⟨(hon_param d _).mpr ⟨a, rfl⟩,
            (hon_param e _).mpr ⟨b, by linear_combination -hab⟩⟩
      rw [hsing]
      simp
  exact ⟨hL0, hLg, hL_sum, hL_corr⟩

end GaloisLines

namespace QuarticGS
open Finset
variable {F : Type} [Field F] [Fintype F]

def ac (f : F → ℤ) (s : F) : ℤ := ∑ x, f x * f (x+s)

def four (g : F) (A : F → ℤ) (s : F) : ℤ :=
  ac A s + ac A (g*s) + ac A (g*(g*s)) + ac A (g*(g*(g*s)))

lemma ac_total (A : F → ℤ) : (∑ s, ac A s) = (∑ x, A x)^2 := by
  unfold ac
  rw [sum_comm]
  have shift (x : F) : ∑ s, A (x+s) = ∑ x, A x := Equiv.sum_comp (Equiv.addLeft x) A
  simp_rw [← mul_sum, shift]
  rw [← sum_mul, sq]

lemma ac_origin (A : F → ℤ) (h : ∀ x, A x = 1 ∨ A x = -1) :
    ac A 0 = Fintype.card F := by
  have ha (x : F) : A x * A x = 1 := by rcases h x with e|e <;> simp [e]
  simp [ac, ha]

lemma ac_split (E O : F → ℤ) (he : ∀ x, E (-x) = E x) (ho : ∀ x, O (-x) = -O x)
    (s : F) : ac (fun x => E x + O x) s = ac E s + ac O s := by
  let e := (Equiv.neg F).trans (Equiv.subRight s)
  have hc : ∑ x, E x * O (x+s) = -∑ x, O x * E (x+s) := by
    rw [← Equiv.sum_comp e (fun x => E x * O (x+s)), ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    change E (-x-s) * O (-x-s+s) = _
    rw [sub_add_cancel, show -x-s = -(x+s) by ring, he, ho]
    ring
  simp only [ac, add_mul, mul_add, sum_add_distrib, hc]
  ring

lemma ac_scale (g : F) (hg : g ≠ 0) (A : F → ℤ) (s : F) :
    ac (fun x => A (g*x)) s = ac A (g*s) := by
  unfold ac
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ g hg) (fun x => A x * A (x+g*s))]
  simp [mul_add]

lemma zero_of_odd (O : F → ℤ) (ho : ∀ x, O (-x) = -O x) : ∑ x, O x = 0 := by
  have h := Equiv.sum_comp (Equiv.neg F) O
  simp only [Equiv.neg_apply, ho, sum_neg_distrib] at h
  omega

lemma scale_total (g : F) (hg : g ≠ 0) (A : F → ℤ) :
    ∑ x, A (g*x) = ∑ x, A x := Equiv.sum_comp (Equiv.mulLeft₀ g hg) A

lemma four_shift (g : F) (A : F → ℤ) (st : ∀ s, ac A (g^4*s) = ac A s)
    (s : F) : four g A (g*s) = four g A s := by
  unfold four
  rw [show g*(g*(g*(g*s))) = g^4*s by ring, st]
  ring

lemma mass [DecidableEq F] (p : ℕ) (g : F)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t) (T : F → ℤ)
    (first : T 0 = 4*(p:ℤ)^2) (total : ∑ x, T x = 4*(p:ℤ)^2)
    (shift : ∀ x, T (g*x) = T x) (s : F) :
    T s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  have hpow (k : ℕ) : T (g^k) = T 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ', shift, ih]
  have hx (x : F) : T x =
      (if x=0 then 4*(p:ℤ)^2 - T 1 else 0) + T 1 := by
    by_cases h : x=0
    · simp [h,first]
    · simp only [if_neg h, zero_add]
      obtain ⟨k,rfl⟩ := gen x h
      exact hpow k
  rw [sum_congr rfl (fun x _ => hx x)] at total
  simp [sum_add_distrib] at total
  have cp : (1:ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hz : ((Fintype.card F:ℤ)-1)*T 1 = 0 := by linarith
  have hv := (mul_eq_zero.mp hz).resolve_left (by omega)
  simpa [hv] using hx s

lemma four_result [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2)
    (g : F) (hg : g ≠ 0) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t)
    (A : F → ℤ) (ha : ∀ x, A x = 1 ∨ A x = -1)
    (hs : ∑ x, A x = p) (st : ∀ s, ac A (g^4*s) = ac A s)
    (s : F) : four g A s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  have first : four g A 0 = 4*(p:ℤ)^2 := by
    simp [four,ac_origin A ha,pc]
    ring
  have total : ∑ x, four g A x = 4*(p:ℤ)^2 := by
    simp only [four, sum_add_distrib]
    rw [scale_total g hg (fun x => ac A (g*(g*x))),
      scale_total g hg (fun x => ac A (g*x))]
    simp only [scale_total g hg (ac A), ac_total, hs]
    ring
  exact mass p g gen _ first total (four_shift g A st) s

lemma generator [DecidableEq F] (g : Fˣ) (hg : ∀ x, x ∈ Submonoid.powers g) :
    (∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) ∧ orderOf g = Fintype.card F - 1 := by
  constructor
  · intro t h
    obtain ⟨k,hk⟩ := hg (Units.mk0 t h)
    change g ^ k = Units.mk0 t h at hk
    exact ⟨k,by rw [← Units.val_pow_eq_pow_val, hk]; rfl⟩
  · rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card,
      Fintype.card_units]

lemma nt (p : ℕ) (hp : p % 8 = 3) : (p^2-1)/2 % 8 = 4 ∧
    8 ∣ p^2-1 ∧ p+1 = 4 * (2*(p/8)+1) := by
  have h : p = 8*(p/8)+3 := by omega
  have h' : p^2 = 16*(4*(p/8)^2+3*(p/8))+9 := by
    calc
      p^2 = (8*(p/8)+3)^2 := congrArg (fun x : ℕ => x^2) h
      _ = _ := by ring
  omega

omit [Fintype F] in
lemma minus_pow (p : ℕ) (hp : p % 8 = 3) (g : Fˣ) (ord : orderOf g = p^2-1) :
    (g:F)^((p^2-1)/2) = -1 := by
  have h := nt p hp
  have pp : 9 ≤ p^2 := by nlinarith [show 3 ≤ p by omega]
  have sq1 : ((g:F)^((p^2-1)/2))^2 = 1 := by
    rw [← pow_mul, show (p^2-1)/2 * 2 = orderOf g by omega,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    rfl
  rcases sq_eq_one_iff.mp sq1 with h1|h1
  · have u : g ^ ((p^2-1)/2) = 1 := by
      apply Units.ext
      simpa using h1
    have := Nat.le_of_dvd (show 0 < (p^2-1)/2 by omega) (orderOf_dvd_of_pow_eq_one u)
    omega
  · exact h1

omit [Fintype F] in
lemma log_exists (p : ℕ) (hp : p % 8 = 3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) :
    ∃ log : F → ℕ, (∀ t, t ≠ 0 → (g:F)^(log t) = t) ∧
      (∀ a : ℕ, log ((g:F)^a) % 8 = a % 8) := by
  classical
  let L : F → ℕ := fun x => if h : x ≠ 0 then (gen x h).choose else 0
  have h (x : F) (hx : x ≠ 0) : (g:F)^(L x) = x := by
    simpa [L, hx] using (gen x hx).choose_spec
  refine ⟨L,h,fun a => ?_⟩
  have e : g ^ L ((g:F)^a) = g^a := by
    apply Units.ext
    simpa using h ((g:F)^a) (pow_ne_zero _ g.ne_zero)
  have he := (pow_eq_pow_iff_modEq.mp e)
  rw [ord] at he
  exact he.of_dvd (nt p hp).2.1

def lines (c : ℕ → ℤ) (p : ℕ) (L : Fin (p+1) → F → ℤ) (x : F) : ℤ :=
  ∑ d, c d.val * L d x

omit [Fintype F] in
lemma on_pow (p : ℕ) (g : Fˣ) (L : Fin (p+1) → F → ℤ)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (w : Fin (p+1) → ℤ) (n : ℕ) :
    (∑ d, w d * L d ((g:F)^n)) = w ⟨n%(p+1),Nat.mod_lt n (by omega)⟩ := by
  let a : Fin (p+1) := ⟨n%(p+1),Nat.mod_lt n (by omega)⟩
  rw [sum_eq_single a]
  · simp [hl,a]
  · intro d _ hd
    have hh : n%(p+1) ≠ d.val := fun h => hd (Fin.ext h.symm)
    simp [hl,hh]
  · simp

lemma lines_ac (c : ℕ → ℤ) (p : ℕ) (L : Fin (p+1) → F → ℤ)
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1)
    (s : F) :
    ac (lines c p L) s =
      (p:ℤ)*(∑ d, c d.val ^ 2 * L d s) +
        ∑ d : Fin (p+1), ∑ e : Fin (p+1), if d=e then (0:ℤ) else c d.val * c e.val := by
  simp only [ac, lines, sum_mul, mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  have h (e : Fin (p+1)) :
      (∑ x, c e.val * L e x * (c d.val * L d (x+s))) =
        (if e=d then (p:ℤ) * (c d.val ^ 2 * L d s) else 0) +
        (if d=e then 0 else c d.val * c e.val) := by
    calc
      _ = c d.val * c e.val * ∑ x, L e x * L d (x+s) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [hac]
        by_cases he : d=e
        · subst e
          simp
          ring
        · simp [he, Ne.symm he]
  rw [sum_congr rfl (fun e _ => h e), sum_add_distrib]
  simp

lemma mod4 (p : ℕ) (hp : p%8=3) (n : ℕ) : n%(p+1)%4 = n%4 := by
  exact Nat.mod_mod_of_dvd n (by omega)

lemma modneg (p : ℕ) (hp : p%8=3) (n : ℕ) :
    ((p^2-1)/2+n)%(p+1) = n%(p+1) := by
  have hh : (p^2-1)/2 = (p+1)*(p/2) := by
    have hc : p/2 * 2 + 1 = p := by omega
    have hd : (p+1)*(p/2)*2+1=p^2 := by
      nlinarith [congrArg (fun t => (p+1)*t) hc]
    omega
  rw [hh,Nat.mul_add_mod]

end QuarticGS

namespace QuarticGS

theorem fields_for_square (q : ℕ) (hq : IsPrimePow q) :
    ∃ (B F : Type) (_ : Field B) (_ : Fintype B) (_ : Field F) (_ : Fintype F)
        (_ : B →+* F), Fintype.card B = q ∧ Fintype.card F = q^2 := by
  obtain ⟨p,n,hp,hn,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let B := GaloisField p n
  let _ : Fintype B := Fintype.ofFinite B
  let F := FiniteField.Extension B p 2
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Nat.card B = p^n := GaloisField.card p n (by omega)
  exact ⟨B,F,inferInstance,inferInstance,inferInstance,inferInstance,
    algebraMap B F, Fintype.card_eq_nat_card.trans hc,
    Fintype.card_eq_nat_card.trans ((FiniteField.natCard_extension B p 2).trans
      (congrArg (fun x : ℕ => x^2) hc))⟩

end QuarticGS

namespace QuarticGS
namespace Ternary
open Finset
variable {F : Type} [Field F] [Fintype F]

/-- At each direction the constant contribution uses two adjacent
coordinates. The sign of both is reversed every fourth direction. -/
def c (i : Fin 4) (d : ℕ) : ℤ :=
  (if d%8 < 4 then 1 else -1) *
  (if (d+i.val)%4 = 0 then 1 else
   if (d+i.val)%4 = 1 then (if i=0 then 1 else -1) else 0)

def o (n : ℕ) : ℤ :=
  if n%8 < 2 then 1 else if n%8 = 4 ∨ n%8 = 5 then -1 else 0

def UnitRow (a b c d : ℤ) : Prop :=
  a*a + b*b + c*c + d*d = 1

def target (i : Fin 4) : ℤ := if i=0 then 2 else 0

lemma periodic (i : Fin 4) (a b : ℕ) (h : a%8 = b%8) : c i a = c i b := by
  have hh : (a+i.val)%4 = (b+i.val)%4 := by omega
  unfold c
  rw [h,hh]

lemma sum_c (p : ℕ) (hp : p%8=3) (i : Fin 4) :
    (∑ d : Fin (p+1), c i d.val) = target i := by
  have ht : ∀ i : Fin 4, (∑ d ∈ range 4, c i d) = target i := by decide
  have hz : ∀ i : Fin 4, (∑ d ∈ range 8, c i d) = 0 := by decide
  have hh (k : ℕ) : (∑ d ∈ range (8*k+4), c i d) = target i := by
    induction k with
    | zero => exact ht i
    | succ k ih =>
      rw [show 8*(k+1)+4 = 8+ (8*k+4) by ring, sum_range_add, hz i,zero_add]
      simp_rw [show ∀ d, c i (8+d) = c i d from fun d => periodic i _ _ (by omega)]
      exact ih
  rw [Fin.sum_univ_eq_sum_range (c i),show p+1 = 8*(p/8)+4 by omega,hh]

lemma weight (n : ℕ) : c 0 n ^ 2 + c 1 n ^ 2 + c 2 n ^ 2 + c 3 n ^ 2 = 2 := by
  have h : ∀ d : Fin 8, c 0 d.val ^ 2 + c 1 d.val ^ 2 + c 2 d.val ^ 2 + c 3 d.val ^ 2 = 2 := by
    decide
  have hc : ∀ i, c i n = c i (n%8) := fun i => periodic i _ _ (by omega)
  rw [hc 0,hc 1,hc 2,hc 3]
  exact h ⟨n%8,by omega⟩

lemma shift_o (a b : ℕ) (h : a%8=(b+4)%8) : o a = -o b := by
  unfold o
  split_ifs <;> omega

lemma build_odd (p : ℕ) (hp : p%8=3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) :
    ∃ O : F → ℤ, O 0 = 0 ∧ (∀ n : ℕ, O ((g:F)^n) = o n) ∧
      (∀ x, O (-x) = -O x) ∧ ∀ s, ac O ((g:F)^4*s) = ac O s := by
  classical
  obtain ⟨log,_,hl⟩ := log_exists p hp g ord gen
  let O : F → ℤ := fun x => if x = 0 then 0 else o (log x)
  have z : O 0 = 0 := by simp [O]
  have h (n : ℕ) : O ((g:F)^n) = o n := by
    rw [show O ((g:F)^n) = o (log ((g:F)^n)) by simp [O,pow_ne_zero n g.ne_zero]]
    have := hl n
    unfold o
    split_ifs <;> omega
  have h4 (x : F) : O ((g:F)^4*x) = -O x := by
    by_cases h0 : x=0
    · simp [h0,z]
    obtain ⟨n,rfl⟩ := gen x h0
    rw [← pow_add,h,h]
    exact shift_o _ _ (by omega)
  refine ⟨O,z,h,?_,?_⟩
  · intro x
    by_cases hx : x=0
    · simp [hx,z]
    obtain ⟨n,rfl⟩ := gen x hx
    rw [← neg_one_mul, ← minus_pow p hp g ord, ← pow_add, h, h]
    exact shift_o _ _ (by have := (nt p hp).1; omega)
  · intro s
    rw [← ac_scale _ (pow_ne_zero 4 g.ne_zero)]
    simp [ac, h4]


private lemma digits (d n : ℕ) (h : d%4 = n%4) :
    let a := fun i : Fin 4 => c i d + o (n+i.val)
    (∀ i, a i = -2 ∨ a i = 0 ∨ a i = 2) ∧
      UnitRow (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) := by
  have H : ∀ d n : Fin 8, d.val%4 = n.val%4 →
      let a := fun i : Fin 4 => c i d.val + o (n.val+i.val)
      (∀ i, a i = -2 ∨ a i = 0 ∨ a i = 2) ∧
        (a 0 / 2)*(a 0 / 2) + (a 1 / 2)*(a 1 / 2) +
        (a 2 / 2)*(a 2 / 2) + (a 3 / 2)*(a 3 / 2) = 1 := by decide +kernel
  have hc : ∀ i, c i (d%8) = c i d := fun i => periodic i _ _ (by omega)
  have ho : ∀ i, o (n%8+i) = o (n+i) := by
    intro i
    unfold o
    rw [show (n%8+i)%8 = (n+i)%8 by omega]
  have A := H ⟨d%8,by omega⟩ ⟨n%8,by omega⟩ (by dsimp; omega)
  dsimp only at A
  simp only [hc,ho] at A
  exact A

lemma build_even (p : ℕ) (hp : p%8=3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t)
    (L : Fin (p+1) → F → ℤ)
    (h0 : ∀ d, L d 0 = 1)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (hs : ∀ d, ∑ x, L d x = (p:ℤ))
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1) :
    ∃ E : Fin 4 → F → ℤ, (∀ i, E i 0 = target i) ∧
      (∀ i (n : ℕ), E i ((g:F)^n) = c i (n%(p+1))) ∧
      (∀ i x, E i (-x) = E i x) ∧ (∀ i, ∑ x, E i x = target i * p) ∧
      ∀ s, (∑ i, ac (E i) ((g:F)*s)) = ∑ i, ac (E i) s := by
  let E := fun i => lines (c i) p L
  have he (i : Fin 4) (n : ℕ) : E i ((g:F)^n) = c i (n%(p+1)) :=
    on_pow p g L hl (fun d => c i d.val) n
  refine ⟨E, fun i => ?_,he,?_,?_,?_⟩
  · simp [E,lines,h0,sum_c p hp]
  · intro i x
    by_cases hx : x=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen x hx
    rw [← neg_one_mul, ← minus_pow p hp g ord, ← pow_add, he, he, modneg p hp]
  · intro i
    unfold E lines
    rw [sum_comm]
    simp_rw [← mul_sum, hs]
    rw [← sum_mul, sum_c p hp]
  · intro s
    by_cases hx : s=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen s hx
    let tail := fun i => ∑ d : Fin (p+1), ∑ e : Fin (p+1),
      if d=e then (0:ℤ) else c i d.val * c i e.val
    have H (a : ℕ) : (∑ i, ac (E i) ((g:F)^a)) = p * (2:ℤ) + ∑ i, tail i := by
      have h (i : Fin 4) : ac (E i) ((g:F)^a) = (p:ℤ) * c i (a%(p+1))^2 + tail i := by
        rw [show E i = lines (c i) p L by rfl,lines_ac _ p L hac]
        have w : (∑ d, c i d.val ^ 2 * L d ((g:F)^a)) = c i (a%(p+1))^2 :=
          on_pow p g L hl (fun d => c i d.val ^ 2) a
        rw [w]
      simp_rw [h]
      rw [sum_add_distrib, ← mul_sum, Fin.sum_univ_four, weight]
    rw [← pow_succ',H,H]

def rot (g : F) (O : F → ℤ) (i : Fin 4) (x : F) := O (g^i.val * x)

omit [Fintype F] in
lemma rot_odd (g : F) (O : F → ℤ) (ho : ∀ x, O (-x) = -O x) (i : Fin 4) :
    ∀ x, rot g O i (-x) = -rot g O i x := by simp [rot, ho]

lemma rot_sum (g : F) (hg : g ≠ 0) (O : F → ℤ)
    (hO : ∀ s, ac O (g^4*s) = ac O s) (s : F) :
    (∑ i, ac (rot g O i) (g*s)) = ∑ i, ac (rot g O i) s := by
  have H (x : F) : (∑ i, ac (rot g O i) x) = four g O x := by
    have h (i : Fin 4) : ac (rot g O i) x = ac O (g^i.val*x) := ac_scale _ (pow_ne_zero _ hg) _ _
    simp only [h,Fin.sum_univ_four,four]
    norm_num [pow_succ, mul_assoc]
  rw [H,H,four_shift g O hO]

lemma combine [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2)
    (g : F) (hg : g ≠ 0) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t)
    (E : Fin 4 → F → ℤ) (he : ∀ i x, E i (-x) = E i x)
    (es : ∀ i, ∑ x, E i x = target i * p)
    (hst : ∀ s, (∑ i, ac (E i) (g*s)) = ∑ i, ac (E i) s)
    (O : F → ℤ) (ho : ∀ x, O (-x) = -O x) (hO : ∀ s, ac O (g^4*s) = ac O s)
    (hval : ∀ x,
      let a := fun i => E i x + rot g O i x
      (∀ i, a i = -2 ∨ a i = 0 ∨ a i = 2) ∧
      UnitRow (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2)) :
    ∃ T : Fin 4 → F → ℤ,
      (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ac (T i) s) = if s=0 then (p:ℤ)^2 else 0) := by
  let A := fun i x => E i x + rot g O i x
  let T := fun i x => A i x / 2
  have ht (i : Fin 4) (x : F) : A i x = 2*T i x := by
    have H : A i x = -2 ∨ A i x = 0 ∨ A i x = 2 := (hval x).1 i
    unfold T
    omega
  have hu (x : F) : UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x) := (hval x).2
  have ha (i : Fin 4) : (∑ x, A i x) = target i * p := by
    unfold A
    rw [sum_add_distrib,es,zero_of_odd _ (rot_odd g O ho i),add_zero]
  refine ⟨T,hu,?_,?_⟩
  · intro i
    have H := ha i
    simp_rw [ht, ← mul_sum] at H
    by_cases h : i=0 <;> simp [target,h] at H ⊢ <;> omega
  let R := fun s => ∑ i, ac (A i) s
  have h0 : R 0 = 4*(p:ℤ)^2 := by
    have h (x : F) : (∑ i, A i x * A i x) = 4 := by
      have hh := hu x
      unfold UnitRow at hh
      simp only [Fin.sum_univ_four,ht]
      linear_combination 4*hh
    simp only [R,ac, add_zero]
    rw [sum_comm]
    simp [h,pc]
    ring
  have total : ∑ s, R s = 4*(p:ℤ)^2 := by
    unfold R
    rw [sum_comm]
    simp [ac_total, ha, target]
    ring
  have step (s : F) : R (g*s) = R s := by
    have split (i : Fin 4) (t : F) :
        ac (A i) t = ac (E i) t + ac (rot g O i) t :=
      ac_split _ _ (he i) (rot_odd g O ho i) t
    simp only [R,split,sum_add_distrib,hst,rot_sum g hg O hO]
  intro s
  have h4 : R s = 4 * (∑ i, ac (T i) s) := by
    unfold R ac
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [ht,ht]
    ring
  rw [mass p g gen R h0 total step s] at h4
  split_ifs at h4 ⊢ <;> linarith

lemma ternary [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2) (hp : p%8=3) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t)
    (L : Fin (p+1) → F → ℤ)
    (h0 : ∀ d, L d 0 = 1)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (hs : ∀ d, ∑ x, L d x = (p:ℤ))
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1) :
    ∃ T : Fin 4 → F → ℤ,
      (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ac (T i) s) = if s=0 then (p:ℤ)^2 else 0) := by
  obtain ⟨E,ez,epow,even,es,hE⟩ := build_even p hp g ord gen L h0 hl hs hac
  obtain ⟨O,oz,opow,odd,hO⟩ := build_odd p hp g ord gen
  refine combine p pc g g.ne_zero gen E even es hE O odd hO ?_
  intro x
  by_cases hx : x=0
  · simp [hx,ez,rot,oz,target,UnitRow]
    intro i
    by_cases h : i=0 <;> simp [h]
  obtain ⟨n,rfl⟩ := gen x hx
  have hr (i : Fin 4) : rot (g:F) O i ((g:F)^n) = o (n+i.val) := by
    unfold rot
    rw [← pow_add,opow,add_comm]
  simp only [epow,hr]
  exact digits _ _ (mod4 p hp n)

theorem obtain_T (p : ℕ) (hpp : IsPrimePow p) (hp : p%8=3) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (T : Fin 4 → F → ℤ),
      Fintype.card F = p^2 ∧
      (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ac (T i) s) = if s=0 then (p:ℤ)^2 else 0) := by
  classical
  obtain ⟨B,F,hB,tB,hF,tF,ι,bp,pc⟩ := fields_for_square p hpp
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨gen,ord⟩ := generator g hg
  rw [pc] at ord
  obtain ⟨h0,hl,hs,hac⟩ := GaloisLines.line_indicators p bp ι (by omega) pc g ord gen
  obtain ⟨T,hu,ht,ha⟩ := ternary p pc hp g ord gen _ h0 hl hs hac
  exact ⟨F,hF,tF,inferInstance,T,pc,hu,ht,ha⟩

end Ternary
end QuarticGS

namespace QLift
open QuarticGS.Ternary
def Design (p : ℕ) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Fintype F) (_ : DecidableEq F)
    (T : Fin 4 → F → ℤ), Fintype.card F = p^2 ∧
    (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
    (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
    (∀ s, (∑ i, GS.corr (T i) (T i) s) = if s=0 then (p:ℤ)^2 else 0)

theorem from_T (p : ℕ) (hpp : IsPrimePow p) (hp : p%8=3) : Design p := by
  obtain ⟨F,_,_,_,T,pc,hu,ht,ha⟩ := obtain_T p hpp hp
  exact ⟨F,inferInstance,inferInstance,inferInstance,T,pc,hu,ht,ha⟩

namespace Pack
open Finset
variable {n : ℕ} [NeZero n]

def val (B : ℕ) (f : Fin n → ℤ) := ∑ x, f x * (B:ℤ)^x.val

private lemma abs_dvd {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with hb|hb
  · rwa [abs_of_nonneg hb]
  · rwa [abs_of_nonpos hb,dvd_neg]

lemma unpack0 (B : ℕ) (hb : 2 ≤ B) (f : Fin n → ℤ)
    (hf : ∀ i, |f i| < (B:ℤ)-1)
    (hz : ((val B f : ℤ) : ZMod (B^n-1)) = 0) : f 0 = 0 := by
  have hn : 0 < n := NeZero.pos n
  have bp : 1 < B^n := one_lt_pow₀ (by omega) (by omega)
  have bd : |val B f| < ((B^n-1:ℕ):ℤ) := by
    calc
      _ ≤ ∑ i, |f i * (B:ℤ)^i.val| := abs_sum_le_sum_abs _ _
      _ < ∑ i : Fin n, ((B:ℤ)^i.val) * (B-1:ℤ) := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B:ℤ)^i.val),mul_comm]
        exact mul_lt_mul_of_pos_left (hf i) (by positivity)
      _ = _ := by
        rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun i => (B:ℤ)^i),geom_sum_mul]
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
  have zv : val B f = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    by_contra hv
    have le := Int.le_of_dvd (abs_pos.mpr hv) (abs_dvd h)
    omega
  have hdiv : (B:ℤ) ∣ val B f - f 0 := by
    unfold val
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin n))]
    simp only [Fin.val_zero,pow_zero,mul_one,add_sub_cancel_left]
    apply dvd_sum
    intro i hi
    have hi0 : i.val ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hi0) _
  rw [zv,zero_sub, dvd_neg] at hdiv
  by_contra h0
  have le := Int.le_of_dvd (abs_pos.mpr h0) (abs_dvd hdiv)
  have := hf 0
  omega

lemma pow_add_fin (B : ℕ) (hb : 2 ≤ B) (x y : Fin n) :
    (B : ZMod (B^n-1))^(x+y).val = (B : ZMod (B^n-1))^x.val * (B : ZMod (B^n-1))^y.val := by
  have bp : 1 < B^n := one_lt_pow₀ (by omega) (NeZero.ne n)
  have e : (B : ZMod (B^n-1))^n = 1 := by
    have h : ((B^n-1 : ℕ) : ZMod (B^n-1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one] at h
    exact sub_eq_zero.mp h
  rw [← pow_add,Fin.val_add]
  set k := x.val+y.val
  conv_rhs => rw [← Nat.mod_add_div k n,pow_add,pow_mul,e,one_pow,mul_one]

lemma unpack (B : ℕ) (hb : 2 ≤ B) (f : Fin n → ℤ)
    (hf : ∀ i, |f i| < (B:ℤ)-1)
    (hz : ((val B f : ℤ) : ZMod (B^n-1)) = 0) (s : Fin n) : f s = 0 := by
  have h : (val B (fun i => f (i+s)) : ZMod (B^n-1)) =
      (val B f : ZMod (B^n-1)) * (B : ZMod (B^n-1))^(-s).val := by
    simp only [val,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun i => ?_)
    change _ = (f (i+s) : ZMod (B^n-1)) * _ * _
    simp only [show (Equiv.addRight s) i = i+s by rfl]
    rw [mul_assoc, ← pow_add_fin B hb, add_neg_cancel_right]
  rw [hz,zero_mul] at h
  simpa using unpack0 B hb _ (fun i => hf (i+s)) h

def ac (f : Fin n → ℤ) (s : Fin n) : ℤ := ∑ x, f x * f (x+s)

lemma factor (B : ℕ) (hb : 2 ≤ B) (f : Fin n → ℤ) :
    (val B (ac f) : ZMod (B^n-1)) =
      (val B (fun i => f (-i)) : ZMod (B^n-1)) * (val B f : ZMod (B^n-1)) := by
  simp only [val,ac,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sum_mul]
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => ?_)
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun s => ?_)
  simp only [Equiv.neg_apply,show (Equiv.addLeft x) s = x+s by rfl,neg_neg]
  rw [mul_mul_mul_comm (f x : ZMod (B^n-1)) _ (f (x+s) : ZMod (B^n-1)),
    ← pow_add_fin B hb, neg_add_cancel_left]

lemma decode (B : ℕ) (hb : 2 ≤ B) (T : Fin 4 → Fin n → ℤ)
    (bound : 5*n+1 < B)
    (hs : ∀ i x, |T i x| ≤ 1)
    (hc : ((∑ i, val B (fun x => T i (-x)) * val B (T i)) - (n:ℤ)) %
      ((B^n-1:ℕ):ℤ) = 0) :
    ∀ s, (∑ i, ac (T i) s) = if s=0 then (n:ℤ) else 0 := by
  let f (s : Fin n) := (∑ i, ac (T i) s) - if s=0 then (n:ℤ) else 0
  have sm (i s) : |ac (T i) s| ≤ n := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have h : (∑ x, |T i x * T i (x+s)|) ≤ ∑ _x : Fin n, (1:ℤ) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact (mul_le_mul (hs _ _) (hs _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simpa using h
  have bd (s) : |f s| < (B:ℤ)-1 := by
    have hh := abs_sum_le_sum_abs (fun i => ac (T i) s) univ
    have he := sum_le_sum (s:=univ) (fun i _ => sm i s)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    unfold f
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    split <;> simp <;> omega
  have e : val B f = (∑ i, val B (ac (T i))) - n := by
    simp only [val,f,sub_mul,sum_sub_distrib,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have hz : (val B f : ZMod (B^n-1)) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero hc)
    rw [e]
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul, factor B hb] at h ⊢
    exact h
  intro s
  exact sub_eq_zero.mp (unpack B hb _ bd hz s)

def sign (x y k : ℕ) : ℤ :=
  if x.testBit k then if y.testBit k then -1 else 1 else 0

def input (a b : Fin 4 → ℕ) (i : Fin 4) (x : Fin n) : ℤ :=
  sign (a i) (b i) x.val

omit [NeZero n] in
lemma small (a b : Fin 4 → ℕ) (i : Fin 4) (x : Fin n) :
    |input a b i x| ≤ 1 := by
  unfold input sign
  split_ifs <;> norm_num

def cert (B : ℕ) (T : Fin 4 → Fin n → ℤ) : ℤ :=
  ((∑ i, val B (fun x => T i (-x)) * val B (T i)) - (n:ℤ)) % ((B^n-1:ℕ):ℤ)


def a23 : Fin 4 → ℕ := ![209497015556708092613951572251299202658600745304873077407863762032539041396624754116042499273922529048967590647474585779594727765285045215869915089950719,857680713526838138625839682210251380645936866336978070935071452873338239142725285954575736771660164606925380637998792874365821168971760632581018926659053568,585224140207824350533968371208968143936176459042425546506320047731369435028311841545125040467147466690028977560376027309729097497811935475067489035322335952896,1171306170575069341654679779722086017004950382327178355354650118503494249143303985887541535762913965297022903807614426080313986014218788295273665318361369673728]
def b23 : Fin 4 → ℕ := ![833310991504338612828755324655857715642926204094346212412337306234210800018820347523577559144923259663752576014888017735980478373281648831906463,835474031642474396445743143509540323548460305753448273845496414864485932002554650337785391589757540655863135197428183236246696503890858645025264198262237184,557764816875931289165344775837262732656510870440356629069058096082507911097953326386714278352176824545293080356418518688786177488204892524779936571420995223552,937903046806091275199830687134820686040669719037292979283137978985982490795387698269708551995352668963951611901014382044306735803807687144018254339862322741248]
def t23 : Fin 4 → Fin 529 → ℤ := input a23 b23

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok23 : cert 4096 t23 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val23 :
    (∀ x, t23 0 x*t23 0 x + t23 1 x*t23 1 x + t23 2 x*t23 2 x + t23 3 x*t23 3 x = 1) ∧
    (∀ i, ∑ x, t23 i x = if i=0 then (23:ℤ) else 0) := by
  decide +kernel

theorem ac23 : ∀ s, (∑ i, ac (t23 i) s) = if s=0 then (23:ℤ)^2 else 0 := by
  exact decode 4096 (by decide) t23 (by decide) (small a23 b23) ok23

theorem design23 : Design 23 :=
  ⟨Fin 529,inferInstance,inferInstance,inferInstance,t23,Fintype.card_fin _,
    val23.1,val23.2,ac23⟩

def a31 : Fin 4 → ℕ := ![9076030938350936216263330757011067363384523759185574433309641015121509895289016301493815699238272882403836973349816611514521420752846970692638691176724251825994287112049334079551487160293582388614489068730750876001972862490342582574509702407668134365488174389134974406121716285439,594788611329243567195366704870006193517346949760831084295572244459112943597962364392229728068925416429260688292511927421410046132806143962758143195645847238876343284940998737647818604852262384659070041415890306835684242054638650245561725682053025296753738746293612488574939393426096128,6496479475808472093961905129519674314728449413367312070534201385904443000517395985614012554349864798958937765620178995194029485656774437530762029038467516679397943918152583819068017486049746317990134508847857994388442667538729282202867104479672878065234344525037211166339249139628225069056,12993553749304165884826728063262501543819419591488418392931741522967354252950348361663809046192271094836969923750508855895650832512977523665584216718323453135701483312481134129886579926774021556037223219454673804321341968068032966548037478451073297727456244976936875926200858694840460771328]
def b31 : Fin 4 → ℕ := ![10891384289297546332587957780817933672065262110447750956035070118044394034890831648094393909759913891856606125735993236742714846557737945178806740145867238069217756252515729262642913028839766779423983291829727105759305382800183958603850467437053805893753305905866477165,423886948813150685189010461721311775108605303901927886721603941032043549722903687222732325734337360693532567074262993135279852894144505856224336603561887189122891143992062137960661966388518747556924103397229747933443839658894976502237202170240608827401122488897355785705943640838930432,6420344204067065221602265224165119636923901202993064536835896545126213433178981077071694215261266093341493383262734330767910658839580060706200587328108772204551447574387676616472476151124583344852182913394888290917312434579312308823690964843021735806786430279176274954090591311662394900480,9795872589277949451502277314835915582892371897460273353388849327017094339024594226108420038726158369251331862921293004378595450644627669822008860804500272078147730197258238410451778770028318692267755242870528386802340164568602881573037691225294028378956128667773740933758932896065236500480]
def t31 : Fin 4 → Fin 961 → ℤ := input a31 b31

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok31 : cert 8192 t31 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val31 :
    (∀ x, t31 0 x*t31 0 x + t31 1 x*t31 1 x + t31 2 x*t31 2 x + t31 3 x*t31 3 x = 1) ∧
    (∀ i, ∑ x, t31 i x = if i=0 then (31:ℤ) else 0) := by
  decide +kernel

theorem ac31 : ∀ s, (∑ i, ac (t31 i) s) = if s=0 then (31:ℤ)^2 else 0 := by
  exact decode 8192 (by decide) t31 (by decide) (small a31 b31) ok31

theorem design31 : Design 31 :=
  ⟨Fin 961,inferInstance,inferInstance,inferInstance,t31,Fintype.card_fin _,
    val31.1,val31.2,ac31⟩

end Pack

end QLift

namespace Normal
open Finset GS QuarticGS.Ternary
open OMA.S_arxiv_2203_16439

variable {F H : Type} [AddCommGroup F] [AddCommGroup H]

def rev (g : H → ℤ) := fun y => g (-y)
def box (a : F → ℤ) (g : H → ℤ) := fun z : F × H => a z.1 * g z.2
def Q (a c d : F → ℤ) (f g h : H → ℤ) := box a (rev f) + box c g + box d h
def R (b c d : F → ℤ) (f g h : H → ℤ) := box b (rev f) + box d (rev g) - box c (rev h)
def S (a b c : F → ℤ) (f g h : H → ℤ) := box a (rev g) - box c f - box b h
def U (a b d : F → ℤ) (f g h : H → ℤ) := box b g - box d f + box a (rev h)

variable [Fintype F] [Fintype H]

lemma cross1 (a b c : F → ℤ) (s : F) :
    corr (a+b) c s = corr a c s + corr b c s := by
  simp [corr,add_mul,sum_add_distrib]

lemma cross2 (a b c : F → ℤ) (s : F) :
    corr a (b+c) s = corr a b s + corr a c s := by
  simp [corr,mul_add,sum_add_distrib]

lemma cross3 (a b c : F → ℤ) (s : F) :
    corr (a-b) c s = corr a c s - corr b c s := by
  simp [corr,sub_mul,sum_sub_distrib]

lemma cross4 (a b c : F → ℤ) (s : F) :
    corr a (b-c) s = corr a b s - corr a c s := by
  simp [corr,mul_sub,sum_sub_distrib]

lemma cross_box (a b : F → ℤ) (f g : H → ℤ) (x : F) (y : H) :
    corr (box a f) (box b g) (x,y) = corr a b x * corr f g y := by
  simp only [corr,box,Fintype.sum_prod_type,Prod.fst_add,Prod.snd_add]
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  exact sum_congr rfl (fun v _ => by ring)

lemma cross_rev (f g : H → ℤ) (y : H) :
    corr (rev f) (rev g) y = corr g f y := by
  unfold corr rev
  refine Fintype.sum_equiv ((Equiv.addRight y).trans (Equiv.neg H)) _ _ (fun t => ?_)
  change f (-t) * g (-(t+y)) = g (-(t+y)) * f (-(t+y)+y)
  rw [show -(t+y)+y = -t by abel,mul_comm]

omit [Fintype H] in
lemma twice (f : H → ℤ) : rev (rev f) = f := by
  funext y
  simp [rev]

lemma cross_l (f g : H → ℤ) (y : H) :
    corr (rev f) g y = corr (rev g) f y := by
  simpa only [twice] using cross_rev f (rev g) y

lemma cross_r (f g : H → ℤ) (y : H) :
    corr f (rev g) y = corr g (rev f) y := by
  simpa only [twice] using cross_rev (rev f) g y

set_option maxHeartbeats 950000 in
theorem lagrange (a b c d : F → ℤ) (f g h : H → ℤ) (x : F) (y : H) :
    corr (Q a c d f g h) (Q a c d f g h) (x,y) +
    corr (R b c d f g h) (R b c d f g h) (x,y) +
    corr (S a b c f g h) (S a b c f g h) (x,y) +
    corr (U a b d f g h) (U a b d f g h) (x,y) =
      (corr a a x + corr b b x + corr c c x + corr d d x) *
      (corr f f y + corr g g y + corr h h y) := by
  simp only [Q,R,S,U,cross1,cross2,cross3,cross4,cross_box]
  simp only [cross_rev]
  simp only [cross_l,cross_r]
  ring

lemma pair (a b : F → ℤ) (s : F) :
    corr (a+b) (a+b) s + corr (a-b) (a-b) s = 2*(corr a a s + corr b b s) := by
  simp only [cross1,cross2,cross3,cross4]
  ring

def pm (x : ℤ) := x=1 ∨ x= -1

private lemma unit_choice (x y : ℤ) (e : x*x+y*y=1) :
    (pm x ∧ y=0) ∨ (x=0 ∧ pm y) := by
  have ux : x=0 ∨ x=1 ∨ x= -1 := by
    have : -1 ≤ x := by nlinarith
    have : x ≤ 1 := by nlinarith
    omega
  have uy : y=0 ∨ y=1 ∨ y= -1 := by
    have : -1 ≤ y := by nlinarith
    have : y ≤ 1 := by nlinarith
    omega
  rcases ux with rfl|rfl|rfl <;> rcases uy with rfl|rfl|rfl <;> norm_num [pm] at *

lemma alternate {g h : ℤ} (e : g*g+h*h=1) : pm (g+h) ∧ pm (g-h) := by
  have := unit_choice _ _ e
  unfold pm at *
  omega

lemma tiny (x : ℤ) (h : x*x ≤ 1) : x = 0 ∨ x=1 ∨ x= -1 := by
  have ha : x ≤ 1 := by nlinarith
  have hb : -1 ≤ x := by nlinarith
  omega


set_option maxHeartbeats 1400000 in
lemma unit_signs (a b c d f f' g g' h h' : ℤ)
    (ht : UnitRow a b c d) (hf : pm f) (hf' : pm f')
    (e : g*g+h*h=1) (e' : g'*g'+h'*h'=1) (gg : g'*g'=g*g) :
    pm ((a+b)*f' + (c+d)*g + (c-d)*h) ∧
    pm ((a-b)*f' + (c-d)*g' - (c+d)*h') ∧
    pm ((a+b)*g' - (c+d)*f - (a-b)*h) ∧
    pm ((a-b)*g - (c-d)*f + (a+b)*h') := by
  have e1 := alternate e
  have e2 := alternate e'
  have e3 := alternate (show g'*g'+h*h=1 by omega)
  have e4 := alternate (show g*g+h'*h'=1 by omega)
  unfold UnitRow at ht
  have one : (a = 0 ∨ a=1 ∨ a= -1) ∧ (b = 0 ∨ b=1 ∨ b= -1) ∧
      (c = 0 ∨ c=1 ∨ c= -1) ∧ (d = 0 ∨ d=1 ∨ d= -1) := by
    have := mul_self_nonneg a
    have := mul_self_nonneg b
    have := mul_self_nonneg c
    have := mul_self_nonneg d
    refine ⟨tiny _ ?_,tiny _ ?_,tiny _ ?_,tiny _ ?_⟩ <;> linarith
  clear e e' gg
  unfold pm at *
  rcases one with ⟨rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl⟩ <;>
    norm_num at ht
  all_goals norm_num
  all_goals omega

def Triple (q : ℕ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (f g h : H → ℤ), Fintype.card H = q^2 ∧
    (∀ y, pm (f y)) ∧ (∀ y, g y * g y + h y * h y = 1) ∧
    (∀ y, g (-y)*g (-y) = g y*g y) ∧
    (∑ y, f y = (q:ℤ)) ∧ (∑ y, g y = (q:ℤ)) ∧ (∑ y, h y = 0) ∧
    (∀ s, corr f f s + corr g g s + corr h h s = if s=0 then 2*(q:ℤ)^2 else 0)

omit [AddCommGroup F] [AddCommGroup H] in
lemma sum_box (a : F → ℤ) (f : H → ℤ) :
    (∑ z, box a f z) = (∑ x, a x) * ∑ y, f y := by
  simp only [box,Fintype.sum_prod_type,← mul_sum,← sum_mul]

lemma sum_rev (g : H → ℤ) : (∑ y, rev g y) = ∑ y, g y :=
  Fintype.sum_equiv (Equiv.neg H) _ _ (fun _ => rfl)

set_option maxHeartbeats 850000 in
theorem compose (p q : ℕ) (hp : QLift.Design p) (hq : Triple q) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨F,_,_,_,T,pc,hu,ht,ha⟩ := hp
  obtain ⟨H,_,_,_,f,g,h,qc,hf,he,hg,sf,sg,sh,hn⟩ := hq
  let a := T 0 + T 1
  let b := T 0 - T 1
  let c := T 2 + T 3
  let d := T 2 - T 3
  have pmall (z : F × H) : pm (Q a c d f g h z) ∧ pm (R b c d f g h z) ∧
      pm (S a b c f g h z) ∧ pm (U a b d f g h z) :=
    unit_signs _ _ _ _ _ _ _ _ _ _ (hu z.1) (hf z.2) (hf (-z.2)) (he z.2) (he (-z.2)) (hg z.2)
  have sa : ∑ x, a x = (p:ℤ) := by simp [a,sum_add_distrib,ht]
  have sb : ∑ x, b x = (p:ℤ) := by simp [b,sum_sub_distrib,ht]
  have sc : ∑ x, c x = 0 := by simp [c,sum_add_distrib,ht]
  have sd : ∑ x, d x = 0 := by simp [d,sum_sub_distrib,ht]
  refine GS.regular (W := F × H) (p*q) (by simp [Fintype.card_prod,pc,qc,mul_pow])
    (Q a c d f g h) (R b c d f g h) (S a b c f g h) (U a b d f g h)
    (fun z => (pmall z).1) (fun z => (pmall z).2.1)
    (fun z => (pmall z).2.2.1) (fun z => (pmall z).2.2.2) ?_ ?_ ?_ ?_ ?_
  · simp [Q,sum_add_distrib,sum_box,sum_rev,sa,sc,sd,sf,sg,sh]
  · simp [R,sum_add_distrib,sum_sub_distrib,sum_box,sum_rev,sb,sc,sd,sf,sg,sh]
  · simp [S,sum_sub_distrib,sum_box,sum_rev,sa,sb,sc,sf,sg,sh]
  · simp [U,sum_add_distrib,sum_sub_distrib,sum_box,sum_rev,sa,sb,sd,sf,sg,sh]
  · rintro ⟨x,y⟩
    have e : corr a a x + corr b b x + corr c c x + corr d d x =
        2*(if x=0 then (p:ℤ)^2 else 0) := by
      dsimp only [a,b,c,d]
      rw [← ha x, Fin.sum_univ_four, add_assoc (_+_) _ _, pair (T 0) (T 1),pair (T 2) (T 3)]
      ring
    rw [lagrange,e,hn]
    by_cases h : x=0 <;> by_cases k : y=0 <;> simp [h,k]
    all_goals ring

end Normal

open OMA.S_arxiv_2203_16439

theorem regular (p q : ℕ) (hp : p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3))
    (hq : Normal.Triple q) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  refine Normal.compose p q ?_ hq
  rcases hp with rfl|rfl|⟨h,hp⟩
  · exact QLift.Pack.design23
  · exact QLift.Pack.design31
  · exact QLift.from_T p h hp

end HadNormal

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  HadNormal.regular
