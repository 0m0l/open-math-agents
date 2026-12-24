import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Products using normal sequences

Joint with Codex d6d80914 and Gemini 62c1c436. For the ten first
factors p, the ternary functions on the cyclic group of order p²
are obtained by taking a normal sequence of length (p-1)/2 and
applying Yang multiplication to the associated base sequence.
See Đoković, https://arxiv.org/abs/1002.4008, Section 4.
The two disjoint signed pairs are split by sums and differences.

We give self-contained certificates. Kronecker substitution in
base B sends cyclic convolution of length n to multiplication
modulo B^n-1. Bounding every coefficient makes decoding unique
for the test against n times the delta function. This uses a
single integer remainder for all shifts together.

The second factor uses even complementary signs from field lines
and small examples, including Đoković, Section 5.5,
https://files.ele-math.com/articles/oam-03-33.pdf. Quaternion
multiplication and the Goethals–Seidel array give the matrix.
-/

namespace HadYang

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

namespace QuarticGS.Ternary
def UnitRow (a b c d : ℤ) : Prop :=
  a*a + b*b + c*c + d*d = 1

end QuarticGS.Ternary

namespace QuarticGS
open Finset
variable {F : Type} [Field F] [Fintype F]
namespace Pair
def coeff (d : ℕ) : ℤ := if d % 2 = 0 then if d % 4 = 0 then 1 else -1 else 0
def aux (d : ℕ) : ℤ := if d % 2 = 0 then 0 else if d % 4 < 2 then 1 else -1

lemma sum_coeff (p : ℕ) (hp : p%4=1) : (∑ d : Fin (p+1), coeff d.val) = 1 := by
  have hh (k : ℕ) : (∑ d ∈ range (4*k+2), coeff d) = 1 := by
    induction k with
    | zero => norm_num [sum_range_succ,coeff]
    | succ k ih =>
      rw [show 4*(k+1)+2 = 4*k+2+4 by ring, sum_range_add, ih]
      have cp (d : ℕ) : coeff (4*k+2+d) = coeff (2+d) := by
        unfold coeff
        split_ifs <;> omega
      simp_rw [cp]
      norm_num [sum_range_succ,coeff]
  rw [Fin.sum_univ_eq_sum_range coeff (p+1), show p+1 = 4*(p/4)+2 by omega, hh]

lemma shift_coeff (a b : ℕ) (h : a%2=b%2) : coeff a ^ 2 = coeff b ^ 2 := by
  unfold coeff
  split_ifs <;> first | norm_num; done | omega

omit [Fintype F] in
lemma choose_aux (p : ℕ) (hp : p%4=1) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t) :
    ∃ O : F → ℤ, O 0 = 0 ∧ (∀ n : ℕ, O ((g:F)^n) = aux n) ∧
      ∀ x, O ((g:F)^2*x) = -O x := by
  classical
  let L : F → ℕ := fun x => if h : x ≠ 0 then (gen x h).choose else 0
  let O : F → ℤ := fun x => if x = 0 then 0 else aux (L x)
  have z : O 0 = 0 := by simp [O]
  have h (n : ℕ) : O ((g:F)^n) = aux n := by
    have gn : (g:F)^n ≠ 0 := pow_ne_zero _ g.ne_zero
    have e : g ^ L ((g:F)^n) = g^n := by
      apply Units.ext
      simpa [L,gn] using (gen ((g:F)^n) gn).choose_spec
    have hd : 4 ∣ orderOf g := by
      rw [ord]
      have hh : p^2%4=1 := by rw [sq,Nat.mul_mod,hp]
      have : 1 ≤ p^2 := by nlinarith [show 1 ≤ p by omega]
      omega
    have he : L ((g:F)^n)%4=n%4 := (pow_eq_pow_iff_modEq.mp e).of_dvd hd
    rw [show O ((g:F)^n) = aux (L ((g:F)^n)) by simp [O,gn]]
    unfold aux
    split_ifs <;> omega
  refine ⟨O,z,h,fun x => ?_⟩
  by_cases h0 : x=0
  · simp [h0,z]
  obtain ⟨n,rfl⟩ := gen x h0
  rw [← pow_add,h,h]
  unfold aux
  split_ifs <;> omega

lemma pair_result [DecidableEq F] (p : ℕ) (pc : Fintype.card F = p^2)
    (g : F) (hg : g ≠ 0) (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, g^k = t)
    (E O : F → ℤ) (he : ∑ x, E x = p) (ho : ∀ x, O (g^2*x) = -O x)
    (hE : ∀ s, ac E (g^2*s) = ac E s)
    (evenE : ∀ x, E (-x) = E x) (evenO : ∀ x, O (-x) = O x)
    (hpm : ∀ x, (E x + O x = 1 ∨ E x + O x = -1) ∧
                  (E x - O x = 1 ∨ E x - O x = -1)) :
    ∃ A B C D : F → ℤ,
      (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
      (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
      (∑ x, A x = p) ∧ (∑ x, B x = p) ∧ (∑ x, C x = p) ∧ (∑ x, D x = p) ∧
      (∀ x, A (-x) = A x) ∧ (∀ x, B (-x) = B x) ∧
      (∀ x, C (-x) = C x) ∧ (∀ x, D (-x) = D x) ∧
      ∀ s, ac A s + ac B s + ac C s + ac D s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  let A (x : F) := E x + O x
  let B (x : F) := E x - O x
  let C (x : F) := A (g*x)
  let D (x : F) := B (g*x)
  have so : ∑ x, O x = 0 := by
    have := scale_total _ (pow_ne_zero 2 hg) O
    simp only [ho,sum_neg_distrib] at this
    omega
  have sa : ∑ x, A x = p := by simp [A,sum_add_distrib,he,so]
  have sb : ∑ x, B x = p := by simp [B,sum_sub_distrib,he,so]
  have sc : ∑ x, C x = p := (scale_total g hg A).trans sa
  have sd : ∑ x, D x = p := (scale_total g hg B).trans sb
  have ha (x) : A x = 1 ∨ A x = -1 := (hpm x).1
  have hb (x) : B x = 1 ∨ B x = -1 := (hpm x).2
  have hc (x) : C x = 1 ∨ C x = -1 := ha (g*x)
  have hd (x) : D x = 1 ∨ D x = -1 := hb (g*x)
  have ea (x) : A (-x) = A x := by simp [A,evenE,evenO]
  have eb (x) : B (-x) = B x := by simp [B,evenE,evenO]
  have ec (x) : C (-x) = C x := by simp [C,ea]
  have ed (x) : D (-x) = D x := by simp [D,eb]
  refine ⟨A,B,C,D,ha,hb,hc,hd,sa,sb,sc,sd,ea,eb,ec,ed,fun s => ?_⟩
  let T (s : F) := ac A s + ac B s + ac C s + ac D s
  apply mass p g gen T _ _ _ s
  · simp [T, ac_origin A ha, ac_origin B hb, ac_origin C hc, ac_origin D hd,pc]
    ring
  · simp only [T,sum_add_distrib,ac_total,sa,sb,sc,sd]
    ring
  · have pair (x : F) : ac A x + ac B x = 2*ac E x + 2*ac O x := by
      simp only [ac, A, B, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      ring
    have hO (x : F) : ac O (g^2*x) = ac O x := by
      rw [← ac_scale _ (pow_ne_zero 2 hg)]
      simp [ac,ho]
    have form (x : F) : T x = (2*ac E x + 2*ac O x) + (2*ac E (g*x) + 2*ac O (g*x)) := by
      unfold T C D
      rw [ac_scale g hg A,ac_scale g hg B,add_assoc (ac A x + ac B x),pair,pair]
    intro x
    rw [form, form, ← mul_assoc, ← sq, hE, hO, add_comm]

lemma pair_from_lines [DecidableEq F] (p : ℕ) (hp : p%4=1) (pc : Fintype.card F = p^2) (g : Fˣ) (ord : orderOf g = p^2-1)
    (gen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, (g:F)^k = t)
    (L : Fin (p+1) → F → ℤ)
    (h0 : ∀ d, L d 0 = 1)
    (hl : ∀ (d : Fin (p+1)) (n : ℕ), L d ((g:F)^n) = if n%(p+1)=d.val then 1 else 0)
    (hs : ∀ d, ∑ x, L d x = (p:ℤ))
    (hac : ∀ d e s, (∑ x, L d x * L e (x+s)) = if d=e then (p:ℤ)*L d s else 1) :
    ∃ A B C D : F → ℤ,
      (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
      (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
      (∑ x, A x = p) ∧ (∑ x, B x = p) ∧ (∑ x, C x = p) ∧ (∑ x, D x = p) ∧
      (∀ x, A (-x) = A x) ∧ (∀ x, B (-x) = B x) ∧
      (∀ x, C (-x) = C x) ∧ (∀ x, D (-x) = D x) ∧
      ∀ s, ac A s + ac B s + ac C s + ac D s = if s=0 then 4*(p:ℤ)^2 else 0 := by
  obtain ⟨O,oz,opow,ho⟩ := choose_aux p hp g ord gen
  have md (a : ℕ) : a%(p+1)%2 = a%2 := Nat.mod_mod_of_dvd a (by omega)
  obtain ⟨k,hk⟩ := gen (-1) (by simp)
  have ko : orderOf g ∣ 2*k := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, mul_comm, pow_mul,hk]
    simp
  have fac : orderOf g = 2*((p+1)*(2*(p/4))) := by
    rw [ord]
    have hh : p^2 = 2*((p+1)*(2*(p/4)))+1 := by
      have hh : p = 4*(p/4)+1 := by omega
      nlinarith [congrArg (fun t => (p+1)*t) hh]
    omega
  rw [fac] at ko
  have kd : (p+1)*(2*(p/4)) ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ko
  have kp : p+1 ∣ k := dvd_trans (dvd_mul_right _ _) kd
  have k4 : 4 ∣ k := by
    apply dvd_trans _ kd
    exact Nat.mul_dvd_mul (show 2 ∣ p+1 by omega) (dvd_mul_right 2 _)
  apply pair_result p pc g g.ne_zero gen (lines coeff p L) O _ ho
  · intro s
    by_cases hx : s=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen s hx
    have hs' (a : ℕ) : (∑ d, coeff d.val ^ 2 * L d ((g:F)^a)) = coeff (a%(p+1))^2 :=
      on_pow p g L hl (fun d => coeff d.val ^ 2) a
    rw [← pow_add, lines_ac coeff p L hac, lines_ac coeff p L hac, hs', hs',
      shift_coeff ((2+n)%(p+1)) (n%(p+1)) (by rw [md,md]; omega)]
  · intro x
    by_cases hx : x=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen x hx
    have le (a : ℕ) : lines coeff p L ((g:F)^a) = coeff (a%(p+1)) :=
      on_pow p g L hl (fun d => coeff d.val) a
    rw [← neg_one_mul,← hk,← pow_add,le,le,Nat.add_mod,Nat.mod_eq_zero_of_dvd kp,
      zero_add,Nat.mod_mod]
  · intro x
    by_cases hx : x=0
    · simp [hx]
    obtain ⟨n,rfl⟩ := gen x hx
    rw [← neg_one_mul,← hk,← pow_add,opow,opow]
    unfold aux
    split_ifs <;> omega
  · intro x
    by_cases hx : x=0
    · simp [hx,lines,h0,oz,sum_coeff p hp]
    obtain ⟨n,rfl⟩ := gen x hx
    have he : lines coeff p L ((g:F)^n) = coeff (n%(p+1)) :=
      on_pow p g L hl (fun d => coeff d.val) n
    rw [he,opow]
    have := md n
    unfold coeff aux
    split_ifs <;> omega
  · unfold lines
    rw [sum_comm]
    simp_rw [← mul_sum, hs]
    rw [← sum_mul, sum_coeff p hp, one_mul]

end Pair

end QuarticGS

namespace QLift
open Finset
open QuarticGS QuarticGS.Ternary
abbrev V := ℤ × ℤ × ℤ × ℤ

def dot (a b : V) : ℤ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2

def mul (u v : V) : V :=
  let (a,b,c,d) := u
  let (w,x,y,z) := v
  (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)

/- Polarizing the four-square identity lets us use evenness in just one factor. -/
set_option maxHeartbeats 850000 in
lemma polar (a b c d : V) :
    dot (mul a b) (mul c d) + dot (mul a d) (mul c b) = 2 * dot a c * dot b d := by
  simp only [dot, mul]
  ring

def signs (v : V) : Prop :=
  (v.1 = 1 ∨ v.1 = -1) ∧ (v.2.1 = 1 ∨ v.2.1 = -1) ∧
  (v.2.2.1 = 1 ∨ v.2.2.1 = -1) ∧ (v.2.2.2 = 1 ∨ v.2.2.2 = -1)

lemma pm (x : ℤ) (h : x*x ≤ 1) : x = 0 ∨ x=1 ∨ x= -1 := by
  have ha : x ≤ 1 := by nlinarith
  have hb : -1 ≤ x := by nlinarith
  omega

set_option maxHeartbeats 650000 in
lemma mul_sign {v w : V} (hv : dot v v = 1) (hw : signs w) : signs (mul v w) := by
  obtain ⟨a,b,c,d⟩ := v
  obtain ⟨x,y,z,t⟩ := w
  simp only [dot] at hv
  have one : (a = 0 ∨ a=1 ∨ a= -1) ∧ (b = 0 ∨ b=1 ∨ b= -1) ∧
      (c = 0 ∨ c=1 ∨ c= -1) ∧ (d = 0 ∨ d=1 ∨ d= -1) := by
    have := mul_self_nonneg a
    have := mul_self_nonneg b
    have := mul_self_nonneg c
    have := mul_self_nonneg d
    refine ⟨pm _ ?_,pm _ ?_,pm _ ?_,pm _ ?_⟩ <;> linarith
  simp only [signs] at hw
  obtain ⟨hx,hy,hz,ht⟩ := hw
  rcases one with ⟨rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl⟩ <;>
    norm_num at hv
  all_goals simp [signs,mul]
  all_goals omega

variable {F H : Type} [AddCommGroup F] [Fintype F] [AddCommGroup H] [Fintype H]

def total (A : F → V) (x : F) := ∑ t, dot (A t) (A (t+x))

lemma factor (A : F → V) (B : H → V) (hb : ∀ t, B (-t) = B t) (x : F) (y : H) :
    (∑ z : F × H, dot (mul (A z.1) (B z.2)) (mul (A (z.1+x)) (B (z.2+y)))) =
      total A x * total B y := by
  rw [Fintype.sum_prod_type]
  unfold total
  rw [sum_mul]
  refine sum_congr rfl (fun u _ => ?_)
  let a := A u
  let c := A (u+x)
  let f := fun t => dot (mul a (B t)) (mul c (B (t+y)))
  let g := fun t => dot (mul a (B (t+y))) (mul c (B t))
  have he : ∑ t, f t = ∑ t, g t := by
    symm
    refine Fintype.sum_equiv ((Equiv.neg H).trans (Equiv.subRight y)) _ _ (fun t => ?_)
    change _ = dot (mul a (B (-t-y))) (mul c (B (-t-y+y)))
    rw [sub_add_cancel,show -t-y = -(t+y) by abel,hb,hb]
  change (∑ t, f t) = dot a c * _
  have h : (∑ t, f t) + ∑ t, g t = 2 * dot a c * ∑ t, dot (B t) (B (t+y)) := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun t _ => polar _ _ _ _)
  rw [← he] at h
  linarith

open OMA.S_arxiv_2203_16439

set_option maxHeartbeats 950000 in
theorem compose [DecidableEq F] [DecidableEq H] (p q : ℕ)
    (pc : Fintype.card F = p^2) (qc : Fintype.card H = q^2)
    (T : Fin 4 → F → ℤ)
    (hu : ∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x))
    (ht : ∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0)
    (ha : ∀ s, (∑ i, GS.corr (T i) (T i) s) = if s=0 then (p:ℤ)^2 else 0)
    (A B C D : H → ℤ)
    (hA : ∀ x, A x = 1 ∨ A x = -1) (hB : ∀ x, B x = 1 ∨ B x = -1)
    (hC : ∀ x, C x = 1 ∨ C x = -1) (hD : ∀ x, D x = 1 ∨ D x = -1)
    (sA : ∑ x, A x = (q:ℤ)) (sB : ∑ x, B x = (q:ℤ))
    (sC : ∑ x, C x = (q:ℤ)) (sD : ∑ x, D x = (q:ℤ))
    (hs : ∀ s, GS.corr A A s + GS.corr B B s + GS.corr C C s + GS.corr D D s = if s=0 then 4*(q:ℤ)^2 else 0)
    (he : ∀ y, A (-y) = A y ∧ B (-y) = B y ∧ C (-y) = C y ∧ D (-y) = D y) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  let L : F → V := fun x => (T 0 x,T 1 x,T 2 x,T 3 x)
  let R : H → V := fun y => (A y,B y,C y,D y)
  let M : F × H → V := fun z => mul (L z.1) (R z.2)
  have pmM (z : F × H) : signs (M z) :=
    mul_sign (v := L z.1) (w := R z.2) (hu z.1) ⟨hA _,hB _,hC _,hD _⟩
  refine GS.regular (W := F × H) (p*q) (by simp [Fintype.card_prod,pc,qc,mul_pow])
    (fun z => (M z).1) (fun z => (M z).2.1) (fun z => (M z).2.2.1) (fun z => (M z).2.2.2)
    (fun z => (pmM z).1) (fun z => (pmM z).2.1) (fun z => (pmM z).2.2.1)
    (fun z => (pmM z).2.2.2) ?_ ?_ ?_ ?_ ?_
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · simp [M,L,R,mul,Fintype.sum_prod_type,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_mul,ht,sA,sB,sC,sD]
  · rintro ⟨x,y⟩
    have hR (u : H) : R (-u) = R u := by
      obtain ⟨a,b,c,d⟩ := he u
      simp only [R,a,b,c,d]
    have hL : total L x = if x=0 then (p:ℤ)^2 else 0 := by
      rw [← ha, Fin.sum_univ_four]
      simp only [total,dot,L,sum_add_distrib,GS.corr]
    have hr : total R y = if y=0 then 4*(q:ℤ)^2 else 0 := by
      rw [← hs]
      simp only [total,dot,R,sum_add_distrib,GS.corr]
    have ff := factor L R hR x y
    rw [hL,hr] at ff
    simp only [GS.corr,← sum_add_distrib,M,Prod.fst_add,Prod.snd_add]
    change (∑ z : F × H, dot (mul (L z.1) (R z.2))
      (mul (L (z.1+x)) (R (z.2+y)))) = _
    rw [ff]
    by_cases h : x=0 <;> by_cases k : y=0 <;> simp [h,k]
    all_goals ring

def EvenSigns (q : ℕ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (A B C D : H → ℤ), Fintype.card H = q^2 ∧
    (∀ x, A x = 1 ∨ A x = -1) ∧ (∀ x, B x = 1 ∨ B x = -1) ∧
    (∀ x, C x = 1 ∨ C x = -1) ∧ (∀ x, D x = 1 ∨ D x = -1) ∧
    (∑ x, A x = q) ∧ (∑ x, B x = q) ∧ (∑ x, C x = q) ∧ (∑ x, D x = q) ∧
    (∀ x, A (-x) = A x ∧ B (-x) = B x ∧ C (-x) = C x ∧ D (-x) = D x) ∧
    (∀ s, GS.corr A A s + GS.corr B B s + GS.corr C C s + GS.corr D D s =
      if s=0 then 4*(q:ℤ)^2 else 0)

lemma three : EvenSigns 3 := by
  let A : ZMod 3 × ZMod 3 → ℤ := fun t => if t.2 = 0 then -1 else 1
  let B : ZMod 3 × ZMod 3 → ℤ := fun t => if t.1 = 0 then -1 else 1
  let C : ZMod 3 × ZMod 3 → ℤ := fun t => if t.1 = t.2 then -1 else 1
  let D : ZMod 3 × ZMod 3 → ℤ := fun t => if t.1 + t.2 = 0 then -1 else 1
  refine ⟨ZMod 3 × ZMod 3,inferInstance,inferInstance,inferInstance,A,B,C,D,?_⟩
  unfold A B C D
  decide +kernel

/-- The four symmetric difference blocks on the additive plane of order 49,
from the example of Đoković, Supplementary difference sets with symmetry
for Hadamard matrices, Section 5.5. Bit u+7v records membership of u+vx.
The kernel verifies every character-free autocorrelation directly. -/
def entry (m : ℕ) (x : ZMod 7 × ZMod 7) : ℤ :=
  if (m >>> (x.1.val + 7*x.2.val)) % 2 = 1 then -1 else 1

set_option maxHeartbeats 950000 in
lemma seven_even : EvenSigns 7 := by
  refine ⟨ZMod 7 × ZMod 7,inferInstance,inferInstance,inferInstance,
    entry 141964898026087,entry 260081769934501,entry 370435662173477,entry 213863587022361,?_⟩
  decide +kernel

def Design (p : ℕ) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Fintype F) (_ : DecidableEq F)
    (T : Fin 4 → F → ℤ), Fintype.card F = p^2 ∧
    (∀ x, UnitRow (T 0 x) (T 1 x) (T 2 x) (T 3 x)) ∧
    (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
    (∀ s, (∑ i, GS.corr (T i) (T i) s) = if s=0 then (p:ℤ)^2 else 0)

lemma lift (p q : ℕ) (hT : Design p) (hq : EvenSigns q) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨F,_,_,_,T,pc,hu,ht,ha⟩  := hT
  obtain ⟨H,_,_,_,A,B,C,D,qc,hA,hB,hC,hD,sA,sB,sC,sD,he,hs⟩ := hq
  exact compose p q pc qc T hu ht ha A B C D hA hB hC hD sA sB sC sD hs he

lemma from_power (p : ℕ) (hpp : IsPrimePow p) (hp : p%4=1) : EvenSigns p := by
  classical
  obtain ⟨B,F,hB,tB,hF,tF,ι,bp,pc⟩ := fields_for_square p hpp
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨gen,ord⟩ := generator g hg
  rw [pc] at ord
  have hp2 : 2 < p := by have := hpp.one_lt; omega
  obtain ⟨h0,hl,hs,hac⟩ := GaloisLines.line_indicators p bp ι hp2 pc g ord gen
  obtain ⟨A,B,C,D,hA,hB,hC,hD,sA,sB,sC,sD,eA,eB,eC,eD,tot⟩ :=
    QuarticGS.Pair.pair_from_lines p hp pc g ord gen _ h0 hl hs hac
  exact ⟨F,inferInstance,tF,inferInstance,A,B,C,D,pc,hA,hB,hC,hD,sA,sB,sC,sD,
    fun x => ⟨eA x,eB x,eC x,eD x⟩,tot⟩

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


def a9 : Fin 4 → ℕ := ![4731283611162634879471,141671282750550498607120,4565586609758242332160,2266883486257786973593600]
def b9 : Fin 4 → ℕ := ![1405123152459333697,75557863731411994804240,719425833633029774336,1662273002005301366358016]
def t9 : Fin 4 → Fin 81 → ℤ := input a9 b9

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok9 : cert 512 t9 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val9 :
    (∀ x, t9 0 x*t9 0 x + t9 1 x*t9 1 x + t9 2 x*t9 2 x + t9 3 x*t9 3 x = 1) ∧
    (∀ i, ∑ x, t9 i x = if i=0 then (9:ℤ) else 0) := by
  decide +kernel

theorem ac9 : ∀ s, (∑ i, ac (t9 i) s) = if s=0 then (9:ℤ)^2 else 0 := by
  exact decode 512 (by decide) t9 (by decide) (small a9 b9) ok9

theorem design9 : Design 9 :=
  ⟨Fin 81,inferInstance,inferInstance,inferInstance,t9,Fintype.card_fin _,
    val9.1,val9.2,ac9⟩

def a15 : Fin 4 → ℕ := ![1645518090789340032843883446523765637142818454585407030457016959,417958194241399635035878670384558852852411920349689797028496825728,14323673656582002555746116548659113193501782800440973127820012158976,39176615965387088058519191071549065535282951305835896630328254496768]
def b15 : Fin 4 → ℕ := ![67429803860898030135226930936546511694544633547634778668,332391931956130539287688868363141492535228773993962028115091800064,14322844476550811724431535721890116710218629985378143644965031378944,38754925543569266511821854310395101323554685266857466499851545575424]
def t15 : Fin 4 → Fin 225 → ℤ := input a15 b15

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok15 : cert 2048 t15 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val15 :
    (∀ x, t15 0 x*t15 0 x + t15 1 x*t15 1 x + t15 2 x*t15 2 x + t15 3 x*t15 3 x = 1) ∧
    (∀ i, ∑ x, t15 i x = if i=0 then (15:ℤ) else 0) := by
  decide +kernel

theorem ac15 : ∀ s, (∑ i, ac (t15 i) s) = if s=0 then (15:ℤ)^2 else 0 := by
  exact decode 2048 (by decide) t15 (by decide) (small a15 b15) ok15

theorem design15 : Design 15 :=
  ⟨Fin 225,inferInstance,inferInstance,inferInstance,t15,Fintype.card_fin _,
    val15.1,val15.2,ac15⟩

def a17 : Fin 4 → ℕ := ![7588608142781448935921973904253318293439958099703729570876461924514552493224623871,3870160683844022848981593429953631567384613271234846265494443535402383311715113632000,7573671077230608100094127255773903757833719812570137198333817930881984025258229760,990761149856509249404746886762528021411476414645548314748664299971061214176833154580480]
def b17 : Fin 4 → ℕ := ![1446164322522470257225762936802689237559478823202941991269376536951140650037,2610461323928323439133593174279403731615412554789568279645855281684865351824955146496,189551650092701949746978558742925175104290770719264351889362057783812945603723264,617768707727781844730998533050148450701188539785188447203117940094470825414008942624768]
def t17 : Fin 4 → Fin 289 → ℤ := input a17 b17

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok17 : cert 2048 t17 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val17 :
    (∀ x, t17 0 x*t17 0 x + t17 1 x*t17 1 x + t17 2 x*t17 2 x + t17 3 x*t17 3 x = 1) ∧
    (∀ i, ∑ x, t17 i x = if i=0 then (17:ℤ) else 0) := by
  decide +kernel

theorem ac17 : ∀ s, (∑ i, ac (t17 i) s) = if s=0 then (17:ℤ)^2 else 0 := by
  exact decode 2048 (by decide) t17 (by decide) (small a17 b17) ok17

theorem design17 : Design 17 :=
  ⟨Fin 289,inferInstance,inferInstance,inferInstance,t17,Fintype.card_fin _,
    val17.1,val17.2,ac17⟩

def a21 : Fin 4 → ℕ := ![2707686538658749549272352802207112704956679647284659759448093146000054258945225420787091281336152051899562215713917122218294271,5539924017745930434733650014229342707647221163715059453326742750186980941700146201477639978076659177518910523306244573855116952576,2706361845102954076388214651729312126694707129938932657132424175776531513874880813609827794910558379006507381754017306210467840,5672882195493299140278232938543352145505344257819180062903398857831235680858448309678155546804124950055507383456050802597455529508864]
def b21 : Fin 4 → ℕ := ![28247544504733957189635058682298420692850483594630437850220854214919128259101173428512614280987394469335980477025136837,3530821563606975172744393263084565627105037570947145072489875609979523193501232761065073691286344303292183627945373924982574285824,59239394453205297560573355912538793235014249628966759156934914938048584864410575158373839598737264079489181425982809068011520,3366021008662669239528252652410804434764741577854039954425614395477237500094389205670973747797196151085659392017869476021395913703424]
def t21 : Fin 4 → Fin 441 → ℤ := input a21 b21

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok21 : cert 4096 t21 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val21 :
    (∀ x, t21 0 x*t21 0 x + t21 1 x*t21 1 x + t21 2 x*t21 2 x + t21 3 x*t21 3 x = 1) ∧
    (∀ i, ∑ x, t21 i x = if i=0 then (21:ℤ) else 0) := by
  decide +kernel

theorem ac21 : ∀ s, (∑ i, ac (t21 i) s) = if s=0 then (21:ℤ)^2 else 0 := by
  exact decode 4096 (by decide) t21 (by decide) (small a21 b21) ok21

theorem design21 : Design 21 :=
  ⟨Fin 441,inferInstance,inferInstance,inferInstance,t21,Fintype.card_fin _,
    val21.1,val21.2,ac21⟩

def a25 : Fin 4 → ℕ := ![4149515653583801935696936089163129159585961484132145982046700798987161164738655786167266075759665076899672774624200813697088039912414812206122542738461053954152373728050496319434751,33984532509174294718290478071782361931194036674542710629706221348763323429427002664077623104655558568000454812038957549910151356928031089941692144280441605789964838279179292556262461440,43850755529106935701741569297641211674463462723956606362492602379360146777812839962918301919200499427034365691195193075810857051150983353636388081053268310236894652200428453492707483975680,95349893777826830738621615345841252643165041906842423269926793516996881707759818616376849284245035117117881343162596104605432794293679989426627225993696784484225133470791959174093272514560]
def b25 : Fin 4 → ℕ := ![2066310766773042922647541952972591619373669710092976226728683621199614417841464881011288877307576768311235976693113066879406531363953001297418765034848493116590417854890477,24365955420507896411013828705539957348929837383673964450419829090146115633031467795003299844915426542780579396915555322328469067502348236961946428093488365358854565611934255864952672256,35148587881976263637436171270690380884605380499964448223737553839218114163532987658798106393824504082775320879302600244761233062052427022080187611662534372802255489407573596198435167404032,76857793411307212172957297294765959124469635028244184624988998517864589281959927919567358907170253420767146839257750233557338708120606011572263627266524163883453514437223530861529567068160]
def t25 : Fin 4 → Fin 625 → ℤ := input a25 b25

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok25 : cert 4096 t25 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val25 :
    (∀ x, t25 0 x*t25 0 x + t25 1 x*t25 1 x + t25 2 x*t25 2 x + t25 3 x*t25 3 x = 1) ∧
    (∀ i, ∑ x, t25 i x = if i=0 then (25:ℤ) else 0) := by
  decide +kernel

theorem ac25 : ∀ s, (∑ i, ac (t25 i) s) = if s=0 then (25:ℤ)^2 else 0 := by
  exact decode 4096 (by decide) t25 (by decide) (small a25 b25) ok25

theorem design25 : Design 25 :=
  ⟨Fin 625,inferInstance,inferInstance,inferInstance,t25,Fintype.card_fin _,
    val25.1,val25.2,ac25⟩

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

def a33 : Fin 4 → ℕ := ![772103322337620399618935186457516636697429028136615192604502353470178437845046768307638147775331708238432888659364112950142204550122898941268243418124310999628957817083774292917007660468477081322525926195121650683898147568441498329284442086612201149905654872804117406075460518221314656483556056317207636122173647552511,101199582447010813704076135284174817448006949618214911619760274708766643590170333329103501635523948080695178081283198142284266725312666050293659647068074944242981735524012446129073751742146638200804311602742295304554016050006752050985627436805475384285624301075686636165644199701834231688694777306389823025029970327926538240,772097431476987455082373570158916740064220241172167351208724390595670349275798702364159854208304728790543840968600790600483869376309908181674416386229527715694611966620584537173662272087333999890642918491470620073206777240229478046276240081507658428260940574202847769213447937615622770630217036065849756311140056432640,6632215835247306577546255590448889385965990915760141450098541395754901856254632569501583278955258169526573035250875279886314064889306294057495194306668391613810201261635432733040363729050498433875732821763423323424743036443705398787596048754914172698671518729329301027047730510623262816906055457912232851029984544856510006558720]
def b33 : Fin 4 → ℕ := ![1265203648514642556547501381413692306258868072212647619396827679088693662902606094340178006943511783653926784062573505743329995299350546298584896407466015876749674808644326091875696774336945574099476545880211036218257089573983800966577218836826898602900559964426492079105926040955251209619845325461105413269,66882678186387920395532825142591449014113698260983644242710956055357194302103096668765633718536734176246755943420438337275069916623101521494783459963723605451539603346327352100753717423987847757774818645681195511068140060117336218123823351052363828763136531187451091613192767061640896659678727637467585990547002787979395072,10868016586300537515149987298509869886152919539205310533691371544879869338482644691850478322276096949453904454097748689577164466878660247820872271559492720694882598501478097225025960295525794845798986066596841887533241473275571770567789654820333642708326138910154245832299844216531257719850061425124425088044034424832,4307018749252916303231924730505200839284747782495986837302963032062951604504418493894796889308364964501354638476129435429939623599663778842871017282474507331745612889752682255316758792964742469536089253201296920495049057305217758511356335912282915322996613357524044581487421346606616924808783322309212648849043025036329286107136]
def t33 : Fin 4 → Fin 1089 → ℤ := input a33 b33

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok33 : cert 8192 t33 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val33 :
    (∀ x, t33 0 x*t33 0 x + t33 1 x*t33 1 x + t33 2 x*t33 2 x + t33 3 x*t33 3 x = 1) ∧
    (∀ i, ∑ x, t33 i x = if i=0 then (33:ℤ) else 0) := by
  decide +kernel

theorem ac33 : ∀ s, (∑ i, ac (t33 i) s) = if s=0 then (33:ℤ)^2 else 0 := by
  exact decode 8192 (by decide) t33 (by decide) (small a33 b33) ok33

theorem design33 : Design 33 :=
  ⟨Fin 1089,inferInstance,inferInstance,inferInstance,t33,Fintype.card_fin _,
    val33.1,val33.2,ac33⟩

def a37 : Fin 4 → ℕ := ![93746319107609769608639488893391374952154543552478860645678455806544863706368872795948337009799469689493765992385132363794540879677051051898030899863122344794559150180124174719998905158098594205348462809202018098906381783227398320307209942128948663040938379138230550498376102347659637830707534797361334350109746134474753998164441632079423261260739906572286570986401233552286158936654952388932634673151,49149882659424851777089678363345477906508719492183763966231199041176489100862493135390418257206224357751676265318934640346369366283122026082604722303331154293250507831764614488618592319722183331962173700773773748924244313068860838273119421547138683693237017220230923145071972545853773959421950577779952225555125567448983526348770861266144320867771747219140921389733340151723985604918240855199364229677449216,4689801393829176964345898684407452473463095774600749098884016656063990872956238382460696204281359426415685197650989253264273963099527893895717983768649562872059949824899713458467802885379660538497905006055427538054611057141696366024016159325225358581962262475370489212866072138064886789786571585752757468484048414822796494347825776338047419120365481739829625890060457770293164523772791658994048159396572361129984,8194545446136837633929582168264431808139676658228376859981665273644570740995453509005774945281296977952469443693183362237595067436691575518986135321109421047577569783863510073727859593270441474971903971265805713070690128833206426101731904528767966032318819333734931260556227439441339636494593053243712941760562129497663608763224609677648187392320734213020413894758734814004969335094177609792574274418259640975360]
def b37 : Fin 4 → ℕ := ![178203252505698258147107861954719524879785718390518207437187382361463629023569538773159590807049626216502555679816636159057221104245440492904903765551116533068038067414003970992299685651303338947887557815055046829666333731509826614744089264178182145804790463453102737670163155443087290120245973957037132081688348411078118025403782081078897079999600203149309427220511588935721046660618661,31792751676731224116209788262118502056325684225120736259510955635881654897457414257289171941490083055384791857061617484591926593309457292839824145554842220677924683211860268178339999859602737772649895616158188000342323878829139727146679145749602143903778273249870390815285251036206910780075622541014049352651178500510327006929540541914381070854422704719725785873867840414019385507734211064764525820880617472,3279784181247192878288823583235475717084265619742040629393337030653229534411923511149834465001744085113861007660897240220766352101674802316201752547539140675367161522938758002260349430834215154002753700819707210248714771918173954813785987963644595401454440261810355900289903482034022489225731206344487222966699934755855316815476697349247861576212121696056140539972038353732009784370028993762254419851675651014656,6483336603719660154573179980515433137318745941810174328987617986205522129749679389725142095442337937524892492111982579737984222565216170132306614964918295429882891017259308153680454582068815791786614137743266350481833745164674430139572321822958506320267043377029750137062863626071302307877974472827248799726134034368000944888867188148164807394187491804391196711386226690399283828452338049369951509558081729069056]
def t37 : Fin 4 → Fin 1369 → ℤ := input a37 b37

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok37 : cert 8192 t37 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val37 :
    (∀ x, t37 0 x*t37 0 x + t37 1 x*t37 1 x + t37 2 x*t37 2 x + t37 3 x*t37 3 x = 1) ∧
    (∀ i, ∑ x, t37 i x = if i=0 then (37:ℤ) else 0) := by
  decide +kernel

theorem ac37 : ∀ s, (∑ i, ac (t37 i) s) = if s=0 then (37:ℤ)^2 else 0 := by
  exact decode 8192 (by decide) t37 (by decide) (small a37 b37) ok37

theorem design37 : Design 37 :=
  ⟨Fin 1369,inferInstance,inferInstance,inferInstance,t37,Fintype.card_fin _,
    val37.1,val37.2,ac37⟩

def a39 : Fin 4 → ℕ := ![133799217645436384710243014047926589912602954074091166720754348849019372134811162304217463265981510953856820758672461626274438182278105684504813028342416591529541602637906212118372228175921987227965778745742640624859710106337444261824806252049830998342201913048810801080429699358581534326421837913272092561913139152404156569540347342926899226767706882774821769925626157632423048304191493752283351637068301782442014150089683546968847067237312888831,140298380843300864403985608197104024627271810785455315855887184857096933634029557116680182993387263613324130813396191941484004726334897284048789205712142103346331084295765444996258493192001161871705232141585037024388826652269755507030632110959729402230303469994533306620584865391957221987950092515261372205848900518372575496432432313659500661475967502263996600023744550659124642446086235648390646013909836902461320081667828978108070094238845415754039296,12955177197220150311825640136937560740402879885771611363975335727943765438455864413883166467023868040433766205833875163334255637139407139994409666707766685450354200178357899741512433391815524230395187518060991208735526926229888205539856251595171872747287686331555227286387491142295861220965113638726876663315098162749517601115278418804643605195829589857670543022584269392391866470993973033617217990764913439984623488373299327104216845939331443886101889024000,60601580298486172397329210838822921044359443203972558556702925197437042536898054470468760185952362566051066640993320000204095779131293695964407481427494183771754154922149149876817691417775594025522314905732191834512875046329848566718092581680433009617140856655643217064054970394170958370372839947160151519698281595654432477215849068718244772301420035065579658025375244330090058426831104847372525107693860412036060225413397297695458139677529816723980785025024]
def b39 : Fin 4 → ℕ := ![7622406946324775349057995261349528578189794433537552549288106773355685062281573230456320664335295085960513166510826347139002758019387099695842277892115048836891824779528805043021947262696633337960557721496552281345376089296159538868140440909230309183952105363702216230176789970051568728848951680263364645470937601137842074470460857306893213374050661743184167770538052331283039734998148824314109046783774359537134320610553151292120578,104965218644375925239751984563786513585825210597723383562251808424070186050183619247326058563364293106126045789941202816422265170963536169447477086650131052937998482865516756821156644149274750275460551654214105691459350076843659982491130394130148009733025101926665153944391663813720963741466880994452946160152496193414403735052219630551038651299144584597019007719188775992201003604095940169439980740126624353265723373193374479726856054917718728433991680,2608993666457365936977041948190054493683878422357861465881673986599309513659030844719786728248790663120842776611894848391125888648223103266142473947587407250065875682844560073620808485716920121639303771234467156715418541281101667647513353501704849551202403603086812355173227570540684452865415927910806938330829208725543121059392106127834762664126788567967349846507527199708574839711681060365612682090559257910056328790017940304628475560238626215700146946048,42139260254073411558554308538491187424626665920236290888389780539733121539679143532023078316803612956068727741943868504630842909791332760105221410933590601015039152872718390470450227356349033923422566696775116589339851643251569365554603307561691463783766906281547027887437757043840326550666805675100495419874555677897158179952378763014198190014282760891744342363812970621990132209617618305518938511402730066653781751339328297385844295924076351804641481064448]
def t39 : Fin 4 → Fin 1521 → ℤ := input a39 b39

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok39 : cert 8192 t39 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val39 :
    (∀ x, t39 0 x*t39 0 x + t39 1 x*t39 1 x + t39 2 x*t39 2 x + t39 3 x*t39 3 x = 1) ∧
    (∀ i, ∑ x, t39 i x = if i=0 then (39:ℤ) else 0) := by
  decide +kernel

theorem ac39 : ∀ s, (∑ i, ac (t39 i) s) = if s=0 then (39:ℤ)^2 else 0 := by
  exact decode 8192 (by decide) t39 (by decide) (small a39 b39) ok39

theorem design39 : Design 39 :=
  ⟨Fin 1521,inferInstance,inferInstance,inferInstance,t39,Fintype.card_fin _,
    val39.1,val39.2,ac39⟩

def a41 : Fin 4 → ℕ := ![48886943915606347616028133378502822136393147603273478659345014137234555315957127604860123772917488651797092000497967031687368188698102561327636905565863901855201811048227069011477537193999298060295350198684475481124646470536245097334059777665806912727081362270729144322683801099850437415662271202341181671751684156522002847011217376371547173570676880681661326203202133611603009400326480152078628852734746423068095173190201049906541972879793318166826446661940076462367074174814292064698763313151,102523254432567229746827149866082722337450682675439444452355955626167897848365869075477900134693286516418990856899717305898786248809083481000244859946193810362307574669724802685796935245954605348623075454191995360043261931365675316088071262548146495749343908557183962896904839372224443136310413417302897630313644358906140484906907714994298132297440507210634739337847820365312766960988711978891943755384046896379139089685962372617504333359421355707236107000149195976125785915602471264979985371050803200,48886920604450475267469259973559341216622484225641740605617221085486320238980461119441416135442601576307502951983805581766362454127231228144933838723822109128507062883859775505311707626231937937308837966031374645659698608952624310940978237216329418564196283638161570970844932036885774728097214415250302400188004528022653449157996273378553915689626109719270941727694975627315970395403787530457031902013798850370272788250255015417131833337484059732768837388062685471507546115532677736452797235200,107503424039883615522320125792316119849942912266282597618153862150825572655435711573645909555861192225596875501629555980184960867475596035951507860520378226969299306869065794365183772839776062860349448954921090150184760889406599009741589367888400562221287064917849970486324657045058916525922910432617548484174235859190936478164225150381318692666913214847495377867009278997948901023675332265411196702337255603969836230090656624166649156414716435790803848254224086587842403819290915252675910211688435862732800]
def b41 : Fin 4 → ℕ := ![491457252329239071999533056354424540773801664777088156527415449213247530823838238850874997145314416597255798857952000659649766615760433566968597783551332553618779879604506964943490719989639008441846400069237717670874065465928377305116182566229982885372730327931835161243928403251593722160397560746513795623975895077540760571033333092400666124335037692587193408442738545272722616916914574565304896314651133509822650951174096304554824093299165578694744858707086375558078554827676019,82740174838247805355797151688688087933595752479596329631513889474599024144856688458841638630585152996930743087898012254889524641707460380462255742331261990314098399118480220644888948605762277567948326243269475210218672113765059773035833520864921759657715946920304894340436227791301432413825217602062140333975415163629349257568826768220806550217324112097502552066015402794054611349536955389466451324972611781168433886395885945776195869169844985562479086232256760722915172699674763762128048372006780928,1080725926981684039067332507808347334411927902109715982763722924092215638856231936273630181210255123718495901571632181132919738769143307791308810899181777397139183629865152271128677533905683565876061713036746649267351663477405203944202154499600471493886287628069075168060653700888646211446310992124506057275371967747252892628474088988573685101667270064395356553362517350086448413667582658736912693481434973093453518776046317390443439615441498915394838915668772552983644635855109370632954970112,86778943531461963665395130584542575379490050613565148748093204006430626848747678803147312958526298125177156188034389789846422027439604084591089801162888310339350991412679888815216419285217274974020612333644783100133990745872051399895522686935539238746060424950265516106536645722970942789676607690290216264778658568067500366556197660472837366259312623173901849702801146324912118243124843412225252336213000909566786612862080824376306163531421531899754462481620679310103573994224429609176654164499620532584448]
def t41 : Fin 4 → Fin 1681 → ℤ := input a41 b41

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
theorem ok41 : cert 16384 t41 = 0 := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem val41 :
    (∀ x, t41 0 x*t41 0 x + t41 1 x*t41 1 x + t41 2 x*t41 2 x + t41 3 x*t41 3 x = 1) ∧
    (∀ i, ∑ x, t41 i x = if i=0 then (41:ℤ) else 0) := by
  decide +kernel

theorem ac41 : ∀ s, (∑ i, ac (t41 i) s) = if s=0 then (41:ℤ)^2 else 0 := by
  exact decode 16384 (by decide) t41 (by decide) (small a41 b41) ok41

theorem design41 : Design 41 :=
  ⟨Fin 1681,inferInstance,inferInstance,inferInstance,t41,Fintype.card_fin _,
    val41.1,val41.2,ac41⟩

end Pack

theorem regular (p q : ℕ)
    (hp : p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41)
    (hq : q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1)) :
    ∃ M : Matrix (Fin ((2*(p*q))^2)) (Fin ((2*(p*q))^2)) ℤ, IsHadamardMatrix M ∧
      M.mulVec (fun _ => 1) = ((2*(p*q) : ℕ) : ℤ) • (fun _ => 1) := by
  have hT : Design p := by
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Pack.design9
    · exact Pack.design15
    · exact Pack.design17
    · exact Pack.design21
    · exact Pack.design25
    · exact Pack.design31
    · exact Pack.design33
    · exact Pack.design37
    · exact Pack.design39
    · exact Pack.design41
  apply lift p q hT
  rcases hq with rfl|rfl|⟨h,hq⟩
  · exact three
  · exact seven_even
  · exact from_power q h hq

end QLift
end HadYang

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  HadYang.QLift.regular
