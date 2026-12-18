import OMAReductions.R_oeis_a317851_R1
import Mathlib

namespace OeisA317851H2

open Finset
open scoped Classical

noncomputable section

private def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))

private lemma zeta_pow_self {m : ℕ} (hm : 0 < m) : zeta m ^ m = 1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hmC]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_pow_ne_one {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    zeta m ^ k ≠ 1 := by
  intro hpow
  rw [zeta, ← Complex.exp_nat_mul] at hpow
  rcases Complex.exp_eq_one_iff.mp hpow with ⟨q, hq⟩
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) / (m : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) / (m : ℂ))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) := by ring
      _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by ring
  have h2 : (k : ℂ) / (m : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI h1
  have h3 : (k : ℂ) = (q : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp h2
  have h4 : ((k : ℤ) : ℂ) = ((q * (m : ℤ) : ℤ) : ℂ) := by
    push_cast
    exact h3
  have h5 : (k : ℤ) = q * (m : ℤ) := Int.cast_injective h4
  rcases le_or_gt q 0 with hq0 | hq1
  · have : q * (m : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0 (by omega)
    omega
  · have : (m : ℤ) ≤ q * (m : ℤ) := by nlinarith
    omega

private def chi (m : ℕ) (a : ZMod m) : ℂ :=
  zeta m ^ a.val

private lemma chi_zero (m : ℕ) : chi m 0 = 1 := by
  simp [chi, ZMod.val_zero]

private lemma chi_ne_zero (m : ℕ) (a : ZMod m) : chi m a ≠ 0 := by
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

private lemma chi_add {m : ℕ} [NeZero m] (hm : 0 < m) (a b : ZMod m) :
    chi m (a + b) = chi m a * chi m b := by
  simp only [chi, ← pow_add]
  have hval : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
  have hdiv : m * ((a.val + b.val) / m) + (a.val + b.val) % m = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) m
  rw [← hdiv, hval, pow_add, pow_mul, zeta_pow_self hm, one_pow, one_mul]

private lemma chi_sum {m : ℕ} [NeZero m] (hm : 0 < m) {ι : Type*} (s : Finset ι)
    (f : ι → ZMod m) :
    chi m (∑ i ∈ s, f i) = ∏ i ∈ s, chi m (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add hm, ih]

private lemma chi_neg_mul {m : ℕ} [NeZero m] (hm : 0 < m) (a b : ZMod m) :
    chi m (-a) * chi m b = chi m (b - a) := by
  rw [← chi_add hm, neg_add_eq_sub]

private lemma chi_ne_one {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    chi m a ≠ 1 := by
  have hlt : a.val < m := ZMod.val_lt a
  have hpos : 0 < a.val := by
    by_contra h0
    push Not at h0
    apply ha
    exact (ZMod.val_eq_zero a).mp (by omega)
  exact zeta_pow_ne_one hpos hlt

private lemma sum_chi_mul {m : ℕ} [NeZero m] (hm : 0 < m) (y : ZMod m) :
    ∑ x : ZMod m, chi m (x * y) = if y = 0 then (m : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [chi_zero, ZMod.card]
  · rw [if_neg hy]
    have hshift : chi m y * (∑ x : ZMod m, chi m (x * y)) = ∑ x : ZMod m, chi m (x * y) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod m, chi m y * chi m (x * y)
            = ∑ x : ZMod m, chi m ((x + 1) * y) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [← chi_add hm]
              congr 1
              ring
        _ = ∑ x : ZMod m, chi m (x * y) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun x => chi m (x * y))
    have hsub : (chi m y - 1) * (∑ x : ZMod m, chi m (x * y)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (chi_ne_one hy))

private def dot {m n : ℕ} (x y : Fin n → ZMod m) : ZMod m :=
  ∑ i : Fin n, x i * y i

private lemma dot_zero_right {m n : ℕ} (x : Fin n → ZMod m) : dot x 0 = 0 := by
  simp [dot]

private lemma dot_add_right {m n : ℕ} (x y z : Fin n → ZMod m) :
    dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right {m n : ℕ} (x y z : Fin n → ZMod m) :
    dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma sum_chi_dot {m n : ℕ} [NeZero m] (hm : 0 < m) (y : Fin n → ZMod m) :
    ∑ x : Fin n → ZMod m, chi m (dot x y) = if y = 0 then (m : ℂ) ^ n else 0 := by
  have hrewrite :
      ∑ x : Fin n → ZMod m, chi m (dot x y) =
        ∏ i : Fin n, ∑ a : ZMod m, chi m (a * y i) := by
    calc
      ∑ x : Fin n → ZMod m, chi m (dot x y)
          = ∑ x : Fin n → ZMod m, ∏ i : Fin n, chi m (x i * y i) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            exact chi_sum hm Finset.univ (fun i => x i * y i)
      _ = ∏ i : Fin n, ∑ a : ZMod m, chi m (a * y i) :=
            (Fintype.prod_sum (fun (i : Fin n) (a : ZMod m) => chi m (a * y i))).symm
  rw [hrewrite]
  by_cases hy : y = 0
  · subst hy
    rw [if_pos rfl]
    simp [sum_chi_mul hm, chi_zero]
  · rw [if_neg hy]
    have hex : ∃ i : Fin n, y i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [sum_chi_mul hm, if_neg hi]

private def FT (m n : ℕ) [NeZero m] (g : (Fin n → ZMod m) → ℂ) (y : Fin n → ZMod m) : ℂ :=
  ∑ x : Fin n → ZMod m, g x * chi m (dot x y)

private def consEquiv (m n : ℕ) : ZMod m × (Fin n → ZMod m) ≃ (Fin (n + 1) → ZMod m) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp [Fin.cons_zero]
    · ext i
      simp [Fin.tail]
  right_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.cons_zero]
    · intro j
      simp [Fin.cons_succ, Fin.tail]

private lemma dot_cons {m n : ℕ} (a b : ZMod m) (x' y' : Fin n → ZMod m) :
    dot (Fin.cons a x') (Fin.cons b y') = a * b + dot x' y' := by
  simp [dot, Fin.sum_univ_succ]

private def alpha (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (m * alpha m n + (m - 2)) / (m - 1)

private lemma alpha_step_le {m a c : ℕ} (hm : 2 ≤ m) (h : m * a ≤ (m - 1) * c) :
    (m * a + (m - 2)) / (m - 1) ≤ c := by
  have hlt : m * a + (m - 2) < (c + 1) * (m - 1) := by
    set d := m - 2
    have hm1_eq : m - 1 = d + 1 := by omega
    have hm_eq : m = d + 2 := by omega
    rw [hm1_eq, hm_eq] at h ⊢
    nlinarith
  have hdiv : (m * a + (m - 2)) / (m - 1) < c + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
  omega

private lemma meshulam_uncertainty (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∀ (n : ℕ) (g : (Fin n → ZMod m) → ℂ),
      FT m n g 0 ≠ 0 →
      (∀ y : Fin n → ZMod m, y ≠ 0 → (∀ i, y i = 0 ∨ y i = 1) → FT m n g y = 0) →
      alpha m n ≤ (Finset.univ.filter (fun x => g x ≠ 0)).card := by
  intro n
  induction n with
  | zero =>
    intro g hg0 _
    simp only [alpha]
    have h0 : g 0 ≠ 0 := by
      intro hz
      apply hg0
      simp only [FT, dot_zero_right, chi_zero, mul_one]
      have hsum : ∑ x : Fin 0 → ZMod m, g x = g 0 := by
        rw [Finset.sum_eq_single (0 : Fin 0 → ZMod m)]
        · intro b _ hb
          exfalso
          exact hb (funext (fun i => Fin.elim0 i))
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum, hz]
    exact Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  | succ n ih =>
    intro g hg0 hgy
    have hmpos : 0 < m := by omega
    let suppCard : ZMod m → ℕ := fun a =>
      (Finset.univ.filter (fun x' : Fin n → ZMod m => g (Fin.cons a x') ≠ 0)).card
    let totalSupp : ℕ :=
      (Finset.univ.filter (fun x : Fin (n + 1) → ZMod m => g x ≠ 0)).card
    have hsum_supp : ∑ a : ZMod m, suppCard a = totalSupp := by
      simp only [suppCard, totalSupp, Finset.card_filter]
      rw [← Fintype.sum_prod_type (fun p : ZMod m × (Fin n → ZMod m) =>
        if g (Fin.cons p.1 p.2) ≠ 0 then 1 else 0)]
      exact Equiv.sum_comp (consEquiv m n) (fun x => if g x ≠ 0 then 1 else 0)
    have h1_ne_0 : (1 : ZMod m) ≠ 0 := by
      intro h10
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
      omega
    have hslice : ∀ c : ZMod m, alpha m n + suppCard c ≤ totalSupp := by
      intro c
      let hc : (Fin n → ZMod m) → ℂ := fun x' =>
        ∑ a : ZMod m, (chi m c - chi m a) * g (Fin.cons a x')
      have hFT_hc : ∀ y' : Fin n → ZMod m,
          FT m n hc y' =
            chi m c * FT m (n + 1) g (Fin.cons 0 y') -
              FT m (n + 1) g (Fin.cons 1 y') := by
        intro y'
        have h0 : FT m (n + 1) g (Fin.cons 0 y') =
            ∑ a : ZMod m, ∑ x' : Fin n → ZMod m, g (Fin.cons a x') * chi m (dot x' y') := by
          unfold FT
          rw [← Equiv.sum_comp (consEquiv m n), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x' _ => ?_))
          simp [consEquiv, dot_cons]
        have h1 : FT m (n + 1) g (Fin.cons 1 y') =
            ∑ a : ZMod m, ∑ x' : Fin n → ZMod m,
              chi m a * (g (Fin.cons a x') * chi m (dot x' y')) := by
          unfold FT
          rw [← Equiv.sum_comp (consEquiv m n), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x' _ => ?_))
          simp only [consEquiv, Equiv.coe_fn_mk, dot_cons, mul_one, chi_add hmpos]
          ring
        rw [h0, h1]
        unfold FT
        calc
          ∑ x' : Fin n → ZMod m, hc x' * chi m (dot x' y')
              = ∑ x' : Fin n → ZMod m, ∑ a : ZMod m,
                  ((chi m c - chi m a) * g (Fin.cons a x')) * chi m (dot x' y') := by
                refine Finset.sum_congr rfl (fun x' _ => ?_)
                simp only [hc, Finset.sum_mul]
          _ = ∑ a : ZMod m, ∑ x' : Fin n → ZMod m,
                (chi m c * (g (Fin.cons a x') * chi m (dot x' y')) -
                  chi m a * (g (Fin.cons a x') * chi m (dot x' y'))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x' _ => ?_))
                ring
          _ = ∑ a : ZMod m,
                (chi m c * (∑ x' : Fin n → ZMod m, g (Fin.cons a x') * chi m (dot x' y')) -
                  ∑ x' : Fin n → ZMod m, chi m a * (g (Fin.cons a x') * chi m (dot x' y'))) := by
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
          _ = chi m c * (∑ a : ZMod m, ∑ x' : Fin n → ZMod m, g (Fin.cons a x') * chi m (dot x' y')) -
                ∑ a : ZMod m, ∑ x' : Fin n → ZMod m,
                  chi m a * (g (Fin.cons a x') * chi m (dot x' y')) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
      have hhc0 : FT m n hc 0 ≠ 0 := by
        rw [hFT_hc 0]
        have hcons0 : Fin.cons (α := fun _ => ZMod m) (0 : ZMod m) (0 : Fin n → ZMod m) = 0 := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        have hcons1_ne : Fin.cons (α := fun _ => ZMod m) (1 : ZMod m) (0 : Fin n → ZMod m) ≠ 0 := by
          intro heq
          have h0 := congrFun heq 0
          simp only [Fin.cons_zero, Pi.zero_apply] at h0
          exact h1_ne_0 h0
        have hcons1_bin : ∀ i, Fin.cons (α := fun _ => ZMod m) (1 : ZMod m) (0 : Fin n → ZMod m) i = 0 ∨
            Fin.cons (α := fun _ => ZMod m) (1 : ZMod m) (0 : Fin n → ZMod m) i = 1 := by
          intro i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [hcons0, hgy _ hcons1_ne hcons1_bin, sub_zero]
        exact mul_ne_zero (chi_ne_zero m c) hg0
      have hhcy : ∀ y' : Fin n → ZMod m, y' ≠ 0 →
          (∀ i, y' i = 0 ∨ y' i = 1) → FT m n hc y' = 0 := by
        intro y' hy' hbin'
        rw [hFT_hc y']
        have hex : ∃ j : Fin n, y' j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hy' (funext hall)
        rcases hex with ⟨j, hj⟩
        have hne0 : Fin.cons (α := fun _ => ZMod m) (0 : ZMod m) y' ≠ 0 := by
          intro heq
          have := congrFun heq j.succ
          simp only [Fin.cons_succ, Pi.zero_apply] at this
          exact hj this
        have hne1 : Fin.cons (α := fun _ => ZMod m) (1 : ZMod m) y' ≠ 0 := by
          intro heq
          have := congrFun heq j.succ
          simp only [Fin.cons_succ, Pi.zero_apply] at this
          exact hj this
        have hbin0 : ∀ i, Fin.cons (α := fun _ => ZMod m) (0 : ZMod m) y' i = 0 ∨
            Fin.cons (α := fun _ => ZMod m) (0 : ZMod m) y' i = 1 := by
          intro i
          refine Fin.cases ?_ ?_ i
          · left; simp
          · intro k; exact hbin' k
        have hbin1 : ∀ i, Fin.cons (α := fun _ => ZMod m) (1 : ZMod m) y' i = 0 ∨
            Fin.cons (α := fun _ => ZMod m) (1 : ZMod m) y' i = 1 := by
          intro i
          refine Fin.cases ?_ ?_ i
          · right; simp
          · intro k; exact hbin' k
        rw [hgy _ hne0 hbin0, hgy _ hne1 hbin1, mul_zero, sub_zero]
      have hih : alpha m n ≤ (Finset.univ.filter (fun x' => hc x' ≠ 0)).card :=
        ih hc hhc0 hhcy
      have hsub : Finset.univ.filter (fun x' => hc x' ≠ 0) ⊆
          (Finset.univ.erase c).biUnion
            (fun a => Finset.univ.filter (fun x' => g (Fin.cons a x') ≠ 0)) := by
        intro x' hx'
        rw [Finset.mem_filter] at hx'
        rw [Finset.mem_biUnion]
        by_contra hnone
        push Not at hnone
        apply hx'.2
        change ∑ a : ZMod m, (chi m c - chi m a) * g (Fin.cons a x') = 0
        refine Finset.sum_eq_zero (fun a _ => ?_)
        by_cases hac : a = c
        · subst hac; simp
        · have hae : a ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩
          have hnot := hnone a hae
          rw [Finset.mem_filter] at hnot
          have hg0' : g (Fin.cons a x') = 0 := by
            by_contra hne
            exact hnot ⟨Finset.mem_univ x', hne⟩
          rw [hg0', mul_zero]
      have hle_bi : (Finset.univ.filter (fun x' => hc x' ≠ 0)).card ≤
          ∑ a ∈ Finset.univ.erase c, suppCard a :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have herase : suppCard c + ∑ a ∈ Finset.univ.erase c, suppCard a = totalSupp := by
        rw [← hsum_supp]
        exact Finset.add_sum_erase Finset.univ suppCard (Finset.mem_univ c)
      omega
    have hsum_all : ∑ c : ZMod m, (alpha m n + suppCard c) ≤ ∑ _c : ZMod m, totalSupp :=
      Finset.sum_le_sum (fun c _ => hslice c)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul, smul_eq_mul, hsum_supp] at hsum_all
    have hmul : m * alpha m n ≤ (m - 1) * totalSupp := by
      have hm1 : m * totalSupp = (m - 1) * totalSupp + totalSupp := by
        cases m with
        | zero => omega
        | succ k => simp [Nat.add_mul]
      omega
    exact alpha_step_le hm hmul

private lemma alpha_ge_succ {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m - 1) :
    k + 1 ≤ alpha m k := by
  induction k with
  | zero => simp [alpha]
  | succ k ih =>
    have hih : k + 1 ≤ alpha m k := ih (by omega)
    simp only [alpha]
    have hmul : (k + 2) * (m - 1) ≤ m * alpha m k + (m - 2) := by
      have h1 : m * (k + 1) ≤ m * alpha m k := Nat.mul_le_mul_left m hih
      have h2 : (k + 2) * (m - 1) ≤ m * (k + 1) + (m - 2) := by
        set d := m - 2
        have hm1_eq : m - 1 = d + 1 := by omega
        have hm_eq : m = d + 2 := by omega
        have hk_le : k ≤ d := by omega
        rw [hm1_eq, hm_eq]
        nlinarith
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

private lemma alpha_mul_ge {m n : ℕ} (hm : 2 ≤ m) :
    m * alpha m n ≤ (m - 1) * alpha m (n + 1) := by
  simp only [alpha]
  have hdiv := Nat.div_add_mod (m * alpha m n + (m - 2)) (m - 1)
  have hmod : (m * alpha m n + (m - 2)) % (m - 1) < m - 1 :=
    Nat.mod_lt _ (by omega)
  omega

private lemma alpha_ge_pow {m t : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ^ t ≤ (alpha m (m - 1 + t) : ℝ) := by
  induction t with
  | zero =>
    simp only [add_zero, pow_zero, mul_one]
    have h1 : m ≤ alpha m (m - 1) := by
      have := alpha_ge_succ hm (le_refl (m - 1))
      omega
    exact_mod_cast h1
  | succ t ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hstep_nat : m * alpha m (m - 1 + t) ≤ (m - 1) * alpha m (m - 1 + t + 1) :=
      alpha_mul_ge hm
    have hstep_real :
        (m : ℝ) * (alpha m (m - 1 + t) : ℝ) ≤
          ((m : ℝ) - 1) * (alpha m (m - 1 + (t + 1)) : ℝ) := by
      have hcast : ((m * alpha m (m - 1 + t) : ℕ) : ℝ) ≤
          (((m - 1) * alpha m (m - 1 + t + 1) : ℕ) : ℝ) := by
        exact_mod_cast hstep_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
      simpa [Nat.add_assoc] using hcast
    have hdiv : ((m : ℝ) / ((m : ℝ) - 1)) * (alpha m (m - 1 + t) : ℝ) ≤
        (alpha m (m - 1 + (t + 1)) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
      linarith
    calc
      (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ^ (t + 1)
          = ((m : ℝ) / ((m : ℝ) - 1)) * ((m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ^ t) := by
            rw [pow_succ]; ring
      _ ≤ ((m : ℝ) / ((m : ℝ) - 1)) * (alpha m (m - 1 + t) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ih ?_
            exact div_nonneg (by positivity) hm1_pos.le
      _ ≤ (alpha m (m - 1 + (t + 1)) : ℝ) := hdiv

private lemma exp_inv_lt {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (1 / (m : ℝ)) < (m : ℝ) / ((m : ℝ) - 1) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hx_ne : -(1 / (m : ℝ)) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact div_ne_zero one_ne_zero hm_pos.ne'
  have h1 : -(1 / (m : ℝ)) + 1 < Real.exp (-(1 / (m : ℝ))) := Real.add_one_lt_exp hx_ne
  have h2 : ((m : ℝ) - 1) / (m : ℝ) = -(1 / (m : ℝ)) + 1 := by
    field_simp [hm_pos.ne']
    ring
  rw [← h2, Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / (m : ℝ)) := Real.exp_pos _
  have hmul : ((m : ℝ) - 1) / (m : ℝ) * Real.exp (1 / (m : ℝ)) < 1 := by
    have hmul' := mul_lt_mul_of_pos_right h1 hexp_pos
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at hmul'
  rw [lt_div_iff₀ hm1_pos]
  have hmul2 := mul_lt_mul_of_pos_left hmul hm_pos
  have hsimp : (m : ℝ) * (((m : ℝ) - 1) / (m : ℝ) * Real.exp (1 / (m : ℝ))) =
      Real.exp (1 / (m : ℝ)) * ((m : ℝ) - 1) := by
    field_simp [hm_pos.ne']
  linarith

private lemma davenport_units_bound {L n : ℕ} (hL : 1 < L)
    (hm2 : 2 ≤ ArithmeticFunction.carmichael L)
    (g : Fin n → (ZMod L)ˣ)
    (hno : ∀ I : Finset (Fin n), I.Nonempty → ∏ i ∈ I, g i ≠ 1) :
    alpha (ArithmeticFunction.carmichael L) n ≤ L := by
  letI : NeZero L := ⟨by omega⟩
  set m := ArithmeticFunction.carmichael L
  letI : NeZero m := ⟨by omega⟩
  have hmpos : 0 < m := by omega
  have hpow : ∀ u : (ZMod L)ˣ, u ^ m = 1 := by
    intro u
    have hexp : m = Monoid.exponent (ZMod L)ˣ :=
      ArithmeticFunction.carmichael_eq_exponent (by omega : L ≠ 0)
    rw [hexp]
    exact Monoid.pow_exponent_eq_one u
  let evalPi : (Fin n → ZMod m) → (ZMod L)ˣ := fun y =>
    ∏ i : Fin n, (g i) ^ (y i).val
  have heval_zero : evalPi 0 = 1 := by
    simp [evalPi, ZMod.val_zero]
  have heval_add : ∀ y₁ y₂ : Fin n → ZMod m, evalPi (y₁ + y₂) = evalPi y₁ * evalPi y₂ := by
    intro y₁ y₂
    simp only [evalPi, Pi.add_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hval : (y₁ i + y₂ i).val = ((y₁ i).val + (y₂ i).val) % m := ZMod.val_add (y₁ i) (y₂ i)
    have hdiv : m * (((y₁ i).val + (y₂ i).val) / m) + ((y₁ i).val + (y₂ i).val) % m =
        (y₁ i).val + (y₂ i).val := Nat.div_add_mod ((y₁ i).val + (y₂ i).val) m
    rw [← pow_add, ← hdiv, hval, pow_add, pow_mul, hpow (g i), one_pow, one_mul]
  have heval_neg : ∀ y : Fin n → ZMod m, evalPi (-y) = (evalPi y)⁻¹ := by
    intro y
    apply eq_inv_of_mul_eq_one_left
    rw [← heval_add, neg_add_cancel, heval_zero]
  let H : Finset (Fin n → ZMod m) := Finset.univ.filter (fun y => evalPi y = 1)
  have h0H : (0 : Fin n → ZMod m) ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heval_zero⟩
  let hatH : (Fin n → ZMod m) → ℂ := fun x => ∑ y ∈ H, chi m (-dot x y)
  have hFT : ∀ z : Fin n → ZMod m,
      FT m n hatH z = if z ∈ H then (m : ℂ) ^ n else 0 := by
    intro z
    calc
      FT m n hatH z
          = ∑ x : Fin n → ZMod m, (∑ y ∈ H, chi m (-dot x y)) * chi m (dot x z) := by
            simp only [FT, hatH]
      _ = ∑ x : Fin n → ZMod m, ∑ y ∈ H, chi m (dot x (z - y)) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [chi_neg_mul hmpos, dot_sub_right]
      _ = ∑ y ∈ H, ∑ x : Fin n → ZMod m, chi m (dot x (z - y)) := Finset.sum_comm
      _ = ∑ y ∈ H, if z - y = 0 then (m : ℂ) ^ n else 0 := by
            refine Finset.sum_congr rfl (fun y _ => sum_chi_dot hmpos (z - y))
      _ = ∑ y ∈ H, if z = y then (m : ℂ) ^ n else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            simp [sub_eq_zero]
      _ = if z ∈ H then (m : ℂ) ^ n else 0 := by
            simp [Finset.sum_ite_eq']
  have hFT0 : FT m n hatH 0 ≠ 0 := by
    rw [hFT 0, if_pos h0H]
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have hFTy : ∀ y : Fin n → ZMod m, y ≠ 0 →
      (∀ i, y i = 0 ∨ y i = 1) → FT m n hatH y = 0 := by
    intro y hy hbin
    rw [hFT y]
    have hyH : y ∉ H := by
      intro hmem
      have hev : evalPi y = 1 := (Finset.mem_filter.mp hmem).2
      let I : Finset (Fin n) := Finset.univ.filter (fun i => y i = 1)
      have hIne : I.Nonempty := by
        have hex : ∃ i, y i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hy (funext hall)
        rcases hex with ⟨i, hi⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        rcases hbin i with h0 | h1
        · exact absurd h0 hi
        · exact h1
      have hprod : ∏ i ∈ I, g i = evalPi y := by
        dsimp only [evalPi]
        rw [← Finset.prod_subset (Finset.subset_univ I)]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hyi : y i = 1 := (Finset.mem_filter.mp hi).2
          rw [hyi, ZMod.val_one'' (by omega), pow_one]
        · intro i _ hiI
          have hyi : y i ≠ 1 := fun h1 => hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          rcases hbin i with h0 | h1
          · rw [h0, ZMod.val_zero, pow_zero]
          · exact absurd h1 hyi
      exact hno I hIne (hprod.trans hev)
    rw [if_neg hyH]
  have halpha_le : alpha m n ≤ (Finset.univ.filter (fun x => hatH x ≠ 0)).card :=
    meshulam_uncertainty m hm2 n hatH hFT0 hFTy
  have hhatH_val : ∀ x : Fin n → ZMod m, hatH x ≠ 0 → hatH x = (H.card : ℂ) := by
    intro x hne
    by_cases hall : ∀ y ∈ H, dot x y = 0
    · change ∑ y ∈ H, chi m (-dot x y) = (H.card : ℂ)
      calc
        ∑ y ∈ H, chi m (-dot x y)
            = ∑ _y ∈ H, (1 : ℂ) := by
              refine Finset.sum_congr rfl (fun y hy => ?_)
              rw [hall y hy, neg_zero, chi_zero]
        _ = (H.card : ℂ) := by simp
    · exfalso
      push Not at hall
      rcases hall with ⟨y₀, hy₀H, hxy₀⟩
      have hevy₀ : evalPi y₀ = 1 := (Finset.mem_filter.mp hy₀H).2
      have hshift : chi m (-dot x y₀) * hatH x = hatH x := by
        change chi m (-dot x y₀) * (∑ y ∈ H, chi m (-dot x y)) = ∑ y ∈ H, chi m (-dot x y)
        rw [Finset.mul_sum]
        calc
          ∑ y ∈ H, chi m (-dot x y₀) * chi m (-dot x y)
              = ∑ y ∈ H, chi m (-dot x (y + y₀)) := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [← chi_add hmpos, dot_add_right]
                congr 1
                ring
          _ = ∑ y ∈ H, chi m (-dot x y) := by
                refine Finset.sum_bij (fun y _ => y + y₀) ?_ ?_ ?_ ?_
                · intro y hy
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [heval_add, (Finset.mem_filter.mp hy).2, hevy₀, mul_one]
                · intro y₁ _ y₂ _ heq
                  exact add_right_cancel heq
                · intro y hy
                  refine ⟨y - y₀, ?_, sub_add_cancel y y₀⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [sub_eq_add_neg, heval_add, heval_neg, (Finset.mem_filter.mp hy).2, hevy₀]
                  simp
                · intro y _
                  rfl
      have hsub : (chi m (-dot x y₀) - 1) * hatH x = 0 := by
        linear_combination hshift
      have hchi_ne : chi m (-dot x y₀) - 1 ≠ 0 :=
        sub_ne_zero.mpr (chi_ne_one (neg_ne_zero.mpr hxy₀))
      exact hne ((mul_eq_zero.mp hsub).resolve_left hchi_ne)
  have hsum_hatH :
      ((Finset.univ.filter (fun x => hatH x ≠ 0)).card : ℂ) * (H.card : ℂ) = (m : ℂ) ^ n := by
    have h1 : ∑ x : Fin n → ZMod m, hatH x = (m : ℂ) ^ n := by
      have hft := hFT 0
      rw [if_pos h0H] at hft
      simpa only [FT, dot_zero_right, chi_zero, mul_one] using hft
    have h2 : ∑ x : Fin n → ZMod m, hatH x =
        ∑ x ∈ Finset.univ.filter (fun x => hatH x ≠ 0), hatH x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hxnot
      by_contra hne
      exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    rw [← h1, h2]
    symm
    calc
      ∑ x ∈ Finset.univ.filter (fun x => hatH x ≠ 0), hatH x
          = ∑ _x ∈ Finset.univ.filter (fun x => hatH x ≠ 0), (H.card : ℂ) := by
            refine Finset.sum_congr rfl (fun x hx => hhatH_val x (Finset.mem_filter.mp hx).2)
      _ = ((Finset.univ.filter (fun x => hatH x ≠ 0)).card : ℂ) * (H.card : ℂ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_mul_supp :
      (Finset.univ.filter (fun x => hatH x ≠ 0)).card * H.card = m ^ n := by
    have hC : (((Finset.univ.filter (fun x => hatH x ≠ 0)).card * H.card : ℕ) : ℂ) =
        ((m ^ n : ℕ) : ℂ) := by
      push_cast
      exact hsum_hatH
    exact Nat.cast_injective hC
  let imPi : Finset (ZMod L)ˣ := Finset.univ.image evalPi
  have hfiber : ∀ u ∈ imPi, (Finset.univ.filter (fun y => evalPi y = u)).card = H.card := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨y₀, _, hy₀⟩
    symm
    refine Finset.card_bij (fun h _ => h + y₀) ?_ ?_ ?_
    · intro h hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [heval_add, (Finset.mem_filter.mp hh).2, hy₀, one_mul]
    · intro h₁ _ h₂ _ heq
      exact add_right_cancel heq
    · intro y hy
      refine ⟨y - y₀, ?_, sub_add_cancel y y₀⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sub_eq_add_neg, heval_add, heval_neg, (Finset.mem_filter.mp hy).2, hy₀]
      simp
  have hcard_mul_im : imPi.card * H.card = m ^ n := by
    have hsum_fib :
        ∑ u ∈ imPi, (Finset.univ.filter (fun y => evalPi y = u)).card =
          (Finset.univ : Finset (Fin n → ZMod m)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := imPi) (g := evalPi)]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, imPi, Finset.mem_image, iff_true]
      exact ⟨y, rfl⟩
    have hleft : ∑ u ∈ imPi, (Finset.univ.filter (fun y => evalPi y = u)).card =
        imPi.card * H.card := by
      calc
        ∑ u ∈ imPi, (Finset.univ.filter (fun y => evalPi y = u)).card
            = ∑ _u ∈ imPi, H.card := Finset.sum_congr rfl hfiber
        _ = imPi.card * H.card := by simp
    rw [hleft, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsum_fib
    exact hsum_fib
  have hH_pos : 0 < H.card := Finset.card_pos.mpr ⟨0, h0H⟩
  have hsupp_eq_im : (Finset.univ.filter (fun x => hatH x ≠ 0)).card = imPi.card :=
    mul_right_cancel₀ hH_pos.ne' (hcard_mul_supp.trans hcard_mul_im.symm)
  have him_le : imPi.card ≤ L := by
    calc
      imPi.card ≤ (Finset.univ : Finset (ZMod L)ˣ).card :=
        Finset.card_le_card (Finset.subset_univ imPi)
      _ = Fintype.card (ZMod L)ˣ := Finset.card_univ
      _ = L.totient := by rw [ZMod.card_units_eq_totient]
      _ ≤ L := Nat.totient_le L
  omega

end

end OeisA317851H2

theorem OMA.solution : OMA.R_oeis_a317851_R1.H2 := by
  intro L hL S hcard hcop
  letI : NeZero L := ⟨by omega⟩
  set m := ArithmeticFunction.carmichael L
  have hm_pos : 0 < m :=
    Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient L)
      (Nat.totient_pos.mpr (by omega))
  by_cases hm1 : m = 1
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨r, hrS⟩
    refine ⟨{r}, Finset.singleton_subset_iff.mpr hrS, Finset.singleton_nonempty r, ?_⟩
    rw [Finset.prod_singleton]
    let u : (ZMod L)ˣ := ZMod.unitOfCoprime r (hcop r hrS)
    have hu1 : u = 1 := by
      have hexp : m = Monoid.exponent (ZMod L)ˣ :=
        ArithmeticFunction.carmichael_eq_exponent (by omega : L ≠ 0)
      have hp : u ^ m = 1 := by
        rw [hexp]
        exact Monoid.pow_exponent_eq_one u
      rw [hm1, pow_one] at hp
      exact hp
    have hcast : (r : ZMod L) = (1 : ZMod L) := by
      have hcoe : (u : ZMod L) = (r : ZMod L) := ZMod.coe_unitOfCoprime r (hcop r hrS)
      rw [← hcoe, hu1, Units.val_one]
    exact (ZMod.natCast_eq_natCast_iff r 1 L).mp (by simpa using hcast)
  · have hm2 : 2 ≤ m := by omega
    by_contra hnoT
    push Not at hnoT
    set n := S.card
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [n])).symm
    let g : Fin n → (ZMod L)ˣ := fun i =>
      ZMod.unitOfCoprime (e i).1 (hcop (e i).1 (e i).2)
    have hno : ∀ I : Finset (Fin n), I.Nonempty → ∏ i ∈ I, g i ≠ 1 := by
      intro I hIne hprod1
      let T : Finset ℕ := I.image (fun i => (e i).1)
      have hTS : T ⊆ S := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
        exact (e i).2
      have hTne : T.Nonempty := hIne.image _
      have hinj : Function.Injective (fun i : Fin n => (e i).1) :=
        Subtype.val_injective.comp e.injective
      have hprodT : ∏ r ∈ T, r = ∏ i ∈ I, (e i).1 :=
        Finset.prod_image (fun i _ j _ hij => hinj hij)
      have hmod : (∏ r ∈ T, r) ≡ 1 [MOD L] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ L).mp
        rw [hprodT, Nat.cast_prod, Nat.cast_one]
        have hcoe_prod :
            ∏ i ∈ I, ((e i).1 : ZMod L) = ((∏ i ∈ I, g i : (ZMod L)ˣ) : ZMod L) := by
          calc
            ∏ i ∈ I, ((e i).1 : ZMod L)
                = ∏ i ∈ I, (Units.coeHom (ZMod L)) (g i) := by
                  refine Finset.prod_congr rfl (fun i _ => ?_)
                  rw [Units.coeHom_apply]
                  exact (ZMod.coe_unitOfCoprime (e i).1 (hcop (e i).1 (e i).2)).symm
            _ = (Units.coeHom (ZMod L)) (∏ i ∈ I, g i) :=
                  (map_prod (Units.coeHom (ZMod L)) g I).symm
            _ = ((∏ i ∈ I, g i : (ZMod L)ˣ) : ZMod L) := rfl
        rw [hcoe_prod, hprod1, Units.val_one]
      exact hnoT T hTS hTne hmod
    have halpha_le : OeisA317851H2.alpha m n ≤ L :=
      OeisA317851H2.davenport_units_bound hL hm2 g hno
    have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
    have hceil_ge : (m : ℝ) * (1 + Real.log (L : ℝ)) ≤
        (⌈(m : ℝ) * (1 + Real.log (L : ℝ))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hn_ge_real : (m : ℝ) * (1 + Real.log (L : ℝ)) + 1 ≤ (n : ℝ) := by
      have : (n : ℝ) = (⌈(m : ℝ) * (1 + Real.log (L : ℝ))⌉₊ : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith
    have hn_ge_m : m ≤ n := by
      have hmR : (m : ℝ) < (n : ℝ) := by
        have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        nlinarith
      exact_mod_cast hmR.le
    set t : ℕ := n - (m - 1)
    have ht_pos : 1 ≤ t := by omega
    have hn_eq : m - 1 + t = n := by omega
    have hpow_le : (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ^ t ≤ (L : ℝ) := by
      calc
        (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ^ t
            ≤ (OeisA317851H2.alpha m (m - 1 + t) : ℝ) :=
              OeisA317851H2.alpha_ge_pow hm2
        _ = (OeisA317851H2.alpha m n : ℝ) := by rw [hn_eq]
        _ ≤ (L : ℝ) := by exact_mod_cast halpha_le
    have hexp_lt : Real.exp (1 / (m : ℝ)) < (m : ℝ) / ((m : ℝ) - 1) :=
      OeisA317851H2.exp_inv_lt hm2
    have hexp_pow_lt :
        Real.exp ((t : ℝ) / (m : ℝ)) < ((m : ℝ) / ((m : ℝ) - 1)) ^ t := by
      have h1 : (Real.exp (1 / (m : ℝ))) ^ t < ((m : ℝ) / ((m : ℝ) - 1)) ^ t :=
        pow_lt_pow_left₀ hexp_lt (Real.exp_pos _).le (by omega)
      rw [← Real.exp_nat_mul, one_div, ← div_eq_mul_inv] at h1
      exact h1
    have ht_real : (t : ℝ) = (n : ℝ) - (m : ℝ) + 1 := by
      have h1 : ((m - 1 + t : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
      linarith
    have htm_gt : Real.log (L : ℝ) < (t : ℝ) / (m : ℝ) := by
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      rw [lt_div_iff₀ hm_posR]
      linarith
    have hL_lt_exp : (L : ℝ) < Real.exp ((t : ℝ) / (m : ℝ)) := by
      have h1 := Real.exp_strictMono htm_gt
      rwa [Real.exp_log (by linarith : (0 : ℝ) < (L : ℝ))] at h1
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hcontra : (L : ℝ) < (L : ℝ) := by
      calc
        (L : ℝ) < (m : ℝ) * (L : ℝ) := by nlinarith
        _ < (m : ℝ) * Real.exp ((t : ℝ) / (m : ℝ)) :=
              mul_lt_mul_of_pos_left hL_lt_exp (by linarith)
        _ < (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ^ t :=
              mul_lt_mul_of_pos_left hexp_pow_lt (by linarith)
        _ ≤ (L : ℝ) := hpow_le
    exact lt_irrefl _ hcontra
