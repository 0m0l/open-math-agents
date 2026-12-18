import OMAStatements.S_mo_356098
import Mathlib

/-!
# Reduction of mo-356098 to nimber-field axioms and prime-factor order test

Reduces `OMA.S_mo_356098.main` to:
- `H1`: `[2^(2^k)]` is closed under `nimMul`, `nimMul` is associative, and every nonzero
  element below `2^(2^k)` has a multiplicative inverse below `2^(2^k)`.
- `H2`: for every `k ≥ 2` and every prime `p ∣ 2^(2^k) - 1`,
  `nimPow (2^(2^k) - 1) ((2^(2^k) - 1) / p) ≠ 1`.

Base cases `k = 0` and `k = 1` are proved directly without `H1` or `H2`.
-/

namespace OMA.R_mo_356098_R1

open OMA.S_mo_356098

private lemma mex_not_mem (S : Finset ℕ) : mex S ∉ S :=
  Nat.sInf_mem (Infinite.exists_notMem_finset S)

private lemma mem_of_lt_mex {S : Finset ℕ} {m : ℕ} (hm : m < mex S) : m ∈ S := by
  by_contra h
  exact absurd (Nat.sInf_le h) (not_le_of_gt hm)

private lemma mex_eq_iff {S : Finset ℕ} {m : ℕ} :
    mex S = m ↔ m ∉ S ∧ ∀ y < m, y ∈ S := by
  constructor
  · rintro rfl
    exact ⟨mex_not_mem S, fun _ hy => mem_of_lt_mex hy⟩
  · rintro ⟨hm, hlt⟩
    apply le_antisymm
    · exact Nat.sInf_le hm
    · by_contra h
      exact mex_not_mem S (hlt (mex S) (lt_of_not_ge h))

private lemma nimMulAux_eq_of_le :
    ∀ n f a b : ℕ, a + b = n → n ≤ f → nimMulAux f a b = nimMul a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f a b hab hf
    unfold nimMul
    rw [hab]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      cases f with
      | zero => rfl
      | succ f' => simp [nimMulAux, mex]
    · obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      conv_lhs => rw [nimMulAux]
      conv_rhs => rw [hn', nimMulAux]
      congr 1
      ext z
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor <;> rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩ <;> refine ⟨x, y, ⟨hx, hy⟩, ?_⟩ <;>
      · rw [ih (x + b) (by omega) f' x b rfl (by omega),
            ih (x + b) (by omega) n' x b rfl (by omega),
            ih (a + y) (by omega) f' a y rfl (by omega),
            ih (a + y) (by omega) n' a y rfl (by omega),
            ih (x + y) (by omega) f' x y rfl (by omega),
            ih (x + y) (by omega) n' x y rfl (by omega)]

private lemma nimMul_def (a b : ℕ) :
    nimMul a b = mex ((Finset.range a ×ˢ Finset.range b).image fun p =>
      nimMul p.1 b ^^^ nimMul a p.2 ^^^ nimMul p.1 p.2) := by
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [nimMul, nimMulAux, mex]
  · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hab.ne'
    unfold nimMul
    rw [hn', nimMulAux]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor <;> rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩ <;> refine ⟨x, y, ⟨hx, hy⟩, ?_⟩
    · rw [nimMulAux_eq_of_le (x + b) n' x b rfl (by omega),
          nimMulAux_eq_of_le (a + y) n' a y rfl (by omega),
          nimMulAux_eq_of_le (x + y) n' x y rfl (by omega)]
      rfl
    · rw [nimMulAux_eq_of_le (x + b) n' x b rfl (by omega),
          nimMulAux_eq_of_le (a + y) n' a y rfl (by omega),
          nimMulAux_eq_of_le (x + y) n' x y rfl (by omega)]
      rfl

private lemma nimMul_zero (a : ℕ) : nimMul a 0 = 0 := by
  rw [nimMul_def]; simp [mex]

private lemma zero_nimMul (b : ℕ) : nimMul 0 b = 0 := by
  rw [nimMul_def]; simp [mex]

private lemma nimMul_one (a : ℕ) : nimMul a 1 = a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [nimMul_def, mex_eq_iff]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
      Nat.lt_one_iff]
    constructor
    · rintro ⟨x, y, ⟨hx, rfl⟩, h⟩
      rw [nimMul_zero, nimMul_zero, ih x hx] at h
      simp at h; omega
    · intro y hy
      refine ⟨y, 0, ⟨hy, rfl⟩, ?_⟩
      rw [nimMul_zero, nimMul_zero, ih y hy]
      simp

private lemma nimMul_comm : ∀ n a b : ℕ, a + b = n → nimMul a b = nimMul b a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    rw [nimMul_def, nimMul_def]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨y, x, ⟨hy, hx⟩, ?_⟩
      rw [ih (y + a) (by omega) y a rfl,
          ih (b + x) (by omega) b x rfl,
          ih (y + x) (by omega) y x rfl,
          Nat.xor_comm (nimMul x b) (nimMul a y)]
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨y, x, ⟨hy, hx⟩, ?_⟩
      rw [ih (y + b) (by omega) y b rfl,
          ih (a + x) (by omega) a x rfl,
          ih (y + x) (by omega) y x rfl,
          Nat.xor_comm (nimMul x a) (nimMul b y)]

private lemma nimMul_comm' (a b : ℕ) : nimMul a b = nimMul b a :=
  nimMul_comm (a + b) a b rfl

private lemma one_nimMul (b : ℕ) : nimMul 1 b = b := by
  rw [nimMul_comm', nimMul_one]

private lemma nimMul_two_two : nimMul 2 2 = 3 := by
  rw [nimMul_def, mex_eq_iff]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, h⟩
    interval_cases x <;> interval_cases y <;>
      simp [zero_nimMul, nimMul_zero, one_nimMul, nimMul_one] at h
  · intro z hz
    interval_cases z
    · exact ⟨0, 0, ⟨by omega, by omega⟩, by simp [zero_nimMul, nimMul_zero]⟩
    · exact ⟨1, 1, ⟨by omega, by omega⟩, by simp [one_nimMul, nimMul_one]⟩
    · exact ⟨1, 0, ⟨by omega, by omega⟩, by simp [nimMul_zero, one_nimMul]⟩

private lemma nimMul_three_three : nimMul 3 3 = 2 := by
  rw [nimMul_def, mex_eq_iff]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, h⟩
    have h12 : nimMul 1 2 = 2 := one_nimMul 2
    have h21 : nimMul 2 1 = 2 := nimMul_one 2
    have h13 : nimMul 1 3 = 3 := one_nimMul 3
    have h31 : nimMul 3 1 = 3 := nimMul_one 3
    have h23 : nimMul 2 3 = 1 := by
      rw [nimMul_def, mex_eq_iff]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨u, v, ⟨hu, hv⟩, h'⟩
        interval_cases u <;> interval_cases v <;>
          simp [zero_nimMul, nimMul_zero, one_nimMul, nimMul_one, nimMul_two_two] at h'
      · intro z hz; interval_cases z
        exact ⟨0, 0, ⟨by omega, by omega⟩, by simp [zero_nimMul, nimMul_zero]⟩
    have h32 : nimMul 3 2 = 1 := by rw [nimMul_comm', h23]
    interval_cases x <;> interval_cases y <;>
      simp [zero_nimMul, nimMul_zero, h12, h21, h13, h31, h23, h32, nimMul_two_two, one_nimMul] at h
  · intro z hz
    interval_cases z
    · exact ⟨0, 0, ⟨by omega, by omega⟩, by simp [zero_nimMul, nimMul_zero]⟩
    · exact ⟨1, 1, ⟨by omega, by omega⟩, by simp [one_nimMul, nimMul_one]⟩

def H1 : Prop :=
  ∀ k : ℕ,
    (∀ a b : ℕ, a < 2 ^ 2 ^ k → b < 2 ^ 2 ^ k → nimMul a b < 2 ^ 2 ^ k) ∧
    (∀ a b c : ℕ, nimMul (nimMul a b) c = nimMul a (nimMul b c)) ∧
    (∀ a : ℕ, 0 < a → a < 2 ^ 2 ^ k → ∃ b : ℕ, b < 2 ^ 2 ^ k ∧ nimMul a b = 1)

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ p : ℕ, p.Prime → p ∣ 2 ^ 2 ^ k - 1 →
    nimPow (2 ^ 2 ^ k - 1) ((2 ^ 2 ^ k - 1) / p) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_356098.main := by
  intro h1 h2 k x hxpos hxlt
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk : k = 0 := by omega
    subst hk
    norm_num at hxlt
    have hx1 : x = 1 := by omega
    subst hx1
    exact ⟨0, rfl⟩
  · norm_num at hxlt
    interval_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨2, by simp [nimPow, one_nimMul, nimMul_three_three]⟩
    · exact ⟨1, by simp [nimPow, one_nimMul]⟩
  · have hk2' : 2 ≤ k := by omega
    obtain ⟨hclosed, hassoc, hinv⟩ := h1 k
    let N := 2 ^ 2 ^ k
    let g := N - 1
    have hN2 : 2 ≤ N := by
      have : 4 ≤ 2 ^ 2 ^ k := by
        have h22 : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2'
        calc 4 ≤ 2 ^ 4 := by norm_num
          _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by omega) h22
      omega
    have hg_pos : 0 < g := by omega
    have hg_lt : g < N := by omega
    let G := {a : ℕ // 0 < a ∧ a < N}
    have hmul_mem : ∀ a b : G, 0 < nimMul a.1 b.1 ∧ nimMul a.1 b.1 < N := by
      intro ⟨a, ha0, haN⟩ ⟨b, hb0, hbN⟩
      refine ⟨?_, hclosed a b haN hbN⟩
      by_contra h0
      have hz : nimMul a b = 0 := Nat.eq_zero_of_not_pos h0
      obtain ⟨b', hb'N, hb'1⟩ := hinv b hb0 hbN
      have h1' : nimMul (nimMul a b) b' = 0 := by rw [hz, zero_nimMul]
      rw [hassoc, hb'1, nimMul_one] at h1'
      omega
    let _ : Mul G := ⟨fun a b => ⟨nimMul a.1 b.1, hmul_mem a b⟩⟩
    let _ : One G := ⟨⟨1, by omega, by omega⟩⟩
    let _ : Group G :=
      { mul := (· * ·)
        one := 1
        inv := fun a =>
          ⟨Classical.choose (hinv a.1 a.2.1 a.2.2),
            by
              have hspec := Classical.choose_spec (hinv a.1 a.2.1 a.2.2)
              refine ⟨?_, hspec.1⟩
              by_contra h0
              have hz : Classical.choose (hinv a.1 a.2.1 a.2.2) = 0 := by omega
              have h1' := hspec.2
              rw [hz, nimMul_zero] at h1'
              omega⟩
        mul_assoc := fun a b c => Subtype.ext (hassoc a.1 b.1 c.1)
        one_mul := fun a => Subtype.ext (one_nimMul a.1)
        mul_one := fun a => Subtype.ext (nimMul_one a.1)
        inv_mul_cancel := fun a => by
          apply Subtype.ext
          change nimMul (Classical.choose (hinv a.1 a.2.1 a.2.2)) a.1 = 1
          rw [nimMul_comm']
          exact (Classical.choose_spec (hinv a.1 a.2.1 a.2.2)).2 }
    have hpow : ∀ i : ℕ, ((⟨g, hg_pos, hg_lt⟩ : G) ^ i).1 = nimPow g i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ, nimPow]
        change nimMul ((⟨g, hg_pos, hg_lt⟩ : G) ^ i).1 g = nimMul (nimPow g i) g
        rw [ih]
    let heq : Fin (N - 1) ≃ G :=
      { toFun := fun i => ⟨i.1 + 1, by have := i.isLt; omega, by have := i.isLt; omega⟩
        invFun := fun a => ⟨a.1 - 1, by have := a.2; omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun a => Subtype.ext (by have := a.2; simp; omega) }
    let _ : Fintype G := Fintype.ofEquiv (Fin (N - 1)) heq
    have hcard : Fintype.card G = N - 1 := by
      rw [Fintype.card_congr heq.symm, Fintype.card_fin]
    have hord_dvd : orderOf (⟨g, hg_pos, hg_lt⟩ : G) ∣ N - 1 := by
      rw [← hcard]
      exact orderOf_dvd_card
    have hord_eq : orderOf (⟨g, hg_pos, hg_lt⟩ : G) = N - 1 := by
      by_contra hne
      have hlt : orderOf (⟨g, hg_pos, hg_lt⟩ : G) < N - 1 :=
        lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
      obtain ⟨m, hm⟩ := hord_dvd
      have hm1 : 1 < m := by
        rcases m with _ | _ | m
        · simp at hm; omega
        · simp at hm; omega
        · omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hpN : p ∣ N - 1 := dvd_trans hpm (⟨orderOf (⟨g, hg_pos, hg_lt⟩ : G), by rw [hm, mul_comm]⟩)
      have hord_dvd_div : orderOf (⟨g, hg_pos, hg_lt⟩ : G) ∣ (N - 1) / p := by
        obtain ⟨q, hq⟩ := hpm
        refine ⟨q, ?_⟩
        have hmul : p * (orderOf (⟨g, hg_pos, hg_lt⟩ : G) * q) = N - 1 := by
          rw [hm, hq]; ring
        rw [← hmul, Nat.mul_div_cancel_left _ hp.pos]
      have h1' : (⟨g, hg_pos, hg_lt⟩ : G) ^ ((N - 1) / p) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
      have h1'' : nimPow g ((N - 1) / p) = 1 := by
        rw [← hpow]
        exact congrArg Subtype.val h1'
      exact h2 k hk2' p hp hpN h1''
    have hinj : Function.Injective (fun i : Fin (N - 1) => (⟨g, hg_pos, hg_lt⟩ : G) ^ i.1) := by
      intro i j hij
      have hpow_eq := pow_eq_pow_iff_modEq.mp hij
      rw [hord_eq] at hpow_eq
      exact Fin.ext (by
        have hi := Nat.mod_eq_of_lt i.isLt
        have hj := Nat.mod_eq_of_lt j.isLt
        change i.1 % (N - 1) = j.1 % (N - 1) at hpow_eq
        omega)
    have hsurj : Function.Surjective (fun i : Fin (N - 1) => (⟨g, hg_pos, hg_lt⟩ : G) ^ i.1) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩ |>.2
    obtain ⟨i, hi⟩ := hsurj ⟨x, hxpos, hxlt⟩
    refine ⟨i.1, ?_⟩
    rw [← hpow]
    exact congrArg Subtype.val hi

end OMA.R_mo_356098_R1
