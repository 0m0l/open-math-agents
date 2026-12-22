import OMAStatements.S_mo_403943

-- Problem: Center of Grothendieck differential operators in positive characteristic
-- Upstream: formal-conjectures statements/mo-403943.lean:0 (declaration OMA.S_mo_403943.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

namespace OMA.P_mo_403943

open OMA.S_mo_403943

section Helpers

variable {k : Type*} [Field k]

private lemma mult_apply (f h : k[X]) : mult f h = f * h := rfl

private lemma mult_one : mult (1 : k[X]) = 1 :=
  map_one (Algebra.lmul k k[X])

private lemma mult_zero : mult (0 : k[X]) = 0 :=
  map_zero (Algebra.lmul k k[X])

private lemma mult_add (f g : k[X]) : mult (f + g) = mult f + mult g :=
  map_add (Algebra.lmul k k[X]) f g

private lemma mult_mul (f g : k[X]) : mult (f * g) = mult f * mult g :=
  map_mul (Algebra.lmul k k[X]) f g

private lemma mult_smul (c : k) (f : k[X]) : mult (c • f) = c • mult f :=
  map_smul (Algebra.lmul k k[X]) c f

private lemma commute_mult (f g : k[X]) : Commute (mult f) (mult g) := by
  rw [Commute, SemiconjBy, ← mult_mul, ← mult_mul, mul_comm]

private lemma signOp_apply (h : k[X]) : signOp k h = aeval (-X : k[X]) h := rfl

private lemma signOp_one : signOp k 1 = 1 :=
  map_one (aeval (-X : k[X]))

private lemma signOp_mul (f g : k[X]) : signOp k (f * g) = signOp k f * signOp k g :=
  map_mul (aeval (-X : k[X])) f g

private lemma signOp_C (c : k) : signOp k (C c) = C c := by
  rw [signOp_apply, aeval_C, algebraMap_eq]

private lemma signOp_X_pow (n : ℕ) : signOp k (X ^ n) = C ((-1 : k) ^ n) * X ^ n := by
  rw [signOp_apply, map_pow, aeval_X, neg_eq_neg_one_mul, mul_pow]
  have h1 : (-1 : k[X]) ^ n = C ((-1 : k) ^ n) := by simp
  rw [h1]

private lemma signOp_X : signOp k X = C (-1 : k) * X := by
  simpa using signOp_X_pow (k := k) 1

private lemma signOp_coeff (f : k[X]) (n : ℕ) :
    (signOp k f).coeff n = (-1 : k) ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, coeff_add, hf, hg, mul_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, signOp_mul, signOp_apply, aeval_C,
      algebraMap_eq, signOp_X_pow]
    rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma signOp_eq_self_iff (f : k[X]) :
    signOp k f = f ↔ ∀ a ∈ f.support, (-1 : k) ^ a = 1 := by
  rw [Polynomial.ext_iff]
  constructor
  · intro h a ha
    have h1 := h a
    rw [signOp_coeff] at h1
    have hne : f.coeff a ≠ 0 := mem_support_iff.mp ha
    exact mul_right_cancel₀ hne (by simpa using h1)
  · intro h n
    rw [signOp_coeff]
    by_cases hn : n ∈ f.support
    · rw [h n hn, one_mul]
    · have hc0 : f.coeff n = 0 := by simpa using hn
      rw [hc0, mul_zero]

private lemma signOp_eq_id_of_two_eq_zero (h2 : (2 : k) = 0) : signOp k = 1 := by
  apply LinearMap.ext
  intro f
  apply Polynomial.ext
  intro n
  rw [Module.End.one_apply, signOp_coeff]
  have hneg : (-1 : k) = 1 := by
    have h : (1 : k) + 1 = 0 := by rwa [one_add_one_eq_two]
    exact eq_neg_of_add_eq_zero_left h |>.symm
  rw [hneg, one_pow, one_mul]

private lemma neg_one_pow_eq_one_iff (h2 : (2 : k) ≠ 0) (a : ℕ) :
    (-1 : k) ^ a = 1 ↔ 2 ∣ a := by
  constructor
  · intro h
    by_contra hdvd
    have hmod : a % 2 = 1 := by omega
    have hdiv : a = 2 * (a / 2) + 1 := by omega
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at h
    apply h2
    rw [← one_add_one_eq_two]
    calc (1 : k) + 1 = (-1 : k) + 1 := by nth_rw 1 [← h]
      _ = 0 := neg_add_cancel 1
  · rintro ⟨m, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]

private lemma commute_signOp_mult (f : k[X]) (hf : signOp k f = f) :
    Commute (signOp k) (mult f) := by
  ext h
  simp [Module.End.mul_apply, mult_apply, signOp_mul, hf]

private lemma hasseDeriv_zero_eq : (hasseDeriv 0 : Module.End k k[X]) = 1 := by
  ext f
  simp [hasseDeriv_zero]

private lemma hasseDeriv_one_apply_one (j : ℕ) (hj : 0 < j) :
    hasseDeriv j (1 : k[X]) = 0 := by
  ext n
  rw [hasseDeriv_coeff, coeff_zero]
  simp [coeff_one, hj.ne']

private lemma hasseDeriv_X_pow (j n : ℕ) :
    hasseDeriv j (X ^ n : k[X]) = C (n.choose j : k) * X ^ (n - j) := by
  ext m
  rw [hasseDeriv_coeff, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · subst h1; simp
  · omega
  · have hlt : n < j := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · simp

private lemma hasseDeriv_X (j : ℕ) :
    hasseDeriv j (X : k[X]) = if j = 0 then X else if j = 1 then 1 else 0 := by
  have h := hasseDeriv_X_pow (k := k) j 1
  rw [pow_one] at h
  rw [h]
  rcases j with _ | _ | j
  · simp
  · simp
  · have h0 : Nat.choose 1 (j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

private lemma hasseDeriv_X_sq (j : ℕ) :
    hasseDeriv j (X ^ 2 : k[X]) =
      if j = 0 then X ^ 2 else if j = 1 then C (2 : k) * X else if j = 2 then 1 else 0 := by
  rw [hasseDeriv_X_pow]
  rcases j with _ | _ | _ | j
  · simp
  · simp
  · simp
  · have h0 : Nat.choose 2 (j + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

private lemma hasseDeriv_mul_comp (j : ℕ) (f : k[X]) :
    hasseDeriv j * mult f =
      ∑ i ∈ Finset.range (j + 1), mult (hasseDeriv i f) * hasseDeriv (j - i) := by
  apply LinearMap.ext
  intro g
  simp only [Module.End.mul_apply, mult_apply, LinearMap.sum_apply, hasseDeriv_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => hasseDeriv a f * hasseDeriv b g)]

private lemma hasseDeriv_comp_hasseDeriv (a b : ℕ) :
    (hasseDeriv a : Module.End k k[X]) * hasseDeriv b =
      ((a + b).choose a : k) • hasseDeriv (a + b) := by
  apply LinearMap.ext
  intro f
  apply Polynomial.ext
  intro n
  simp only [Module.End.mul_apply, LinearMap.smul_apply, coeff_smul, smul_eq_mul,
    hasseDeriv_coeff]
  have hnat : (n + a).choose a * (n + a + b).choose b =
      (a + b).choose a * (n + (a + b)).choose (a + b) := by
    have h1 := Nat.choose_mul (n := n + a + b) (k := a + b) (s := b) (by omega)
    have h2 : a + b - b = a := by omega
    have h3 : n + a + b - b = n + a := by omega
    have hsymm : (a + b).choose b = (a + b).choose a := by
      have hs := Nat.choose_symm (by omega : a ≤ a + b)
      rwa [show a + b - a = b by omega] at hs
    rw [h2, h3, hsymm] at h1
    rw [← add_assoc n a b, mul_comm ((a + b).choose a), mul_comm ((n + a).choose a), ← h1]
  have hcast : ((n + a).choose a : k) * ((n + a + b).choose b : k) =
      ((a + b).choose a : k) * ((n + (a + b)).choose (a + b) : k) := by
    simp only [← Nat.cast_mul, hnat]
  calc ((n + a).choose a : k) * (((n + a + b).choose b : k) * f.coeff (n + a + b))
      = (((n + a).choose a : k) * ((n + a + b).choose b : k)) * f.coeff (n + a + b) := by ring
    _ = (((a + b).choose a : k) * ((n + (a + b)).choose (a + b) : k)) * f.coeff (n + a + b) := by
        rw [hcast]
    _ = ((a + b).choose a : k) * (((n + (a + b)).choose (a + b) : k) * f.coeff (n + (a + b))) := by
        rw [add_assoc]; ring

private lemma hasseDeriv_X_pow_add_one_coeff (a i : ℕ) :
    ((X + 1 : k[X]) ^ a).coeff i = (a.choose i : k) := by
  rw [add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ≤ a
    · simp
    · have hlt : a < i := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  · intro j _ hj
    simp [hj.symm]
  · intro hi
    have hlt : a < i := by simpa [Finset.mem_range] using hi
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma X_add_one_pow_char_pow (p t : ℕ) [CharP k p] (hp : p.Prime) :
    (X + 1 : k[X]) ^ (p ^ t) = X ^ (p ^ t) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_succ, one_pow]

private lemma choose_eq_zero_of_dvd_of_lt (p r a i : ℕ) [CharP k p] (hp : p.Prime)
    (hdvd : p ^ (r + 1) ∣ a) (hi0 : 0 < i) (hi : i < p ^ (r + 1)) :
    (a.choose i : k) = 0 := by
  rcases hdvd with ⟨m, rfl⟩
  rw [← hasseDeriv_X_pow_add_one_coeff (k := k), pow_mul,
    X_add_one_pow_char_pow p (r + 1) hp, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, ← pow_mul, coeff_X_pow]
  apply Finset.sum_eq_zero
  intro j _
  have hne : p ^ (r + 1) * j ≠ i := by
    intro heq
    have hd : p ^ (r + 1) ∣ i := ⟨j, heq.symm⟩
    exact absurd (Nat.le_of_dvd hi0 hd) (by omega)
  simp [hne.symm]

private lemma dvd_succ_of_choose_pow_eq_zero (p s a : ℕ) [CharP k p] (hp : p.Prime)
    (hs : p ^ s ∣ a) (hc : (a.choose (p ^ s) : k) = 0) : p ^ (s + 1) ∣ a := by
  rcases hs with ⟨m, rfl⟩
  have hcoeff : ((X + 1 : k[X]) ^ (p ^ s * m)).coeff (p ^ s) = (m : k) := by
    rw [pow_mul, X_add_one_pow_char_pow p s hp, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, ← pow_mul, coeff_X_pow]
    have hppos : 0 < p ^ s := pow_pos hp.pos s
    by_cases hm : m = 0
    · subst hm; simp [hp.ne_zero]
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj
        have hne : p ^ s ≠ p ^ s * j := by
          intro h
          have : p ^ s * 1 = p ^ s * j := by simpa using h
          exact hj (Nat.mul_left_cancel hppos this).symm
        simp [hne]
      · intro h1
        exfalso
        exact h1 (Finset.mem_range.mpr (by omega))
  rw [← hasseDeriv_X_pow_add_one_coeff (k := k), hcoeff] at hc
  rw [CharP.cast_eq_zero_iff k p m] at hc
  rcases hc with ⟨q, rfl⟩
  exact ⟨q, by rw [pow_succ]; ring⟩

private lemma dvd_pow_succ_of_forall_choose_eq_zero (p r a : ℕ) [CharP k p] (hp : p.Prime)
    (h : ∀ s ≤ r, (a.choose (p ^ s) : k) = 0) : p ^ (r + 1) ∣ a := by
  suffices ∀ t ≤ r + 1, p ^ t ∣ a from this (r + 1) le_rfl
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    exact dvd_succ_of_choose_pow_eq_zero p t a hp (ih (by omega)) (h t (by omega))

private def diffOps (k : Type*) [Field k] : Subalgebra k (Module.End k k[X]) where
  carrier := {T | ∃ (N : ℕ) (g : ℕ → k[X]),
    T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j}
  zero_mem' := ⟨0, fun _ => 0, by simp⟩
  add_mem' := by
    rintro T₁ T₂ ⟨N₁, g₁, rfl⟩ ⟨N₂, g₂, rfl⟩
    refine ⟨max N₁ N₂, fun j => (if j < N₁ then g₁ j else 0) + (if j < N₂ then g₂ j else 0), ?_⟩
    have h1 : ∑ j ∈ Finset.range N₁, mult (g₁ j) * hasseDeriv j =
        ∑ j ∈ Finset.range (max N₁ N₂), mult (if j < N₁ then g₁ j else 0) * hasseDeriv j := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        simp [hj]
      · intro j _ hj
        rw [Finset.mem_range] at hj
        simp [hj, mult_zero]
    have h2 : ∑ j ∈ Finset.range N₂, mult (g₂ j) * hasseDeriv j =
        ∑ j ∈ Finset.range (max N₁ N₂), mult (if j < N₂ then g₂ j else 0) * hasseDeriv j := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂))]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        simp [hj]
      · intro j _ hj
        rw [Finset.mem_range] at hj
        simp [hj, mult_zero]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mult_add, add_mul]
  one_mem' := ⟨1, fun _ => 1, by rw [Finset.sum_range_one, mult_one, hasseDeriv_zero_eq, mul_one]⟩
  algebraMap_mem' c := by
    refine ⟨1, fun _ => C c, ?_⟩
    simp only [Finset.range_one, Finset.sum_singleton, hasseDeriv_zero_eq, mul_one]
    ext h
    simp [mult_apply, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul]
  mul_mem' := by
    have hterm : ∀ (j₁ j₂ : ℕ) (g₁ g₂ : k[X]),
        (mult g₁ * hasseDeriv j₁) * (mult g₂ * hasseDeriv j₂) ∈
          {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
            T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j} := by
      intro j₁ j₂ g₁ g₂
      have hmul : (mult g₁ * hasseDeriv j₁) * (mult g₂ * hasseDeriv j₂) =
          ∑ i ∈ Finset.range (j₁ + 1),
            mult (((j₁ - i + j₂).choose (j₁ - i) : k) • (g₁ * hasseDeriv i g₂)) *
              hasseDeriv (j₁ - i + j₂) := by
        rw [mul_assoc (mult g₁), ← mul_assoc (hasseDeriv j₁), hasseDeriv_mul_comp]
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, ← mul_assoc (mult g₁), ← mult_mul]
        rw [hasseDeriv_comp_hasseDeriv, mul_smul_comm, ← smul_mul_assoc, ← mult_smul]
      rw [hmul]
      -- sum of terms in an additive submonoid is in it
      clear hmul
      induction Finset.range (j₁ + 1) using Finset.induction with
      | empty => exact ⟨0, fun _ => 0, by simp⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hsingle : ∀ (m : ℕ) (h : k[X]),
            mult h * hasseDeriv m ∈ {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
              T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j} := by
          intro m h
          refine ⟨m + 1, fun j => if j = m then h else 0, ?_⟩
          rw [Finset.sum_eq_single m]
          · simp
          · intro j _ hj; simp [hj, mult_zero]
          · intro hm; exfalso; exact hm (Finset.mem_range.mpr (by omega))
        have hadd : ∀ {A B : Module.End k k[X]},
            A ∈ {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
              T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j} →
            B ∈ {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
              T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j} →
            A + B ∈ {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
              T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j} := by
          rintro A B ⟨N₁, g₁', rfl⟩ ⟨N₂, g₂', rfl⟩
          refine ⟨max N₁ N₂, fun j => (if j < N₁ then g₁' j else 0) + (if j < N₂ then g₂' j else 0), ?_⟩
          have h1 : ∑ j ∈ Finset.range N₁, mult (g₁' j) * hasseDeriv j =
              ∑ j ∈ Finset.range (max N₁ N₂), mult (if j < N₁ then g₁' j else 0) * hasseDeriv j := by
            rw [← Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))]
            · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj; simp [hj]
            · intro j _ hj; rw [Finset.mem_range] at hj; simp [hj, mult_zero]
          have h2 : ∑ j ∈ Finset.range N₂, mult (g₂' j) * hasseDeriv j =
              ∑ j ∈ Finset.range (max N₁ N₂), mult (if j < N₂ then g₂' j else 0) * hasseDeriv j := by
            rw [← Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂))]
            · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj; simp [hj]
            · intro j _ hj; rw [Finset.mem_range] at hj; simp [hj, mult_zero]
          rw [h1, h2, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; rw [mult_add, add_mul]
        exact hadd (hsingle _ _) ih
    rintro T₁ T₂ ⟨N₁, g₁, rfl⟩ ⟨N₂, g₂, rfl⟩
    rw [Finset.sum_mul]
    have hsum : ∀ (s : Finset ℕ) (F : ℕ → Module.End k k[X]),
        (∀ x ∈ s, F x ∈ {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
          T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j}) →
        ∑ x ∈ s, F x ∈ {T : Module.End k k[X] | ∃ (N : ℕ) (g : ℕ → k[X]),
          T = ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j} := by
      intro s F hF
      induction s using Finset.induction with
      | empty => exact ⟨0, fun _ => 0, by simp⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have haF := hF a (Finset.mem_insert_self a s)
        have hsF := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
        rcases haF with ⟨N₁', g₁', hA⟩
        rcases hsF with ⟨N₂', g₂', hB⟩
        rw [hA, hB]
        refine ⟨max N₁' N₂', fun j => (if j < N₁' then g₁' j else 0) + (if j < N₂' then g₂' j else 0), ?_⟩
        have h1 : ∑ j ∈ Finset.range N₁', mult (g₁' j) * hasseDeriv j =
            ∑ j ∈ Finset.range (max N₁' N₂'), mult (if j < N₁' then g₁' j else 0) * hasseDeriv j := by
          rw [← Finset.sum_subset (Finset.range_mono (le_max_left N₁' N₂'))]
          · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj; simp [hj]
          · intro j _ hj; rw [Finset.mem_range] at hj; simp [hj, mult_zero]
        have h2 : ∑ j ∈ Finset.range N₂', mult (g₂' j) * hasseDeriv j =
            ∑ j ∈ Finset.range (max N₁' N₂'), mult (if j < N₂' then g₂' j else 0) * hasseDeriv j := by
          rw [← Finset.sum_subset (Finset.range_mono (le_max_right N₁' N₂'))]
          · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj; simp [hj]
          · intro j _ hj; rw [Finset.mem_range] at hj; simp [hj, mult_zero]
        rw [h1, h2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; rw [mult_add, add_mul]
    apply hsum
    intro j₁ _
    rw [Finset.mul_sum]
    apply hsum
    intro j₂ _
    exact hterm j₁ j₂ (g₁ j₁) (g₂ j₂)

private lemma operators_le_diffOps (p r : ℕ) : operators k p r ≤ diffOps k := by
  apply Algebra.adjoin_le
  intro T hT
  rcases hT with ⟨_, hspan⟩
  change T ∈ (diffOps k).toSubmodule
  refine Submodule.span_le.mpr ?_ hspan
  rintro S ⟨j, g, _, rfl⟩
  refine ⟨j + 1, fun i => if i = j then g else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi, mult_zero]
  · intro hj; exfalso; exact hj (Finset.mem_range.mpr (by omega))

private lemma diffOps_coeff_eq_zero (N : ℕ) (g : ℕ → k[X])
    (h : ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j = 0) :
    ∀ j < N, g j = 0 := by
  intro j hjN
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have heval := congr_arg (fun L : Module.End k k[X] => L (X ^ j)) h
    simp only [LinearMap.sum_apply, LinearMap.zero_apply, Module.End.mul_apply,
      mult_apply, hasseDeriv_X_pow] at heval
    rw [Finset.sum_eq_single j] at heval
    · simpa using heval
    · intro l hl hlj
      rw [Finset.mem_range] at hl
      rcases Nat.lt_trichotomy l j with hlt | heq | hgt
      · simp [ih l hlt (by omega)]
      · exact absurd heq hlj
      · have hc : j.choose l = 0 := Nat.choose_eq_zero_of_lt hgt
        simp [hc]
    · intro hjmem
      exfalso
      exact hjmem (Finset.mem_range.mpr hjN)

private lemma hasseDeriv_comm_X (j : ℕ) :
    (hasseDeriv j : Module.End k k[X]) * mult X =
      mult X * hasseDeriv j + (if 1 ≤ j then hasseDeriv (j - 1) else 0) := by
  rw [hasseDeriv_mul_comp]
  rcases j with _ | j
  · simp [hasseDeriv_X]
  · rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hasseDeriv_X,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mult_one, one_mul,
      le_add_iff_nonneg_left, zero_le]
    have hrest : ∑ x ∈ Finset.range j,
        mult (if x + 1 + 1 = 1 then (1 : k[X]) else 0) * hasseDeriv (j - (x + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx : x + 1 + 1 ≠ 1 := by omega
      simp [mult_zero]
    rw [hrest, zero_add, add_comm]

private lemma hasseDeriv_comm_X_sq (j : ℕ) :
    (hasseDeriv j : Module.End k k[X]) * mult (X ^ 2) =
      mult (X ^ 2) * hasseDeriv j +
        (if 1 ≤ j then mult (C (2 : k) * X) * hasseDeriv (j - 1) else 0) +
        (if 2 ≤ j then hasseDeriv (j - 2) else 0) := by
  rw [hasseDeriv_mul_comp]
  rcases j with _ | _ | j
  · simp [hasseDeriv_X_sq]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_zero, zero_add]
    have h21 : ¬ (2 ≤ 1) := by omega
    simp only [Nat.zero_add, hasseDeriv_X_sq, ↓reduceIte, one_ne_zero,
      Nat.sub_zero, Nat.sub_self, le_refl, h21, add_zero]
    rw [add_comm]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [hasseDeriv_X_sq]
    have hrest : ∑ i ∈ Finset.range j,
        mult (if i + 3 = 0 then (X ^ 2 : k[X]) else if i + 3 = 1 then C (2 : k) * X
          else if i + 3 = 2 then 1 else 0) * hasseDeriv (j + 2 - (i + 3)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have h1 : i + 3 ≠ 0 := by omega
      have h2 : i + 3 ≠ 1 := by omega
      have h3 : i + 3 ≠ 2 := by omega
      simp [h2, h3, mult_zero]
    rw [hrest, zero_add]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.reduceEqDiff, mult_one, one_mul, le_add_iff_nonneg_left,
      zero_le, Nat.add_one_sub_one]
    have hs1 : j + 2 - 0 = j + 2 := rfl
    have hs2 : j + 2 - 1 = j + 1 := by omega
    have hs3 : j + 2 - 2 = j := by omega
    rw [hs1, hs2, hs3]
    abel

private lemma eq_mult_of_comm_X {T : Module.End k k[X]} (hT : T ∈ diffOps k)
    (hcomm : Commute (mult X) T) : ∃ f : k[X], T = mult f := by
  rcases hT with ⟨N, g, rfl⟩
  rcases N with _ | N
  · exact ⟨0, by simp [mult_zero]⟩
  · have hzero : ∑ m ∈ Finset.range N, mult (g (m + 1)) * hasseDeriv m = 0 := by
      have hsub : (∑ j ∈ Finset.range (N + 1), mult (g j) * hasseDeriv j) * mult X -
          mult X * (∑ j ∈ Finset.range (N + 1), mult (g j) * hasseDeriv j) = 0 := by
        rw [hcomm.symm.eq, sub_self]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
      have hrewrite : ∑ j ∈ Finset.range (N + 1),
          (mult (g j) * hasseDeriv j * mult X - mult X * (mult (g j) * hasseDeriv j)) =
          ∑ m ∈ Finset.range N, mult (g (m + 1)) * hasseDeriv m := by
        rw [Finset.sum_range_succ']
        have hz : mult (g 0) * hasseDeriv 0 * mult X - mult X * (mult (g 0) * hasseDeriv 0) = 0 := by
          rw [mul_assoc (mult (g 0)), hasseDeriv_comm_X]
          simp [← mul_assoc, (commute_mult (g 0) X).eq]
        rw [hz, add_zero]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_assoc (mult (g (m + 1))), hasseDeriv_comm_X]
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_one_sub_one, mul_add]
        rw [← mul_assoc (mult (g (m + 1))), (commute_mult (g (m + 1)) X).eq, mul_assoc]
        abel
      rw [hrewrite] at hsub
      exact hsub
    have hg0 : ∀ j < N + 1, 1 ≤ j → g j = 0 := by
      intro j hj h1
      rcases Nat.exists_eq_add_of_le' h1 with ⟨m, rfl⟩
      exact diffOps_coeff_eq_zero N (fun m => g (m + 1)) hzero m (by omega)
    refine ⟨g 0, ?_⟩
    rw [Finset.sum_eq_single 0]
    · rw [hasseDeriv_zero_eq, mul_one]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [hg0 j hj (by omega), mult_zero, zero_mul]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))

private lemma eq_mult_of_comm_X_sq {T : Module.End k k[X]} (hT : T ∈ diffOps k)
    (h2 : (2 : k) ≠ 0) (hcomm : Commute (mult (X ^ 2)) T) : ∃ f : k[X], T = mult f := by
  rcases hT with ⟨N, g, rfl⟩
  by_contra hnone
  have hex : ∃ j, j < N ∧ 1 ≤ j ∧ g j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnone
    rcases N with _ | N
    · exact ⟨0, by simp [mult_zero]⟩
    · refine ⟨g 0, ?_⟩
      rw [Finset.sum_eq_single 0]
      · rw [hasseDeriv_zero_eq, mul_one]
      · intro j hj hj0
        rw [Finset.mem_range] at hj
        rw [hall j hj (by omega), mult_zero, zero_mul]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  classical
  let S := (Finset.range N).filter (fun j => 1 ≤ j ∧ g j ≠ 0)
  have hS : S.Nonempty := by
    rcases hex with ⟨j, hjN, hj1, hgj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hj1, hgj⟩⟩
  let J := S.max' hS
  have hJmem := S.max'_mem hS
  rw [Finset.mem_filter, Finset.mem_range] at hJmem
  rcases hJmem with ⟨hJN, hJ1, hJg⟩
  have hg_above : ∀ j, J < j → j < N → g j = 0 := by
    intro j hjJ hjN
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, by omega, hne⟩
    exact absurd (Finset.le_max' S j hmem) (by omega)
  have hT_trunc : ∑ j ∈ Finset.range N, mult (g j) * hasseDeriv j =
      ∑ j ∈ Finset.range (J + 1), mult (g j) * hasseDeriv j := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : J + 1 ≤ N))]
    intro j hjN hjJ
    rw [Finset.mem_range] at hjN hjJ
    rw [hg_above j (by omega) hjN, mult_zero, zero_mul]
  have hcomm_sub : (∑ j ∈ Finset.range (J + 1), mult (g j) * hasseDeriv j) * mult (X ^ 2) -
      mult (X ^ 2) * (∑ j ∈ Finset.range (J + 1), mult (g j) * hasseDeriv j) = 0 := by
    rw [← hT_trunc, hcomm.symm.eq, sub_self]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib] at hcomm_sub
  let h : ℕ → k[X] := fun m => g (m + 1) * (C (2 : k) * X) + (if m + 2 ≤ J then g (m + 2) else 0)
  have hre : ∑ j ∈ Finset.range (J + 1),
      (mult (g j) * hasseDeriv j * mult (X ^ 2) - mult (X ^ 2) * (mult (g j) * hasseDeriv j)) =
      ∑ m ∈ Finset.range J, mult (h m) * hasseDeriv m := by
    have hstep : ∀ j,
        mult (g j) * hasseDeriv j * mult (X ^ 2) - mult (X ^ 2) * (mult (g j) * hasseDeriv j) =
          (if 1 ≤ j then mult (g j * (C (2 : k) * X)) * hasseDeriv (j - 1) else 0) +
          (if 2 ≤ j then mult (g j) * hasseDeriv (j - 2) else 0) := by
      intro j
      rw [mul_assoc (mult (g j)), hasseDeriv_comm_X_sq]
      rw [mul_add, mul_add, ← mul_assoc (mult (g j)), (commute_mult (g j) (X ^ 2)).eq,
        mul_assoc (mult (X ^ 2)), add_assoc, add_sub_cancel_left]
      congr 1
      · split_ifs <;> simp [← mul_assoc, ← mult_mul]
      · split_ifs <;> simp
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (J + 1),
        (if 1 ≤ j then mult (g j * (C (2 : k) * X)) * hasseDeriv (j - 1) else 0) =
        ∑ m ∈ Finset.range J, mult (g (m + 1) * (C (2 : k) * X)) * hasseDeriv m := by
      rw [Finset.sum_range_succ']
      simp
    have hsum2 : ∑ j ∈ Finset.range (J + 1),
        (if 2 ≤ j then mult (g j) * hasseDeriv (j - 2) else 0) =
        ∑ m ∈ Finset.range J, mult (if m + 2 ≤ J then g (m + 2) else 0) * hasseDeriv m := by
      by_cases hJ_one : J = 1
      · rw [hJ_one]
        simp [Finset.sum_range_succ', mult_zero]
      · obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 2 := ⟨J - 2, by omega⟩
        rw [hJ', Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.not_le_of_gt (by omega : 0 < 2), Nat.not_le_of_gt (by omega : 1 < 2),
          ↓reduceIte, add_zero]
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : (if J' + 1 + 2 ≤ J' + 2 then g (J' + 1 + 2) else 0) = 0 := by
          simp [show ¬ (J' + 1 + 2 ≤ J' + 2) by omega]
        rw [hlast, mult_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        have hm2 : 2 ≤ m + 1 + 1 := by omega
        have hmJ : m + 2 ≤ J' + 2 := by omega
        have hsub : m + 1 + 1 - 2 = m := by omega
        have hadd : m + 1 + 1 = m + 2 := by omega
        simp [hm2, hmJ, hsub, hadd]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp [h, mult_add, add_mul]
  rw [hre] at hcomm_sub
  have hzero := diffOps_coeff_eq_zero J h hcomm_sub (J - 1) (by omega)
  have hJeq : J - 1 + 1 = J := by omega
  have hJgt : ¬ (J - 1 + 2 ≤ J) := by omega
  simp only [h, hJeq, hJgt, ↓reduceIte, add_zero] at hzero
  have hmul0 : C (2 : k) * X ≠ 0 := by
    apply mul_ne_zero
    · exact C_ne_zero.mpr h2
    · exact X_ne_zero
  exact hJg (eq_zero_of_ne_zero_of_mul_right_eq_zero hmul0 hzero)

private lemma commute_signOp_X_hasseDeriv_odd (p s : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Commute (signOp k) (mult X * hasseDeriv (p ^ s)) := by
  have hp_odd : p ^ s % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2
    exact Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr this))
  rw [Commute, SemiconjBy]
  apply LinearMap.ext
  intro h
  induction h using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Module.End.mul_apply, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    simp only [LinearMap.map_smul, Module.End.mul_apply]
    congr 1
    simp only [mult_apply, hasseDeriv_X_pow, signOp_mul, signOp_X_pow, signOp_X, signOp_C]
    by_cases hn : p ^ s ≤ n
    · have hsign : (-1 : k) ^ (n - p ^ s) * (-1 : k) = (-1 : k) ^ n := by
        rw [← pow_succ]
        have hpar : (n - p ^ s + 1) % 2 = n % 2 := by omega
        rcases Nat.even_or_odd (n - p ^ s + 1) with he | ho
        · have he' : Even n := Nat.even_iff.mpr (by rw [← hpar]; exact Nat.even_iff.mp he)
          rw [he.neg_one_pow, he'.neg_one_pow]
        · have ho' : Odd n := Nat.odd_iff.mpr (by rw [← hpar]; exact Nat.odd_iff.mp ho)
          rw [ho.neg_one_pow, ho'.neg_one_pow]
      have hk : (-1 : k) * (n.choose (p ^ s) : k) * (-1 : k) ^ (n - p ^ s) =
          (-1 : k) ^ n * (n.choose (p ^ s) : k) := by
        rw [mul_right_comm, mul_comm (-1 : k), hsign]
      have hL : C (-1 : k) * X *
          (C (n.choose (p ^ s) : k) * (C ((-1 : k) ^ (n - p ^ s)) * X ^ (n - p ^ s))) =
          C ((-1 : k) * (n.choose (p ^ s) : k) * (-1 : k) ^ (n - p ^ s)) *
            (X * X ^ (n - p ^ s)) := by
        rw [mul_assoc (C (-1 : k)), mul_left_comm X, mul_left_comm X, ← mul_assoc,
          ← mul_assoc, ← C_mul, ← C_mul]
      have hR : X * (hasseDeriv (p ^ s)) (C ((-1 : k) ^ n) * X ^ n) =
          C ((-1 : k) ^ n * (n.choose (p ^ s) : k)) * (X * X ^ (n - p ^ s)) := by
        rw [← smul_eq_C_mul, LinearMap.map_smul, hasseDeriv_X_pow, smul_eq_C_mul]
        rw [mul_left_comm X, mul_left_comm X, ← mul_assoc, ← C_mul]
      rw [hL, hR, hk]
    · have hlt : n < p ^ s := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, map_zero, zero_mul, mul_zero]
      rw [← smul_eq_C_mul, LinearMap.map_smul, hasseDeriv_X_pow, Nat.choose_eq_zero_of_lt hlt,
        Nat.cast_zero, map_zero, zero_mul, smul_zero, mul_zero]

end Helpers

end OMA.P_mo_403943

theorem OMA.solution : type_of% @OMA.S_mo_403943.main := by
  intro k _ p r _ hp T
  open OMA.S_mo_403943 OMA.P_mo_403943 in
  constructor
  · rintro ⟨hTmem, hTcomm⟩
    have hTdiff : T ∈ diffOps k := operators_le_diffOps p r hTmem
    have h2r_pos : 0 < 2 * p ^ r := mul_pos two_pos (pow_pos hp.pos r)
    have hsign_T : Commute (signOp k) T := by
      refine Algebra.adjoin_induction (p := fun S _ => Commute (signOp k) S) ?_ ?_ ?_ ?_ hTmem
      · intro S hS; exact hS.1
      · intro c
        rw [Algebra.algebraMap_eq_smul_one]
        exact (Commute.one_right _).smul_right c
      · intro A B _ _ hA hB; exact hA.add_right hB
      · intro A B _ _ hA hB; exact hA.mul_right hB
    have hmult_f : ∃ f : k[X], T = mult f := by
      by_cases h2 : (2 : k) = 0
      · have hX_mem : mult (X : k[X]) ∈ operators k p r := by
          apply Algebra.subset_adjoin
          refine ⟨?_, Submodule.subset_span ⟨0, X, h2r_pos, by rw [hasseDeriv_zero_eq, mul_one]⟩⟩
          rw [signOp_eq_id_of_two_eq_zero h2]
          exact Commute.one_left _
        exact eq_mult_of_comm_X hTdiff (hTcomm (mult X) hX_mem)
      · have hX2_mem : mult (X ^ 2 : k[X]) ∈ operators k p r := by
          apply Algebra.subset_adjoin
          refine ⟨?_, Submodule.subset_span ⟨0, X ^ 2, h2r_pos, by rw [hasseDeriv_zero_eq, mul_one]⟩⟩
          apply commute_signOp_mult
          rw [signOp_X_pow, neg_one_sq, map_one, one_mul]
        exact eq_mult_of_comm_X_sq hTdiff h2 (hTcomm (mult (X ^ 2)) hX2_mem)
    rcases hmult_f with ⟨f, rfl⟩
    refine ⟨f, rfl, ?_⟩
    have hhasse_zero : ∀ s ≤ r, hasseDeriv (p ^ s) f = 0 := by
      intro s hs
      have hps_lt : p ^ s < 2 * p ^ r := by
        calc p ^ s ≤ p ^ r := Nat.pow_le_pow_right hp.pos hs
          _ < 2 * p ^ r := by linarith [pow_pos hp.pos r]
      have hps_pos : 0 < p ^ s := pow_pos hp.pos s
      by_cases hp2 : p = 2
      · have hchar2 : (2 : k) = 0 := by
          have := CharP.cast_eq_zero k p
          simpa [hp2] using this
        have hmem : (hasseDeriv (p ^ s) : Module.End k k[X]) ∈ operators k p r := by
          apply Algebra.subset_adjoin
          refine ⟨?_, Submodule.subset_span ⟨p ^ s, 1, hps_lt, by simp [mult_one]⟩⟩
          rw [signOp_eq_id_of_two_eq_zero hchar2]
          exact Commute.one_left _
        have hceval := congr_arg (fun L : Module.End k k[X] => L 1) (hTcomm _ hmem).eq
        simp only [Module.End.mul_apply, mult_apply, mul_one, hasseDeriv_one_apply_one _ hps_pos,
          mul_zero] at hceval
        exact hceval
      · have hmem : mult (X : k[X]) * hasseDeriv (p ^ s) ∈ operators k p r := by
          apply Algebra.subset_adjoin
          refine ⟨commute_signOp_X_hasseDeriv_odd p s hp hp2,
            Submodule.subset_span ⟨p ^ s, X, hps_lt, rfl⟩⟩
        have hceval := congr_arg (fun L : Module.End k k[X] => L 1) (hTcomm _ hmem).eq
        simp only [Module.End.mul_apply, mult_apply, mul_one, hasseDeriv_one_apply_one _ hps_pos,
          mul_zero] at hceval
        exact eq_zero_of_ne_zero_of_mul_left_eq_zero X_ne_zero hceval
    intro a ha
    have hdvd_pr : p ^ (r + 1) ∣ a := by
      apply dvd_pow_succ_of_forall_choose_eq_zero (k := k) p r a hp
      intro s hs
      by_cases hlt : a < p ^ s
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · have hle : p ^ s ≤ a := Nat.le_of_not_lt hlt
        have hcoeff := congr_arg (fun g : k[X] => g.coeff (a - p ^ s)) (hhasse_zero s hs)
        rw [hasseDeriv_coeff, coeff_zero, Nat.sub_add_cancel hle] at hcoeff
        exact mul_eq_zero.mp hcoeff |>.resolve_right (mem_support_iff.mp ha)
    apply Nat.lcm_dvd
    · by_cases hp2 : p = 2
      · have h2pr : 2 ∣ p ^ (r + 1) := by rw [hp2]; exact dvd_pow_self 2 (by omega)
        exact dvd_trans h2pr hdvd_pr
      · have h2ne : (2 : k) ≠ 0 := by
          intro h20
          have h20' : ((2 : ℕ) : k) = 0 := by simpa using h20
          rw [CharP.cast_eq_zero_iff k p 2] at h20'
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h20')
        have hsign_f : signOp k f = f := by
          have heval := congr_arg (fun L : Module.End k k[X] => L 1) hsign_T.eq
          simpa [Module.End.mul_apply, mult_apply, mul_one, signOp_one] using heval
        rw [signOp_eq_self_iff] at hsign_f
        exact (neg_one_pow_eq_one_iff h2ne a).mp (hsign_f a ha)
    · exact hdvd_pr
  · rintro ⟨f, rfl, hf⟩
    have h2r_pos : 0 < 2 * p ^ r := mul_pos two_pos (pow_pos hp.pos r)
    have h2r_le : 2 * p ^ r ≤ p ^ (r + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (p ^ r) hp.two_le
    have hhasse_f : ∀ i, 0 < i → i < 2 * p ^ r → hasseDeriv i f = 0 := by
      intro i hi0 hi
      ext n
      rw [hasseDeriv_coeff, coeff_zero]
      by_cases hmem : n + i ∈ f.support
      · have hdvd : p ^ (r + 1) ∣ n + i := dvd_trans (Nat.dvd_lcm_right 2 (p ^ (r + 1))) (hf _ hmem)
        rw [choose_eq_zero_of_dvd_of_lt p r (n + i) i hp hdvd hi0 (lt_of_lt_of_le hi h2r_le),
          zero_mul]
      · have hc0 : f.coeff (n + i) = 0 := by simpa using hmem
        rw [hc0, mul_zero]
    have hsign_f : signOp k f = f := by
      rw [signOp_eq_self_iff]
      intro a ha
      have h2a : 2 ∣ a := dvd_trans (Nat.dvd_lcm_left 2 (p ^ (r + 1))) (hf a ha)
      rcases h2a with ⟨m, rfl⟩
      rw [pow_mul, neg_one_sq, one_pow]
    constructor
    · apply Algebra.subset_adjoin
      refine ⟨commute_signOp_mult f hsign_f, ?_⟩
      exact Submodule.subset_span ⟨0, f, h2r_pos, by rw [hasseDeriv_zero_eq, mul_one]⟩
    · intro S hS
      refine Algebra.adjoin_induction (p := fun S _ => Commute S (mult f)) ?_ ?_ ?_ ?_ hS
      · intro S hSgen
        rcases hSgen with ⟨_, hspan⟩
        refine Submodule.span_induction (p := fun U _ => Commute U (mult f)) ?_ ?_ ?_ ?_ hspan
        · rintro U ⟨j, g, hj, rfl⟩
          apply Commute.mul_left (commute_mult g f)
          rw [Commute, SemiconjBy, hasseDeriv_mul_comp]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i hi hi0
            rw [Finset.mem_range] at hi
            have hi0' : 0 < i := Nat.pos_of_ne_zero hi0
            rw [hhasse_f i hi0' (by omega), mult_zero, zero_mul]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
        · exact Commute.zero_left _
        · intro A B _ _ hA hB; exact hA.add_left hB
        · intro c A _ hA; exact hA.smul_left c
      · intro c
        rw [Algebra.algebraMap_eq_smul_one]
        exact (Commute.one_left _).smul_left c
      · intro A B _ _ hA hB; exact hA.add_left hB
      · intro A B _ _ hA hB; exact hA.mul_left hB
