import OMAStatements.S_mo_139346
import Mathlib

namespace OMA.MO139346

open OMA.S_mo_139346

open OMA.S_mo_139346

theorem expWt_mul {r : ℕ} (μ ν : Fin r → ℤ) : expWt μ * expWt ν = expWt (μ + ν) := by
  unfold expWt
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

theorem expWt_zero {r : ℕ} : expWt (0 : Fin r → ℤ) = 1 := by
  unfold expWt
  rfl

theorem W_ind {r : ℕ} {P : WeightRing r → Prop} (h0 : ∀ μ, P (expWt μ))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℤ) (x : WeightRing r), P x → P (c • x))
    (x : WeightRing r) : P x := by
  refine AddMonoidAlgebra.induction_on x (fun m => ?_) hadd hsmul
  have h := h0 m
  simpa [expWt] using h

theorem dOp_single (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) (c : ℤ) :
    demazureOp R i (AddMonoidAlgebra.single μ c) = c • demazureBasis R i μ := by
  simp [demazureOp, AddMonoidAlgebra.coeffLinearEquiv]

theorem dOp_exp (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    demazureOp R i (expWt μ) = demazureBasis R i μ := by
  unfold expWt
  rw [dOp_single, one_smul]

theorem refl_exp (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    reflOp R i (expWt μ) = expWt (reflWt R i μ) := by
  unfold reflOp expWt
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem pair_sub_smul (R : RootPairing) (i : Fin R.r) (u v : Fin R.r → ℤ) (c : ℤ) :
    R.pair i (u - c • v) = R.pair i u - c * R.pair i v := by
  rw [sub_eq_add_neg, R.h_pair_add, ← neg_smul, R.h_pair_smul]
  ring

theorem pair_neg (R : RootPairing) (i : Fin R.r) (u : Fin R.r → ℤ) :
    R.pair i (-u) = -R.pair i u := by
  have h := R.h_pair_smul i (-1) u
  simpa using h

theorem key_tele {r : ℕ} (α ν : Fin r → ℤ) :
    (1 - expWt (-α)) * expWt ν = expWt ν - expWt (ν - α) := by
  rw [sub_mul, one_mul, expWt_mul, neg_add_eq_sub]

theorem tele_down {r : ℕ} (α μ : Fin r → ℤ) (M : ℕ) :
    (1 - expWt (-α)) * ∑ k ∈ Finset.range M, expWt (μ - (k : ℤ) • α) =
      expWt μ - expWt (μ - (M : ℤ) • α) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, key_tele]
    have h : μ - (M : ℤ) • α - α = μ - ((M + 1 : ℕ) : ℤ) • α := by
      push_cast
      module
    rw [h]
    abel

theorem tele_up {r : ℕ} (α μ : Fin r → ℤ) (M : ℕ) :
    (1 - expWt (-α)) * ∑ k ∈ Finset.range M, expWt (μ + ((k + 1 : ℕ) : ℤ) • α) =
      expWt (μ + (M : ℤ) • α) - expWt μ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, key_tele]
    have h : μ + ((M + 1 : ℕ) : ℤ) • α - α = μ + (M : ℤ) • α := by
      push_cast
      module
    rw [h]
    abel

theorem basis_id (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    (1 - expWt (-R.α i)) * demazureBasis R i μ =
      expWt μ - expWt (-R.α i) * expWt (reflWt R i μ) := by
  have hR : expWt (-R.α i) * expWt (reflWt R i μ) = expWt (μ - (R.pair i μ + 1) • R.α i) := by
    rw [expWt_mul]
    congr 1
    unfold reflWt
    module
  rw [hR]
  simp only [demazureBasis]
  by_cases h0 : 0 ≤ R.pair i μ
  · rw [if_pos h0]
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hN, Int.toNat_natCast, tele_down]
    push_cast
    rfl
  · rw [if_neg h0]
    by_cases h1 : R.pair i μ = -1
    · rw [if_pos h1, h1]
      simp
    · rw [if_neg h1]
      obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -R.pair i μ - 1 by omega)
      rw [hM, Int.toNat_natCast, mul_neg, tele_up]
      have h2 : R.pair i μ + 1 = -(M : ℤ) := by omega
      rw [h2, neg_smul, sub_neg_eq_add]
      abel

theorem dOp_a (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    (1 - expWt (-R.α i)) * demazureOp R i f = f - expWt (-R.α i) * reflOp R i f := by
  induction f using W_ind with
  | h0 μ => rw [dOp_exp, refl_exp, basis_id]
  | hadd x y hx hy =>
    rw [map_add, map_add, mul_add, hx, hy]
    ring
  | hsmul c x hx =>
    rw [map_zsmul, map_zsmul, mul_smul_comm, hx, mul_smul_comm, smul_sub]

theorem one_sub_exp_ne {r : ℕ} (μ : Fin r → ℤ) (hμ : μ ≠ 0) : (1 : WeightRing r) - expWt μ ≠ 0 := by
  intro h
  have h1 : ((1 : WeightRing r) - expWt μ).coeff 0 = 0 := by
    rw [h]
    rfl
  rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.one_def] at h1
  unfold expWt at h1
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single] at h1
  simp [hμ] at h1

theorem reflWt_reflWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R i μ) = μ := by
  unfold reflWt
  rw [pair_sub_smul, R.h_pair_self]
  module

theorem refl_refl (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (reflOp R i f) = f := by
  induction f using W_ind with
  | h0 μ => rw [refl_exp, refl_exp, reflWt_reflWt]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_zsmul, map_zsmul, hx]

theorem dOp_b (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (demazureOp R i f) = demazureOp R i f := by
  have hne : (1 : WeightRing R.r) - expWt (R.α i) ≠ 0 := one_sub_exp_ne _ (R.h_α_ne i)
  apply mul_left_cancel₀ hne
  have ha := dOp_a R i f
  have hs := congrArg (reflOp R i) ha
  rw [map_mul, map_sub, map_sub, map_one, map_mul, refl_exp, refl_refl] at hs
  have hw : reflWt R i (-R.α i) = R.α i := by
    unfold reflWt
    rw [pair_neg, R.h_pair_self]
    module
  rw [hw] at hs
  have hee : expWt (R.α i) * expWt (-R.α i) = 1 := by
    rw [expWt_mul, add_neg_cancel, expWt_zero]
  rw [hs]
  linear_combination (expWt (R.α i)) * ha + (demazureOp R i f - reflOp R i f) * hee

theorem dOp_c (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R i f) = demazureOp R i f := by
  have hne : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne i))
  apply mul_left_cancel₀ hne
  rw [dOp_a R i (demazureOp R i f), dOp_b]
  ring

theorem dOp_d (R : RootPairing) (i : Fin R.r) (f g : WeightRing R.r) (hf : reflOp R i f = f) :
    demazureOp R i (f * g) = f * demazureOp R i g := by
  have hne : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne i))
  apply mul_left_cancel₀ hne
  rw [dOp_a R i (f * g), map_mul, hf]
  linear_combination (-f) * dOp_a R i g

theorem pair_zero (R : RootPairing) (i : Fin R.r) : R.pair i 0 = 0 := by
  have h := R.h_pair_smul i 0 0
  simpa using h

theorem refl_comm_wt (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = 0)
    (hij : R.pair i (R.α j) = 0) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R j μ) = reflWt R j (reflWt R i μ) := by
  unfold reflWt
  rw [pair_sub_smul, pair_sub_smul, hji, hij]
  module

theorem refl_comm (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = 0)
    (hij : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) := by
  induction f using W_ind with
  | h0 μ => rw [refl_exp, refl_exp, refl_exp, refl_exp, refl_comm_wt R i j hji hij]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, hx]

theorem reflWt_neg_of_orth (R : RootPairing) (i j : Fin R.r) (hij : R.pair i (R.α j) = 0) :
    reflWt R i (-R.α j) = -R.α j := by
  unfold reflWt
  rw [pair_neg, hij]
  module

theorem refl_dOp_comm (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = 0)
    (hij : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    reflOp R i (demazureOp R j f) = demazureOp R j (reflOp R i f) := by
  have hne : (1 : WeightRing R.r) - expWt (-R.α j) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne j))
  apply mul_left_cancel₀ hne
  have h1 := congrArg (reflOp R i) (dOp_a R j f)
  rw [map_mul, map_sub, map_sub, map_one, map_mul, refl_exp, reflWt_neg_of_orth R i j hij] at h1
  rw [h1, dOp_a R j (reflOp R i f), refl_comm R i j hji hij]

theorem dOp_comm (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = 0)
    (hij : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
  have hi : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne i))
  have hj : (1 : WeightRing R.r) - expWt (-R.α j) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne j))
  apply mul_left_cancel₀ hj
  apply mul_left_cancel₀ hi
  have e1 := dOp_a R i (demazureOp R j f)
  have e2 := dOp_a R j f
  have e3 := dOp_a R j (demazureOp R i f)
  have e4 := dOp_a R i f
  rw [refl_dOp_comm R i j hji hij] at e1
  rw [refl_dOp_comm R j i hij hji] at e3
  have e5 := dOp_a R j (reflOp R i f)
  have e6 := dOp_a R i (reflOp R j f)
  have e7 := refl_comm R i j hji hij f
  linear_combination (1 - expWt (-R.α j)) * e1 + e2 - expWt (-R.α i) * e5
    - (1 - expWt (-R.α i)) * e3 - e4 + expWt (-R.α j) * e6
    - (expWt (-R.α i) * expWt (-R.α j)) * e7

theorem weyl_id (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = -1)
    (hij : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
      demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f := by
  have hc : expWt (-R.α i - R.α j) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [expWt_mul, sub_eq_add_neg]
  have w2 : reflWt R i (-R.α j) = -R.α i - R.α j := by
    unfold reflWt
    rw [pair_neg, hij]
    module
  have w3 : reflWt R j (-R.α i) = -R.α i - R.α j := by
    unfold reflWt
    rw [pair_neg, hji]
    module
  have p4 : R.pair i (-R.α i - R.α j) = -1 := by
    rw [sub_eq_add_neg, R.h_pair_add, pair_neg, pair_neg, R.h_pair_self, hij]
    norm_num
  have w4 : reflWt R i (-R.α i - R.α j) = -R.α j := by
    unfold reflWt
    rw [p4]
    module
  have E1 := dOp_a R i f
  have E2 := dOp_a R j (demazureOp R i f)
  have E3 := dOp_a R i (demazureOp R j (demazureOp R i f))
  have E4 := dOp_b R i f
  have E5 := congrArg (reflOp R i) E2
  rw [map_mul, map_sub, map_sub, map_one, map_mul, refl_exp, w2, E4] at E5
  have E6 := congrArg (reflOp R j) E1
  rw [map_mul, map_sub, map_sub, map_one, map_mul, refl_exp, w3] at E6
  have E7 := congrArg (reflOp R i) E6
  rw [map_mul, map_sub, map_sub, map_one, map_mul, refl_exp, w4] at E7
  rw [hc] at E5 E6
  simp only [weylSumA2]
  rw [hc]
  linear_combination (1 - expWt (-R.α j)) * (1 - expWt (-R.α i) * expWt (-R.α j)) * E3
    + (1 - expWt (-R.α i) * expWt (-R.α j)) * E2 - expWt (-R.α j) * E6
    - expWt (-R.α i) * (1 - expWt (-R.α j)) * E5
    + expWt (-R.α i) * (expWt (-R.α i) * expWt (-R.α j)) * E7 + E1

theorem braid_wt (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = -1)
    (hij : R.pair i (R.α j) = -1) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R j (reflWt R i μ)) = reflWt R j (reflWt R i (reflWt R j μ)) := by
  unfold reflWt
  simp only [pair_sub_smul, hji, hij, R.h_pair_self]
  module

theorem braid_refl (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = -1)
    (hij : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) := by
  induction f using W_ind with
  | h0 μ =>
    simp only [refl_exp]
    rw [braid_wt R i j hji hij]
  | hadd x y hx hy =>
    simp only [map_add]
    rw [hx, hy]
  | hsmul c x hx =>
    simp only [map_zsmul]
    rw [hx]

theorem dOp_braid (R : RootPairing) (i j : Fin R.r) (hji : R.pair j (R.α i) = -1)
    (hij : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j (demazureOp R i f)) =
      demazureOp R j (demazureOp R i (demazureOp R j f)) := by
  have hi : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne i))
  have hj : (1 : WeightRing R.r) - expWt (-R.α j) ≠ 0 :=
    one_sub_exp_ne _ (neg_ne_zero.mpr (R.h_α_ne j))
  have hsum : -R.α i - R.α j ≠ 0 := by
    intro h
    have h1 : R.pair i (-R.α i - R.α j) = -1 := by
      rw [sub_eq_add_neg, R.h_pair_add, pair_neg, pair_neg, R.h_pair_self, hij]
      norm_num
    rw [h, pair_zero] at h1
    omega
  have hs : (1 : WeightRing R.r) - expWt (-R.α i - R.α j) ≠ 0 := one_sub_exp_ne _ hsum
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hi hj) hs)
  have h1 := weyl_id R i j hji hij f
  have h2 := weyl_id R j i hij hji f
  have hc' : expWt (-R.α j - R.α i) = expWt (-R.α i - R.α j) := by
    congr 1
    abel
  rw [hc'] at h2
  rw [h1]
  simp only [weylSumA2] at h2 ⊢
  rw [braid_refl R i j hji hij f]
  linear_combination -h2

theorem iterOpt_succ' {B : Type} (g : B → Option B) (k : ℕ) (x : B) :
    iterOpt g (k + 1) x = (iterOpt g k x).bind g := by
  induction k generalizing x with
  | zero =>
    show (g x).bind (iterOpt g 0) = g x
    cases g x <;> rfl
  | succ k ih =>
    show (g x).bind (iterOpt g (k + 1)) = ((g x).bind (iterOpt g k)).bind g
    cases g x with
    | none => rfl
    | some y => exact ih y

theorem iterOpt_closed {B : Type} (g : B → Option B) (P : B → Prop)
    (hP : ∀ x y, P x → g x = some y → P y) :
    ∀ (k : ℕ) (x y : B), P x → iterOpt g k x = some y → P y := by
  intro k
  induction k with
  | zero =>
    intro x y hx h
    have hxy : x = y := by simpa [iterOpt] using h
    rw [← hxy]
    exact hx
  | succ k ih =>
    intro x y hx h
    change (g x).bind (iterOpt g k) = some y at h
    cases hg : g x with
    | none =>
      rw [hg] at h
      simp at h
    | some z =>
      rw [hg] at h
      exact ih z y (hP x z hx hg) h

theorem iterOpt_add {B : Type} (g : B → Option B) (k : ℕ) (x y : B) (h1 : iterOpt g k x = some y) :
    ∀ (l : ℕ) (z : B), iterOpt g l y = some z → iterOpt g (k + l) x = some z := by
  intro l
  induction l with
  | zero =>
    intro z h2
    have hyz : y = z := by simpa [iterOpt] using h2
    rw [← hyz]
    exact h1
  | succ l ih =>
    intro z h2
    rw [iterOpt_succ'] at h2
    cases hw : iterOpt g l y with
    | none =>
      rw [hw] at h2
      simp at h2
    | some w =>
      rw [hw] at h2
      rw [← add_assoc, iterOpt_succ', ih w hw]
      exact h2

theorem eps_of_e {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (b b' : B)
    (h : C.e i b = some b') : C.eps i b = C.eps i b' + 1 :=
  C.h_eps_f i b' b ((C.h_ef i b b').mp h)

theorem head_of_eps_zero {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r)
    (b : B) (h : C.eps i b = 0) : stringHead C i b = b := by
  unfold stringHead
  rw [h]
  rfl

theorem head_spec {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) :
    ∀ (n : ℕ) (b : B), C.eps i b = n →
      iterOpt (C.e i) n b = some (stringHead C i b) ∧ C.eps i (stringHead C i b) = 0 := by
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [head_of_eps_zero C i b hb]
    exact ⟨rfl, hb⟩
  | succ n ih =>
    intro b hb
    cases he : C.e i b with
    | none =>
      have h0 := (C.h_eps_zero i b).mp he
      omega
    | some b' =>
      have h1 := eps_of_e C i b b' he
      have h2 : C.eps i b' = n := by omega
      obtain ⟨h4, h5⟩ := ih b' h2
      have h6 : iterOpt (C.e i) (n + 1) b = some (stringHead C i b') := by
        change (C.e i b).bind (iterOpt (C.e i) n) = _
        rw [he]
        exact h4
      have h3 : stringHead C i b = stringHead C i b' := by
        have h7 : stringHead C i b = (iterOpt (C.e i) (C.eps i b) b).getD b := rfl
        rw [h7, hb, h6]
        rfl
      rw [h3]
      exact ⟨h6, h5⟩

theorem head_iter {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) :
    iterOpt (C.e i) (C.eps i b) b = some (stringHead C i b) :=
  (head_spec C i _ b rfl).1

theorem head_eps {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) :
    C.eps i (stringHead C i b) = 0 :=
  (head_spec C i _ b rfl).2

theorem head_head {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) :
    stringHead C i (stringHead C i b) = stringHead C i b :=
  head_of_eps_zero C i _ (head_eps C i b)

theorem head_of_f {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (b b' : B)
    (h : C.f i b = some b') : stringHead C i b' = stringHead C i b := by
  have he : C.e i b' = some b := (C.h_ef i b' b).mpr h
  have h1 := C.h_eps_f i b b' h
  have h2 := head_iter C i b'
  rw [h1] at h2
  change (C.e i b').bind (iterOpt (C.e i) (C.eps i b)) = _ at h2
  rw [he] at h2
  change iterOpt (C.e i) (C.eps i b) b = _ at h2
  rw [head_iter C i b] at h2
  exact (Option.some.inj h2).symm

theorem head_of_iter {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (k : ℕ)
    (x y : B) (h : iterOpt (C.f i) k x = some y) : stringHead C i y = stringHead C i x :=
  iterOpt_closed (C.f i) (fun z => stringHead C i z = stringHead C i x)
    (fun u v hu huv => (head_of_f C i u v huv).trans hu) k x y rfl h

theorem iter_head {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) :
    ∀ (n : ℕ) (b : B), C.eps i b = n → iterOpt (C.f i) n (stringHead C i b) = some b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [head_of_eps_zero C i b hb]
    rfl
  | succ n ih =>
    intro b hb
    cases he : C.e i b with
    | none =>
      have h0 := (C.h_eps_zero i b).mp he
      omega
    | some b' =>
      have hf : C.f i b' = some b := (C.h_ef i b b').mp he
      have h1 := eps_of_e C i b b' he
      have h2 : C.eps i b' = n := by omega
      rw [head_of_f C i b' b hf, iterOpt_succ', ih b' h2]
      exact hf

theorem iter_f_props {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) :
    ∀ (k : ℕ) (x y : B), iterOpt (C.f i) k x = some y →
      C.eps i y = C.eps i x + k ∧ C.phi i x = C.phi i y + k ∧
        C.wt y = C.wt x - (k : ℤ) • R.α i := by
  intro k
  induction k with
  | zero =>
    intro x y h
    have hxy : x = y := by simpa [iterOpt] using h
    rw [← hxy]
    simp
  | succ k ih =>
    intro x y h
    rw [iterOpt_succ'] at h
    cases hz : iterOpt (C.f i) k x with
    | none =>
      rw [hz] at h
      simp at h
    | some z =>
      rw [hz] at h
      change C.f i z = some y at h
      obtain ⟨h1, h2, h3⟩ := ih x z hz
      have h4 := C.h_eps_f i z y h
      have h5 := C.h_phi_f i z y h
      have h6 := C.h_wt_f i z y h
      refine ⟨by omega, by omega, ?_⟩
      rw [h6, h3]
      push_cast
      module

theorem iter_f_exists {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) :
    ∀ (k : ℕ) (x : B), k ≤ C.phi i x → ∃ y, iterOpt (C.f i) k x = some y := by
  intro k
  induction k with
  | zero =>
    intro x _
    exact ⟨x, rfl⟩
  | succ k ih =>
    intro x hk
    obtain ⟨z, hz⟩ := ih x (by omega)
    have h2 := (iter_f_props C i k x z hz).2.1
    cases hf : C.f i z with
    | none =>
      have h0 := (C.h_phi_zero i z).mp hf
      omega
    | some y =>
      refine ⟨y, ?_⟩
      rw [iterOpt_succ', hz]
      exact hf

theorem mem_dSub {R : RootPairing} {B : Type} [Fintype B] (C : KashiwaraCrystal R B) (i : Fin R.r)
    (S : Finset B) (y : B) :
    y ∈ demazureSub C i S ↔ ∃ x ∈ S, ∃ k : ℕ, iterOpt (C.f i) k x = some y := by
  unfold demazureSub
  simp

theorem mem_iString {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (b x : B) :
    x ∈ iString C i b ↔ stringHead C i x = stringHead C i b := by
  unfold iString
  simp

theorem sub_dSub {R : RootPairing} {B : Type} [Fintype B] (C : KashiwaraCrystal R B) (i : Fin R.r)
    (S : Finset B) : S ⊆ demazureSub C i S := by
  intro x hx
  rw [mem_dSub]
  exact ⟨x, hx, 0, rfl⟩

theorem dSub_idem {R : RootPairing} {B : Type} [Fintype B] (C : KashiwaraCrystal R B) (i : Fin R.r)
    (S : Finset B) : demazureSub C i (demazureSub C i S) = demazureSub C i S := by
  apply Finset.Subset.antisymm
  · intro z hz
    rw [mem_dSub] at hz
    obtain ⟨y, hy, l, hl⟩ := hz
    rw [mem_dSub] at hy
    obtain ⟨x, hx, k, hk⟩ := hy
    rw [mem_dSub]
    exact ⟨x, hx, k + l, iterOpt_add _ k x y hk l z hl⟩
  · exact sub_dSub C i _

theorem stringProp_of {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (P : B → Prop)
    (hPS : ∀ x, P x → x ∈ S)
    (hPe : ∀ x y, P x → C.e i x = some y → P y)
    (hPf : ∀ x y, P x → C.f i x = some y → P y)
    (hrest : ∀ x, x ∈ S → ¬ P x → C.eps i x = 0) : HasStringProp C i S := by
  intro b
  by_cases hex : ∃ x, x ∈ iString C i b ∧ P x
  · right
    right
    obtain ⟨x, hx, hPx⟩ := hex
    rw [mem_iString] at hx
    apply Finset.inter_eq_right.mpr
    intro y hy
    rw [mem_iString] at hy
    have h1 : P (stringHead C i x) :=
      iterOpt_closed (C.e i) P hPe _ x _ hPx (head_iter C i x)
    have h3 := iter_head C i _ y rfl
    rw [hy, ← hx] at h3
    exact hPS y (iterOpt_closed (C.f i) P hPf _ _ y h1 h3)
  · have hsub : S ∩ iString C i b ⊆ {stringHead C i b} := by
      intro x hx
      rw [Finset.mem_inter, mem_iString] at hx
      rw [Finset.mem_singleton]
      have h1 : C.eps i x = 0 :=
        hrest x hx.1 (fun hP => hex ⟨x, (mem_iString C i b x).mpr hx.2, hP⟩)
      rw [← hx.2, head_of_eps_zero C i x h1]
    rcases Finset.subset_singleton_iff.mp hsub with h | h
    · left
      exact h
    · right
      left
      exact h

theorem dSub_eq_of {R : RootPairing} {B : Type} [Fintype B] (C : KashiwaraCrystal R B)
    (i : Fin R.r) (S X : Finset B) (hSX : S ⊆ X)
    (hf : ∀ x y, x ∈ X → C.f i x = some y → y ∈ X)
    (he : ∀ y, y ∈ X → y ∉ S → ∃ y', C.e i y = some y' ∧ y' ∈ X) :
    demazureSub C i S = X := by
  apply Finset.Subset.antisymm
  · intro y hy
    rw [mem_dSub] at hy
    obtain ⟨x, hx, k, hk⟩ := hy
    exact iterOpt_closed (C.f i) (fun z => z ∈ X) hf k x y (hSX hx) hk
  · have key : ∀ (n : ℕ) (y : B), C.eps i y = n → y ∈ X → y ∈ demazureSub C i S := by
      intro n
      induction n with
      | zero =>
        intro y hy hyX
        by_cases hyS : y ∈ S
        · exact sub_dSub C i S hyS
        · obtain ⟨y', hy', -⟩ := he y hyX hyS
          have h1 := eps_of_e C i y y' hy'
          omega
      | succ n ih =>
        intro y hy hyX
        by_cases hyS : y ∈ S
        · exact sub_dSub C i S hyS
        · obtain ⟨y', hy', hy'X⟩ := he y hyX hyS
          have h1 := eps_of_e C i y y' hy'
          have h2 := ih y' (by omega) hy'X
          rw [mem_dSub] at h2
          obtain ⟨x, hx, k, hk⟩ := h2
          rw [mem_dSub]
          refine ⟨x, hx, k + 1, ?_⟩
          rw [iterOpt_succ', hk]
          exact (C.h_ef i y y').mp hy'
    intro y hy
    exact key _ y rfl hy

theorem dSub_inter_empty {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (b : B)
    (h : S ∩ iString C i b = ∅) : demazureSub C i S ∩ iString C i b = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [Finset.mem_inter, mem_dSub, mem_iString] at hy
  obtain ⟨⟨x, hx, k, hk⟩, hyb⟩ := hy
  have hxb : x ∈ S ∩ iString C i b := by
    rw [Finset.mem_inter, mem_iString]
    exact ⟨hx, (head_of_iter C i k x y hk).symm.trans hyb⟩
  rw [h] at hxb
  simp at hxb

theorem dSub_inter_full {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (b : B)
    (hh : stringHead C i b ∈ S) : demazureSub C i S ∩ iString C i b = iString C i b := by
  apply Finset.inter_eq_right.mpr
  intro y hy
  rw [mem_iString] at hy
  rw [mem_dSub]
  refine ⟨stringHead C i b, hh, C.eps i y, ?_⟩
  rw [← hy]
  exact iter_head C i _ y rfl

theorem head_mem_of_ne {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (b : B)
    (h : S ∩ iString C i b = {stringHead C i b} ∨ S ∩ iString C i b = iString C i b) :
    stringHead C i b ∈ S := by
  rcases h with h | h
  · have h1 : stringHead C i b ∈ S ∩ iString C i b := by
      rw [h]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp h1).1
  · have h1 : stringHead C i b ∈ S ∩ iString C i b := by
      rw [h, mem_iString]
      exact head_head C i b
    exact (Finset.mem_inter.mp h1).1

theorem dSub_string {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (hS : HasStringProp C i S) (b : B) :
    demazureSub C i S ∩ iString C i b = ∅ ∨
      demazureSub C i S ∩ iString C i b = iString C i b := by
  rcases hS b with h | h
  · left
    exact dSub_inter_empty C i S b h
  · right
    exact dSub_inter_full C i S b (head_mem_of_ne C i S b h)

theorem string_char {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (h : B) (hh : C.eps i h = 0) :
    ∑ y ∈ iString C i h, expWt (C.wt y) = demazureBasis R i (C.wt h) := by
  have hn : R.pair i (C.wt h) = (C.phi i h : ℤ) := by
    have h1 := C.h_pair i h
    rw [hh] at h1
    rw [← h1]
    simp
  have hhead : stringHead C i h = h := head_of_eps_zero C i h hh
  have hmem : ∀ y, y ∈ iString C i h → iterOpt (C.f i) (C.eps i y) h = some y := by
    intro y hy
    rw [mem_iString, hhead] at hy
    have h1 := iter_head C i _ y rfl
    rw [hy] at h1
    exact h1
  simp only [demazureBasis]
  rw [hn, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  refine Finset.sum_nbij' (fun y => C.eps i y) (fun k => (iterOpt (C.f i) k h).getD h)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have h1 := (iter_f_props C i _ h y (hmem y hy)).2.1
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨y, hy⟩ := iter_f_exists C i k h (by omega)
    rw [hy, mem_iString]
    exact head_of_iter C i k h y hy
  · intro y hy
    show (iterOpt (C.f i) (C.eps i y) h).getD h = y
    rw [hmem y hy]
    rfl
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨y, hy⟩ := iter_f_exists C i k h (by omega)
    show C.eps i ((iterOpt (C.f i) k h).getD h) = k
    rw [hy]
    have h1 := (iter_f_props C i k h y hy).1
    show C.eps i y = k
    omega
  · intro y hy
    have h1 := (iter_f_props C i _ h y (hmem y hy)).2.2
    rw [h1]

theorem dSub_char {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (hS : HasStringProp C i S) :
    crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
  unfold crystalChar
  rw [map_sum]
  simp only [dOp_exp]
  rw [← Finset.sum_fiberwise (demazureSub C i S) (fun y => stringHead C i y)
      (fun y => expWt (C.wt y)),
    ← Finset.sum_fiberwise S (fun y => stringHead C i y) (fun b => demazureBasis R i (C.wt b))]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : stringHead C i h = h
  · have he : C.eps i h = 0 := by
      have h1 := head_eps C i h
      rw [hh] at h1
      exact h1
    have e1 : (demazureSub C i S).filter (fun y => stringHead C i y = h) =
        demazureSub C i S ∩ iString C i h := by
      ext y
      rw [Finset.mem_filter, Finset.mem_inter, mem_iString, hh]
    have e2 : S.filter (fun y => stringHead C i y = h) = S ∩ iString C i h := by
      ext y
      rw [Finset.mem_filter, Finset.mem_inter, mem_iString, hh]
    rw [e1, e2]
    rcases hS h with c | c
    · rw [c, dSub_inter_empty C i S h c]
      simp
    · rw [dSub_inter_full C i S h (head_mem_of_ne C i S h c), string_char C i h he]
      rcases c with c | c
      · rw [c, hh]
        simp
      · rw [c]
        have h2 : ∑ b ∈ iString C i h, demazureBasis R i (C.wt b) =
            demazureOp R i (∑ b ∈ iString C i h, expWt (C.wt b)) := by
          rw [map_sum]
          simp only [dOp_exp]
        rw [h2, string_char C i h he, ← dOp_exp, dOp_c]
  · have e1 : (demazureSub C i S).filter (fun y => stringHead C i y = h) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ hy
      apply hh
      rw [← hy]
      exact head_head C i y
    have e2 : S.filter (fun y => stringHead C i y = h) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ hy
      apply hh
      rw [← hy]
      exact head_head C i y
    rw [e1, e2]
    simp

theorem stringProp_high {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (u : B) (hu : ∀ i, C.e i u = none) (i : Fin R.r) :
    HasStringProp C i {u} := by
  apply stringProp_of C i {u} (fun _ => False)
  · intro x hx
    exact hx.elim
  · intro x y hx _
    exact hx
  · intro x y hx _
    exact hx
  · intro x hx _
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact (C.h_eps_zero i u).mp (hu i)

theorem chain_char {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) :
    ∀ (w : List (Fin R.r)) (S : Finset B), StringChain C w S →
      S ⊆ iterDemazureSub C w S ∧
        crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
  intro w
  induction w with
  | nil =>
    intro S _
    exact ⟨Finset.Subset.refl _, rfl⟩
  | cons i ws ih =>
    intro S hS
    change HasStringProp C i S ∧ StringChain C ws (demazureSub C i S) at hS
    obtain ⟨h1, h2⟩ := hS
    obtain ⟨h3, h4⟩ := ih (demazureSub C i S) h2
    refine ⟨(sub_dSub C i S).trans h3, ?_⟩
    change crystalChar C (iterDemazureSub C ws (demazureSub C i S)) =
      iterDemazureOp R ws (demazureOp R i (crystalChar C S))
    rw [h4, dSub_char C i S h1]

theorem expWt_ne_zero {r : ℕ} (μ : Fin r → ℤ) : expWt μ ≠ 0 := by
  intro h
  have h1 : (expWt μ).coeff μ = 0 := by
    rw [h]
    rfl
  unfold expWt at h1
  rw [AddMonoidAlgebra.coeff_single] at h1
  simp at h1

theorem basis_zero (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) (h : R.pair i μ = 0) :
    demazureBasis R i μ = expWt μ := by
  simp only [demazureBasis]
  rw [h]
  simp

theorem sl2_not :
    ¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) := by
  intro h
  have h0 : stringHead sl2Crystal2 ⟨0, by decide⟩ (0 : Fin 3) = 0 := by decide
  have h1 : stringHead sl2Crystal2 ⟨0, by decide⟩ (1 : Fin 3) = 0 := by decide
  rcases h 1 with c | c | c
  · have hm : (1 : Fin 3) ∈ ({⟨1, by decide⟩} : Finset (Fin 3)) ∩
        iString sl2Crystal2 ⟨0, by decide⟩ (1 : Fin 3) := by
      rw [Finset.mem_inter, mem_iString]
      exact ⟨Finset.mem_singleton_self _, rfl⟩
    rw [c] at hm
    simp at hm
  · have hm : (1 : Fin 3) ∈ ({⟨1, by decide⟩} : Finset (Fin 3)) ∩
        iString sl2Crystal2 ⟨0, by decide⟩ (1 : Fin 3) := by
      rw [Finset.mem_inter, mem_iString]
      exact ⟨Finset.mem_singleton_self _, rfl⟩
    rw [c, Finset.mem_singleton, h1] at hm
    exact absurd hm (by decide)
  · have hm : (0 : Fin 3) ∈ iString sl2Crystal2 ⟨0, by decide⟩ (1 : Fin 3) := by
      rw [mem_iString, h0, h1]
    rw [← c, Finset.mem_inter, Finset.mem_singleton] at hm
    exact absurd hm.1 (by decide)

theorem sl2_dSub :
    demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) =
      ({1, 2} : Finset (Fin 3)) := by
  apply dSub_eq_of
  · decide
  · decide
  · decide

theorem sl2_char :
    crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) := by
  intro h
  rw [sl2_dSub] at h
  have hR : demazureOp sl2RootPairing ⟨0, by decide⟩
      (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) =
        expWt (sl2Crystal2.wt (1 : Fin 3)) := by
    unfold crystalChar
    rw [Finset.sum_singleton, dOp_exp]
    exact basis_zero _ _ _ (by decide)
  have hL : crystalChar sl2Crystal2 ({1, 2} : Finset (Fin 3)) =
      expWt (sl2Crystal2.wt (1 : Fin 3)) + expWt (sl2Crystal2.wt (2 : Fin 3)) := by
    unfold crystalChar
    rw [Finset.sum_pair (by decide)]
  rw [hR, hL] at h
  exact expWt_ne_zero _ (add_eq_left.mp h)

theorem a2_cases (i : Fin a2RootPairing.r) : i = a2i0 ∨ i = a2i1 := by
  rcases i with ⟨_ | _ | i, hi⟩
  · left
    rfl
  · right
    rfl
  · exfalso
    change i + 1 + 1 < 2 at hi
    omega

theorem tab_bounds (a b : ℕ) (t : SL3Tab a b) :
    t.1.1 + t.1.2.1 ≤ a + t.1.2.2 ∧ t.1.2.1 ≤ a ∧ t.1.2.2 ≤ b := by
  have ht := t.2
  simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  omega

theorem F0_spec (a b : ℕ) (t t' : SL3Tab a b) (h : sl3F0 a b t = some t') :
    t.1.1 + t.1.2.1 < a + t.1.2.2 ∧ t'.1 = (t.1.1 + 1, t.1.2.1, t.1.2.2) := by
  unfold sl3F0 at h
  by_cases h1 : t.1.1 + t.1.2.1 < a + t.1.2.2
  · rw [dif_pos h1] at h
    have h2 := Option.some.inj h
    rw [← h2]
    exact ⟨h1, rfl⟩
  · rw [dif_neg h1] at h
    cases h

theorem E0_spec (a b : ℕ) (t t' : SL3Tab a b) (h : sl3E0 a b t = some t') :
    0 < t.1.1 ∧ t'.1 = (t.1.1 - 1, t.1.2.1, t.1.2.2) := by
  unfold sl3E0 at h
  by_cases h1 : 0 < t.1.1
  · rw [dif_pos h1] at h
    have h2 := Option.some.inj h
    rw [← h2]
    exact ⟨h1, rfl⟩
  · rw [dif_neg h1] at h
    cases h

theorem F1_spec (a b : ℕ) (t t' : SL3Tab a b) (h : sl3F1 a b t = some t') :
    (t.1.2.2 < t.1.1 ∧ t'.1 = (t.1.1 - 1, t.1.2.1 + 1, t.1.2.2)) ∨
      (¬ t.1.2.2 < t.1.1 ∧ t.1.2.2 < b ∧ t'.1 = (t.1.1, t.1.2.1, t.1.2.2 + 1)) := by
  unfold sl3F1 at h
  by_cases h1 : t.1.2.2 < t.1.1
  · rw [dif_pos h1] at h
    have h2 := Option.some.inj h
    rw [← h2]
    exact Or.inl ⟨h1, rfl⟩
  · rw [dif_neg h1] at h
    by_cases h3 : t.1.2.2 < b
    · rw [dif_pos h3] at h
      have h2 := Option.some.inj h
      rw [← h2]
      exact Or.inr ⟨h1, h3, rfl⟩
    · rw [dif_neg h3] at h
      cases h

theorem E1_spec (a b : ℕ) (t t' : SL3Tab a b) (h : sl3E1 a b t = some t') :
    (t.1.1 < t.1.2.2 ∧ t'.1 = (t.1.1, t.1.2.1, t.1.2.2 - 1)) ∨
      (¬ t.1.1 < t.1.2.2 ∧ 0 < t.1.2.1 ∧ t'.1 = (t.1.1 + 1, t.1.2.1 - 1, t.1.2.2)) := by
  unfold sl3E1 at h
  by_cases h1 : t.1.1 < t.1.2.2
  · rw [dif_pos h1] at h
    have h2 := Option.some.inj h
    rw [← h2]
    exact Or.inl ⟨h1, rfl⟩
  · rw [dif_neg h1] at h
    by_cases h3 : 0 < t.1.2.1
    · rw [dif_pos h3] at h
      have h2 := Option.some.inj h
      rw [← h2]
      exact Or.inr ⟨h1, h3, rfl⟩
    · rw [dif_neg h3] at h
      cases h

theorem E0_ex (a b : ℕ) (t : SL3Tab a b) (h : 0 < t.1.1) :
    ∃ t', sl3E0 a b t = some t' ∧ t'.1 = (t.1.1 - 1, t.1.2.1, t.1.2.2) := by
  unfold sl3E0
  rw [dif_pos h]
  exact ⟨_, rfl, rfl⟩

theorem E1_ex1 (a b : ℕ) (t : SL3Tab a b) (h : t.1.1 < t.1.2.2) :
    ∃ t', sl3E1 a b t = some t' ∧ t'.1 = (t.1.1, t.1.2.1, t.1.2.2 - 1) := by
  unfold sl3E1
  rw [dif_pos h]
  exact ⟨_, rfl, rfl⟩

theorem E1_ex2 (a b : ℕ) (t : SL3Tab a b) (h1 : ¬ t.1.1 < t.1.2.2) (h2 : 0 < t.1.2.1) :
    ∃ t', sl3E1 a b t = some t' ∧ t'.1 = (t.1.1 + 1, t.1.2.1 - 1, t.1.2.2) := by
  unfold sl3E1
  rw [dif_neg h1, dif_pos h2]
  exact ⟨_, rfl, rfl⟩

def sl3X0 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.1 = 0 ∧ t.1.2.2 = 0)

def sl3X1 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.1 = 0 ∧ t.1.2.1 = 0)

def sl3X10 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.2 = 0 ∨ t.1.1 = 0)

def sl3X01 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.1 = 0)

theorem mem_X0 (a b : ℕ) (t : SL3Tab a b) : t ∈ sl3X0 a b ↔ t.1.2.1 = 0 ∧ t.1.2.2 = 0 := by
  simp [sl3X0]

theorem mem_X1 (a b : ℕ) (t : SL3Tab a b) : t ∈ sl3X1 a b ↔ t.1.1 = 0 ∧ t.1.2.1 = 0 := by
  simp [sl3X1]

theorem mem_X10 (a b : ℕ) (t : SL3Tab a b) : t ∈ sl3X10 a b ↔ t.1.2.2 = 0 ∨ t.1.1 = 0 := by
  simp [sl3X10]

theorem mem_X01 (a b : ℕ) (t : SL3Tab a b) : t ∈ sl3X01 a b ↔ t.1.2.1 = 0 := by
  simp [sl3X01]

theorem mem_high (a b : ℕ) (t : SL3Tab a b) :
    t ∈ ({sl3High a b} : Finset (SL3Tab a b)) ↔ t.1.1 = 0 ∧ t.1.2.1 = 0 ∧ t.1.2.2 = 0 := by
  rw [Finset.mem_singleton]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · exact h.1
    · apply Prod.ext
      · exact h.2.1
      · exact h.2.2

theorem T1 (a b : ℕ) :
    demazureSub (sl3Crystal a b) a2i0 {sl3High a b} = sl3X0 a b := by
  apply dSub_eq_of
  · intro t ht
    rw [mem_high] at ht
    rw [mem_X0]
    omega
  · intro t t' ht h
    obtain ⟨-, e⟩ := F0_spec a b t t' h
    rw [mem_X0] at ht
    rw [mem_X0, e]
    exact ht
  · intro t ht hn
    rw [mem_X0] at ht
    rw [mem_high] at hn
    obtain ⟨t', h1, e⟩ := E0_ex a b t (by omega)
    refine ⟨t', h1, ?_⟩
    rw [mem_X0, e]
    exact ht

theorem T2 (a b : ℕ) :
    demazureSub (sl3Crystal a b) a2i1 {sl3High a b} = sl3X1 a b := by
  apply dSub_eq_of
  · intro t ht
    rw [mem_high] at ht
    rw [mem_X1]
    omega
  · intro t t' ht h
    rw [mem_X1] at ht
    rcases F1_spec a b t t' h with ⟨c, -⟩ | ⟨-, -, e⟩
    · omega
    · rw [mem_X1, e]
      exact ht
  · intro t ht hn
    rw [mem_X1] at ht
    rw [mem_high] at hn
    obtain ⟨t', h1, e⟩ := E1_ex1 a b t (by omega)
    refine ⟨t', h1, ?_⟩
    rw [mem_X1, e]
    exact ht

theorem T3 (a b : ℕ) :
    demazureSub (sl3Crystal a b) a2i1 (sl3X0 a b) = sl3X10 a b := by
  apply dSub_eq_of
  · intro t ht
    rw [mem_X0] at ht
    rw [mem_X10]
    omega
  · intro t t' ht h
    rw [mem_X10] at ht
    rcases F1_spec a b t t' h with ⟨c, e⟩ | ⟨c, -, e⟩
    · rw [mem_X10, e]
      show t.1.2.2 = 0 ∨ t.1.1 - 1 = 0
      omega
    · rw [mem_X10, e]
      show t.1.2.2 + 1 = 0 ∨ t.1.1 = 0
      omega
  · intro t ht hn
    rw [mem_X10] at ht
    rw [mem_X0] at hn
    by_cases c : t.1.1 < t.1.2.2
    · obtain ⟨t', h1, e⟩ := E1_ex1 a b t c
      refine ⟨t', h1, ?_⟩
      rw [mem_X10, e]
      show t.1.2.2 - 1 = 0 ∨ t.1.1 = 0
      omega
    · obtain ⟨t', h1, e⟩ := E1_ex2 a b t c (by omega)
      refine ⟨t', h1, ?_⟩
      rw [mem_X10, e]
      show t.1.2.2 = 0 ∨ t.1.1 + 1 = 0
      omega

theorem T4 (a b : ℕ) :
    demazureSub (sl3Crystal a b) a2i0 (sl3X1 a b) = sl3X01 a b := by
  apply dSub_eq_of
  · intro t ht
    rw [mem_X1] at ht
    rw [mem_X01]
    omega
  · intro t t' ht h
    obtain ⟨-, e⟩ := F0_spec a b t t' h
    rw [mem_X01] at ht
    rw [mem_X01, e]
    exact ht
  · intro t ht hn
    rw [mem_X01] at ht
    rw [mem_X1] at hn
    obtain ⟨t', h1, e⟩ := E0_ex a b t (by omega)
    refine ⟨t', h1, ?_⟩
    rw [mem_X01, e]
    exact ht

theorem T5 (a b : ℕ) :
    demazureSub (sl3Crystal a b) a2i0 (sl3X10 a b) = Finset.univ := by
  apply dSub_eq_of
  · exact Finset.subset_univ _
  · intro t t' _ _
    exact Finset.mem_univ _
  · intro t _ hn
    rw [mem_X10] at hn
    obtain ⟨t', h1, -⟩ := E0_ex a b t (by omega)
    exact ⟨t', h1, Finset.mem_univ _⟩

theorem T6 (a b : ℕ) :
    demazureSub (sl3Crystal a b) a2i1 (sl3X01 a b) = Finset.univ := by
  apply dSub_eq_of
  · exact Finset.subset_univ _
  · intro t t' _ _
    exact Finset.mem_univ _
  · intro t _ hn
    rw [mem_X01] at hn
    by_cases c : t.1.1 < t.1.2.2
    · obtain ⟨t', h1, -⟩ := E1_ex1 a b t c
      exact ⟨t', h1, Finset.mem_univ _⟩
    · obtain ⟨t', h1, -⟩ := E1_ex2 a b t c (by omega)
      exact ⟨t', h1, Finset.mem_univ _⟩

theorem T_univ (a b : ℕ) (i : Fin a2RootPairing.r) :
    demazureSub (sl3Crystal a b) i Finset.univ = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _) (sub_dSub _ i _)

def sl3Six (a b : ℕ) (S : Finset (SL3Tab a b)) : Prop :=
  S = {sl3High a b} ∨ S = sl3X0 a b ∨ S = sl3X1 a b ∨ S = sl3X10 a b ∨ S = sl3X01 a b ∨
    S = Finset.univ

theorem six_step (a b : ℕ) (S : Finset (SL3Tab a b)) (hS : sl3Six a b S)
    (i : Fin a2RootPairing.r) : sl3Six a b (demazureSub (sl3Crystal a b) i S) := by
  rcases a2_cases i with hi | hi <;> rcases hS with h | h | h | h | h | h <;> rw [hi, h]
  · rw [T1]
    exact Or.inr (Or.inl rfl)
  · rw [← T1, dSub_idem, T1]
    exact Or.inr (Or.inl rfl)
  · rw [T4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rw [T5]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rw [← T4, dSub_idem, T4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rw [T_univ]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rw [T2]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [T3]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [← T2, dSub_idem, T2]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [← T3, dSub_idem, T3]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [T6]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rw [T_univ]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem high_e (a b : ℕ) (i : Fin a2RootPairing.r) :
    (sl3Crystal a b).e i (sl3High a b) = none := by
  rcases a2_cases i with hi | hi <;> rw [hi] <;> rfl

theorem S_e0 (a b : ℕ) (P : SL3Tab a b → Prop)
    (hP : ∀ t t' : SL3Tab a b, P t → 0 < t.1.1 → t'.1 = (t.1.1 - 1, t.1.2.1, t.1.2.2) → P t') :
    ∀ x y, P x → (sl3Crystal a b).e a2i0 x = some y → P y := by
  intro x y hx h
  obtain ⟨c, e⟩ := E0_spec a b x y h
  exact hP x y hx c e

theorem S_f0 (a b : ℕ) (P : SL3Tab a b → Prop)
    (hP : ∀ t t' : SL3Tab a b, P t → t'.1 = (t.1.1 + 1, t.1.2.1, t.1.2.2) → P t') :
    ∀ x y, P x → (sl3Crystal a b).f a2i0 x = some y → P y := by
  intro x y hx h
  obtain ⟨-, e⟩ := F0_spec a b x y h
  exact hP x y hx e

theorem six_prop (a b : ℕ) (S : Finset (SL3Tab a b)) (hS : sl3Six a b S)
    (i : Fin a2RootPairing.r) : HasStringProp (sl3Crystal a b) i S := by
  rcases hS with h | h | h | h | h | h
  · rw [h]
    exact stringProp_high (sl3Crystal a b) (sl3High a b) (high_e a b) i
  · rw [h]
    rcases a2_cases i with hi | hi <;> rw [hi]
    · apply stringProp_of _ _ _ (fun t => t ∈ sl3X0 a b)
      · intro x hx
        exact hx
      · apply S_e0
        intro t t' ht _ e
        rw [mem_X0] at ht
        rw [mem_X0, e]
        exact ht
      · apply S_f0
        intro t t' ht e
        rw [mem_X0] at ht
        rw [mem_X0, e]
        exact ht
      · intro x hx hn
        exact absurd hx hn
    · apply stringProp_of _ _ _ (fun _ => False)
      · intro x hx
        exact hx.elim
      · intro x y hx _
        exact hx
      · intro x y hx _
        exact hx
      · intro x hx _
        rw [mem_X0] at hx
        show x.1.2.1 + (x.1.2.2 - x.1.1) = 0
        omega
  · rw [h]
    rcases a2_cases i with hi | hi <;> rw [hi]
    · apply stringProp_of _ _ _ (fun _ => False)
      · intro x hx
        exact hx.elim
      · intro x y hx _
        exact hx
      · intro x y hx _
        exact hx
      · intro x hx _
        rw [mem_X1] at hx
        show x.1.1 = 0
        omega
    · apply stringProp_of _ _ _ (fun t => t ∈ sl3X1 a b)
      · intro x hx
        exact hx
      · intro x y hx hxy
        rw [mem_X1] at hx
        rcases E1_spec a b x y hxy with ⟨-, e⟩ | ⟨-, c, -⟩
        · rw [mem_X1, e]
          exact hx
        · omega
      · intro x y hx hxy
        rw [mem_X1] at hx
        rcases F1_spec a b x y hxy with ⟨c, -⟩ | ⟨-, -, e⟩
        · omega
        · rw [mem_X1, e]
          exact hx
      · intro x hx hn
        exact absurd hx hn
  · rw [h]
    rcases a2_cases i with hi | hi <;> rw [hi]
    · apply stringProp_of _ _ _ (fun t => t.1.2.2 = 0)
      · intro x hx
        rw [mem_X10]
        exact Or.inl hx
      · apply S_e0
        intro t t' ht _ e
        rw [e]
        exact ht
      · apply S_f0
        intro t t' ht e
        rw [e]
        exact ht
      · intro x hx hn
        rw [mem_X10] at hx
        show x.1.1 = 0
        omega
    · apply stringProp_of _ _ _ (fun t => t ∈ sl3X10 a b)
      · intro x hx
        exact hx
      · intro x y hx hxy
        rw [mem_X10] at hx
        rcases E1_spec a b x y hxy with ⟨c, e⟩ | ⟨c, -, e⟩
        · rw [mem_X10, e]
          show x.1.2.2 - 1 = 0 ∨ x.1.1 = 0
          omega
        · rw [mem_X10, e]
          show x.1.2.2 = 0 ∨ x.1.1 + 1 = 0
          omega
      · intro x y hx hxy
        rw [mem_X10] at hx
        rcases F1_spec a b x y hxy with ⟨c, e⟩ | ⟨c, -, e⟩
        · rw [mem_X10, e]
          show x.1.2.2 = 0 ∨ x.1.1 - 1 = 0
          omega
        · rw [mem_X10, e]
          show x.1.2.2 + 1 = 0 ∨ x.1.1 = 0
          omega
      · intro x hx hn
        exact absurd hx hn
  · rw [h]
    rcases a2_cases i with hi | hi <;> rw [hi]
    · apply stringProp_of _ _ _ (fun t => t ∈ sl3X01 a b)
      · intro x hx
        exact hx
      · apply S_e0
        intro t t' ht _ e
        rw [mem_X01] at ht
        rw [mem_X01, e]
        exact ht
      · apply S_f0
        intro t t' ht e
        rw [mem_X01] at ht
        rw [mem_X01, e]
        exact ht
      · intro x hx hn
        exact absurd hx hn
    · apply stringProp_of _ _ _ (fun t => t.1.2.1 = 0 ∧ t.1.1 ≤ t.1.2.2)
      · intro x hx
        rw [mem_X01]
        exact hx.1
      · intro x y hx hxy
        rcases E1_spec a b x y hxy with ⟨c, e⟩ | ⟨-, c, -⟩
        · rw [e]
          show x.1.2.1 = 0 ∧ x.1.1 ≤ x.1.2.2 - 1
          omega
        · omega
      · intro x y hx hxy
        rcases F1_spec a b x y hxy with ⟨c, -⟩ | ⟨-, -, e⟩
        · omega
        · rw [e]
          show x.1.2.1 = 0 ∧ x.1.1 ≤ x.1.2.2 + 1
          omega
      · intro x hx hn
        rw [mem_X01] at hx
        show x.1.2.1 + (x.1.2.2 - x.1.1) = 0
        omega
  · rw [h]
    apply stringProp_of _ _ _ (fun _ => True)
    · intro x _
      exact Finset.mem_univ _
    · intro x y _ _
      trivial
    · intro x y _ _
      trivial
    · intro x _ hn
      exact absurd trivial hn

theorem six_iter (a b : ℕ) :
    ∀ (w : List (Fin a2RootPairing.r)) (S : Finset (SL3Tab a b)), sl3Six a b S →
      sl3Six a b (iterDemazureSub (sl3Crystal a b) w S) := by
  intro w
  induction w with
  | nil =>
    intro S hS
    exact hS
  | cons i ws ih =>
    intro S hS
    exact ih _ (six_step a b S hS i)

theorem six_chain (a b : ℕ) :
    ∀ (w : List (Fin a2RootPairing.r)) (S : Finset (SL3Tab a b)), sl3Six a b S →
      StringChain (sl3Crystal a b) w S := by
  intro w
  induction w with
  | nil =>
    intro S _
    trivial
  | cons i ws ih =>
    intro S hS
    exact ⟨six_prop a b S hS i, ih _ (six_step a b S hS i)⟩

theorem high_char (a b : ℕ) :
    crystalChar (sl3Crystal a b) {sl3High a b} = expWt ![(a : ℤ), (b : ℤ)] := by
  unfold crystalChar
  rw [Finset.sum_singleton]
  congr 1

theorem sl3_univ0 (a b : ℕ) :
    iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ := by
  change demazureSub (sl3Crystal a b) a2i0 (demazureSub (sl3Crystal a b) a2i1
    (demazureSub (sl3Crystal a b) a2i0 {sl3High a b})) = Finset.univ
  rw [T1, T3, T5]

theorem sl3_univ1 (a b : ℕ) :
    iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ := by
  change demazureSub (sl3Crystal a b) a2i1 (demazureSub (sl3Crystal a b) a2i0
    (demazureSub (sl3Crystal a b) a2i1 {sl3High a b})) = Finset.univ
  rw [T2, T4, T6]

theorem sl3_weyl (a b : ℕ) :
    ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
        (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
        crystalChar (sl3Crystal a b) Finset.univ =
      weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)]) := by
  have h1 := (chain_char (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b}
    (six_chain a b _ _ (Or.inl rfl))).2
  rw [sl3_univ0, high_char] at h1
  rw [h1]
  exact weyl_id a2RootPairing a2i0 a2i1 rfl rfl _

theorem main' : 
    (∀ (R : RootPairing) (i : Fin R.r) (f g : WeightRing R.r),
      ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f =
        f - expWt (-R.α i) * reflOp R i f ∧
      reflOp R i (demazureOp R i f) = demazureOp R i f ∧
      demazureOp R i (demazureOp R i f) = demazureOp R i f ∧
      (reflOp R i f = f → demazureOp R i (f * g) = f * demazureOp R i g)) ∧
    (∀ (R : RootPairing) (i j : Fin R.r) (f : WeightRing R.r),
      (R.pair j (R.α i) = 0 → R.pair i (R.α j) = 0 →
        demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f)) ∧
      (R.pair j (R.α i) = -1 → R.pair i (R.α j) = -1 →
        ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
          demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f ∧
        demazureOp R i (demazureOp R j (demazureOp R i f)) =
          demazureOp R j (demazureOp R i (demazureOp R j f)))) ∧
    (∀ (R : RootPairing) (B : Type) [Fintype B] [DecidableEq B] (C : KashiwaraCrystal R B),
      (∀ i S, S ⊆ demazureSub C i S ∧
        demazureSub C i (demazureSub C i S) = demazureSub C i S) ∧
      (∀ i S, HasStringProp C i S →
        (∀ b : B,
          demazureSub C i S ∩ iString C i b = ∅ ∨
          demazureSub C i S ∩ iString C i b = iString C i b) ∧
        crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S)) ∧
      (∀ u : B, (∀ i, C.e i u = none) → ∀ i, HasStringProp C i {u}) ∧
      (∀ (w : List (Fin R.r)) (S : Finset B),
        StringChain C w S →
        S ⊆ iterDemazureSub C w S ∧
        crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S))) ∧
    (¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) ∧
      crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3)))) ∧
    (∀ a b : ℕ,
      (∀ (w : List (Fin a2RootPairing.r)) (i : Fin a2RootPairing.r),
        HasStringProp (sl3Crystal a b) i
          (iterDemazureSub (sl3Crystal a b) w {sl3High a b})) ∧
      (∀ w : List (Fin a2RootPairing.r),
        StringChain (sl3Crystal a b) w {sl3High a b} ∧
        crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
          iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)])) ∧
      iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ ∧
      iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ ∧
      ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
          (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
          crystalChar (sl3Crystal a b) Finset.univ =
        weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)]))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R i f g
    exact ⟨dOp_a R i f, dOp_b R i f, dOp_c R i f, dOp_d R i f g⟩
  · intro R i j f
    exact ⟨fun h1 h2 => dOp_comm R i j h1 h2 f,
      fun h1 h2 => ⟨weyl_id R i j h1 h2 f, dOp_braid R i j h1 h2 f⟩⟩
  · intro R B _ _ C
    exact ⟨fun i S => ⟨sub_dSub C i S, dSub_idem C i S⟩,
      fun i S hS => ⟨fun b => dSub_string C i S hS b, dSub_char C i S hS⟩,
      fun u hu i => stringProp_high C u hu i,
      fun w S h => chain_char C w S h⟩
  · exact ⟨sl2_not, sl2_char⟩
  · intro a b
    refine ⟨fun w i => six_prop a b _ (six_iter a b w _ (Or.inl rfl)) i, fun w => ?_,
      sl3_univ0 a b, sl3_univ1 a b, sl3_weyl a b⟩
    have hc := six_chain a b w _ (Or.inl rfl)
    refine ⟨hc, ?_⟩
    exact (chain_char (sl3Crystal a b) w {sl3High a b} hc).2.trans
      (congrArg (iterDemazureOp a2RootPairing w) (high_char a b))

end OMA.MO139346

theorem OMA.solution : type_of% @OMA.S_mo_139346.main := by
  exact OMA.MO139346.main'
