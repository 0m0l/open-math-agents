import OMAStatements.S_mo_336944
import Mathlib

namespace OMA_H_S
open OMA.S_mo_336944

theorem cases3 : ∀ U : Finset (Fin 3), U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {2} ∨ U = {0,1} ∨ U = {0,2} ∨ U = {1,2} ∨ U = {0,1,2} := by decide
theorem cases2 : ∀ U : Finset (Fin 2), U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0,1} := by decide

variable (A B : PolyVec 3) (x : Fin 3 → ℝ)

theorem ws {m : ℕ} (S T : Finset (Fin m)) (n : ℕ) (h : Disjoint S T) (hn : ((S ×ˢ T).filter fun p => p.2 < p.1).card = n) : wedgeSign S T = (-1)^n := by
  simp [wedgeSign, h, hn]


theorem w0 : wedge A B ∅ x = A ∅ x * B ∅ x := by
  have : (∅ : Finset (Fin 3)).powerset = {∅} := by decide
  unfold wedge; rw [this, Finset.sum_singleton]
  rw [ws _ _ 0 (by decide) (by decide)]; simp
theorem w1 (i : Fin 3) : wedge A B {i} x = A ∅ x * B {i} x + A {i} x * B ∅ x := by
  have : ({i} : Finset (Fin 3)).powerset = {∅, {i}} := by revert i; decide
  have h1 : (∅ : Finset (Fin 3)) ∉ ({{i}} : Finset (Finset (Fin 3))) := by revert i; decide
  have h2 : ({i} : Finset (Fin 3)) \ ∅ = {i} := by simp
  have h3 : ({i} : Finset (Fin 3)) \ {i} = ∅ := by simp
  unfold wedge; rw [this, Finset.sum_insert h1, Finset.sum_singleton, h2, h3]
  rw [ws ∅ {i} 0 (by simp) (by simp), ws {i} ∅ 0 (by simp) (by simp)]; simp
theorem w2 (i j : Fin 3) (h : i < j) : wedge A B {i,j} x = A ∅ x * B {i,j} x + A {i} x * B {j} x - A {j} x * B {i} x + A {i,j} x * B ∅ x := by
  have key : ∀ i j : Fin 3, i < j → ({i,j} : Finset (Fin 3)).powerset = {∅, {i}, {j}, {i,j}} ∧
      (∅ : Finset (Fin 3)) ∉ ({{i}, {j}, {i,j}} : Finset (Finset (Fin 3))) ∧
      ({i} : Finset (Fin 3)) ∉ ({{j}, {i,j}} : Finset (Finset (Fin 3))) ∧
      ({j} : Finset (Fin 3)) ∉ ({{i,j}} : Finset (Finset (Fin 3))) ∧
      ({i,j} : Finset (Fin 3)) \ ∅ = {i,j} ∧ ({i,j} : Finset (Fin 3)) \ {i} = {j} ∧
      ({i,j} : Finset (Fin 3)) \ {j} = {i} ∧ ({i,j} : Finset (Fin 3)) \ {i,j} = ∅ ∧
      Disjoint ({i} : Finset (Fin 3)) {j} ∧ Disjoint ({j} : Finset (Fin 3)) {i} ∧
      ((({i} : Finset (Fin 3)) ×ˢ {j}).filter fun p => p.2 < p.1).card = 0 ∧
      ((({j} : Finset (Fin 3)) ×ˢ {i}).filter fun p => p.2 < p.1).card = 1 := by decide
  obtain ⟨a,b,c,d,e,f,g,k,l,m,n,o⟩ := key i j h
  unfold wedge; rw [a, Finset.sum_insert b, Finset.sum_insert c, Finset.sum_insert d, Finset.sum_singleton, e, f, g, k]
  rw [ws ∅ {i,j} 0 (by simp) (by simp), ws {i} {j} 0 l n, ws {j} {i} 1 m o, ws {i,j} ∅ 0 (by simp) (by simp)]
  ring
theorem w3 : wedge A B {0,1,2} x = A ∅ x * B {0,1,2} x + A {0} x * B {1,2} x - A {1} x * B {0,2} x + A {2} x * B {0,1} x
    + A {0,1} x * B {2} x - A {0,2} x * B {1} x + A {1,2} x * B {0} x + A {0,1,2} x * B ∅ x := by
  have a : ({0,1,2} : Finset (Fin 3)).powerset = {∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}} := by decide
  unfold wedge; rw [a]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [show ({0,1,2} : Finset (Fin 3)) \ ∅ = {0,1,2} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {0} = {1,2} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {1} = {0,2} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {2} = {0,1} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {0,1} = {2} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {0,2} = {1} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {1,2} = {0} by decide,
    show ({0,1,2} : Finset (Fin 3)) \ {0,1,2} = ∅ by decide]
  rw [ws ∅ {0,1,2} 0 (by decide) (by decide), ws {0} {1,2} 0 (by decide) (by decide),
    ws {1} {0,2} 1 (by decide) (by decide), ws {2} {0,1} 2 (by decide) (by decide),
    ws {0,1} {2} 0 (by decide) (by decide), ws {0,2} {1} 1 (by decide) (by decide),
    ws {1,2} {0} 2 (by decide) (by decide), ws {0,1,2} ∅ 0 (by decide) (by decide)]
  ring

theorem c_in (j : Fin 3) (S : Finset (Fin 3)) (h : j ∈ S) : contr j A S x = 0 := by simp [contr, h]
theorem c_out (j : Fin 3) (S T : Finset (Fin 3)) (n : ℕ) (h : j ∉ S) (hn : (S.filter (· < j)).card = n) (hT : insert j S = T) :
    contr j A S x = (-1)^n * A T x := by simp [contr, h, hn, hT]

theorem c00 : contr 0 A ∅ x = A {0} x := by rw [c_out A x 0 ∅ {0} 0 (by decide) (by decide) (by decide)]; ring
theorem c01 : contr 0 A {1} x = A {0,1} x := by rw [c_out A x 0 {1} {0,1} 0 (by decide) (by decide) (by decide)]; ring
theorem c02 : contr 0 A {2} x = A {0,2} x := by rw [c_out A x 0 {2} {0,2} 0 (by decide) (by decide) (by decide)]; ring
theorem c012 : contr 0 A {1,2} x = A {0,1,2} x := by rw [c_out A x 0 {1,2} {0,1,2} 0 (by decide) (by decide) (by decide)]; ring
theorem c10 : contr 1 A ∅ x = A {1} x := by rw [c_out A x 1 ∅ {1} 0 (by decide) (by decide) (by decide)]; ring
theorem c11 : contr 1 A {0} x = -A {0,1} x := by rw [c_out A x 1 {0} {0,1} 1 (by decide) (by decide) (by decide)]; ring
theorem c12 : contr 1 A {2} x = A {1,2} x := by rw [c_out A x 1 {2} {1,2} 0 (by decide) (by decide) (by decide)]; ring
theorem c13 : contr 1 A {0,2} x = -A {0,1,2} x := by rw [c_out A x 1 {0,2} {0,1,2} 1 (by decide) (by decide) (by decide)]; ring
theorem c20 : contr 2 A ∅ x = A {2} x := by rw [c_out A x 2 ∅ {2} 0 (by decide) (by decide) (by decide)]; ring
theorem c21 : contr 2 A {0} x = -A {0,2} x := by rw [c_out A x 2 {0} {0,2} 1 (by decide) (by decide) (by decide)]; ring
theorem c22 : contr 2 A {1} x = -A {1,2} x := by rw [c_out A x 2 {1} {1,2} 1 (by decide) (by decide) (by decide)]; ring
theorem c23 : contr 2 A {0,1} x = A {0,1,2} x := by rw [c_out A x 2 {0,1} {0,1,2} 2 (by decide) (by decide) (by decide)]; ring

theorem w01 : wedge A B {0,1} x = A ∅ x * B {0,1} x + A {0} x * B {1} x - A {1} x * B {0} x + A {0,1} x * B ∅ x := w2 A B x 0 1 (by decide)
theorem w02 : wedge A B {0,2} x = A ∅ x * B {0,2} x + A {0} x * B {2} x - A {2} x * B {0} x + A {0,2} x * B ∅ x := w2 A B x 0 2 (by decide)
theorem w12 : wedge A B {1,2} x = A ∅ x * B {1,2} x + A {1} x * B {2} x - A {2} x * B {1} x + A {1,2} x * B ∅ x := w2 A B x 1 2 (by decide)

abbrev wz (X : PolyVec 3) : PolyVec 3 := wedge (basisVec 2) X

theorem wz_add (X Y : PolyVec 3) : wz (X+Y) = wz X + wz Y := by
  funext U x; simp only [wz, wedge, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem wz_smul (c : ℝ) (X : PolyVec 3) : wz (c • X) = c • wz X := by
  funext U x; simp only [wz, wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem wz_zero : wz 0 = 0 := by
  funext U x; simp [wz, wedge]
theorem io_add (X Y : PolyVec 3) : iotaOmega (X+Y) = iotaOmega X + iotaOmega Y := by
  funext U x; simp only [iotaOmega, contr, Pi.add_apply]; split_ifs <;> ring
theorem io_smul (c : ℝ) (X : PolyVec 3) : iotaOmega (c • X) = c • iotaOmega X := by
  funext U x; simp only [iotaOmega, contr, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem io_zero : iotaOmega 0 = 0 := by
  funext U x; simp [iotaOmega, contr]

theorem wzwz (X : PolyVec 3) : wz (wz X) = 0 := by
  funext U x
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp only [wz] <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp) <;> (try ring)
theorem ioio (X : PolyVec 3) : iotaOmega (iotaOmega X) = 0 := by
  funext U x
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp) <;> (try ring)
theorem iowz (X : PolyVec 3) : iotaOmega (wz X) + wz (iotaOmega X) = X := by
  funext U x
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp only [wz, Pi.add_apply] <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp) <;> (try ring)

theorem D_single (r : ℕ) (X : PolyVec 3) : cartanD (Finsupp.single r X) = Finsupp.single (r-1) ((r:ℝ) • wz X) := by
  unfold cartanD
  rw [Finsupp.sum_single_index]
  all_goals (cases r <;> simp [cartanSingle, wz_zero])
theorem D_apply (a : CartanElem) (n : ℕ) : cartanD a n = ((n+1 : ℕ):ℝ) • wz (a (n+1)) := by
  unfold cartanD
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (n+1)]
  · simp [cartanSingle]
  · intro b _ hb
    cases b with
    | zero => rfl
    | succ m =>
      have : m ≠ n := by omega
      simp [cartanSingle, this]
  · intro h
    rw [Finsupp.notMem_support_iff] at h
    simp only [h]
    change (cartanSingle n (((n+1 : ℕ):ℝ) • wz 0)) n = 0
    simp [wz_zero, cartanSingle]

theorem shift_apply (f : ℕ → PolyVec 3 → PolyVec 3) (hf : ∀ r, f r 0 = 0) (a : CartanElem) :
    (a.sum fun r X => cartanSingle (r+1) (f r X)) 0 = 0 ∧ ∀ n, (a.sum fun r X => cartanSingle (r+1) (f r X)) (n+1) = f n (a n) := by
  constructor
  · rw [Finsupp.sum_apply, Finsupp.sum]
    exact Finset.sum_eq_zero (fun r _ => by simp [cartanSingle])
  · intro n
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single n]
    · simp [cartanSingle]
    · intro b _ hb; simp [cartanSingle, hb]
    · intro h
      rw [Finsupp.notMem_support_iff] at h
      simp [h, hf, cartanSingle]

theorem H0 (a : CartanElem) : cartanH a 0 = 0 :=
  (shift_apply (fun r X => ((r+1 : ℝ))⁻¹ • iotaOmega X) (fun r => by simp [io_zero]) a).1
theorem Hs (a : CartanElem) (n : ℕ) : cartanH a (n+1) = ((n+1 : ℝ))⁻¹ • iotaOmega (a n) :=
  (shift_apply (fun r X => ((r+1 : ℝ))⁻¹ • iotaOmega X) (fun r => by simp [io_zero]) a).2 n
theorem T0 (a : CartanElem) : hTilde a 0 = 0 :=
  (shift_apply (fun _ X => iotaOmega X) (fun _ => io_zero) a).1
theorem Ts (a : CartanElem) (n : ℕ) : hTilde a (n+1) = iotaOmega (a n) :=
  (shift_apply (fun _ X => iotaOmega X) (fun _ => io_zero) a).2 n
theorem G_apply (a : CartanElem) (n : ℕ) : degSum a n = wz (iotaOmega (a n)) + (n:ℝ) • a n := by
  unfold degSum
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single n]
  · simp [cartanSingle, degVertPV]
  · intro b _ hb; simp [cartanSingle, hb]
  · intro h
    rw [Finsupp.notMem_support_iff] at h
    have : degVertPV 0 = 0 := by
      show wz (iotaOmega 0) = 0
      rw [io_zero, wz_zero]
    simp [h, this, cartanSingle]

theorem pd0 {m} (j : Fin m) : pderivPV j (0 : PolyVec m) = 0 := by
  funext U x; simp only [pderivPV, Pi.zero_apply]
  change fderiv ℝ (fun _ => (0:ℝ)) x _ = 0
  simp
theorem pd_smul {m} (j : Fin m) (c : ℝ) (A : PolyVec m) : pderivPV j (c • A) = c • pderivPV j A := by
  funext U x
  simp only [pderivPV, Pi.smul_apply]
  rw [fderiv_const_smul_field]
  rfl
theorem contr_smul {m} (j : Fin m) (c : ℝ) (A : PolyVec m) : contr j (c • A) = c • contr j A := by
  funext U x; simp only [contr, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem contr0 {m} (j : Fin m) : contr j (0 : PolyVec m) = 0 := by
  funext U x; simp [contr]
theorem sh_smul {m} (c d : ℝ) (A B : PolyVec m) : schouten (c • A) (d • B) = (c*d) • schouten A B := by
  funext U x
  simp only [schouten, pd_smul, contr_smul, wedge, signShift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem sh0l {m} (B : PolyVec m) : schouten 0 B = 0 := by
  have := sh_smul 0 1 (0 : PolyVec m) B
  simpa using this
theorem sh0r {m} (B : PolyVec m) : schouten B 0 = 0 := by
  have := sh_smul 1 0 B (0 : PolyVec m)
  simpa using this

theorem B_apply (a b : CartanElem) (n : ℕ) : cartanBracket a b n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, schouten (a p.1) (b p.2) := by
  classical
  have e : cartanBracket a b n = ∑ p ∈ a.support ×ˢ b.support, if p.1 + p.2 = n then schouten (a p.1) (b p.2) else 0 := by
    unfold cartanBracket
    rw [Finset.sum_product, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [cartanSingle, Finsupp.single_apply]
  rw [e, ← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p) ?_ ?_ ?_ ?_
  · intro p hp _; simp only [Finset.mem_filter] at hp; simpa using hp.2
  · intro _ _ _ _ _ _ h; exact h
  · intro p hp hne
    refine ⟨p, ?_, hne, rfl⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff]
    refine ⟨⟨?_, ?_⟩, hp⟩
    · intro h; exact hne (by rw [h, sh0l])
    · intro h; exact hne (by rw [h, sh0r])
  · intro _ _ _; rfl

theorem B_single (r s : ℕ) (X Y : PolyVec 3) : cartanBracket (Finsupp.single r X) (Finsupp.single s Y) = Finsupp.single (r+s) (schouten X Y) := by
  unfold cartanBracket
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  all_goals simp [cartanSingle, sh0r, sh0l]
theorem H_single (r : ℕ) (X : PolyVec 3) : cartanH (Finsupp.single r X) = Finsupp.single (r+1) (((r+1 : ℝ))⁻¹ • iotaOmega X) := by
  unfold cartanH
  rw [Finsupp.sum_single_index]
  all_goals simp [cartanSingle, io_zero]

theorem inv_eq (X : PolyVec 3) (h : IsGInv X) (S) (x : Fin 3 → ℝ) : X S x = X S ![x 0, x 1, 0] := by
  have := h S x (-(x 2))
  rw [← this]
  congr 1
  funext i; fin_cases i <;> simp [Function.update]

theorem pd2 (X : PolyVec 3) (h : IsGInv X) (hs : IsSmoothPV X) : pderivPV 2 X = 0 := by
  funext S x
  have hd : DifferentiableAt ℝ (X S) x := ((hs S).differentiable (by simp)) x
  have h1 : HasDerivAt (fun t : ℝ => x + t • (Pi.single 2 1 : Fin 3 → ℝ)) (Pi.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single 2 1 : Fin 3 → ℝ)).const_add x
  have h2 : HasDerivAt (fun t : ℝ => X S (x + t • (Pi.single 2 1 : Fin 3 → ℝ))) (fderiv ℝ (X S) x (Pi.single 2 1)) 0 := by
    have h3 : HasFDerivAt (X S) (fderiv ℝ (X S) x) (x + (0:ℝ) • (Pi.single 2 1 : Fin 3 → ℝ)) := by
      simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h1
  have e : (fun t : ℝ => X S (x + t • (Pi.single 2 1 : Fin 3 → ℝ))) = fun _ => X S x := by
    funext t
    rw [← h S x t]
    congr 1
    funext i; fin_cases i <;> simp [Function.update]
  rw [e] at h2
  exact h2.unique (hasDerivAt_const 0 (X S x))

theorem pd_wz (j : Fin 3) (X : PolyVec 3) : pderivPV j (wz X) = wz (pderivPV j X) := by
  funext U x
  have key : ∀ (c : ℝ) (f : (Fin 3 → ℝ) → ℝ), fderiv ℝ (fun y => c * f y) x (Pi.single j 1) = c * fderiv ℝ f x (Pi.single j 1) := by
    intro c f
    have : (fun y => c * f y) = c • f := rfl
    rw [this, fderiv_const_smul_field]; rfl
  have n : ∀ f : (Fin 3 → ℝ) → ℝ, fderiv ℝ (fun y => -f y) x (Pi.single j 1) = - fderiv ℝ f x (Pi.single j 1) := by
    intro f; rw [fderiv_fun_neg]; rfl
  have e0 : ∀ Y : PolyVec 3, wz Y ∅ = fun y => 0 := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e653 : ∀ Y : PolyVec 3, wz Y {0} = fun y => 0 := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e1310 : ∀ Y : PolyVec 3, wz Y {1} = fun y => 0 := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e1968 : ∀ Y : PolyVec 3, wz Y {2} = fun y => Y ∅ y := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e2630 : ∀ Y : PolyVec 3, wz Y {0,1} = fun y => 0 := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e3290 : ∀ Y : PolyVec 3, wz Y {0,2} = fun y => -Y {0} y := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e3957 : ∀ Y : PolyVec 3, wz Y {1,2} = fun y => -Y {1} y := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  have e4624 : ∀ Y : PolyVec 3, wz Y {0,1,2} = fun y => Y {0,1} y := by
    intro Y; funext y; simp only [wz]; simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp only [pderivPV, e0, e653, e1310, e1968, e2630, e3290, e3957, e4624] <;> (try simp [n])

theorem leib (p : ℕ) (X Y : PolyVec 3) (hX : IsSmoothPV X) (gX : IsGInv X) (hY : IsSmoothPV Y) (gY : IsGInv Y)
    (hp : IsHomogPV p X) (c : ℝ) : schouten (c • wz X) Y = c • wz (schouten X Y) ∧ schouten X (c • wz Y) = ((-1:ℝ)^(p+1) * c) • wz (schouten X Y) := by
  have a := sh_smul c 1 (wz X) Y
  have b := sh_smul 1 c X (wz Y)
  rw [one_smul, mul_one] at a
  rw [one_smul, one_mul] at b
  rw [a, b, mul_comm _ c, mul_smul c]
  suffices schouten (wz X) Y = wz (schouten X Y) ∧ schouten X (wz Y) = (-1:ℝ)^(p+1) • wz (schouten X Y) by
    rw [this.1, this.2]; exact ⟨rfl, rfl⟩
  have dX := pd2 X gX hX
  have dY := pd2 Y gY hY
  have z : ∀ S : Finset (Fin 3), S.card ≠ p → ∀ x, X S x = 0 ∧ ∀ j, pderivPV j X S x = 0 := by
    intro S hS x
    have := hp S hS
    refine ⟨by rw [this]; rfl, fun j => ?_⟩
    simp only [pderivPV, this]
    change fderiv ℝ (fun _ => (0:ℝ)) x _ = 0
    simp
  have key : ∀ U x, schouten (wz X) Y U x = wz (schouten X Y) U x ∧ schouten X (wz Y) U x = (-1:ℝ)^(p+1) * wz (schouten X Y) U x := by
    intro U x
    have z0 := fun h => z ∅ h x
    have z1 := fun h => z {0} h x
    have z2 := fun h => z {1} h x
    have z3 := fun h => z {2} h x
    have z4 := fun h => z {0,1} h x
    have z5 := fun h => z {0,2} h x
    have z6 := fun h => z {1,2} h x
    have z7 := fun h => z {0,1,2} h x
    simp +decide only [Finset.card_empty, Finset.card_singleton] at z0 z1 z2 z3
    rw [show ({0,1} : Finset (Fin 3)).card = 2 by decide] at z4
    rw [show ({0,2} : Finset (Fin 3)).card = 2 by decide] at z5
    rw [show ({1,2} : Finset (Fin 3)).card = 2 by decide] at z6
    rw [show ({0,1,2} : Finset (Fin 3)).card = 3 by decide] at z7
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with h|h|h|h|h
    all_goals
      (try have y0 := z0 (by omega))
      (try have y1 := z1 (by omega))
      (try have y2 := z2 (by omega))
      (try have y3 := z3 (by omega))
      (try have y4 := z4 (by omega))
      (try have y5 := z5 (by omega))
      (try have y6 := z6 (by omega))
      (try have y7 := z7 (by omega))
    all_goals
      rcases cases3 U with hU|hU|hU|hU|hU|hU|hU|hU <;> subst hU <;> simp only [wz, schouten, Fin.sum_univ_three, pd_wz, dX, dY] <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;>
        (try simp only [Pi.zero_apply]) <;> (try simp only [*]) <;> (try subst p) <;> (constructor <;> (try simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero, sub_zero, zero_add, zero_sub]) <;> (try ring))
  constructor
  · funext U x; exact (key U x).1
  · funext U x; exact (key U x).2

def L : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]
theorem L_eq (y : Fin 2 → ℝ) : L y = ![y 0, y 1, 0] := by
  funext i; fin_cases i <;> simp [L]

def res (A : PolyVec 3) : PolyVec 2 := fun S y => A (S.map Fin.castSuccEmb) ![y 0, y 1, 0]

theorem pd_res (A : PolyVec 3) (hs : IsSmoothPV A) (j : Fin 2) : pderivPV j (res A) = res (pderivPV (Fin.castSucc j) A) := by
  funext S y
  simp only [pderivPV, res]
  have e : (fun y : Fin 2 → ℝ => A (S.map Fin.castSuccEmb) ![y 0, y 1, 0]) = (A (S.map Fin.castSuccEmb)) ∘ L := by
    funext z; simp [L_eq]
  change fderiv ℝ (fun y : Fin 2 → ℝ => A (S.map Fin.castSuccEmb) ![y 0, y 1, 0]) y (Pi.single j 1) = _
  rw [e, fderiv_comp y (((hs _).differentiable (by simp)) _) L.differentiableAt, L.fderiv]
  simp only [ContinuousLinearMap.comp_apply, L_eq]
  congr 1
  funext i; fin_cases j <;> fin_cases i <;> simp

theorem m0 : (∅ : Finset (Fin 2)).map Fin.castSuccEmb = (∅ : Finset (Fin 3)) := by decide
theorem m1 : ({0} : Finset (Fin 2)).map Fin.castSuccEmb = ({0} : Finset (Fin 3)) := by decide
theorem m2 : ({1} : Finset (Fin 2)).map Fin.castSuccEmb = ({1} : Finset (Fin 3)) := by decide
theorem m3 : ({0,1} : Finset (Fin 2)).map Fin.castSuccEmb = ({0,1} : Finset (Fin 3)) := by decide

theorem v0 (A B : PolyVec 2) (x) : wedge A B ∅ x = A ∅ x * B ∅ x := by
  have : (∅ : Finset (Fin 2)).powerset = {∅} := by decide
  unfold wedge; rw [this, Finset.sum_singleton]
  rw [ws _ _ 0 (by decide) (by decide)]; simp
theorem v1 (A B : PolyVec 2) (x) (i : Fin 2) : wedge A B {i} x = A ∅ x * B {i} x + A {i} x * B ∅ x := by
  have : ({i} : Finset (Fin 2)).powerset = {∅, {i}} := by revert i; decide
  have h1 : (∅ : Finset (Fin 2)) ∉ ({{i}} : Finset (Finset (Fin 2))) := by revert i; decide
  have h2 : ({i} : Finset (Fin 2)) \ ∅ = {i} := by simp
  have h3 : ({i} : Finset (Fin 2)) \ {i} = ∅ := by simp
  unfold wedge; rw [this, Finset.sum_insert h1, Finset.sum_singleton, h2, h3]
  rw [ws ∅ {i} 0 (by simp) (by simp), ws {i} ∅ 0 (by simp) (by simp)]; simp
theorem v2 (A B : PolyVec 2) (x) : wedge A B {0,1} x = A ∅ x * B {0,1} x + A {0} x * B {1} x - A {1} x * B {0} x + A {0,1} x * B ∅ x := by
  have a : ({0,1} : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0,1}} := by decide
  unfold wedge; rw [a]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [show ({0,1} : Finset (Fin 2)) \ ∅ = {0,1} by decide,
    show ({0,1} : Finset (Fin 2)) \ {0} = {1} by decide,
    show ({0,1} : Finset (Fin 2)) \ {1} = {0} by decide,
    show ({0,1} : Finset (Fin 2)) \ {0,1} = ∅ by decide]
  rw [ws ∅ {0,1} 0 (by decide) (by decide), ws {0} {1} 0 (by decide) (by decide),
    ws {1} {0} 1 (by decide) (by decide), ws {0,1} ∅ 0 (by decide) (by decide)]
  ring
theorem d_out (A : PolyVec 2) (x) (j : Fin 2) (S T : Finset (Fin 2)) (n : ℕ) (h : j ∉ S) (hn : (S.filter (· < j)).card = n) (hT : insert j S = T) :
    contr j A S x = (-1)^n * A T x := by simp [contr, h, hn, hT]
theorem d_in (A : PolyVec 2) (x) (j : Fin 2) (S : Finset (Fin 2)) (h : j ∈ S) : contr j A S x = 0 := by simp [contr, h]
theorem d00 (A : PolyVec 2) (x) : contr 0 A ∅ x = A {0} x := by rw [d_out A x 0 ∅ {0} 0 (by decide) (by decide) (by decide)]; ring
theorem d01 (A : PolyVec 2) (x) : contr 0 A {1} x = A {0,1} x := by rw [d_out A x 0 {1} {0,1} 0 (by decide) (by decide) (by decide)]; ring
theorem d10 (A : PolyVec 2) (x) : contr 1 A ∅ x = A {1} x := by rw [d_out A x 1 ∅ {1} 0 (by decide) (by decide) (by decide)]; ring
theorem d11 (A : PolyVec 2) (x) : contr 1 A {0} x = -A {0,1} x := by rw [d_out A x 1 {0} {0,1} 1 (by decide) (by decide) (by decide)]; ring

theorem sh_res (A B : PolyVec 3) (hA : IsSmoothPV A) (gA : IsGInv A) (hB : IsSmoothPV B) (gB : IsGInv B) :
    res (schouten A B) = schouten (res A) (res B) := by
  funext U y
  have dA := pd2 A gA hA
  have dB := pd2 B gB hB
  have e0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
  have e1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
  have r : schouten (res A) (res B) U y = ∑ j : Fin 2,
      (wedge (signShift (contr j (res A))) (res (pderivPV (Fin.castSucc j) B)) U y -
        wedge (res (pderivPV (Fin.castSucc j) A)) (contr j (res B)) U y) := by
    simp only [schouten, pd_res A hA, pd_res B hB]
  rw [r]
  show schouten A B (U.map Fin.castSuccEmb) ![y 0, y 1, 0] = _
  rcases cases2 U with h|h|h|h <;> subst h <;> simp only [m0,m1,m2,m3, Fin.sum_univ_two, e0, e1] <;>
    simp only [schouten, Fin.sum_univ_three, dA, dB] <;> (try simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or]) <;>
    simp +decide only [res, signShift, v0, v1, v2, d00, d01, d10, d11, d_in, m0,m1,m2,m3, Pi.zero_apply,
      Finset.card_empty, Finset.card_singleton, Finset.mem_singleton, Finset.mem_insert, mul_zero, zero_mul, add_zero, zero_add, sub_zero, pow_zero, pow_one, one_mul] <;> (try ring)

theorem hl (X : PolyVec 2) : res (horLiftPV X) = X := by
  funext U y
  have e : ![(![y 0, y 1, 0] : Fin 3 → ℝ) 0, (![y 0, y 1, 0] : Fin 3 → ℝ) 1] = y := by
    funext i; fin_cases i <;> simp
  show horLiftPV X (U.map Fin.castSuccEmb) ![y 0, y 1, 0] = X U y
  rcases cases2 U with h|h|h|h <;> subst h <;> simp only [m0,m1,m2,m3, horLiftPV, e] <;> simp +decide

theorem hv (X : PolyVec 2) (x : Fin 3 → ℝ) :
    horLiftPV X ∅ x = X ∅ ![x 0, x 1] ∧ horLiftPV X {0} x = X {0} ![x 0, x 1] ∧ horLiftPV X {1} x = X {1} ![x 0, x 1] ∧
    horLiftPV X {2} x = -x 0 * X {1} ![x 0, x 1] ∧ horLiftPV X {0,1} x = X {0,1} ![x 0, x 1] ∧
    horLiftPV X {0,2} x = -x 0 * X {0,1} ![x 0, x 1] ∧ horLiftPV X {1,2} x = 0 ∧ horLiftPV X {0,1,2} x = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp +decide [horLiftPV]

theorem io_hl (X : PolyVec 2) : iotaOmega (horLiftPV X) = 0 := by
  funext U x
  obtain ⟨a,b,c,d,e,f,g,k⟩ := hv X x
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp only [*, Pi.zero_apply]) <;> (try simp) <;> (try ring)

theorem hl_res (A : PolyVec 3) (g : IsGInv A) : horLiftPV (res A) + wz (iotaOmega A) = A := by
  funext U x
  obtain ⟨a,b,c,d,e,f,gg,k⟩ := hv (res A) x
  have r : ∀ S : Finset (Fin 2), res A S ![x 0, x 1] = A (S.map Fin.castSuccEmb) x := by
    intro S; rw [inv_eq A g _ x]; rfl
  simp only [r, m0,m1,m2,m3] at a b c d e f
  simp only [Pi.add_apply]
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp only [wz, a,b,c,d,e,f,gg,k] <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp) <;> (try ring)

theorem biv01 (y) : bivectorXY {0,1} y = 1 := by
  unfold bivectorXY; rw [v2]; simp +decide [basisVec]
theorem biv (S : Finset (Fin 2)) (hS : S ≠ {0,1}) (y) : bivectorXY S y = 0 := by
  unfold bivectorXY
  rcases cases2 S with h|h|h|h
  · subst h; rw [v0]; simp +decide [basisVec]
  · subst h; rw [v1]; simp +decide [basisVec]
  · subst h; rw [v1]; simp +decide [basisVec]
  · exact absurd h hS

abbrev HX : PolyVec 3 := horLiftPV bivectorXY

theorem HXv (x : Fin 3 → ℝ) : HX ∅ x = 0 ∧ HX {0} x = 0 ∧ HX {1} x = 0 ∧ HX {2} x = 0 ∧ HX {0,1} x = 1 ∧ HX {0,2} x = -x 0 ∧ HX {1,2} x = 0 ∧ HX {0,1,2} x = 0 := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := hv bivectorXY x
  refine ⟨?_,?_,?_,?_,?_,?_,g,k⟩
  · rw [HX, a, biv _ (by decide)]
  · rw [HX, b, biv _ (by decide)]
  · rw [HX, c, biv _ (by decide)]
  · rw [HX, d, biv _ (by decide), mul_zero]
  · rw [HX, e, biv01]
  · rw [HX, f, biv01, mul_one]

theorem HXd (j : Fin 3) (x : Fin 3 → ℝ) : pderivPV j HX ∅ x = 0 ∧ pderivPV j HX {0} x = 0 ∧ pderivPV j HX {1} x = 0 ∧ pderivPV j HX {2} x = 0 ∧ pderivPV j HX {0,1} x = 0 ∧ pderivPV j HX {0,2} x = -(Pi.single j 1 : Fin 3 → ℝ) 0 ∧ pderivPV j HX {1,2} x = 0 ∧ pderivPV j HX {0,1,2} x = 0 := by
  have c : ∀ (S) (r : ℝ), (∀ y, HX S y = r) → pderivPV j HX S x = 0 := by
    intro S r h
    have : HX S = fun _ => r := funext h
    simp [pderivPV, this]
  refine ⟨c _ 0 (fun y => (HXv y).1), c _ 0 (fun y => (HXv y).2.1), c _ 0 (fun y => (HXv y).2.2.1),
    c _ 0 (fun y => (HXv y).2.2.2.1), c _ 1 (fun y => (HXv y).2.2.2.2.1), ?_, c _ 0 (fun y => (HXv y).2.2.2.2.2.2.1),
    c _ 0 (fun y => (HXv y).2.2.2.2.2.2.2)⟩
  have : HX {0,2} = fun y => -y 0 := funext (fun y => (HXv y).2.2.2.2.2.1)
  simp only [pderivPV, this]
  rw [fderiv_fun_neg]
  have h0 : fderiv ℝ (fun y : Fin 3 → ℝ => y 0) x = ContinuousLinearMap.proj 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).fderiv
  rw [h0]; rfl

theorem HXsh : schouten HX HX = (-2 : ℝ) • wz HX := by
  funext U x
  obtain ⟨a,b,c,d,e,f,g,k⟩ := HXv x
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,k0⟩ := HXd 0 x
  obtain ⟨a1,b1,c1,d1,e1,f1,g1,k1⟩ := HXd 1 x
  obtain ⟨a2,b2,c2,d2,e2,f2,g2,k2⟩ := HXd 2 x
  simp +decide only [Pi.single_apply, if_true, if_false, neg_zero] at f0 f1 f2
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;> simp only [wz] <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp only [*]) <;> (try simp) <;> (try ring)

theorem io_wzHX : iotaOmega (wz HX) = HX := by
  have := iowz HX
  rwa [io_hl, wz_zero, add_zero] at this

theorem wzHX_ne : wz HX ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h {0,1,2}) 0
  obtain ⟨a,b,c,d,e,f,g,k⟩ := HXv 0
  simp only [wz] at h1
  rw [w3] at h1
  simp +decide [basisVec, e] at h1

theorem F1 (p : ℕ) (X : PolyVec 2) : htTransfer [(p, X)] = horLift X := by
  rw [htTransfer.eq_def]
  rfl

theorem Frec (xs : List (ℕ × PolyVec 2)) (h : 2 ≤ xs.length) : htTransfer xs =
    ((2 : ℝ)⁻¹) • ∑ I ∈ (Finset.univ : Finset (Finset (Fin xs.length))).filter (fun I => I.Nonempty ∧ I ≠ Finset.univ),
      (unshuffleSign xs I * (-1 : ℝ) ^ (sumDeg (sublistOfFinset xs I) + 1)) •
        cartanH (cartanBracket (htTransfer (sublistOfFinset xs I)) (htTransfer (sublistOfFinset xs Iᶜ))) := by
  rw [htTransfer.eq_def]
  split
  · omega
  · omega
  · congr 1
    refine Finset.sum_congr rfl (fun I hI => ?_)
    rw [dif_pos (Finset.mem_filter.1 hI).2]

theorem sub_len (xs : List (ℕ × PolyVec 2)) (I : Finset (Fin xs.length)) : (sublistOfFinset xs I).length = I.card := by
  have e : ∀ l : List (Fin xs.length), (l.filterMap fun i => if i ∈ I then some (xs.get i) else none).length = (l.filter (fun i => decide (i ∈ I))).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => by_cases h : a ∈ I <;> simp_all
  unfold sublistOfFinset
  rw [e, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext; simp

theorem sub_mem (xs : List (ℕ × PolyVec 2)) (I : Finset (Fin xs.length)) : ∀ q ∈ sublistOfFinset xs I, q ∈ xs := by
  intro q hq
  simp only [sublistOfFinset, List.mem_filterMap] at hq
  obtain ⟨i, _, hi⟩ := hq
  split_ifs at hi
  simp only [Option.some.injEq] at hi
  rw [← hi]; exact List.get_mem _ _

theorem proper (n : ℕ) (I : Finset (Fin n)) : (I.Nonempty ∧ I ≠ Finset.univ) ↔ (1 ≤ I.card ∧ I.card < n) := by
  rw [← Finset.card_pos, Ne, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  have := Finset.card_le_univ I
  rw [Fintype.card_fin] at this
  omega

theorem Fbiv (k : ℕ) (hk : 1 ≤ k) : htTransfer (List.replicate k (2, bivectorXY)) =
    ((Nat.factorial k : ℝ)) • Finsupp.single (k - 1) HX := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h | h
    · subst h
      simp [F1, horLift, cartanSingle]
    set xs := List.replicate k (2, bivectorXY) with hxs
    have hl : xs.length = k := by simp [hxs]
    have hsub : ∀ I : Finset (Fin xs.length), sublistOfFinset xs I = List.replicate I.card (2, bivectorXY) := by
      intro I
      rw [List.eq_replicate_iff]
      exact ⟨sub_len _ _, fun q hq => List.eq_of_mem_replicate (sub_mem _ _ q hq)⟩
    have hget : ∀ i : Fin xs.length, (xs.get i).1 = 2 := by
      intro i
      have := List.eq_of_mem_replicate (List.get_mem xs i)
      rw [this]
    rw [Frec xs (by omega)]
    set g : ℕ → CartanElem := fun m => if 1 ≤ m ∧ m < k then
      Finsupp.single (k-1) ((2 * (m.factorial : ℝ) * ((k-m).factorial : ℝ) / ((k:ℝ)-1)) • HX) else 0 with hg
    have hterm : ∀ I : Finset (Fin xs.length), (I.Nonempty ∧ I ≠ Finset.univ) →
        (unshuffleSign xs I * (-1 : ℝ) ^ (sumDeg (sublistOfFinset xs I) + 1)) •
          cartanH (cartanBracket (htTransfer (sublistOfFinset xs I)) (htTransfer (sublistOfFinset xs Iᶜ))) = g I.card := by
      intro I hI
      rw [proper] at hI
      have hc : (Iᶜ).card = k - I.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have u : unshuffleSign xs I = 1 := by
        unfold unshuffleSign
        refine Finset.prod_eq_one (fun i _ => Finset.prod_eq_one (fun j _ => ?_))
        rw [hget, hget]; split_ifs <;> norm_num
      have s : sumDeg (List.replicate I.card (2, bivectorXY)) = 2 * I.card := by
        simp [sumDeg, mul_comm]
      rw [u, hsub, hsub, hc, s, ih I.card (by omega) hI.1, ih (k - I.card) (by omega) (by omega)]
      have o : (-1 : ℝ) ^ (2 * I.card + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [o, Finsupp.smul_single, Finsupp.smul_single, B_single, sh_smul, HXsh, H_single, smul_smul, io_smul, io_wzHX,
        Finsupp.smul_single, smul_smul, smul_smul]
      simp only [hg, if_pos (show 1 ≤ I.card ∧ I.card < k by omega)]
      have e1 : I.card - 1 + (k - I.card - 1) + 1 = k - 1 := by omega
      have e2 : ((I.card - 1 + (k - I.card - 1) : ℕ) : ℝ) + 1 = (k:ℝ) - 1 := by
        have : I.card - 1 + (k - I.card - 1) = k - 2 := by omega
        rw [this, Nat.cast_sub h]; push_cast; ring
      rw [e1, e2]
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun I hI => hterm I (Finset.mem_filter.1 hI).2), Finset.sum_filter]
    have e : ∀ I : Finset (Fin xs.length), (if I.Nonempty ∧ I ≠ Finset.univ then g I.card else 0) = g I.card := by
      intro I
      split_ifs with h1
      · rfl
      · rw [proper] at h1; simp only [hg]; rw [if_neg]; omega
    rw [Finset.sum_congr rfl (fun I _ => e I), ← Finset.powerset_univ, Finset.sum_powerset_apply_card g, Finset.card_univ, Fintype.card_fin, hl]
    have hk1 : (k:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ k := by exact_mod_cast h
      intro h0; linarith
    have t : ∀ m ∈ Finset.range (k+1), k.choose m • g m = if 1 ≤ m ∧ m < k then
        Finsupp.single (k-1) ((2 * (k.factorial : ℝ) / ((k:ℝ)-1)) • HX) else 0 := by
      intro m hm
      simp only [hg]
      split_ifs with h1
      · rw [← Nat.cast_smul_eq_nsmul ℝ, Finsupp.smul_single, smul_smul]
        congr 2
        have := Nat.choose_mul_factorial_mul_factorial (show m ≤ k by omega)
        rw [← this]; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl t, ← Finset.sum_filter]
    have f : (Finset.range (k+1)).filter (fun m => 1 ≤ m ∧ m < k) = Finset.Ico 1 k := by
      ext m; simp; omega
    rw [f, Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, smul_smul, smul_smul]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    field_simp

theorem hom1 (X : PolyVec 2) (h : IsHomogPV 1 X) : ∀ S : Finset (Fin 3), S.card ≠ 1 → ∀ x, horLiftPV X S x = 0 := by
  intro S hS x
  obtain ⟨a,b,c,d,e,f,g,k⟩ := hv X x
  have h0 : X ∅ = 0 := h ∅ (by decide)
  have h2 : X {0,1} = 0 := h {0,1} (by decide)
  rcases cases3 S with hh|hh|hh|hh|hh|hh|hh|hh <;> subst hh
  · rw [a, h0]; rfl
  · exact absurd rfl hS
  · exact absurd rfl hS
  · exact absurd rfl hS
  · rw [e, h2]; rfl
  · rw [f, h2]; simp
  · exact g
  · exact k

def Deg (p : ℕ) (A : PolyVec 3) : Prop := ∀ S : Finset (Fin 3), S.card ≠ p → ∀ x, A S x = 0

theorem shdeg (p q : ℕ) (A B : PolyVec 3) (hA : Deg p A) (hB : Deg q B) (hp : p ≤ 1) (hq : q ≤ 1) :
    Deg (p+q-1) (schouten A B) := by
  intro U hU x
  have dz : ∀ (C : PolyVec 3) r, Deg r C → ∀ S : Finset (Fin 3), S.card ≠ r → ∀ j x, pderivPV j C S x = 0 := by
    intro C r hC S hS j x
    have : C S = fun _ => 0 := funext (hC S hS)
    simp [pderivPV, this]
  have a := fun S h => hA S h x
  have b := fun S h => hB S h x
  have da := fun S h j => dz A p hA S h j x
  have db := fun S h j => dz B q hB S h j x
  have a0 := a ∅
  have a1 := a {0}
  have a2 := a {1}
  have a3 := a {2}
  have a4 := a {0,1}
  have a5 := a {0,2}
  have a6 := a {1,2}
  have a7 := a {0,1,2}
  have b0 := b ∅
  have b1 := b {0}
  have b2 := b {1}
  have b3 := b {2}
  have b4 := b {0,1}
  have b5 := b {0,2}
  have b6 := b {1,2}
  have b7 := b {0,1,2}
  have x0 := da ∅
  have x1 := da {0}
  have x2 := da {1}
  have x3 := da {2}
  have x4 := da {0,1}
  have x5 := da {0,2}
  have x6 := da {1,2}
  have x7 := da {0,1,2}
  have y0 := db ∅
  have y1 := db {0}
  have y2 := db {1}
  have y3 := db {2}
  have y4 := db {0,1}
  have y5 := db {0,2}
  have y6 := db {1,2}
  have y7 := db {0,1,2}
  simp only [show (∅ : Finset (Fin 3)).card = 0 by decide, show ({0} : Finset (Fin 3)).card = 1 by decide,
    show ({1} : Finset (Fin 3)).card = 1 by decide, show ({2} : Finset (Fin 3)).card = 1 by decide,
    show ({0,1} : Finset (Fin 3)).card = 2 by decide, show ({0,2} : Finset (Fin 3)).card = 2 by decide,
    show ({1,2} : Finset (Fin 3)).card = 2 by decide, show ({0,1,2} : Finset (Fin 3)).card = 3 by decide]
    at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
  rcases (show p = 0 ∨ p = 1 by omega) with hp' | hp' <;> rcases (show q = 0 ∨ q = 1 by omega) with hq' | hq' <;>
    subst hp' <;> subst hq' <;>
    simp +decide at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 <;>
    rcases cases3 U with h|h|h|h|h|h|h|h <;> subst h <;>
    first
    | exact absurd (by decide) hU
    | (simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp only [*]) <;> (try simp) <;> (try ring))

theorem iodeg (A : PolyVec 3) (p : ℕ) (hA : Deg p A) (hp : p ≤ 1) : Deg 0 (iotaOmega A) := by
  intro S hS x
  have c : ∀ j : Fin 3, contr j A S x = 0 := by
    intro j
    unfold contr
    split_ifs with h
    · rfl
    · rw [hA _ (by rw [Finset.card_insert_of_notMem h]; omega), mul_zero]
  simp [iotaOmega, c]

theorem iodeg0 (A : PolyVec 3) (hA : Deg 0 A) : iotaOmega A = 0 := by
  funext S x
  have c : ∀ j : Fin 3, contr j A S x = 0 := by
    intro j
    unfold contr
    split_ifs with h
    · rfl
    · rw [hA _ (by rw [Finset.card_insert_of_notMem h]; omega), mul_zero]
  simp [iotaOmega, c]

theorem vec (n : ℕ) : ∀ xs : List (ℕ × PolyVec 2), xs.length = n → 1 ≤ n →
    (∀ pair ∈ xs, pair.1 = 1 ∧ IsSmoothPV pair.2 ∧ IsHomogPV 1 pair.2) →
    (n = 1 → ∃ A, Deg 1 A ∧ htTransfer xs = Finsupp.single 0 A) ∧
    (2 ≤ n → ∃ Z, Deg 0 Z ∧ htTransfer xs = Finsupp.single 1 Z) ∧ (3 ≤ n → htTransfer xs = 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hl hn hx
    have c1 : n = 1 → ∃ A, Deg 1 A ∧ htTransfer xs = Finsupp.single 0 A := by
      intro h
      obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 (hl.trans h)
      subst hq
      exact ⟨horLiftPV q.2, hom1 _ (hx q (by simp)).2.2, F1 q.1 q.2⟩
    have subs : ∀ I : Finset (Fin xs.length), 1 ≤ I.card → I.card < n →
        (I.card = 1 → ∃ A, Deg 1 A ∧ htTransfer (sublistOfFinset xs I) = Finsupp.single 0 A) ∧
        (2 ≤ I.card → ∃ Z, Deg 0 Z ∧ htTransfer (sublistOfFinset xs I) = Finsupp.single 1 Z) := by
      intro I h1 h2
      have := ih I.card h2 (sublistOfFinset xs I) (sub_len _ _) h1 (fun q hq => hx q (sub_mem _ _ q hq))
      exact ⟨this.1, this.2.1⟩
    have zero0 : Deg 0 0 := fun _ _ _ => rfl
    have term : 2 ≤ n → ∀ I : Finset (Fin xs.length), (I.Nonempty ∧ I ≠ Finset.univ) →
        ∃ Z, Deg 0 Z ∧ cartanH (cartanBracket (htTransfer (sublistOfFinset xs I)) (htTransfer (sublistOfFinset xs Iᶜ))) = Finsupp.single 1 Z
          ∧ (3 ≤ n → Z = 0) := by
      intro h2 I hI
      rw [proper] at hI
      have hc : (Iᶜ).card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have s1 := subs I hI.1 (by omega)
      have s2 := subs Iᶜ (by omega) (by omega)
      rcases (show I.card = 1 ∨ 2 ≤ I.card by omega) with a | a <;>
        rcases (show (Iᶜ).card = 1 ∨ 2 ≤ (Iᶜ).card by omega) with b | b
      · obtain ⟨A, dA, eA⟩ := s1.1 a
        obtain ⟨B, dB, eB⟩ := s2.1 b
        refine ⟨(1:ℝ) • iotaOmega (schouten A B), ?_, ?_, fun h3 => by omega⟩
        · rw [one_smul]; exact iodeg _ 1 (shdeg 1 1 A B dA dB le_rfl le_rfl) le_rfl
        · rw [eA, eB, B_single, H_single]; norm_num
      · obtain ⟨A, dA, eA⟩ := s1.1 a
        obtain ⟨B, dB, eB⟩ := s2.2 b
        have z := iodeg0 _ (shdeg 1 0 A B dA dB le_rfl (by omega))
        refine ⟨0, zero0, ?_, fun _ => rfl⟩
        rw [eA, eB, B_single, H_single, z, smul_zero]; simp
      · obtain ⟨A, dA, eA⟩ := s1.2 a
        obtain ⟨B, dB, eB⟩ := s2.1 b
        have z := iodeg0 _ (shdeg 0 1 A B dA dB (by omega) le_rfl)
        refine ⟨0, zero0, ?_, fun _ => rfl⟩
        rw [eA, eB, B_single, H_single, z, smul_zero]; simp
      · obtain ⟨A, dA, eA⟩ := s1.2 a
        obtain ⟨B, dB, eB⟩ := s2.2 b
        have z : schouten A B = 0 := by
          funext U x
          have dz : ∀ (C : PolyVec 3), Deg 0 C → ∀ j : Fin 3, contr j C = 0 := by
            intro C hC j
            funext S y
            unfold contr
            split_ifs with h
            · rfl
            · rw [hC _ (by rw [Finset.card_insert_of_notMem h]; omega), mul_zero]; rfl
          have s0 : signShift (0 : PolyVec 3) = 0 := by
            funext S y; simp [signShift]
          simp [schouten, dz A dA, dz B dB, s0, wedge]
        refine ⟨0, zero0, ?_, fun _ => rfl⟩
        rw [eA, eB, B_single, H_single, z, io_zero, smul_zero]; simp
    refine ⟨c1, ?_, ?_⟩
    · intro h2
      rw [Frec xs (by omega)]
      have : ∀ s : Finset (Finset (Fin xs.length)), (∀ I ∈ s, I.Nonempty ∧ I ≠ Finset.univ) →
          ∃ Z, Deg 0 Z ∧ ∑ I ∈ s, (unshuffleSign xs I * (-1 : ℝ) ^ (sumDeg (sublistOfFinset xs I) + 1)) •
            cartanH (cartanBracket (htTransfer (sublistOfFinset xs I)) (htTransfer (sublistOfFinset xs Iᶜ))) = Finsupp.single 1 Z := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨0, zero0, by simp⟩
        | insert I s hI ihs =>
          intro hs
          obtain ⟨Z, dZ, eZ⟩ := ihs (fun J hJ => hs J (Finset.mem_insert_of_mem hJ))
          obtain ⟨W, dW, eW, _⟩ := term h2 I (hs I (Finset.mem_insert_self _ _))
          refine ⟨(unshuffleSign xs I * (-1 : ℝ) ^ (sumDeg (sublistOfFinset xs I) + 1)) • W + Z, ?_, ?_⟩
          · intro S hS x
            simp [dW S hS x, dZ S hS x]
          · rw [Finset.sum_insert hI, eZ, eW, Finsupp.smul_single, Finsupp.single_add]
      obtain ⟨Z, dZ, eZ⟩ := this _ (fun I hI => (Finset.mem_filter.1 hI).2)
      refine ⟨(2:ℝ)⁻¹ • Z, fun S hS x => by simp [dZ S hS x], ?_⟩
      rw [eZ, Finsupp.smul_single]
    · intro h3
      rw [Frec xs (by omega), Finset.sum_eq_zero, smul_zero]
      intro I hI
      obtain ⟨Z, _, e, z⟩ := term (by omega) I (Finset.mem_filter.1 hI).2
      rw [e, z h3]; simp

end OMA_H_S

open OMA.S_mo_336944 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_336944.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    refine Finsupp.ext (fun n => ?_)
    rw [D_apply, D_apply, wz_smul, wzwz]; simp
  · intro p a b ha hb hp
    refine Finsupp.ext (fun n => ?_)
    have l := fun r s c => leib p (a r) (b s) (ha r).1 (ha r).2 (hb s).1 (hb s).2 (hp r) c
    rw [D_apply, Finsupp.add_apply, Finsupp.smul_apply, B_apply, B_apply, B_apply]
    have e1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n, schouten (cartanD a q.1) (b q.2) = ((q.1+1 : ℕ):ℝ) • wz (schouten (a (q.1+1)) (b q.2)) := by
      intro q _; rw [D_apply, (l _ _ _).1]
    have e2 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n, schouten (a q.1) (cartanD b q.2) = (-1:ℝ)^(p+1) • (((q.2+1 : ℕ):ℝ) • wz (schouten (a q.1) (b (q.2+1)))) := by
      intro q _; rw [D_apply, (l _ _ _).2, mul_smul]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.smul_sum, smul_smul]
    have s : (-1:ℝ)^(p+1) * (-1:ℝ)^(p+1) = 1 := by rw [← mul_pow]; norm_num
    rw [s, one_smul]
    have w : ∀ s : Finset (ℕ × ℕ), ∀ f : ℕ × ℕ → PolyVec 3, wz (∑ q ∈ s, f q) = ∑ q ∈ s, wz (f q) := by
      intro s f
      exact map_sum (AddMonoidHom.mk' wz wz_add) f s
    rw [w, Finset.smul_sum]
    have split : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (n+1), ((n+1 : ℕ):ℝ) • wz (schouten (a q.1) (b q.2)) =
        (q.1:ℝ) • wz (schouten (a q.1) (b q.2)) + (q.2:ℝ) • wz (schouten (a q.1) (b q.2)) := by
      intro q hq
      rw [← add_smul, ← Nat.cast_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
    rw [Finset.sum_congr rfl split, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.Nat.sum_antidiagonal_succ]; simp
    · rw [Finset.Nat.sum_antidiagonal_succ']; simp
  · intro a
    funext S y
    show cartanD a 0 (S.map Fin.castSuccEmb) ![y 0, y 1, 0] = 0
    rw [D_apply]
    have : ∀ S : Finset (Fin 2), wz (a 1) (S.map Fin.castSuccEmb) ![y 0, y 1, 0] = 0 := by
      intro S
      rcases cases2 S with h|h|h|h <;> subst h <;> simp only [m0,m1,m2,m3, wz] <;> simp +decide only [schouten, iotaOmega, Fin.sum_univ_three, signShift, w0, w1, w01, w02, w12, w3, c00, c01, c02, c012, c10, c11, c12, c13, c20, c21, c22, c23, c_in, basisVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.mem_singleton, Finset.mem_insert, ite_true, ite_false, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub, neg_zero, pow_zero, pow_one, or_true, true_or, or_false, false_or] <;> (try simp)
    simp [this]
  · intro a b ha hb
    show res (cartanBracket a b 0) = schouten (res (a 0)) (res (b 0))
    rw [B_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    exact sh_res _ _ (ha 0).1 (ha 0).2 (hb 0).1 (hb 0).2
  · intro X
    show res (horLift X 0) = X
    simp [horLift, cartanSingle, hl]
  · intro X
    rw [horLift, cartanSingle, D_single]; simp
  · intro a
    refine Finsupp.ext (fun n => ?_)
    rw [Finsupp.add_apply, G_apply, D_apply]
    cases n with
    | zero => rw [T0, Ts]; simp
    | succ m =>
      rw [Ts, Ts, D_apply, io_smul]
      have h := iowz (a (m+1))
      conv_rhs => arg 2; rw [← h]
      rw [show (((m+1+1 : ℕ)):ℝ) = ((m+1:ℕ):ℝ) + 1 by push_cast; ring, add_smul, one_smul, smul_add]
      abel
  · intro a ha
    refine Finsupp.ext (fun n => ?_)
    rw [Finsupp.add_apply, Finsupp.add_apply, D_apply, Hs]
    cases n with
    | zero =>
      rw [H0]
      have : horLift (projP a) 0 = horLiftPV (res (a 0)) := by
        simp only [horLift, cartanSingle, Finsupp.single_eq_same]; rfl
      rw [this, add_zero, add_comm]
      simpa using hl_res (a 0) (ha 0).2
    | succ m =>
      have : horLift (projP a) (m+1) = 0 := by
        simp [horLift, cartanSingle]
      rw [this, add_zero, Hs, D_apply, wz_smul, io_smul, smul_smul, smul_smul]
      have h1 : (((m+1+1 : ℕ)):ℝ) * (((m+1 : ℕ):ℝ)+1)⁻¹ = 1 := by
        push_cast; field_simp
      have h2 : ((m:ℝ)+1)⁻¹ * ((m+1 : ℕ):ℝ) = 1 := by
        push_cast; field_simp
      rw [h1, h2, one_smul, one_smul, add_comm]
      exact iowz _
  · intro a
    refine Finsupp.ext (fun n => ?_)
    cases n with
    | zero => rw [H0]; rfl
    | succ m =>
      rw [Hs]
      cases m with
      | zero => rw [H0, io_zero]; simp
      | succ k => rw [Hs, io_smul, ioio]; simp
  · intro a
    show res (cartanH a 0) = 0
    rw [H0]; rfl
  · intro X
    rw [horLift, cartanSingle, H_single, io_hl]; simp
  · intro S
    have : bivectorXY S = fun _ => bivectorXY S 0 := rfl
    rw [this]; exact contDiff_const
  · intro S hS
    funext y
    exact biv S (by rintro rfl; exact hS (by decide)) y
  · have d : ∀ j : Fin 2, pderivPV j bivectorXY = 0 := by
      intro j
      funext S y
      have : bivectorXY S = fun _ => bivectorXY S 0 := rfl
      simp only [pderivPV]
      rw [this]; simp
    funext U y
    simp [schouten, d, wedge]
  · intro k hk
    exact Fbiv k hk
  · intro k hk h
    rw [Fbiv k hk] at h
    have h1 := DFunLike.congr_fun h (k-1)
    rw [Finsupp.smul_apply, Finsupp.single_eq_same] at h1
    have h2 : HX = 0 := (smul_eq_zero.1 h1).resolve_left (by exact_mod_cast (Nat.factorial_ne_zero k))
    exact wzHX_ne (by rw [h2, wz_zero])
  · intro k hk
    have beta : ∀ m, 1 ≤ m → betaCoeff m bivectorXY = Finsupp.single (m-1) HX := by
      intro m hm
      rw [betaCoeff, Fbiv m hm, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero m)), one_smul]
    have t : ∀ q ∈ Finset.Ico 1 k, cartanBracket (betaCoeff q bivectorXY) (betaCoeff (k-q) bivectorXY) = Finsupp.single (k-2) ((-2:ℝ) • wz HX) := by
      intro q hq
      rw [Finset.mem_Ico] at hq
      rw [beta q hq.1, beta (k-q) (by omega), B_single, HXsh, show q - 1 + (k - q - 1) = k - 2 by omega]
    rw [Finset.sum_congr rfl t, Finset.sum_const, Nat.card_Ico, beta k (by omega), D_single, show k - 1 - 1 = k - 2 by omega,
      ← Nat.cast_smul_eq_nsmul ℝ, Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, smul_smul, smul_smul, ← add_smul]
    have : (((k-1 : ℕ)):ℝ) + (2:ℝ)⁻¹ * ((k-1 : ℕ):ℝ) * -2 = 0 := by ring
    rw [this, zero_smul, Finsupp.single_zero]
  · intro F3 h hF
    subst hF
    have z : cartanD 0 = 0 := by simp [cartanD]
    rw [z, zero_add, horLift, cartanSingle, cartanSingle, B_single, HXsh, Finsupp.single_eq_zero] at h
    exact wzHX_ne ((smul_eq_zero.1 h).resolve_left (by norm_num))
  · intro xs h3 hx
    exact (vec xs.length xs rfl (by omega) hx).2.2 h3
