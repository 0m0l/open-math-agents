import OMAStatements.S_mo_165755
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

open OMA.S_mo_165755
open scoped BigOperators

namespace OMA.P_mo_165755

abbrev ringOf {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

abbrev addGroupOf {K M : Type} {R : CommRingData K} (m : ModData R M) : AddCommGroup M :=
  letI : Add M := ⟨m.add⟩
  letI : Neg M := ⟨m.neg⟩
  letI : Zero M := ⟨m.zero⟩
  { AddGroup.ofLeftAxioms m.add_assoc m.zero_add
      (fun a => (m.add_comm _ _).trans (m.add_neg a)) with
    add_comm := m.add_comm }

abbrev moduleOf {K M : Type} {R : CommRingData K} (m : ModData R M) :
    letI := ringOf R
    letI := addGroupOf m
    Module K M :=
  letI := ringOf R
  letI := addGroupOf m
  letI : SMul K M := ⟨m.smul⟩
  Module.ofMinimalAxioms m.smul_add m.add_smul m.smul_mul m.smul_one

theorem stab_eq {E : Type} {k : Nat} (T : (Fin k → E) → Fin k → E) (v : Fin (k + 1) → E) :
    stabMap T v = Fin.snoc (T (Fin.init v)) (v (Fin.last k)) := by
  funext i
  cases i using Fin.lastCases <;> simp [stabMap] <;> rfl

theorem tensor_stab {K E : Type} {R : CommRingData K} (m : ModData R E) {k : Nat}
    {T : (Fin k → E) → Fin k → E} (hT : IsTensorial m k T) :
    IsTensorial m (k + 1) (stabMap T) := by
  intro α hα
  have hs (e : E) : IsMultilinear m k (fun w => α (Fin.snoc w e)) := by
    constructor
    · intro v i x y
      simpa only [← Function.update_apply, Fin.snoc_update] using
        hα.1 (Fin.snoc v e) i.castSucc x y
    · intro v i a x
      simpa only [← Function.update_apply, Fin.snoc_update] using
        hα.2 (Fin.snoc v e) i.castSucc a x
  constructor
  · intro v i x y
    cases i using Fin.lastCases with
    | last =>
      simpa only [← Function.update_apply, stab_eq, Fin.init_update_last,
        Function.update_self, Fin.update_snoc_last] using
        hα.1 (stabMap T v) (Fin.last k) x y
    | cast i =>
      simpa only [← Function.update_apply, stab_eq, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last i).symm] using
        (hT _ (hs (v (Fin.last k)))).1 (Fin.init v) i x y
  · intro v i a x
    cases i using Fin.lastCases with
    | last =>
      simpa only [← Function.update_apply, stab_eq, Fin.init_update_last,
        Function.update_self, Fin.update_snoc_last] using
        hα.2 (stabMap T v) (Fin.last k) a x
    | cast i =>
      simpa only [← Function.update_apply, stab_eq, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last i).symm] using
        (hT _ (hs (v (Fin.last k)))).2 (Fin.init v) i a x

theorem sum_eq {K M : Type} {R : CommRingData K} (m : ModData R M) {n : Nat} (f : Fin n → M) :
    letI := addGroupOf m
    msum m f = ∑ i, f i := by
  let := addGroupOf m
  induction n with
  | zero => exact (Finset.sum_empty).symm
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change msum m (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [ih]

theorem nat_eq {K : Type} (R : CommRingData K) (n : Nat) :
    letI := ringOf R
    natK R n = (n : K) := by
  let := ringOf R
  induction n with
  | zero => rfl
  | succ n ih =>
    change natK R n + 1 = (n.succ : K)
    rw [ih, Nat.cast_succ]

theorem avg_eq {K M : Type} {R : CommRingData K} {m : ModData R M} {n : Nat}
    {G : FinGrp n} (A : RightModAction m G) (φ : CharData R G) (b : K) (x : M) :
    letI := ringOf R
    letI := addGroupOf m
    letI := moduleOf m
    reynolds m G A φ b x = b • ∑ g, φ.val (G.inv g) • A.act x g := by
  unfold reynolds
  rw [sum_eq]
  <;> rfl

theorem avg_add {K M : Type} {R : CommRingData K} {m : ModData R M} {n : Nat}
    {G : FinGrp n} (A : RightModAction m G) (φ : CharData R G) (b : K) (x y : M) :
    reynolds m G A φ b (m.add x y) = m.add (reynolds m G A φ b x) (reynolds m G A φ b y) := by
  let := ringOf R
  let := addGroupOf m
  let := moduleOf m
  change reynolds m G A φ b (m.add x y) = reynolds m G A φ b x + reynolds m G A φ b y
  simp only [avg_eq, A.act_add]
  simp only [show ∀ x y, m.add x y = x + y from fun _ _ => rfl, smul_add, Finset.sum_add_distrib]

theorem avg_smul {K M : Type} {R : CommRingData K} {m : ModData R M} {n : Nat}
    {G : FinGrp n} (A : RightModAction m G) (φ : CharData R G) (b c : K) (x : M) :
    reynolds m G A φ b (m.smul c x) = m.smul c (reynolds m G A φ b x) := by
  let := ringOf R
  let := addGroupOf m
  let := moduleOf m
  change reynolds m G A φ b (m.smul c x) = c • reynolds m G A φ b x
  simp only [avg_eq, A.act_smul]
  simp only [show ∀ (d : K) (z : M), m.smul d z = d • z from fun _ _ => rfl]
  rw [← smul_comm b c]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem avg_norm {K M : Type} {R : CommRingData K} (m : ModData R M) {n : Nat} (b : K)
    (hb : R.mul b (natK R n) = R.one) (x : M) :
    m.smul b (msum m (fun _ : Fin n => x)) = x := by
  let := ringOf R
  let := addGroupOf m
  let := moduleOf m
  change b * natK R n = 1 at hb
  rw [nat_eq] at hb
  change b • msum m (fun _ : Fin n => x) = x
  rw [sum_eq]
  have h : (∑ _ : Fin n, x) = (n : K) • x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [h, ← mul_smul, hb, one_smul]

theorem avg_fix {K M : Type} {R : CommRingData K} {m : ModData R M} {n : Nat}
    {G : FinGrp n} (A : RightModAction m G) (φ : CharData R G) (b : K)
    (hb : R.mul b (natK R n) = R.one) (x : M) (hx : IsCharInv A φ x) :
    reynolds m G A φ b x = x := by
  have hw (g : Fin n) : m.smul (φ.val (G.inv g)) (A.act x g) = x := by
    rw [hx g, ← m.smul_mul, ← φ.val_mul, G.inv_mul, φ.val_one, m.smul_one]
  unfold reynolds
  simp_rw [hw]
  exact avg_norm m b hb x

theorem char_reweight {K : Type} {R : CommRingData K} {n : Nat} {G : FinGrp n}
    (φ : CharData R G) (g h : Fin n) :
    R.mul (φ.val h) (φ.val (G.inv (G.mul h g))) = φ.val (G.inv g) ∧
    R.mul (φ.val h) (φ.val (G.inv (G.mul g h))) = φ.val (G.inv g) := by
  constructor
  · rw [R.mul_comm, ← φ.val_mul]
    congr 1
    calc
      G.mul (G.inv (G.mul h g)) h =
          G.mul (G.inv (G.mul h g)) (G.mul (G.mul h g) (G.inv g)) := by
        rw [G.mul_assoc h g, G.mul_inv, G.mul_one]
      _ = G.inv g := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  · rw [← φ.val_mul]
    congr 1
    calc
      G.mul h (G.inv (G.mul g h)) =
          G.mul (G.mul (G.inv g) (G.mul g h)) (G.inv (G.mul g h)) := by
        rw [← G.mul_assoc (G.inv g), G.inv_mul, G.one_mul]
      _ = G.inv g := by rw [G.mul_assoc, G.mul_inv, G.mul_one]

theorem avg_twist {K M : Type} {R : CommRingData K} {m : ModData R M} {n : Nat}
    {G : FinGrp n} (A : RightModAction m G) (φ : CharData R G) (b : K) (x : M) (h : Fin n) :
    reynolds m G A φ b (A.act x h) = m.smul (φ.val h) (reynolds m G A φ b x) ∧
    A.act (reynolds m G A φ b x) h = m.smul (φ.val h) (reynolds m G A φ b x) := by
  let eL : Fin n ≃ Fin n :=
    { toFun := G.mul h
      invFun := G.mul (G.inv h)
      left_inv := fun g => by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      right_inv := fun g => by rw [← G.mul_assoc, G.mul_inv, G.one_mul] }
  let eR : Fin n ≃ Fin n :=
    { toFun := fun g => G.mul g h
      invFun := fun g => G.mul g (G.inv h)
      left_inv := fun g => by dsimp; rw [G.mul_assoc, G.mul_inv, G.mul_one]
      right_inv := fun g => by dsimp; rw [G.mul_assoc, G.inv_mul, G.mul_one] }
  let := ringOf R
  let := addGroupOf m
  let := moduleOf m
  let f (g : Fin n) : M := φ.val (G.inv g) • A.act x g
  have hr : reynolds m G A φ b x = b • ∑ g, f g := avg_eq A φ b x
  have he (e : Fin n ≃ Fin n) :
      m.smul (φ.val h) (reynolds m G A φ b x) = b • ∑ g, φ.val h • f (e g) := by
    change φ.val h • reynolds m G A φ b x = _
    rw [hr, smul_comm (φ.val h) b, Finset.smul_sum,
      Equiv.sum_comp e (fun g => φ.val h • f g)]
  constructor
  · rw [avg_eq, he eL]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    change φ.val (G.inv g) • A.act (A.act x h) g = φ.val h • f (G.mul h g)
    rw [A.act_mul]
    simp only [f, ← mul_smul]
    exact congrArg (fun c : K => c • A.act x (G.mul h g)) (char_reweight φ g h).1.symm
  · let F : M →+ M := AddMonoidHom.mk' (fun y => A.act y h) (fun y z => A.act_add y z h)
    rw [he eR, hr]
    change A.act (m.smul b _) h = _
    rw [A.act_smul]
    congr 1
    change F (∑ g, f g) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro g _
    change A.act (m.smul (φ.val (G.inv g)) (A.act x g)) h = φ.val h • f (G.mul g h)
    rw [A.act_smul, A.act_mul]
    simp only [f, ← mul_smul]
    exact congrArg (fun c : K => c • A.act x (G.mul g h)) (char_reweight φ g h).2.symm

theorem gap_zero {K M : Type} {R : CommRingData K} (m : ModData R M) {a b c : K} {x : M}
    (hc : R.mul c (R.add a (R.neg b)) = R.one) (hx : m.smul a x = m.smul b x) :
    x = m.zero := by
  let := ringOf R
  let := addGroupOf m
  let := moduleOf m
  change c * (a + -b) = 1 at hc
  change a • x = b • x at hx
  have hz : (a + -b) • x = 0 := by rw [add_smul, neg_smul, hx, add_neg_cancel]
  change x = 0
  rw [← one_smul K x, ← hc, mul_smul, hz, smul_zero]

end OMA.P_mo_165755

open OMA.P_mo_165755

theorem OMA.solution : type_of% @OMA.S_mo_165755.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K E R m k
    refine ⟨fun _ h => h, fun T U hT hU α hα => hU _ (hT α hα), fun T => tensor_stab m, ?_⟩
    intro T U v
    simp only [stab_eq, Fin.init_snoc, Fin.snoc_last]
  · intro K M R m n G A φ b hb
    refine ⟨fun x h => (avg_twist A φ b x h).2, avg_fix A φ b hb, ?_,
      avg_add A φ b, avg_smul A φ b, fun x g => (avg_twist A φ b x g).1, ?_⟩
    · exact fun x => avg_fix A φ b hb _ (fun g => (avg_twist A φ b x g).2)
    · intro ψ g c hc x
      let y := reynolds m G A ψ b x
      apply gap_zero m hc
      rw [← (avg_twist A φ b y g).1, (avg_twist A ψ b x g).2, avg_smul]
  · intro K M₁ M₂ M₃ R m p n₂ n₃ G₂ G₃ A₂ A₃ φ ψ b c half ι D₁ D₂ hb hc hh ha hs hφ hD
    let := ringOf R
    let := addGroupOf m
    let := addGroupOf p
    let := moduleOf m
    let := moduleOf p
    let F : M₂ →ₗ[K] M₃ :=
      { toFun := fun y => reynolds p G₃ A₃ ψ c (D₂ y)
        map_add' := fun x y => by
          change reynolds p G₃ A₃ ψ c (D₂ (m.add x y)) = p.add _ _
          rw [ha, avg_add]
        map_smul' := fun d x => by
          change reynolds p G₃ A₃ ψ c (D₂ (m.smul d x)) = p.smul d _
          rw [hs, avg_smul] }
    have hF (y : M₂) (g : Fin n₂) : F (A₂.act y g) = F (m.smul (φ.val g) y) := by
      change reynolds p G₃ A₃ ψ c (D₂ (A₂.act y g)) =
        reynolds p G₃ A₃ ψ c (D₂ (m.smul (φ.val g) y))
      rw [hD, (avg_twist A₃ ψ c _ _).1, hφ, hs, avg_smul]
    have hAbs (y : M₂) : F (reynolds m G₂ A₂ φ b y) = F y := by
      rw [avg_eq, map_smul, map_sum]
      have hw (g : Fin n₂) : F (φ.val (G₂.inv g) • A₂.act y g) = F y := by
        change F (m.smul (φ.val (G₂.inv g)) (A₂.act y g)) = F y
        calc
          _ = φ.val (G₂.inv g) • F (A₂.act y g) := F.map_smul _ _
          _ = φ.val (G₂.inv g) • F (m.smul (φ.val g) y) := congrArg _ (hF y g)
          _ = F y := by
            rw [show m.smul (φ.val g) y = φ.val g • y from rfl, map_smul, ← mul_smul]
            change R.mul (φ.val (G₂.inv g)) (φ.val g) • F y = F y
            rw [← φ.val_mul, G₂.inv_mul, φ.val_one]
            exact one_smul K _
      simp_rw [hw, ← sum_eq]
      exact avg_norm p b hb (F y)
    refine ⟨hAbs, ?_⟩
    intro τ hτ x hx
    change F (reynolds m G₂ A₂ φ b (D₁ x)) = _
    rw [hAbs]
    have h := (avg_twist A₃ ψ c (D₂ (D₁ x)) τ).1
    rw [hx, hτ] at h
    apply gap_zero p (a := R.one) (b := R.neg R.one) (c := half)
    · change half * (1 + -(-1 : K)) = 1
      rw [neg_neg, mul_comm]
      exact hh
    · rw [p.smul_one]
      exact h
  · intro K R half hh hn
    let := ringOf R
    let P := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Sgn R) half
    let Q := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Triv R) half
    let H (u v : K) : K := u * v
    change half * (1 + 1) = 1 at hh
    change (1 : K) ≠ 0 at hn
    change P H = (fun _ _ => 0) ∧ Q H = H ∧ Q H 1 1 ≠ 0 ∧
      (∀ a, P (Q a) = (fun _ _ => 0)) ∧ (∀ a, (fun u v => P a u v + Q a u v) = a)
    have hP (a : K → K → K) (u v : K) : P a u v = half * (a u v - a v u) := by
      change half * ((0 + 1 * a u v) + (-1) * a v u) = _
      rw [zero_add, one_mul, neg_one_mul, sub_eq_add_neg]
    have hQ (a : K → K → K) (u v : K) : Q a u v = half * (a u v + a v u) := by
      change half * ((0 + 1 * a u v) + 1 * a v u) = _
      simp
    have hH : Q H = H := by
      funext u v
      rw [hQ]
      change half * (u * v + v * u) = u * v
      linear_combination (u * v) * hh
    refine ⟨?_, hH, ?_, ?_, ?_⟩
    · funext u v
      rw [hP]
      change half * (u * v - v * u) = 0
      rw [mul_comm v u, sub_self, mul_zero]
    · rw [hH]
      change (1 : K) * 1 ≠ 0
      rwa [one_mul]
    · intro a
      funext u v
      rw [hP, hQ, hQ, add_comm (a v u), sub_self, mul_zero]
    · intro a
      funext u v
      rw [hP, hQ]
      linear_combination (a u v) * hh
