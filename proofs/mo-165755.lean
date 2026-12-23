import OMAStatements.S_mo_165755
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

namespace OMA.Helper_mo_165755

open OMA.S_mo_165755
open scoped BigOperators

private abbrev ringOf {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

private abbrev addGroupOf {K M : Type} {R : CommRingData K}
    (Mod : ModData R M) : AddCommGroup M :=
  letI : Zero M := ⟨Mod.zero⟩
  letI : Add M := ⟨Mod.add⟩
  letI : Neg M := ⟨Mod.neg⟩
  letI : AddGroup M := AddGroup.ofLeftAxioms Mod.add_assoc Mod.zero_add
    (fun x => (Mod.add_comm _ _).trans (Mod.add_neg x))
  AddCommGroup.mk Mod.add_comm

private abbrev moduleOf {K M : Type} {R : CommRingData K} (Mod : ModData R M) :
    letI := ringOf R
    letI := addGroupOf Mod
    Module K M :=
  letI := ringOf R
  letI := addGroupOf Mod
  letI : SMul K M := ⟨Mod.smul⟩
  Module.ofMinimalAxioms Mod.smul_add Mod.add_smul Mod.smul_mul Mod.smul_one

private abbrev groupOf {n : Nat} (G : FinGrp n) : Group (Fin n) :=
  letI : One (Fin n) := ⟨G.one⟩
  letI : Mul (Fin n) := ⟨G.mul⟩
  letI : Inv (Fin n) := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul

private theorem sum_eq {K M : Type} {R : CommRingData K} (Mod : ModData R M)
    {n : Nat} (f : Fin n → M) :
    letI := addGroupOf Mod
    msum Mod f = ∑ i, f i := by
  let := addGroupOf Mod
  induction n with
  | zero => simp [msum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun y => Mod.add y (f (Fin.last n))) (ih _)

private theorem natK_eq {K : Type} (R : CommRingData K) (n : Nat) :
    letI := ringOf R
    natK R n = (n : K) := by
  let := ringOf R
  induction n with
  | zero => exact (Nat.cast_zero (R := K)).symm
  | succ n ih =>
    rw [Nat.cast_succ]
    exact congrArg (fun z => R.add z R.one) ih

private theorem tensorial {K E : Type} (R : CommRingData K) (ModE : ModData R E) (k : Nat) :
    IsTensorial ModE k id ∧
    (∀ T₁ T₂, IsTensorial ModE k T₁ → IsTensorial ModE k T₂ →
      IsTensorial ModE k (fun v => T₁ (T₂ v))) ∧
    (∀ T, IsTensorial ModE k T → IsTensorial ModE (k + 1) (stabMap T)) ∧
    (∀ (T₁ T₂ : (Fin k → E) → (Fin k → E)) (v : Fin (k + 1) → E),
      stabMap (fun w => T₁ (T₂ w)) v = stabMap T₁ (stabMap T₂ v)) := by
  refine ⟨fun _ h => h, fun _ _ h₁ h₂ α hα => h₂ _ (h₁ α hα), ?_, ?_⟩
  · intro T hT α hα
    have replaceLast (v : Fin (k + 1) → E) (w : E) :
        stabMap T (fun j => if j = Fin.last k then w else v j) =
          fun j => if j = Fin.last k then w else stabMap T v j := by
      funext j
      induction j using Fin.lastCases
      · simp [stabMap]
      · simp [stabMap, Fin.castSucc_ne_last]
    have replaceCast (e : E) (u : Fin k → E) (i : Fin k) (w : E) :
        (fun j => if j = i.castSucc then w else Fin.lastCases e u j) =
          Fin.lastCases e (fun j => if j = i then w else u j) := by
      funext j
      induction j using Fin.lastCases
      · simp [Ne.symm (Fin.castSucc_ne_last i)]
      · simp
    have stabCast (v : Fin (k + 1) → E) (i : Fin k) (w : E) :
        stabMap T (fun j => if j = i.castSucc then w else v j) =
          Fin.lastCases (v (Fin.last k)) (T (fun j => if j = i then w else v j.castSucc)) := by
      unfold stabMap
      simp only [Ne.symm (Fin.castSucc_ne_last i), Fin.castSucc_inj, if_false]
    have slice (e : E) : IsMultilinear ModE k (fun u => α (Fin.lastCases e u)) := by
      constructor
      · intro u i x y
        simpa only [replaceCast] using hα.1 (Fin.lastCases e u) i.castSucc x y
      · intro u i a x
        simpa only [replaceCast] using hα.2 (Fin.lastCases e u) i.castSucc a x
    constructor
    · intro v i x y
      induction i using Fin.lastCases
      · simpa only [replaceLast] using hα.1 (stabMap T v) (Fin.last k) x y
      · rename_i i
        simpa only [stabCast] using
          (hT _ (slice (v (Fin.last k)))).1 (fun j => v j.castSucc) i x y
    · intro v i a x
      induction i using Fin.lastCases
      · simpa only [replaceLast] using hα.2 (stabMap T v) (Fin.last k) a x
      · rename_i i
        simpa only [stabCast] using
          (hT _ (slice (v (Fin.last k)))).2 (fun j => v j.castSucc) i a x
  · intro T₁ T₂ v
    funext j
    induction j using Fin.lastCases <;> simp [stabMap]

private theorem projector {K M : Type} {R : CommRingData K} (Mod : ModData R M)
    {n : Nat} (G : FinGrp n) (A : RightModAction Mod G) (φ : CharData R G) (invN : K)
    (hinvN : R.mul invN (natK R n) = R.one) :
    (∀ x, IsCharInv A φ (reynolds Mod G A φ invN x)) ∧
    (∀ x, IsCharInv A φ x → reynolds Mod G A φ invN x = x) ∧
    (∀ x, reynolds Mod G A φ invN (reynolds Mod G A φ invN x) =
      reynolds Mod G A φ invN x) ∧
    (∀ x y, reynolds Mod G A φ invN (Mod.add x y) =
      Mod.add (reynolds Mod G A φ invN x) (reynolds Mod G A φ invN y)) ∧
    (∀ c x, reynolds Mod G A φ invN (Mod.smul c x) =
      Mod.smul c (reynolds Mod G A φ invN x)) ∧
    (∀ x g, reynolds Mod G A φ invN (A.act x g) =
      Mod.smul (φ.val g) (reynolds Mod G A φ invN x)) ∧
    (∀ (ψ : CharData R G) (g₀ : Fin n) (dinv : K),
      R.mul dinv (R.add (φ.val g₀) (R.neg (ψ.val g₀))) = R.one →
      ∀ x, reynolds Mod G A φ invN (reynolds Mod G A ψ invN x) = Mod.zero) := by
  let := ringOf R
  let := addGroupOf Mod
  let := moduleOf Mod
  let := groupOf G
  let : Mul (Fin n) := ⟨G.mul⟩
  let : One (Fin n) := ⟨G.one⟩
  let : Inv (Fin n) := ⟨G.inv⟩
  let χ (ψ : CharData R G) : Fin n →* K :=
    { toFun := ψ.val, map_one' := ψ.val_one, map_mul' := ψ.val_mul }
  let B (g : Fin n) : M →+ M := AddMonoidHom.mk' (fun x => A.act x g)
    (fun x y => A.act_add x y g)
  have bsmul (g : Fin n) (c : K) (x : M) : B g (c • x) = c • B g x :=
    A.act_smul c x g
  have bmul (x : M) (g h : Fin n) : B h (B g x) = B (g * h) x :=
    A.act_mul x g h
  let P (ψ : CharData R G) (x : M) : M :=
    invN • ∑ h, χ ψ h⁻¹ • B h x
  have hp (ψ) (x) : reynolds Mod G A ψ invN x = P ψ x := by
    unfold reynolds P
    rw [sum_eq Mod]
    rfl
  change invN * natK R n = 1 at hinvN
  rw [natK_eq R] at hinvN
  have invariant (ψ) (x) (g) : B g (P ψ x) = χ ψ g • P ψ x := by
    dsimp only [P]
    rw [bsmul, map_sum]
    rw [smul_comm (χ ψ g) invN]
    simp only [bsmul, bmul]
    apply congrArg (fun y : M => invN • y)
    rw [Finset.smul_sum]
    calc
      (∑ h, χ ψ h⁻¹ • B (h * g) x) =
          ∑ h, χ ψ (h * g⁻¹)⁻¹ • B ((h * g⁻¹) * g) x :=
        (Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun h => χ ψ h⁻¹ • B (h * g) x)).symm
      _ = ∑ h, χ ψ g • (χ ψ h⁻¹ • B h x) := by
        apply Finset.sum_congr rfl
        intro h _
        simp [mul_inv_rev, mul_assoc, mul_smul]
  have fixed (x) (hx : IsCharInv A φ x) : P φ x = x := by
    have h (g : Fin n) : B g x = χ φ g • x := hx g
    dsimp only [P]
    have term (g : Fin n) : χ φ g⁻¹ • B g x = x := by
      rw [h, ← mul_smul, ← (χ φ).map_mul, inv_mul_cancel, map_one, one_smul]
    simp only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, ← mul_smul, hinvN, one_smul]
  have padd (x y : M) : P φ (x + y) = P φ x + P φ y := by
    simp only [P, map_add, smul_add, Finset.sum_add_distrib]
  have psmul (c : K) (x : M) : P φ (c • x) = c • P φ x := by
    simp only [P, bsmul, smul_comm _ c, ← Finset.smul_sum]
  have pact (x : M) (g : Fin n) : P φ (B g x) = χ φ g • P φ x := by
    dsimp only [P]
    rw [smul_comm (χ φ g) invN]
    simp only [bmul]
    apply congrArg (fun y : M => invN • y)
    rw [Finset.smul_sum]
    calc
      (∑ h, χ φ h⁻¹ • B (g * h) x) =
          ∑ h, χ φ (g⁻¹ * h)⁻¹ • B (g * (g⁻¹ * h)) x :=
        (Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun h => χ φ h⁻¹ • B (g * h) x)).symm
      _ = ∑ h, χ φ g • (χ φ h⁻¹ • B h x) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [mul_inv_rev, inv_inv, map_mul, mul_comm (χ φ h⁻¹), mul_smul,
          ← mul_assoc, mul_inv_cancel, one_mul]
  simp only [hp]
  refine ⟨invariant φ, fixed, fun x => fixed _ (invariant φ x), padd, psmul, pact, ?_⟩
  intro ψ g d hd x
  let z := P ψ x
  let y := P φ z
  have heq : χ φ g • y = χ ψ g • y :=
    (pact z g).symm.trans ((congrArg (P φ) (invariant ψ x g)).trans (psmul _ _))
  change d * (χ φ g + -(χ ψ g)) = 1 at hd
  rw [← sub_eq_add_neg] at hd
  have hz : (χ φ g - χ ψ g) • y = 0 := by
    rw [sub_smul, heq, sub_self]
  change y = 0
  calc
    y = (d * (χ φ g - χ ψ g)) • y := by rw [hd, one_smul]
    _ = 0 := by rw [mul_smul, hz, smul_zero]

private theorem derivative {K M₁ M₂ M₃ : Type} {R : CommRingData K}
    (Mod₂ : ModData R M₂) (Mod₃ : ModData R M₃)
    {n₂ n₃ : Nat} (G₂ : FinGrp n₂) (G₃ : FinGrp n₃)
    (A₂ : RightModAction Mod₂ G₂) (A₃ : RightModAction Mod₃ G₃)
    (φ₂ : CharData R G₂) (φ₃ : CharData R G₃)
    (inv₂ inv₃ half : K) (ι : Fin n₂ → Fin n₃) (D₁ : M₁ → M₂) (D₂ : M₂ → M₃)
    (hinv₂ : R.mul inv₂ (natK R n₂) = R.one)
    (hinv₃ : R.mul inv₃ (natK R n₃) = R.one)
    (hhalf : R.mul (R.add R.one R.one) half = R.one)
    (hadd : ∀ x y, D₂ (Mod₂.add x y) = Mod₃.add (D₂ x) (D₂ y))
    (hsmul : ∀ c x, D₂ (Mod₂.smul c x) = Mod₃.smul c (D₂ x))
    (hφ : ∀ g, φ₃.val (ι g) = φ₂.val g)
    (hact : ∀ y g, D₂ (A₂.act y g) = A₃.act (D₂ y) (ι g)) :
    (∀ y, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y)) =
      reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y)) ∧
    (∀ (τ : Fin n₃), φ₃.val τ = R.neg R.one →
      ∀ x : M₁, A₃.act (D₂ (D₁ x)) τ = D₂ (D₁ x) →
        reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ (D₁ x))) =
          Mod₃.zero) := by
  let := ringOf R
  let := addGroupOf Mod₂
  let := addGroupOf Mod₃
  let := moduleOf Mod₂
  let := moduleOf Mod₃
  obtain ⟨_, _, _, pAdd, pSmul, pAct, _⟩ := projector Mod₃ G₃ A₃ φ₃ inv₃ hinv₃
  let P := reynolds Mod₃ G₃ A₃ φ₃ inv₃
  let F : M₂ →+ M₃ := AddMonoidHom.mk' (fun y => P (D₂ y))
    (fun x y => (congrArg P (hadd x y)).trans (pAdd _ _))
  have fsmul (c : K) (y : M₂) : F (c • y) = c • F y :=
    (congrArg P (hsmul c y)).trans (pSmul _ _)
  have fact (y : M₂) (g : Fin n₂) : F (A₂.act y g) = φ₂.val g • F y := by
    change P (D₂ (A₂.act y g)) = Mod₃.smul (φ₂.val g) (P (D₂ y))
    dsimp only [P]
    rw [hact, pAct, hφ]
  change inv₂ * natK R n₂ = 1 at hinv₂
  rw [natK_eq R] at hinv₂
  have absorb (y : M₂) : F (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y) = F y := by
    unfold reynolds
    change F (inv₂ • msum Mod₂ (fun g => φ₂.val (G₂.inv g) • A₂.act y g)) = F y
    rw [fsmul, sum_eq Mod₂, map_sum]
    have term (g : Fin n₂) : F (φ₂.val (G₂.inv g) • A₂.act y g) = F y := by
      rw [fsmul, fact, ← mul_smul]
      change (R.mul (φ₂.val (G₂.inv g)) (φ₂.val g)) • F y = F y
      rw [← φ₂.val_mul, G₂.inv_mul, φ₂.val_one]
      exact one_smul K _
    simp only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, ← mul_smul, hinv₂, one_smul]
  refine ⟨absorb, ?_⟩
  intro τ hτ x hsym
  change F (reynolds Mod₂ G₂ A₂ φ₂ inv₂ (D₁ x)) = 0
  rw [absorb]
  let z := P (D₂ (D₁ x))
  have heq : z = -z := by
    have h := pAct (D₂ (D₁ x)) τ
    rw [hsym, hτ] at h
    change z = (-(1 : K)) • z at h
    simpa only [neg_smul, one_smul] using h
  have hz : ((1 : K) + 1) • z = 0 := by
    rw [add_smul, one_smul]
    exact (congrArg (fun w => z + w) heq).trans (add_neg_cancel z)
  have hnorm : half * ((1 : K) + 1) = 1 :=
    (R.mul_comm _ _).trans hhalf
  change z = 0
  calc
    z = (half * ((1 : K) + 1)) • z := by rw [hnorm, one_smul]
    _ = 0 := by rw [mul_smul, hz, smul_zero]

private theorem tensors {K : Type} (R : CommRingData K) (half : K)
    (hhalf : R.mul half (R.add R.one R.one) = R.one) (h10 : R.one ≠ R.zero) :
    let P_sgn := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Sgn R) half
    let P_triv := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Triv R) half
    let hess : K → K → K := fun u v => R.mul u v
    P_sgn hess = (tensor2Mod R).zero ∧
    P_triv hess = hess ∧
    P_triv hess R.one R.one ≠ R.zero ∧
    (∀ α, P_sgn (P_triv α) = (tensor2Mod R).zero) ∧
    (∀ α, (tensor2Mod R).add (P_sgn α) (P_triv α) = α) := by
  let := ringOf R
  dsimp only
  let P := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Sgn R) half
  let Q := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Triv R) half
  let H : K → K → K := fun u v => u * v
  have sign (α : K → K → K) (u v : K) :
      P α u v = half * (α u v - α v u) := by
    change half * ((0 + 1 * α u v) + (-1) * α v u) = _
    simp [sub_eq_add_neg]
  have triv (α : K → K → K) (u v : K) :
      Q α u v = half * (α u v + α v u) := by
    change half * ((0 + 1 * α u v) + 1 * α v u) = _
    simp
  have double (a : K) : half * (a + a) = a := by
    have hnorm : half * ((1 : K) + 1) = 1 := hhalf
    calc
      half * (a + a) = half * (((1 : K) + 1) * a) := by rw [add_mul, one_mul]
      _ = a := by rw [← mul_assoc, hnorm, one_mul]
  change P H = _ ∧ Q H = H ∧ Q H 1 1 ≠ 0 ∧
    (∀ α, P (Q α) = _) ∧ (∀ α, (tensor2Mod R).add (P α) (Q α) = α)
  have hQ : Q H = H := by
    funext u v
    rw [triv]
    change half * (u * v + v * u) = u * v
    rw [mul_comm v u, double]
  refine ⟨?_, hQ, ?_, ?_, ?_⟩
  · funext u v
    rw [sign]
    change half * (u * v - v * u) = 0
    rw [mul_comm v u, sub_self, mul_zero]
  · rw [hQ]
    change (1 : K) * 1 ≠ 0
    rwa [one_mul]
  · intro α
    funext u v
    rw [sign, triv, triv, add_comm (α v u) (α u v), sub_self, mul_zero]
    rfl
  · intro α
    funext u v
    change P α u v + Q α u v = α u v
    rw [sign, triv, ← mul_add, ← add_assoc, add_comm (α u v - α v u) (α u v),
      add_assoc, sub_add_cancel, double]

end OMA.Helper_mo_165755

open OMA.Helper_mo_165755

theorem OMA.solution : type_of% @OMA.S_mo_165755.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K E R ModE k
    exact tensorial R ModE k
  · intro K M R Mod n G A φ invN hinvN
    exact projector Mod G A φ invN hinvN
  · intro K M₁ M₂ M₃ R Mod₂ Mod₃ n₂ n₃ G₂ G₃ A₂ A₃ φ₂ φ₃ inv₂ inv₃ half ι D₁ D₂
      hinv₂ hinv₃ hhalf hadd hsmul hφ hact
    exact derivative Mod₂ Mod₃ G₂ G₃ A₂ A₃ φ₂ φ₃ inv₂ inv₃ half ι D₁ D₂
      hinv₂ hinv₃ hhalf hadd hsmul hφ hact
  · intro K R half hhalf h10
    exact tensors R half hhalf h10
