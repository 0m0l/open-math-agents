import OMAStatements.S_mo_291280
import Mathlib

-- Problem: mo-291280
-- Upstream: https://mathoverflow.net/questions/291280
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_291280
open OMA.S_mo_291280

instance (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

variable {R : CommRingData} (V : RingModule R)

instance : AddCommGroup V.Vec :=
  letI : Add V.Vec := ⟨V.add⟩
  letI : Neg V.Vec := ⟨V.neg⟩
  letI : Zero V.Vec := ⟨V.zero⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with add_comm := V.add_comm }

instance : Module R.Carrier V.Vec where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  add_smul := V.add_smul
  smul_add := V.smul_add
  zero_smul x := by
    have h := V.add_smul R.zero R.zero x
    rw [R.zero_add] at h
    exact add_left_cancel ((add_zero (V.smul R.zero x)).trans h).symm
  smul_zero a := by
    have h := V.smul_add a V.zero V.zero
    rw [V.zero_add] at h
    exact add_left_cancel ((add_zero (V.smul a V.zero)).trans h).symm

lemma va (x y : V.Vec) : V.add x y = x + y := rfl
lemma vs (a : R.Carrier) (x : V.Vec) : V.smul a x = a • x := rfl
lemma rn (a : R.Carrier) : R.neg a = -a := rfl
lemma ra (a b : R.Carrier) : R.add a b = a + b := rfl
lemma rm (a b : R.Carrier) : R.mul a b = a * b := rfl

lemma inv (c : CutoffPair R) (p : V.Vec × V.Vec) :
    totalGluingAdj V c (totalGluing V c p) = p ∧
    totalGluing V c (totalGluingAdj V c p) = p := by
  have h (x : V.Vec) : (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • x = x := by
    exact (congrArg (fun a => V.smul a x) c.sq_sum).trans (V.one_smul x)
  constructor <;> apply Prod.ext <;>
    simp only [totalGluing, totalGluingAdj, va, vs, rn] <;>
    refine Eq.trans ?_ (h _) <;> module

lemma decomp (c : CutoffPair R) (D : FirstOrderOp V c) (p : V.Vec × V.Vec) :
    let q := totalGluing V c p
    let k := gluingPerturb V c p
    totalGluingAdj V c (D.apply q.1, D.apply q.2) =
      (V.add (D.apply p.1) k.1, V.add (D.apply p.2) k.2) := by
  have h (x y z : V.Vec) :
      (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • x +
      (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) • y + z = x + z := by
    have hs : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    have hd : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
    rw [hs, hd, one_smul, zero_smul, add_zero]
  dsimp only [totalGluing, gluingPerturb, totalGluingAdj]
  simp only [D.map_add, D.leibniz_φ₁, D.leibniz_φ₂, D.leibniz_neg_φ₂]
  simp only [va, vs, cutoffOmega, ra, rm, rn]
  apply Prod.ext
  · refine Eq.trans ?_ (h _ p.1 _)
    module
  · refine Eq.trans ?_ (h _ p.2 _)
    module

end OMA.Aux_mo_291280

open OMA.S_mo_291280 OMA.Aux_mo_291280

theorem OMA.solution : type_of% @OMA.S_mo_291280.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R c
    refine ⟨fun V => inv V c, ?_⟩
    intro x y
    have hs : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    simp only [pairInner, totalGluing, selfModule, ra, rm, rn]
    linear_combination (x.1 * y.1 + x.2 * y.2) * hs
  · intro R c
    have hs : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    have hd : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
    have hw : cutoffOmega c * cutoffOmega c = c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ := by
      simp only [cutoffOmega, ra, rm, rn]
      linear_combination (c.dφ₁^2 + c.dφ₂^2) * hs - (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) * hd
    refine ⟨fun V => decomp V c, hw, ?_, ?_⟩
    · intro x
      simp only [pairInner, gluingPerturb, selfModule, ra, rm, rn]
      rw [← hw]
      ring
    · intro h₁ h₂ V p
      have hz : cutoffOmega c = 0 := by
        change c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁) = 0
        rw [show c.dφ₁ = 0 from h₁, show c.dφ₂ = 0 from h₂]
        ring
      simp only [gluingPerturb, vs, rn, hz, neg_zero, zero_smul]
      rfl
  · intro F A B S T ha hb hs ht he
    have h := F.conj_index _ (F.oplus_fred S T hs (F.inv_fred T ht))
    rw [he, F.perturb_index _ (F.oplus_fred A B ha hb), F.oplus_ker, F.oplus_coker,
      F.oplus_ker, F.oplus_coker, F.inv_ker_zero T ht, F.inv_coker_zero T ht] at h
    constructor
    · unfold fredIndex
      omega
    · intro sa sb sp
      rw [← he] at sp
      have sc := (F.surj_iff_coker_zero _).mp (F.conj_surj _ sp)
      rw [F.oplus_coker] at sc
      rw [F.surj_iff_coker_zero] at sa sb ⊢
      omega
