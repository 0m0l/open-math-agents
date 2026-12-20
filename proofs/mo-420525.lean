import OMAStatements.S_mo_420525
import Mathlib

-- Problem: mo-420525
-- Upstream: https://mathoverflow.net/questions/420525
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420525
open OMA.S_mo_420525

abbrev integers : AbGrp where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

def identity (G : AbGrp) : AbHom G G := ⟨id, fun _ _ => rfl⟩

def unknot : KnotComplementData where
  H1X := integers
  H2Rel := integers
  H3Rel := torusH2Grp
  H1CohX := integers
  H1Bdry := torusH1Grp
  H2Bdry := torusH2Grp
  H1CohBdry := torusH1CohGrp
  bdry2 := ⟨fun n => (0, n), fun _ _ => rfl⟩
  bdry3 := identity _
  iPush := ⟨fun x => x.1, fun _ _ => rfl⟩
  iStar := ⟨fun n => ⟨n, 0, n, by simp⟩, fun _ _ => rfl⟩
  FPush1 := identity _
  FPush2 := identity _
  FStar := identity _
  kronX := fun (n m : Int) => n * m
  kronBdry := torusKron
  capX := fun (n : Int) (s : TorusH2) => -(s.chain.cPlus * n)
  capBdry := torusCap
  fundX := torusH2Grp.neg torusFund
  muStar := (1 : Int)
  seifertClass := (1 : Int)
  kronX_zero_right := fun n => Int.mul_zero n
  kron_i_nat := by
    intro n x
    change (n : Int) * x.1 + 0 * x.2 = (n : Int) * x.1
    simp
  kron_F_nat := fun _ _ => rfl
  capBdry_neg_right := by
    intro b s
    simp [torusCap, torusProjH1, torusCapChain, torusH2Grp, torusH1Grp]
  cap_F_nat := fun _ _ => rfl
  pd_almost_nat := by
    intro n
    simp [identity, torusCap, torusProjH1, torusCapChain, torusH2Grp, torusH1Grp, torusFund]
  bdry3_fundX := rfl
  exact_i_bdry2 := fun _ => rfl
  bdry2_inj := fun _ _ h => congrArg Prod.snd h
  bdry2_seifert := rfl
  kron_muStar_meridian := rfl

lemma doubleNeg (G : AbGrp) (x : G.Carrier) : G.neg (G.neg x) = x := by
  calc
    _ = G.add (G.neg (G.neg x)) (G.add (G.neg x) x) := by
      rw [G.add_left_neg, G.add_zero]
    _ = x := by rw [← G.add_assoc, G.add_left_neg, G.zero_add]

lemma dual (φ : TorusH1Coh) (a : torusKron φ torusA = 1)
    (b : torusKron φ torusB = 0) : φ = torusADual := by
  rcases φ with ⟨x,y,z,h⟩
  simp [torusKron, torusA, torusB, torusADual] at a b ⊢
  omega

end OMA.Aux_mo_420525

open OMA.S_mo_420525 OMA.Aux_mo_420525

theorem OMA.solution : type_of% @OMA.S_mo_420525.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, dual, ⟨rfl, rfl⟩, ?_⟩, ?_, unknot, ?_⟩
  · intro φ h p q
    have e := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    unfold simplex3BdryOfCap simplex3CapOfBdry
    dsimp only
    split_ifs <;> omega
  · rintro ⟨⟨a,b⟩, h⟩
    refine ⟨a, ?_⟩
    simp [torusBdry2] at h ⊢
    omega
  · rintro ⟨a,b,d⟩
    constructor
    · intro h
      refine ⟨⟨a,0⟩, ?_⟩
      simp [torusProjH1, torusBdry2] at h ⊢
      omega
    · rintro ⟨s, h⟩
      rw [← h]
      simp [torusProjH1, torusBdry2]
  · intro φ c
    unfold torusEvalChain torusKron torusProjH1
    rw [← sub_eq_zero.mp φ.isCocycle]
    dsimp
    ring
  · refine ⟨fun x => ⟨x.2, -x.1, x.2 + -x.1, by simp⟩, ?_, ?_⟩
    · rintro ⟨a,b,d,h⟩
      simp [torusCap, torusProjH1, torusCapChain, torusFund]
      omega
    · rintro ⟨a,b⟩
      simp [torusCap, torusProjH1, torusCapChain, torusFund]
  · intro K
    have h : K.FStar.toFun (K.iStar.toFun K.muStar) = torusADual := by
      apply dual
      · rw [K.kron_F_nat, K.kron_i_nat, K.kron_muStar_meridian]
      · rw [K.kron_F_nat, K.kron_i_nat, ← K.bdry2_seifert, K.exact_i_bdry2,
          K.kronX_zero_right]
    have e : K.bdry2.toFun (K.capX K.muStar K.fundX) = K.longitude := by
      rw [K.pd_almost_nat, K.bdry3_fundX, K.capBdry_neg_right, doubleNeg, K.cap_F_nat, h]
      rfl
    exact ⟨h, e, K.bdry2_inj _ _ (e.trans K.bdry2_seifert.symm),
      fun s hs => K.bdry2_inj _ _ (hs.trans e.symm), K.kron_muStar_meridian⟩
  · exact one_ne_zero (α := Int)
