import OMAStatements.S_mo_180439
import Mathlib

-- Problem: mo-180439
-- Upstream: https://mathoverflow.net/questions/180439
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_180439
open OMA.S_mo_180439

lemma rightZero (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

lemma cancel (A : AbGroup) (x y z : A.Carrier)
    (h : A.add x y = A.add x z) : y = z := by
  have e := congrArg (A.add (A.neg x)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at e

lemma mapZero (A B : AbGroup) (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  apply cancel B (f A.zero)
  rw [← hf, A.zero_add, rightZero]

lemma zeroLeft (L : DGLA) {a b : Nat} (y : (L.L b).Carrier) :
    L.br (L.L a).zero y = (L.L (a+b)).zero :=
  mapZero _ _ (fun x => L.br x y) (fun x z => L.br_add_left x z y)

lemma zeroRight (L : DGLA) {a b : Nat} (x : (L.L a).Carrier) :
    L.br x (L.L b).zero = (L.L (a+b)).zero :=
  mapZero _ _ (L.br x) (L.br_add_right x)

lemma obstruction (L : DGLA) (s : FormalMCSeries L) :
    IsCoboundary2 L (L.br (s.α 1) (s.α 1)) := by
  have h := s.mc_higher 2 (by decide)
  change (L.L 2).add ((L.L 2).add (L.d 1 (s.α 2)) (L.d 1 (s.α 2)))
    ((L.L 2).add (L.L 2).zero (L.br (s.α 1) (s.α 1))) = _ at h
  rw [(L.L 2).zero_add, ← L.d_add] at h
  let x := (L.L 1).add (s.α 2) (s.α 2)
  refine ⟨(L.L 1).neg x, cancel (L.L 2) (L.d 1 x) _ _ ?_⟩
  rw [h, (L.L 2).add_comm, ← L.d_add, (L.L 1).add_left_neg]
  exact mapZero _ _ (L.d 1) (L.d_add 1)

lemma blocked (L : DGLA) (u : (L.L 1).Carrier) (h : IsPrimaryObstructed L u) :
    ¬ IntegratesToMC L u := by
  rintro ⟨s, rfl⟩
  exact h.2 (obstruction L s)

lemma sumZero (A : AbGroup) (n : Nat) (f : Fin n → A.Carrier)
    (h : ∀ i, f i = A.zero) : sumAb A n f = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumAb, ih _ (fun i => h _), A.zero_add, h]

lemma cone (L : DGLA) (hf : IsFormalDGLA L) (u : (L.L 1).Carrier) :
    IntegratesToMC L u ↔ L.br u u = (L.L 2).zero := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨v, hv⟩ := obstruction L s
    exact hv.symm.trans (hf 1 v)
  · intro h
    let f := fun n : Nat => if n = 1 then u else (L.L 1).zero
    refine ⟨⟨f, rfl, hf 1 _, ?_⟩, rfl⟩
    intro k _
    rw [hf, (L.L 2).zero_add, (L.L 2).zero_add]
    apply sumZero
    intro i
    dsimp only [f]
    split
    · split
      · exact h
      · exact zeroRight L _
    · exact zeroLeft L _

end OMA.Aux_mo_180439

open OMA.S_mo_180439 OMA.Aux_mo_180439

theorem OMA.solution : type_of% @OMA.S_mo_180439.main := by
  have formal : IsFormalDGLA kahlerSl2DGLA := fun _ _ => rfl
  have obs : IsPrimaryObstructed kahlerSl2DGLA obstructedDef := by
    refine ⟨rfl, ?_⟩
    rintro ⟨v, hv⟩
    have e : (0 : Int) = 4 := congrArg Sl2Int.e hv
    exact absurd e (by decide)
  refine ⟨⟨fun L s => ⟨s.mc_one, obstruction L s⟩, blocked, ?_, ?_⟩, cone, ?_,
    ⟨formal, ?_, ?_⟩, rfl, obs, blocked _ _ obs, rfl, (cone _ formal _).mpr rfl⟩
  · intro L u v hu hv
    unfold IsCocycle1 at hu hv
    rw [L.leibniz_11, hu, hv, zeroLeft, zeroRight, (L.L 3).add_comm,
      (L.L 3).add_left_neg]
  · intro L z u hu
    unfold IsCocycle1 at hu
    refine ⟨L.br z u, ?_⟩
    rw [L.leibniz_01, hu, zeroRight, rightZero]
  · intro L ht
    refine ⟨?_, fun h u => h u u⟩
    intro h u v
    apply ht
    have e := h ((L.L 1).add u v)
    rw [L.br_add_left, L.br_add_right, L.br_add_right, h u, h v,
      (L.L 2).zero_add, rightZero, L.br_symm_11 u v] at e
    exact e
  · change IsTwoTorsionFree sl2AbGroup
    rintro ⟨a,b,c⟩ h
    change Sl2Int.mk (a+a) (b+b) (c+c) = Sl2Int.mk 0 0 0 at h
    change Sl2Int.mk a b c = Sl2Int.mk 0 0 0
    simp only [Sl2Int.mk.injEq] at h ⊢
    exact ⟨by omega, by omega, by omega⟩
  · intro x y z
    simp only [sl2Add, sl2Zero, sl2Bracket, Sl2Int.mk.injEq, Int.mul_sub,
      Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    exact ⟨by omega, by omega, by omega⟩
