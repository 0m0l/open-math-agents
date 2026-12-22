import OMAStatements.S_mo_375979
import Mathlib

-- Problem: mo-375979
-- Upstream: https://mathoverflow.net/questions/375979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_375979
open OMA.S_mo_375979

lemma selfEven {L : Type} (G : GradedLie L) (p : Nat) (x : L)
    (hx : G.homog p x) (hp : p % 2 = 0) : G.bracket x x = G.zero := by
  have h := G.skew_symm p p x x hx hx
  have he : (p * p + 1) % 2 ≠ 0 := by rw [Nat.add_mod, Nat.mul_mod, hp]; decide
  rw [signAct, if_neg he] at h
  apply G.two_torsion_free
  exact (congrArg (fun y => G.add y (G.bracket x x)) h).trans (G.add_left_neg _)

lemma sums (a b : List Nat) :
    sumNat (a ++ b) = sumNat a + sumNat b ∧
    sumPred (a ++ b) = sumPred a + sumPred b := by
  induction a with
  | nil => simp [sumNat, sumPred]
  | cons x xs ih => simp [sumNat, sumPred, ih.1, ih.2, Nat.add_assoc]

def ab (d : Nat) : GradedLie Vec3 where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  bracket := abelianBracket
  homog := vec3Homog d
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  neg_zero := neg_zero
  neg_add := neg_add
  bracket_zero_left := by intros; rfl
  bracket_zero_right := by intros; rfl
  homog_zero := by intro; exact Or.inl rfl
  homog_bracket := by intros; exact Or.inl rfl
  skew_symm := by intros; change (0 : Vec3) = signAct Neg.neg _ 0; simp [signAct]
  jacobi := by
    intros
    simp [abelianBracket, signAct, Prod.mk_add_mk]
  two_torsion_free := by
    rintro ⟨a,b,c⟩ h
    simp [Prod.mk_add_mk] at h ⊢
    omega
  three_torsion_free := by
    rintro ⟨a,b,c⟩ h
    simp [Prod.mk_add_mk] at h ⊢
    omega

def heis (d : Nat) : GradedLie Vec3 := { ab d with
  bracket := heisenbergBracket d
  bracket_zero_left := by intros; simp [heisenbergBracket, ab]
  bracket_zero_right := by intros; simp [heisenbergBracket, ab]
  homog_bracket := by
    intro p q x y hx hy
    change vec3Homog d p x at hx
    change vec3Homog d q y at hy
    change vec3Homog d (p + q) _
    rcases hx with rfl | ⟨rfl,_⟩ | ⟨_,h,k⟩
    · simp [vec3Homog, heisenbergBracket]
    · rcases hy with rfl | ⟨rfl,_⟩ | ⟨_,h,k⟩
      · simp [vec3Homog, heisenbergBracket]
      · right; right; exact ⟨by omega, by unfold heisenbergBracket; split <;> simp⟩
      · simp [vec3Homog, heisenbergBracket,h,k]
    · simp [vec3Homog, heisenbergBracket,h,k]
  skew_symm := by
    intro p q x y hx hy
    change vec3Homog d p x at hx
    change vec3Homog d q y at hy
    change _ = signAct Neg.neg _ _
    rcases hx with rfl | ⟨hp,_⟩ | ⟨_,h,k⟩
    · simp [heisenbergBracket, signAct]
    · rcases hy with rfl | ⟨hq,_⟩ | ⟨_,h,k⟩
      · simp [heisenbergBracket, signAct]
      · subst p; subst q
        have h : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases h with h | h <;>
          simp [heisenbergBracket, signAct, Nat.add_mod, Nat.mul_mod, h] <;> ring
      · simp [heisenbergBracket, signAct,h,k]
    · simp [heisenbergBracket, signAct,h,k]
  jacobi := by
    intros
    by_cases h : d % 2 = 0 <;>
      simp [ab, heisenbergBracket, h, signAct, Prod.mk_add_mk]

}
end OMA.Aux_mo_375979

open OMA.S_mo_375979 OMA.Aux_mo_375979

theorem OMA.solution : type_of% @OMA.S_mo_375979.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro L G p x hx
    refine ⟨selfEven G p x hx, fun hp => ?_⟩
    have hh := G.homog_bracket p p x x hx hx
    have j := G.jacobi p p p x x x hx hx hx
    have ho : p * p % 2 ≠ 0 := by rw [Nat.mul_mod, hp]; decide
    simp only [signAct, if_neg ho] at j
    have hn := G.three_torsion_free _ j
    have hz := G.add_left_neg (G.bracket x (G.bracket x x))
    rw [hn, G.zero_add] at hz
    refine ⟨hz, ?_, selfEven G _ _ hh (by omega)⟩
    rw [G.skew_symm _ _ _ _ hh hx, hz]
    simp [signAct, G.neg_zero]
  · intro a b c d
    simp only [homotopyEuler, formalDim, List.length_append, (sums c d).1, (sums a b).2]
    omega
  · intro k hk
    simp only [homotopyEuler, formalDim, List.length_cons, List.length_nil, sumNat, sumPred]
    omega
  · intro e o he h
    simp only [formalDim, sumNat, sumPred] at h
    omega
  · rintro b n d ⟨hn,h0,h1,hb⟩ hd
    have base : ∀ m, m < n → altBetti b (m + 1) = 1 := by
      intro m
      induction m with
      | zero => simp [altBetti,h0]
      | succ m ih =>
        intro hm
        rw [altBetti, ih (by omega), hb _ (by omega) (by omega)]
        simp
    induction d, hd using Nat.le_induction with
    | base =>
      have h := base (n-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [altBetti, h, h1]
      split <;> norm_num
    | succ d hd ih =>
      rw [altBetti, ih, hb _ (by omega) (by omega)]
      simp
  · rintro p q b c n m ⟨hn,hp,h⟩ ⟨hm,hq,g⟩ he ⟨_,b0,bn,bz⟩ ⟨_,c0,cm,cz⟩
    have eq : n = m := by
      rcases lt_trichotomy n m with l | l | l
      · exact (hp ((he n).trans (g n hn l))).elim
      · exact l
      · exact (hq ((he m).symm.trans (h m hm l))).elim
    subst m
    refine ⟨rfl, fun k => ?_⟩
    by_cases hk : k = 0
    · rw [hk,b0,c0]
    by_cases hl : k = n
    · rw [hl,bn,cm]
    rw [bz k hk hl,cz k hk hl]
  · intro d
    refine ⟨⟨ab d, heis d, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨f,s,h0,h⟩
    obtain ⟨u,hu⟩ := s (1,0,0)
    obtain ⟨v,hv⟩ := s (0,1,0)
    have bad := h u v
    rw [abelianBracket,h0,hu,hv] at bad
    simp [heisenbergBracket] at bad
