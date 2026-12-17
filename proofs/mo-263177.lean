import OMAStatements.S_mo_263177
import Mathlib

-- Problem: mo-263177
-- Upstream: https://mathoverflow.net/questions/263177
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_263177
namespace OMA.Aux_mo_263177
variable {R : CommRingObj} {M N : ModObj R}

lemma cancel (a b : M.carrier) (h : M.add (M.neg a) b = M.zero) : b = a := by
  calc
    b = M.add (M.add a (M.neg a)) b := by rw [M.add_comm a, M.add_left_neg, M.zero_add]
    _ = a := by rw [M.add_assoc, h, M.add_comm, M.zero_add]

lemma mz (f : ModHom M N) : f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at e
  exact e.symm

lemma inj (f : ModHom M N) (h : ∀ x, f.toFun x = N.zero → x = M.zero) : IsInj f := by
  intro x y he
  symm
  apply cancel (M := M)
  apply h
  rw [f.map_add, ← he, ← f.map_add, M.add_left_neg, mz]

variable (F : OrbitFiltration R)
lemma sur (i q : Nat) (h : IsInj (F.γ i (q+1))) : IsSurj (F.δ i q) := by
  intro y
  apply (F.exact_conn i q).2
  apply h
  rw [(F.exact_pair i (q+1)).1, mz]

lemma complex (i q : Nat) (x) :
    (abDiff F (i+1) (q+1)).toFun ((abDiff F i q).toFun x) =
      (F.H_rel (i+2) (q+2)).zero := by
  simp only [abDiff, (F.exact_rel (i+1) (q+1)).1, mz]

lemma equivAB (k : Nat) :
    ((∀ j q, j ≤ k + 1 → IsInj (F.γ j (q + j))) ↔
       (∀ q, IsInj (F.γ 0 q) ∧
             IsExact (F.γ 0 q) (abDiff F 0 q) ∧
             (∀ i, i < k → IsExact (abDiff F i (q + i)) (abDiff F (i + 1) (q + i + 1))))) := by
  constructor
  · intro h q
    refine ⟨h 0 q (by omega), ⟨?_, ?_⟩, ?_⟩
    · intro x
      simp only [abDiff, (F.exact_rel 0 q).1, mz]
    · intro y hy
      apply (F.exact_rel 0 q).2
      apply h 1 q (by omega)
      rw [mz]
      exact hy
    · intro i hi
      refine ⟨complex F i (q+i), ?_⟩
      intro y hy
      have e : (F.δ (i+1) (q+i+1)).toFun y = (F.H_pair (i+2) (q+i+2)).zero := by
        apply h (i+2) q (by omega)
        exact hy.trans (mz (F.γ (i+2) (q+i+2))).symm
      obtain ⟨z, rfl⟩ := (F.exact_rel _ _).2 y e
      have hi' := h i (q+1) (by omega)
      rw [Nat.add_right_comm] at hi'
      obtain ⟨x, rfl⟩ := sur F i (q+i) hi' z
      exact ⟨x, rfl⟩
  · intro h j
    induction j with
    | zero => exact fun q _ => (h q).1
    | succ i ih =>
      intro q hi
      apply inj
      intro y hy
      have hi' := ih (q+1) (by omega)
      rw [Nat.add_right_comm] at hi'
      obtain ⟨x, rfl⟩ := sur F i (q+i) hi' y
      cases i with
      | zero =>
        obtain ⟨z, rfl⟩ := (h q).2.1.2 x hy
        exact (F.exact_rel _ _).1 z
      | succ i =>
        obtain ⟨z, rfl⟩ := ((h q).2.2 i (by omega)).2 x hy
        exact (F.exact_rel _ _).1 _

lemma kill {L : ModObj R} (f : ModHom L M) (g : ModHom M N)
    (e : IsExact f g) (S : MultSet R) (h : IsSTorsion S L)
    (x) (hx : g.toFun x = N.zero) : ∃ s, S.mem s ∧ M.smul s x = M.zero := by
  obtain ⟨y, rfl⟩ := e.2 x hx
  obtain ⟨s, hs, he⟩ := h y
  exact ⟨s, hs, by rw [← f.map_smul, he, mz]⟩

abbrev Z : CommRingObj :=
  ⟨ℤ, 0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, add_comm, zero_add,
    neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add⟩

abbrev modZ (A : Type) [AddCommGroup A] : ModObj Z :=
  ⟨A, 0, (· + ·), Neg.neg, fun (r : ℤ) x => r • x, add_assoc, add_comm,
    zero_add, neg_add_cancel, one_smul ℤ, fun (r s : ℤ) x => mul_smul r s x,
    fun (r : ℤ) x y => smul_add r x y, fun (r s : ℤ) x => add_smul r s x⟩

def ident (A : ModObj Z) : ModHom A A := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def inc : ModHom (freeMod4 Z) (freeMod4 Z) where
  toFun x := ((8 : ℤ) * x.1, x.2)
  map_add x y := by simp [freeMod4, Z, mul_add]
  map_smul r x := by simp [freeMod4, Z, mul_left_comm]

abbrev edges := modZ (ZMod 8 × ZMod 2)
abbrev face := modZ (ZMod 2)

def proj : ModHom (freeMod4 Z) edges where
  toFun x := (Int.cast (R := ZMod 8) x.1, (0 : ZMod 2))
  map_add x y := by simp [freeMod4, Z, edges, modZ, Prod.mk_add_mk]
  map_smul r x := by
    apply Prod.ext <;> simp [freeMod4, Z, zsmul_eq_mul]

def lastMap : ModHom edges face where
  toFun x := x.2
  map_add _ _ := rfl
  map_smul _ _ := rfl

lemma reg (n : ℤ) (hn : n ≠ 0) (x : (freeMod4 Z).carrier)
    (h : (freeMod4 Z).smul n x = (freeMod4 Z).zero) : x = (freeMod4 Z).zero := by
  rcases x with ⟨a,b,c,d⟩
  simp [freeMod4, Z, hn] at h ⊢
  exact h

end OMA.Aux_mo_263177
open OMA.Aux_mo_263177

theorem OMA.solution : type_of% @OMA.S_mo_263177.main := by
  refine ⟨?_, fun _ F k => equivAB F k, ?_⟩
  · intro R C F
    refine ⟨fun k M h S hs => h S (C.mono k S hs), complex F, ?_, ?_, ?_⟩
    · intro i q h h' S hs
      refine ⟨kill _ _ (F.exact_pair i q) S (h S hs), ?_⟩
      intro y
      obtain ⟨s, hm, he⟩ := h' S hs ((F.δ i q).toFun y)
      exact ⟨s, hm, (F.exact_rel i q).2 _ (by rw [(F.δ i q).map_smul, he])⟩
    · intro i q h S hs y hy
      obtain ⟨s, hm, he⟩ := kill _ _ (F.exact_pair (i+1) (q+1)) S (h S hs)
        ((F.δ i q).toFun y) hy
      exact ⟨s, hm, (F.exact_rel i q).2 _ (by rw [(F.δ i q).map_smul, he])⟩
    · intro k h ht
      apply (equivAB F k).mp
      intro j q hj
      apply inj
      intro x hx
      obtain ⟨y, rfl⟩ := (F.exact_pair j (q+j)).2 x hx
      exact ht j q hj _ (F.β j (q+j)) (h j q hj) y
  · intro _
    refine ⟨Z, (2 : ℤ), (4 : ℤ), freeMod4 Z, freeMod4 Z, edges, face,
      ident _, ident _, inc, proj, lastMap, fun _ => rfl, fun _ => rfl, ?_,
      ⟨?_, ?_⟩, ⟨fun _ => rfl, ?_⟩, fun y => ⟨((0 : ZMod 8), y), rfl⟩,
      reg 2 (by decide), reg 4 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩
      intro h
      have hb := congrArg Prod.snd h
      exact Prod.ext (mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide) (congrArg Prod.fst h)) hb
    · intro x
      change (((8 * (x.1 : ℤ) : ℤ) : ZMod 8), (0 : ZMod 2)) = (0,0)
      rw [Int.cast_mul, show ((8 : ℤ) : ZMod 8) = 0 by decide, zero_mul]
    · rintro ⟨a,b⟩ h
      have ha : Int.cast (R := ZMod 8) a = 0 := congrArg Prod.fst h
      obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 8).mp ha
      exact ⟨(z,b), Prod.ext hz.symm rfl⟩
    · rintro ⟨a,b⟩ h
      change b = 0 at h
      subst b
      refine ⟨(((a : ZMod 8).val : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), ?_⟩
      simp [proj]
    · rintro ⟨a,b⟩
      change (8 : ℤ) • (a,b) = (0 : ZMod 8 × ZMod 2)
      apply Prod.ext <;> simp [zsmul_eq_mul, show (8 : ZMod 8) = 0 by decide,
        show (8 : ZMod 2) = 0 by decide]
    · exact ⟨((1 : ZMod 8), (0 : ZMod 2)), by decide⟩
    · exact ⟨((1 : ZMod 8), (0 : ZMod 2)), by decide⟩
    · exact ⟨(1 : ZMod 2), by decide⟩
    · intro y
      change (2 : ℤ) • (y : ZMod 2) = 0
      rw [zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    · intro y
      change (4 : ℤ) • (y : ZMod 2) = 0
      rw [zsmul_eq_mul, show ((4 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
