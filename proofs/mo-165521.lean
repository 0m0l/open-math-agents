import OMAStatements.S_mo_165521
import Mathlib

-- Problem: mo-165521
-- Upstream: https://mathoverflow.net/questions/165521
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_165521
open OMA.S_mo_165521

lemma middle {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (h : Exact f g) (ha : IsTrivial A) (hc : IsTrivial C) : IsTrivial B := by
  intro b
  obtain ⟨a, rfl⟩ := (h b).mp (hc _)
  rw [ha a, f.map_zero]

lemma shift (S : UnboundedProjectiveComplementSystem) (q₀ : Nat)
    (h : LineBundleVanishingFrom S q₀) (q : Nat) (hq : q₀ ≤ q) (F : S.ShU) :
    ∃ (K : S.ShU) (φ : AbHom (S.H q F) (S.H (q + 1) K)), IsIso φ := by
  obtain ⟨G, rfl⟩ := S.extend F
  obtain ⟨ls, K, seq⟩ := S.serre_gen G
  have vanish (n : Nat) (hn : q₀ ≤ n) (xs : List S.LineX) :
      IsTrivial (S.H n (S.res (directSum S.zeroX S.oplusX (xs.map S.ofLineX)))) := by
    induction xs with
    | nil =>
      rw [List.map_nil, directSum, S.res_zero]
      exact S.H_zero n
    | cons L xs ih =>
      rw [List.map_cons, directSum, S.res_oplus]
      obtain ⟨_, _, _, e, _, _⟩ := S.les (S.biproduct_exactU (S.res (S.ofLineX L))
        (S.res (directSum S.zeroX S.oplusX (xs.map S.ofLineX))))
      exact middle (e n) (h n hn L) ih
  obtain ⟨i, p, δ, _, e, t⟩ := S.les (S.res_exact _ _ _ seq)
  refine ⟨S.res K, δ q, ?_, fun y => (t q y).mp (vanish (q+1) (by omega) ls _)⟩
  intro x y he
  let A := S.H q (S.res G)
  have hz : (δ q).toFun (A.add x (A.neg y)) = (S.H (q+1) (S.res K)).zero := by
    rw [(δ q).map_add, he, ← (δ q).map_add, A.add_neg_cancel, (δ q).map_zero]
  obtain ⟨a, ha⟩ := (e q _).mp hz
  rw [vanish q hq ls a, (p q).map_zero] at ha
  calc
    x = A.add x (A.add (A.neg y) y) := by
      rw [A.add_comm (A.neg y), A.add_neg_cancel, A.add_zero]
    _ = y := by rw [← A.add_assoc, ← ha, A.zero_add]

def grp : Bool → AbGroup
  | false => ⟨Unit, (), fun _ _ => (), fun _ => (), by intros; rfl,
      by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩
  | true => ⟨Bool, false, Bool.xor, id, by decide, by decide, by decide,
      by decide, by decide⟩

def z (A B : AbGroup) : AbHom A B :=
  ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add _).symm⟩

def ident (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩

lemma zi (A B : AbGroup) : Exact (z A B) (ident B) := by
  intro b
  exact ⟨fun h => ⟨A.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

lemma iz (A B : AbGroup) : Exact (ident A) (z A B) := by
  intro a
  exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

lemma zz (A B : AbGroup) : Exact (z A (grp false)) (z (grp false) B) := by
  intro b
  exact ⟨fun _ => ⟨A.zero, rfl⟩, fun _ => rfl⟩

def model : UnboundedProjectiveComplementSystem where
  ShX := Bool
  ShU := Bool
  LineX := Unit
  ofLineX := fun _ => false
  zeroX := false
  zeroU := false
  oplusX := Bool.xor
  oplusU := Bool.xor
  ShortExactX := fun k e f => e = Bool.xor k f
  ShortExactU := fun k e f => e = Bool.xor k f
  res := id
  res_zero := rfl
  res_oplus := by intros; rfl
  res_exact := fun _ _ _ h => h
  extend := fun f => ⟨f, rfl⟩
  serre_gen := fun f => ⟨[], f, by cases f <;> rfl⟩
  biproduct_exactU := fun _ _ => rfl
  H := fun _ => grp
  H_zero := fun _ _ => rfl
  les := by
    intro k e f h
    subst e
    cases k <;> cases f
    · exact ⟨fun _ => z _ _, fun _ => z _ _, fun _ => z _ _,
        fun _ => zz _ _, fun _ => zz _ _, fun _ => zz _ _⟩
    · exact ⟨fun _ => z _ _, fun _ => ident _, fun _ => z _ _,
        fun _ => zi _ _, fun _ => iz _ _, fun _ => zz _ _⟩
    · exact ⟨fun _ => ident _, fun _ => z _ _, fun _ => z _ _,
        fun _ => iz _ _, fun _ => zz _ _, fun _ => zi _ _⟩
    · exact ⟨fun _ => z _ _, fun _ => z _ _, fun _ => ident _,
        fun _ => zz _ _, fun _ => zi _ _, fun _ => iz _ _⟩

end OMA.Aux_mo_165521

open OMA.S_mo_165521 OMA.Aux_mo_165521

theorem OMA.solution : type_of% @OMA.S_mo_165521.main := by
  refine ⟨?_, fun S => shift S 1, model, fun _ _ _ _ => rfl, true, ?_⟩
  · intro S hd q₀ h q hq F
    obtain ⟨d, bound⟩ := hd
    suffices ∀ n q : Nat, d < q + n → q₀ ≤ q → ∀ G : S.ShU, IsTrivial (S.H q G) from
      this (d+1) q (by omega) hq F
    intro n
    induction n with
    | zero => exact fun q' h' _ => bound q' h'
    | succ n ih =>
      intro r hr hr₀ G x
      obtain ⟨K, φ, inj, _⟩ := shift S q₀ h r hr₀ G
      apply inj
      rw [φ.map_zero]
      exact ih (r+1) (by omega) (by omega) K _
  · intro q _ h
    have bad : true = false := h true
    contradiction
