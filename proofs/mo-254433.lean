import OMAStatements.S_mo_254433
import Mathlib

namespace OMA.P_mo_254433
open OMA.S_mo_254433

lemma nsmul_add' {G : GaloisGroup} (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a + b) x = M.add (nsmul M a x) (nsmul M b x) := by
  induction b with
  | zero => simp only [Nat.add_zero, nsmul]; rw [M.add_comm, M.zero_add]
  | succ b ih => rw [← Nat.add_assoc, nsmul, nsmul, ih, M.add_assoc]

lemma nsmul_mul' {G : GaloisGroup} (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a * b) x = nsmul M a (nsmul M b x) := by
  induction a with
  | zero => simp [nsmul]
  | succ a ih => rw [Nat.succ_mul, nsmul_add', ih, nsmul]

lemma tate_nsmul {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) (k n : Nat)
    (x : (tateModule A).Carrier) :
    (nsmul (tateModule A) k x).1 n = nsmul (A.level n) k (x.1 n) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsmul]; rw [← ih]; rfl

lemma torsion_p {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (x : (tateModule A).Carrier) (h : nsmul (tateModule A) p x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  apply Subtype.ext
  funext n
  apply (A.incl_inj n)
  show (A.incl n).toFun (x.1 n) = (A.incl n).toFun (A.level n).zero
  rw [(A.incl n).map_zero, ← x.2 n, A.incl_proj, ← tate_nsmul, h]
  rfl

end OMA.P_mo_254433

open OMA.S_mo_254433 OMA.P_mo_254433 in
/-- Functoriality is definitional; isomorphisms transfer levelwise; p-torsion vanishes since
incl_n(x_n) = incl_n(proj_n x_{n+1}) = (p x)_{n+1} and incl is injective, then induct on m;
evaluation kills p^n by killed_by_pow. -/
theorem OMA.solution : type_of% @OMA.S_mo_254433.main := by
  refine ⟨fun G p A => rfl, fun G p A B C ψ φ => rfl, ?_, ?_, ?_⟩
  · intro G p A B e
    exact ⟨⟨tateMap e.toHom, tateMap e.invHom,
      fun x => Subtype.ext (funext fun n => e.left_inv n _),
      fun y => Subtype.ext (funext fun n => e.right_inv n _)⟩, rfl, rfl⟩
  · intro G p A m
    induction m with
    | zero =>
      intro x h
      simpa [nsmul, (tateModule A).zero_add] using h
    | succ m ih =>
      intro x h
      rw [pow_succ, nsmul_mul'] at h
      exact torsion_p A x (ih _ h)
  · intro G p A B φ n x
    refine ⟨?_, rfl⟩
    show (nsmul (tateModule A) (p ^ n) x).1 n = _
    rw [tate_nsmul]
    exact A.killed_by_pow n _
