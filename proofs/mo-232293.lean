import OMAStatements.S_mo_232293
import Mathlib
open OMA.S_mo_232293

private lemma sw {R : Type*} [Ring R] (x y : R) : IsNilpotent (x * y) → IsNilpotent (y * x) := fun ⟨n, h⟩ => ⟨n + 1, by rw [pow_succ', mul_assoc, ← mul_pow_mul, h]; simp⟩
private lemma pm {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n} k (A : Mat R n) : f.mapMatrix (pad k A) = pad k (f.mapMatrix A) := by ext; simp [pad, apply_dite f]
private lemma cm {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {a b : R} (h : Chain a b) : Chain (f a) (f b) := Quot.eqvGen_exact (congrArg (Quot.map f fun a b ⟨x, y, ha, hb⟩ => ⟨f x, f y, by rw [ha, map_mul], by rw [hb, map_mul]⟩) (Quot.eqvGen_sound h))

theorem OMA.solution : type_of% @OMA.S_mo_232293.main :=
  ⟨fun R _ a b h => (Equivalence.eqvGen_iff (r := fun a b : R => IsNilpotent a ↔ IsNilpotent b) ⟨fun _ => .rfl, Iff.symm, Iff.trans⟩).1 (Relation.EqvGen.mono (fun a b ⟨x, y, ha, hb⟩ => by subst ha hb; exact ⟨sw x y, sw y x⟩) _ _ h), @fun R S _ _ f => Quot.map (image f) fun a b ⟨k, ha, hb, h⟩ => ⟨k, ha, hb, by simpa only [image, pm] using cm f.mapMatrix h⟩, fun _ _ _ _ _ _ => rfl, fun R _ a => by induction a using Quot.ind; rfl, fun R S T _ _ _ f g a => by induction a using Quot.ind; rfl⟩
