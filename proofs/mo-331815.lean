import OMAStatements.S_mo_331815

/- References:
MC From Scratch, Exactly Counting the Number of Lattice Points in an n-Dimensional Sphere, 2019 (problem source). https://mathoverflow.net/questions/331815
-/

open OMA.S_mo_331815
open scoped BigOperators

namespace OMA.Mo331815

lemma mem_radiusCoords (m : ℕ) (a : ℤ) :
    a ∈ radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
  have hs : a.natAbs ≤ m.sqrt ↔ a.natAbs ^ 2 ≤ m := Nat.le_sqrt'
  rw [← hs]
  constructor
  · intro ha
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp ha
    change (i : ℤ) - (m.sqrt : ℤ) = a at heq
    have hi' := Finset.mem_range.mp hi
    omega
  · intro ha
    have hnonneg : 0 ≤ a + (m.sqrt : ℤ) := by omega
    let i := (a + (m.sqrt : ℤ)).toNat
    have hi : (i : ℤ) = a + (m.sqrt : ℤ) := Int.toNat_of_nonneg hnonneg
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · change (i : ℤ) - (m.sqrt : ℤ) = a
      omega

def splitBall (n m : ℕ) :
    latticeBall (n + 1) m ≃
      (Σ a : radiusCoords m, latticeBall n (m - a.val.natAbs ^ 2)) where
  toFun x := by
    have hx := x.property
    rw [Fin.sum_univ_succ] at hx
    refine ⟨⟨x.val 0, (mem_radiusCoords m _).mpr ?_⟩, ⟨Fin.tail x.val, ?_⟩⟩
    · omega
    · change (∑ i : Fin n, (x.val i.succ).natAbs ^ 2) ≤ m - (x.val 0).natAbs ^ 2
      omega
  invFun p := ⟨Fin.cons p.1.val p.2.val, by
    have ha := (mem_radiusCoords m p.1.val).mp p.1.property
    have hx := p.2.property
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    omega⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.val)
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩
    rfl

end OMA.Mo331815

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  classical
  intro n
  induction n with
  | zero =>
    intro m
    let x : latticeBall 0 m := ⟨Fin.elim0, by simp⟩
    have : Subsingleton (latticeBall 0 m) :=
      ⟨fun y z => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    exact ⟨⟨Fintype.ofSubsingleton x⟩, Nat.card_of_subsingleton x⟩
  | succ n ih =>
    intro m
    let (a : radiusCoords m) : Fintype (latticeBall n (m - a.val.natAbs ^ 2)) :=
      (ih _).1.some
    let e := OMA.Mo331815.splitBall n m
    refine ⟨⟨Fintype.ofEquiv _ e.symm⟩, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma, ballCount]
    simp_rw [fun a : radiusCoords m => (ih (m - a.val.natAbs ^ 2)).2]
    exact Finset.sum_coe_sort (radiusCoords m) (fun a : ℤ => ballCount n (m - a.natAbs ^ 2))
