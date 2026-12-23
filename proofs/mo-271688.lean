import OMAStatements.S_mo_271688
import Mathlib

namespace OMA.MO271688

open OMA.S_mo_271688

open OMA.S_mo_271688

open OMA.S_mo_271688
theorem main' : 
    ∀ {Curve Surface K3 Mark : Type}
      (jac : Curve → Surface) (km : Surface → K3)
      (marked : Mark → Surface → IntLattice L3Vec → Prop)
      (theta : Mark → Curve → L3Vec → Prop),
    (∀ (L : IntLattice L3Vec) (a b c : Int), 0 < a → b*b < 4*a*c →
      (∀ u v, L.pair u v = (block a b c).pair u v) →
      ∀ (f : L3Vec → U3Vec) (r : U3Vec → L3Vec),
      (∀ u v, f (addL u v) = addU (f u) (f v)) →
      (∀ u v, r (addU u v) = addL (r u) (r v)) →
      (∀ u, r (f u) = u) →
      (∀ u v, u3Lattice.pair (f u) (f v) = L.pair u v) →
      ∃ m A, marked m A L) →
    (∀ m A L, marked m A L → ∀ v, 0 < L.pair polV1 v → L.pair v v = 2 →
      (∀ e, L.pair e e = 0 → L.pair v e ≠ 1) →
      ∃ C, jac C = A ∧ theta m C v) →
    (∀ m A L, marked m A L → ∀ C u v, theta m C u → theta m C v →
      ∃ g : LatticeIso L L, g.toFun u = v) →
    ∃ C D, C ≠ D ∧ jac C = jac D ∧ km (jac C) = km (jac D)
    := by
  intro Curve Surface K3 Mark jac km marked theta h1 h2 h3
  have hblk : ∀ u v : L3Vec, l3Lattice.pair u v = (block 2 1 2).pair u v := by
    intro u v
    show 2 * u.x * v.x - 4 * u.y * v.y + u.y * v.z + u.z * v.y - 4 * u.z * v.z = 2 * u.x * v.x - (2*2) * u.y * v.y + 1*(u.y * v.z) + 1*(u.z * v.y) - (2*2) * u.z * v.z
    ring
  have hf : ∀ u v : L3Vec, l3Embed (addL u v) = addU (l3Embed u) (l3Embed v) := by
    intro u v
    show (⟨u.x+v.x, u.x+v.x, u.y+v.y, -2*(u.y+v.y)+(u.z+v.z), u.z+v.z, -2*(u.z+v.z)⟩ : U3Vec) = ⟨u.x+v.x, u.x+v.x, u.y+v.y, (-2*u.y+u.z)+(-2*v.y+v.z), u.z+v.z, -2*u.z+(-2*v.z)⟩
    rw [show -2*(u.y+v.y)+(u.z+v.z) = (-2*u.y+u.z)+(-2*v.y+v.z) by ring, show -2*(u.z+v.z) = -2*u.z+(-2*v.z) by ring]
  have hpair : ∀ u v : L3Vec, u3Lattice.pair (l3Embed u) (l3Embed v) = l3Lattice.pair u v := by
    intro u v
    show (u.x * v.x + u.x * v.x) + (u.y * (-2 * v.y + v.z) + (-2 * u.y + u.z) * v.y) + (u.z * (-2 * v.z) + (-2 * u.z) * v.z) = 2 * u.x * v.x - 4 * u.y * v.y + u.y * v.z + u.z * v.y - 4 * u.z * v.z
    ring
  obtain ⟨m, A, hm⟩ := h1 l3Lattice 2 1 2 (by decide) (by decide) hblk l3Embed l3Retract hf (fun _ _ => rfl) (fun _ => rfl) hpair
  have hmod : ∀ s p : ZMod 5, 23 * s * s - 6 * s - 1 ≠ 80 * p := by decide
  have irr1 : ∀ e : L3Vec, l3Lattice.pair e e = 0 → l3Lattice.pair polV1 e ≠ 1 := by
    intro e _ h
    have h' : 2 * 1 * e.x - 4 * 0 * e.y + 0 * e.z + 0 * e.y - 4 * 0 * e.z = 1 := h
    omega
  have irr2 : ∀ e : L3Vec, l3Lattice.pair e e = 0 → l3Lattice.pair polV2 e ≠ 1 := by
    intro e h0 h
    have h0' : 2 * e.x * e.x - 4 * e.y * e.y + e.y * e.z + e.z * e.y - 4 * e.z * e.z = 0 := h0
    have h' : 2 * 2 * e.x - 4 * 1 * e.y + 1 * e.z + 1 * e.y - 4 * 1 * e.z = 1 := h
    have key : 23 * (e.y + e.z) * (e.y + e.z) - 6 * (e.y + e.z) - 1 = 80 * (e.y * e.z) := by linear_combination (-8) * h0' + (4 * e.x + 3 * (e.y + e.z) + 1) * h'
    have hc : ((23 * (e.y + e.z) * (e.y + e.z) - 6 * (e.y + e.z) - 1 : Int) : ZMod 5) = ((80 * (e.y * e.z) : Int) : ZMod 5) := congrArg _ key
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one] at hc
    exact hmod _ _ hc
  obtain ⟨C, hC, hθC⟩ := h2 m A l3Lattice hm polV1 (by decide) (by decide) irr1
  obtain ⟨D, hD, hθD⟩ := h2 m A l3Lattice hm polV2 (by decide) (by decide) irr2
  refine ⟨C, D, ?_, hC.trans hD.symm, by rw [hC, hD]⟩
  intro hCD
  subst hCD
  obtain ⟨gI, hg⟩ := h3 m A l3Lattice hm C polV1 polV2 hθC hθD
  have hp := gI.map_pair polV1 (gI.invFun ⟨0, 1, 0⟩)
  rw [hg, gI.right_inv] at hp
  generalize gI.invFun ⟨0, 1, 0⟩ = w at hp
  have hp' : (2 * 2 * 0 - 4 * 1 * 1 + 1 * 0 + 1 * 1 - 4 * 1 * 0 : Int) = 2 * 1 * w.x - 4 * 0 * w.y + 0 * w.z + 0 * w.y - 4 * 0 * w.z := hp
  omega

end OMA.MO271688

theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  exact OMA.MO271688.main'
