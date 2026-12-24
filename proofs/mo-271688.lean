import OMAStatements.S_mo_271688
import Mathlib.Tactic

open OMA.S_mo_271688

namespace OMA.P_mo_271688

lemma isotropic_x (x y z : Int)
    (h : 2 * x * x - 4 * y * y + y * z + z * y - 4 * z * z = 0) :
    x % 3 = 0 := by
  have hsum : x * x + (y - z) * (y - z) = 3 * (y * y - y * z + z * z) := by
    nlinarith only [h]
  have hmod : (x * x + (y - z) * (y - z)) % 3 = 0 := by
    rw [hsum]
    simp
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod (y - z) (y - z)] at hmod
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have ht : (y - z) % 3 = 0 ∨ (y - z) % 3 = 1 ∨ (y - z) % 3 = 2 := by omega
  rcases hx with hx | hx | hx
  · exact hx
  all_goals
    rcases ht with ht | ht | ht <;> norm_num [hx, ht] at hmod

end OMA.P_mo_271688

theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  intro Curve Surface K3 Mark jac km marked theta realize polarization compare
  obtain ⟨m, A, hm⟩ :=
    realize l3Lattice 2 1 2 (by norm_num) (by norm_num)
      (by intro u v; simp [l3Lattice, block, Int.mul_assoc])
      l3Embed l3Retract
      (by
        rintro ⟨x, y, z⟩ ⟨a, b, c⟩
        simp [addL, addU, l3Embed] <;> ring <;> simp)
      (by intros; rfl)
      (by rintro ⟨x, y, z⟩; rfl)
      (by
        intro u v
        simp [u3Lattice, l3Lattice, l3Embed]
        ring)
  obtain ⟨C, hC, hθC⟩ :=
    polarization m A l3Lattice hm polV1
      (by norm_num [l3Lattice, polV1]) (by norm_num [l3Lattice, polV1]) (by
        rintro ⟨x, y, z⟩ _
        simp [l3Lattice, polV1]
        omega)
  obtain ⟨D, hD, hθD⟩ :=
    polarization m A l3Lattice hm polV2
      (by norm_num [l3Lattice, polV1, polV2]) (by norm_num [l3Lattice, polV2]) (by
        rintro ⟨x, y, z⟩ he hp
        have hx := OMA.P_mo_271688.isotropic_x x y z he
        change 2 * 2 * x - 4 * 1 * y + 1 * z + 1 * y - 4 * 1 * z = 1 at hp
        omega)
  refine ⟨C, D, ?_, hC.trans hD.symm, congrArg km (hC.trans hD.symm)⟩
  rintro rfl
  obtain ⟨g, hg⟩ := compare m A l3Lattice hm C polV1 polV2 hθC hθD
  let e : L3Vec := ⟨1, 1, 0⟩
  have hp := g.map_pair polV1 (g.invFun e)
  rw [hg, g.right_inv e] at hp
  have he : l3Lattice.pair polV2 e = 1 := by norm_num [e, l3Lattice, polV2]
  rw [he] at hp
  simp [l3Lattice, polV1] at hp
  omega
