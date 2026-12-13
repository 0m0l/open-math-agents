import OMAStatements.S_oeis_a309810
import Mathlib

-- Problem: oeis-a309810
-- Upstream: https://oeis.org/A309810
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxA309810

def L16 : List (ZMod 16) := [0, 1, 4, 9]
def L9 : List (ZMod 9) := [0, 1, 4, 7]

section
variable {R : Type} [CommRing R]
def e22 (a b c d : R) : R := (a + b + c) - a - d
def e20 (a b c d : R) : R := (a + b + c) - c - d
def e10 (a b c d : R) : R := (a + b + c) - a - e20 a b c d
def e12 (a b c d : R) : R := (a + b + c) - e10 a b c d - d
def e21 (a b c d : R) : R := (a + b + c) - e20 a b c d - e22 a b c d
def sqL (a b c d : R) : List R :=
  [a, b, c, e10 a b c d, d, e12 a b c d, e20 a b c d, e21 a b c d, e22 a b c d]
def Good (L : List R) (a b c d : R) : Prop :=
  b + d + e21 a b c d = a + b + c ∧ c + e12 a b c d + e22 a b c d = a + b + c ∧
  e10 a b c d ∈ L ∧ e12 a b c d ∈ L ∧ e20 a b c d ∈ L ∧ e21 a b c d ∈ L ∧ e22 a b c d ∈ L

instance [DecidableEq R] (L : List R) (a b c d : R) : Decidable (Good L a b c d) := by
  unfold Good; infer_instance

theorem map_sqL {S : Type} [CommRing S] (f : R →+* S) (a b c d : R) :
    (sqL a b c d).map f = sqL (f a) (f b) (f c) (f d) := by
  simp [sqL, e10, e12, e20, e21, e22, map_sub, map_add]

theorem map_good {S : Type} [CommRing S] (f : R →+* S) (L : List S) (a b c d : R)
    (h1 : b + d + e21 a b c d = a + b + c) (h2 : c + e12 a b c d + e22 a b c d = a + b + c)
    (hm : ∀ v ∈ sqL a b c d, f v ∈ L) : Good L (f a) (f b) (f c) (f d) := by
  have hm' : ∀ v ∈ sqL (f a) (f b) (f c) (f d), v ∈ L := by
    rw [← map_sqL]; intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact hm w hw
  refine ⟨?_, ?_, hm' _ (by simp [sqL]), hm' _ (by simp [sqL]), hm' _ (by simp [sqL]),
    hm' _ (by simp [sqL]), hm' _ (by simp [sqL])⟩
  · have := congrArg f h1
    simpa [e21, e20, e22, map_sub, map_add] using this
  · have := congrArg f h2
    simpa [e12, e10, e20, e22, map_sub, map_add] using this
end

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem no_pair : ∀ a ∈ L16, ∀ b ∈ L16, ∀ c ∈ L16, ∀ d ∈ L16, Good L16 a b c d →
    ∀ a' ∈ L9, ∀ b' ∈ L9, ∀ c' ∈ L9, ∀ d' ∈ L9, Good L9 a' b' c' d' →
      ¬ (List.zip (sqL a b c d) (sqL a' b' c' d')).Nodup := by
  decide +kernel

abbrev f16 : ZMod 144 →+* ZMod 16 := ZMod.castHom (by norm_num) (ZMod 16)
abbrev f9 : ZMod 144 →+* ZMod 9 := ZMod.castHom (by norm_num) (ZMod 9)

theorem sq16 : ∀ r : ZMod 16, r * r ∈ L16 := by decide +kernel
theorem sq9 : ∀ r : ZMod 9, r * r ∈ L9 := by decide +kernel
theorem crt0 : ∀ v : ZMod 144, f16 v = 0 → f9 v = 0 → v = 0 := by decide +kernel

theorem crt_inj : Function.Injective (fun v : ZMod 144 => (f16 v, f9 v)) := by
  intro u v h
  simp only [Prod.mk.injEq] at h
  have := crt0 (u - v) (by rw [map_sub, h.1, sub_self]) (by rw [map_sub, h.2, sub_self])
  exact sub_eq_zero.1 this

end OMA.AuxA309810

open OMA.AuxA309810 OMA.S_oeis_a309810 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309810.main := by
  refine ⟨144, by norm_num, by decide, ?_⟩
  rintro ⟨x, s, hinj, hsq, hrow, hcol, hd1, hd2⟩
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have c1 := hcol 1
  have c2 := hcol 2
  have c0 := hcol 0
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2 hd1 hd2
  have h2 : (2 : Fin 3) - 1 = 1 := by decide
  have h0 : (2 : Fin 3) - 0 = 2 := by decide
  have h22 : (2 : Fin 3) - 2 = 0 := by decide
  rw [h2, h0, h22] at hd2
  set a := x (0, 0)
  set b := x (0, 1)
  set c := x (0, 2)
  set d := x (1, 1)
  have q22 : e22 a b c d = x (2, 2) := by unfold e22; linear_combination r0 - hd1
  have q20 : e20 a b c d = x (2, 0) := by unfold e20; linear_combination r0 - hd2
  have q10 : e10 a b c d = x (1, 0) := by unfold e10; rw [q20]; linear_combination r0 - c0
  have q12 : e12 a b c d = x (1, 2) := by unfold e12; rw [q10]; linear_combination r0 - r1
  have q21 : e21 a b c d = x (2, 1) := by unfold e21; rw [q20, q22]; linear_combination r0 - r2
  have g1 : b + d + e21 a b c d = a + b + c := by rw [q21]; linear_combination c1 - r0
  have g2 : c + e12 a b c d + e22 a b c d = a + b + c := by
    rw [q12, q22]; linear_combination c2 - r0
  have hl : sqL a b c d = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1),
      (2, 2)].map x := by
    simp only [sqL, q10, q12, q20, q21, q22, List.map_cons, List.map_nil]; rfl
  have hsqv : ∀ v ∈ sqL a b c d, ∃ r, v = r * r := by
    rw [hl]; intro v hv
    obtain ⟨ij, -, rfl⟩ := List.mem_map.1 hv
    exact hsq ij
  have hnd : (sqL a b c d).Nodup := by
    rw [hl]
    have : [((0 : Fin 3), (0 : Fin 3)), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1),
        (2, 2)].Nodup := by decide
    exact this.map hinj
  have G16 := map_good f16 L16 a b c d g1 g2 (by
    intro v hv; obtain ⟨r, rfl⟩ := hsqv v hv; rw [map_mul]; exact sq16 _)
  have G9 := map_good f9 L9 a b c d g1 g2 (by
    intro v hv; obtain ⟨r, rfl⟩ := hsqv v hv; rw [map_mul]; exact sq9 _)
  have mem16 : ∀ v ∈ sqL a b c d, f16 v ∈ L16 := by
    intro v hv; obtain ⟨r, rfl⟩ := hsqv v hv; rw [map_mul]; exact sq16 _
  have mem9 : ∀ v ∈ sqL a b c d, f9 v ∈ L9 := by
    intro v hv; obtain ⟨r, rfl⟩ := hsqv v hv; rw [map_mul]; exact sq9 _
  apply no_pair _ (mem16 a (by simp [sqL])) _ (mem16 b (by simp [sqL])) _ (mem16 c (by simp [sqL]))
    _ (mem16 d (by simp [sqL])) G16 _ (mem9 a (by simp [sqL])) _ (mem9 b (by simp [sqL]))
    _ (mem9 c (by simp [sqL])) _ (mem9 d (by simp [sqL])) G9
  rw [← map_sqL, ← map_sqL, List.zip_map', ]
  exact hnd.map crt_inj
