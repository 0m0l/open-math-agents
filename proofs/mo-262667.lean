import OMAStatements.S_mo_262667
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.PUnit

open OMA.S_mo_262667

namespace OMA.P_mo_262667

theorem part1 {A : Type*} [AddCommGroup A] (p : ℕ)
    (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (τ : ∀ n, H (n + 1) →+ H n) (κ : ∀ n, A →+ H n)
    (hp : 2 ≤ p) (hA : HasTorsionFreeCoords A) (hK : IsKummerSystem p H τ κ)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) : ∃ n : ℕ, m • κ n x ≠ 0 := by
  by_contra h
  push_neg at h
  have hmx : IsNonTorsion (m • x) := fun k hk => by
    rw [smul_smul]; exact hx _ (mul_ne_zero hk hm)
  obtain ⟨f, hf⟩ := hA _ hmx
  have hN := h (f (m • x)).natAbs
  rw [← map_zsmul] at hN
  obtain ⟨b, hb⟩ := (hK.1 _ _).1 hN
  have hdvd : (((p ^ (f (m • x)).natAbs : ℕ)) : ℤ) ∣ f (m • x) :=
    ⟨f b, by rw [← smul_eq_mul, ← map_zsmul, hb]⟩
  have h2 := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_natCast] at h2
  have hpos : 0 < (f (m • x)).natAbs := Int.natAbs_pos.mpr hf
  have h3 := Nat.le_of_dvd hpos h2
  have h4 : (f (m • x)).natAbs < p ^ (f (m • x)).natAbs := Nat.lt_pow_self (by omega)
  omega

end OMA.P_mo_262667

open OMA.P_mo_262667 in
theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ p H _ τ κ hp hA hK x hx m hm
    exact part1 p H τ κ hp hA hK x hx m hm
  · intro A _ p H G _ _ τ σ κ ψ hp hA hK hcomp hlim x hx m hm
    by_contra h
    push_neg at h
    obtain ⟨k, hk, hkc⟩ := hlim (fun n => κ n (m • x)) (fun n => hK.2 n _)
      (fun n => by simp only [map_zsmul]; exact h n)
    obtain ⟨n, hn⟩ := part1 p H τ κ hp hA hK x hx (k * m) (mul_ne_zero hk hm)
    apply hn
    rw [mul_zsmul, ← map_zsmul]
    exact hkc n
  · intro p hp
    have hTF : HasTorsionFreeCoords ℤ := fun x hx =>
      ⟨AddMonoidHom.id ℤ, by simpa using hx 1 one_ne_zero⟩
    have hNT : IsNonTorsion (1 : ℤ) := fun m hm => by simpa using hm
    have hK : IsKummerSystem p (fun n => ZMod (p ^ n))
        (fun n => (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom)
        (fun n => Int.castAddHom (ZMod (p ^ n))) := by
      refine ⟨fun n a => ?_, fun n a => ?_⟩
      · show ((a : ZMod (p ^ n)) = 0) ↔ _
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨c, hc⟩
          exact ⟨c, by rw [hc, smul_eq_mul]⟩
        · rintro ⟨c, hc⟩
          exact ⟨c, by rw [← hc, smul_eq_mul]⟩
      · exact map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) a
    refine ⟨ℤ, inferInstance, 1, fun n => ZMod (p ^ n), fun _ => Unit,
      fun n => inferInstance, fun _ => (inferInstance : AddCommGroup Unit),
      fun n => (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom,
      fun _ => 0, fun n => Int.castAddHom (ZMod (p ^ n)), fun _ => 0,
      hTF, hNT, hK, fun _ _ => Subsingleton.elim _ _, ?_, fun _ => Subsingleton.elim _ _⟩
    exact fun m hm => part1 p (fun n => ZMod (p ^ n)) _ _ hp hTF hK 1 hNT m hm
