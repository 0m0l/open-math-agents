import OMAStatements.S_mo_262667
import Mathlib

namespace OMA.P_mo_262667
open OMA.S_mo_262667

theorem part1 {A : Type*} [AddCommGroup A] (p : ℕ)
    (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (τ : ∀ n, H (n + 1) →+ H n) (κ : ∀ n, A →+ H n)
    (hp : 2 ≤ p) (hA : HasTorsionFreeCoords A) (hK : IsKummerSystem p H τ κ)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) : ∃ n : ℕ, m • κ n x ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨f, hf⟩ := hA x hx
  have hne : m * f x ≠ 0 := mul_ne_zero hm hf
  have hd : ∀ n : ℕ, ((p ^ n : ℕ) : ℤ) ∣ m * f x := by
    intro n
    have h0 : κ n (m • x) = 0 := by rw [map_zsmul]; exact hc n
    obtain ⟨b, hb⟩ := (hK.1 n (m • x)).1 h0
    refine ⟨f b, ?_⟩
    have := congrArg f hb
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at this
    exact this.symm
  set N := (m * f x).natAbs
  have h1 := Int.natAbs_dvd_natAbs.2 (hd N)
  rw [Int.natAbs_natCast] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hne) h1
  have h3 : N < p ^ N := Nat.lt_pow_self (by omega)
  omega

end OMA.P_mo_262667

open OMA.S_mo_262667 OMA.P_mo_262667 in
/-- Apply a Z-valued functional: m f(x) is divisible by every p^n, impossible; part 2 feeds m*kappa x into the torsion hypothesis; ZMod(p^n) with zero psi is the counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ p H _ τ κ hp hA hK x hx m hm
    exact part1 p H τ κ hp hA hK x hx m hm
  · intro A _ p H G _ _ τ σ κ ψ hp hA hK hcomp htor x hx m hm
    by_contra hc
    push Not at hc
    obtain ⟨k, hk, hkc⟩ := htor (fun n => m • κ n x)
      (fun n => by rw [map_zsmul, hK.2]) (fun n => by rw [map_zsmul]; exact hc n)
    obtain ⟨n, hn⟩ := part1 p H τ κ hp hA hK x hx (k * m) (mul_ne_zero hk hm)
    apply hn
    rw [mul_smul]; exact hkc n
  · intro p hp
    have hK : IsKummerSystem p (fun n => ZMod (p ^ n))
        (fun n => (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom)
        (fun n => Int.castAddHom (ZMod (p ^ n))) := by
      refine ⟨fun n a => ?_, fun n a => ?_⟩
      · simp only [smul_eq_mul]
        rw [show (Int.castAddHom (ZMod (p ^ n))) a = (a : ZMod (p ^ n)) from rfl, ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b, hb.symm⟩
        · rintro ⟨b, hb⟩; exact ⟨b, hb.symm⟩
      · simp
    have hA : HasTorsionFreeCoords ℤ := fun x hx => ⟨AddMonoidHom.id ℤ, by
      have := hx 1 one_ne_zero; simpa using this⟩
    have hx : IsNonTorsion (1 : ℤ) := fun m hm => by simpa using hm
    refine ⟨ℤ, inferInstance, 1, fun n => ZMod (p ^ n), fun _ => PUnit, inferInstance,
      inferInstance, _, fun _ => 0, _, fun _ => 0, hA, hx, hK, fun n h => rfl,
      fun m hm => part1 p _ _ _ hp hA hK 1 hx m hm, fun n => rfl⟩
