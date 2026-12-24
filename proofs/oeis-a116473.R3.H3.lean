import OMAReductions.R_oeis_a116473_R3
import Mathlib
open YoungDiagram Finset

theorem OMA.solution : OMA.R_oeis_a116473_R3.H3 := by
  intro h S T w m U n mass first pos cop hc big
  have eq : h*T + 2*h*U = m*(h*w+S) + S^2 := by
    nlinarith only [congrArg (fun z : ℕ => h*z) first,
      congrArg (fun z : ℕ => z*(h*w+S)) mass]
  have con : 2*h*n + S^2 ≡ h*T [MOD m] := hc
  have prod : 2*h*(n+U) ≡ m*(h*w+S) [MOD m] := by
    apply Nat.ModEq.add_right_cancel' (S^2)
    rw [← eq,show 2*h*(n+U)+S^2 = 2*h*n+S^2+2*h*U by ring]
    exact con.add_right _
  have dvd : m ∣ 2*h*(n+U) := prod.dvd_iff (dvd_refl m) |>.mpr (dvd_mul_right _ _)
  have dn : m ∣ n+U := cop.symm.dvd_of_dvd_mul_left dvd
  obtain ⟨k,hk⟩ := dn
  have le : w+1 ≤ k := Nat.le_of_mul_le_mul_left (by omega : m*(w+1) ≤ m*k) pos
  exact ⟨k-1,by omega,by rw [show k-1+1=k by omega,hk]⟩
