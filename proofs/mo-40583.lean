import OMAStatements.S_mo_40583
import Mathlib

namespace OMA.W207

theorem sol_eq {d k : ℕ} (e : Fin k ≃ OMA.S_mo_40583.Cell d) (n N₁ N₂ : ℕ) :
    OMA.S_mo_40583.Sol d n N₁ N₂ = (fun β : Fin k → ℕ => β ∘ e.symm) ''
      ↑((Finset.Nat.antidiagonalTuple k n).filter (fun β =>
        ∑ i, (e i).val.1.val * β i = N₁ ∧ ∑ i, (e i).val.2.val * β i = N₂)) := by
  ext α
  simp only [OMA.S_mo_40583.Sol, Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter,
    Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨α ∘ e, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← h3]; exact Equiv.sum_comp e α
    · rw [← h1]; exact Equiv.sum_comp e (fun c => c.val.1.val * α c)
    · rw [← h2]; exact Equiv.sum_comp e (fun c => c.val.2.val * α c)
    · funext c; simp
  · rintro ⟨β, ⟨h3, h1, h2⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1, ← Equiv.sum_comp e]; simp
    · rw [← h2, ← Equiv.sum_comp e]; simp
    · rw [← h3, ← Equiv.sum_comp e]; simp

theorem omega_eq {d k : ℕ} (e : Fin k ≃ OMA.S_mo_40583.Cell d) (n N₁ N₂ : ℕ) :
    OMA.S_mo_40583.omega d n N₁ N₂ = ((Finset.Nat.antidiagonalTuple k n).filter (fun β =>
        ∑ i, (e i).val.1.val * β i = N₁ ∧ ∑ i, (e i).val.2.val * β i = N₂)).card := by
  rw [OMA.S_mo_40583.omega, sol_eq e, Set.ncard_image_of_injective, Set.ncard_coe_finset]
  intro β β' h
  funext i
  have := congrFun h (e i)
  simpa using this

def f2 : Fin 6 → OMA.S_mo_40583.Cell 2 :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
    ⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩]

def f3 : Fin 10 → OMA.S_mo_40583.Cell 3 :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩,
    ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(3, 0), by decide⟩]

theorem f2_bij : Function.Bijective f2 := by decide
theorem f3_bij : Function.Bijective f3 := by decide

end OMA.W207

theorem OMA.solution : type_of% @OMA.S_mo_40583.main := by
  intro h
  have := h 2 3 2 2
  rw [OMA.W207.omega_eq (Equiv.ofBijective _ OMA.W207.f2_bij),
    OMA.W207.omega_eq (Equiv.ofBijective _ OMA.W207.f3_bij)] at this
  simp only [Equiv.ofBijective_apply] at this
  revert this
  decide +kernel
