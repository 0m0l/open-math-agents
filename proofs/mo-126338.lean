import OMAStatements.S_mo_126338

open OMA.S_mo_126338

theorem OMA.solution : type_of% @OMA.S_mo_126338.main := by
  intro X M_seq h_closed ⟨s, hs⟩ A hA
  refine ⟨fun n _ => s n, fun a hplay => ?_⟩
  have hM : play a (fun n _ => s n) ∈ M_seq := hA hplay
  have hodd : (fun n => play a (fun k _ => s k) (2 * n + 1)) ∈ M_seq := h_closed _ hM
  have heq : (fun n => play a (fun k _ => s k) (2 * n + 1)) = s := by
    funext n
    simp [play]
    congr 1
    omega
  rw [heq] at hodd
  exact hs hodd
