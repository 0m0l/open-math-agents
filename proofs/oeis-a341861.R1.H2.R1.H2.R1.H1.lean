import OMAReductions.R_oeis_a341861_R1_H2_R1_H2_R1
import Mathlib

namespace A341861Cert

def ps : List ℕ := [457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem covered : ∀ i : Fin 300, (451 + i.val).Prime → 451 + i.val ∈ ps := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness (p : ℕ) (hp : p ∈ ps) : ∃ k : ℕ, 1 ≤ k ∧ (2*k*p+1).Prime ∧ 2*k*p+1 < p^2 := by
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨15, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by norm_num, by norm_num⟩

theorem proof : OMA.R_oeis_a341861_R1_H2_R1_H2_R1.H1 := by
  intro p hl hu hp _
  have hi : p - 451 < 300 := by omega
  let i : Fin 300 := ⟨p-451, hi⟩
  have he : 451 + i.val = p := by dsimp [i]; omega
  exact witness p (he ▸ covered i (he.symm ▸ hp))

end A341861Cert

theorem OMA.solution : OMA.R_oeis_a341861_R1_H2_R1_H2_R1.H1 := A341861Cert.proof
