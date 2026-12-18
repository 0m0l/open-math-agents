import OMAStatements.S_mo_478926
import Mathlib
open OMA.S_mo_478926
theorem OMA.solution : type_of% @OMA.S_mo_478926.main := by
  refine ⟨fun G _ _ _ => ⟨{H | IsOpen (H : Set G)}, ⟨isOpen_univ, fun H h K hk => Subgroup.isOpen_mono hk h, fun H h K k => h.inter k, fun g H h => h.preimage (show Continuous fun x => g * x * g⁻¹ by fun_prop)⟩, fun _ _ _ _ => Iff.rfl⟩, TopologicalSpace.induced (fun n : ℕ => decide (n = 0)) inferInstance, ?_⟩
  let := TopologicalSpace.induced (fun n : ℕ => decide (n = 0)) inferInstance
  have t0 : tr 0 = id := funext fun a => by simp [tr]
  have s0 : trS 0 = id := funext fun s => by simp [trS, t0]
  have o (S : Set ℕ) (h : ∀ n, n ∈ S ↔ n = 0) : IsOpen S := ⟨{true}, trivial, by ext n; simp [h]⟩
  have ev : ⋃₀ ({{0}} ∪ {s | ∃ k : ℤ, s = {2 * k, 2 * k + 2}}) = {a : ℤ | Even a} := by
    ext x; simp only [Set.mem_sUnion, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, rfl | ⟨k, rfl⟩, hx⟩ <;> simp_all; rcases hx with rfl | rfl <;> simp [parity_simps]
    · rintro ⟨k, rfl⟩; exact ⟨_, .inr ⟨k, rfl⟩, by simp [two_mul]⟩
  refine ⟨⟨continuous_induced_rng.2 ((continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp ((continuous_induced_dom.comp continuous_fst).prodMk (continuous_induced_dom.comp continuous_snd)) |>.congr fun p => by simp [Nat.add_eq_zero_iff])⟩, {{0}} ∪ {s | ∃ k : ℤ, s = {2 * k, 2 * k + 2}}, o _ fun n => ⟨fun h => ?_, fun h => by subst h; simp [trF, s0]⟩, fun s hs => o _ fun n => ⟨fun h => ?_, fun h => by subst h; simp [s0]⟩, fun a => o _ fun n => by simp [tr], fun ⟨u, _, hu⟩ => ?_⟩
  · have : trS n {0} ∈ trF n ({{0}} ∪ {s | ∃ k : ℤ, s = {2 * k, 2 * k + 2}}) := ⟨_, .inl rfl, rfl⟩
    rw [h] at this
    rcases this with h1 | ⟨k, hk⟩
    · simpa [trS, tr] using h1
    · have := hk.symm ▸ (show tr n 0 ∈ trS n {0} from ⟨0, rfl, rfl⟩)
      simp [trS, tr, Set.ext_iff] at hk
      have := hk (2 * k); have := hk (2 * k + 2); simp at *; omega
  · rcases hs with rfl | ⟨k, rfl⟩
    · simpa [trS, tr] using h
    · have := h ▸ (show tr n (2 * k + 2) ∈ trS n {2 * k, 2 * k + 2} from ⟨_, .inr rfl, rfl⟩)
      simp [tr] at this; omega
  · have h2 : (2 : ℕ) ∈ {n : ℕ | trS n (⋃₀ ({{0}} ∪ {s | ∃ k : ℤ, s = {2 * k, 2 * k + 2}})) = ⋃₀ ({{0}} ∪ {s | ∃ k : ℤ, s = {2 * k, 2 * k + 2}})} := by
      rw [Set.mem_ofPred_eq, ev]; ext x; simp only [trS, tr, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa [parity_simps] using hy, fun h => ⟨x - 2, by simpa [parity_simps] using h, by push_cast; ring⟩⟩
    rw [← hu] at h2
    have h1 : (1 : ℕ) ∈ (fun n : ℕ => decide (n = 0)) ⁻¹' u := h2
    rw [hu, Set.mem_ofPred_eq, ev] at h1
    have := h1 ▸ (show tr 1 0 ∈ trS 1 {a : ℤ | Even a} from ⟨0, ⟨0, rfl⟩, rfl⟩)
    simp [tr] at this
