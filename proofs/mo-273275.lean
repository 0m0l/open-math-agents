import OMAStatements.S_mo_273275
import Mathlib

-- Problem: mo-273275. Counterexample: V = W = finitely supported rational sequences, F_k the
-- sequences vanishing below k, E_k multiples of the k-th unit sequence, phi = id - shift.
-- phi is the identity on graded pieces, but the coordinate sum of phi(f) is 0, so phi is not onto.

namespace MO273275

abbrev V := ℕ →₀ ℚ

noncomputable def F (k : ℕ) : Submodule ℚ V := Finsupp.supported ℚ ℚ (Set.Ici k)

noncomputable def E (k : ℕ) : Submodule ℚ V := LinearMap.range (Finsupp.lsingle k)

theorem mem_F {k : ℕ} {f : V} : f ∈ F k ↔ ∀ i < k, f i = 0 := by
  simp [F, Finsupp.mem_supported']

noncomputable def S : V →ₗ[ℚ] V := Finsupp.lmapDomain ℚ ℚ Nat.succ

noncomputable def φ : V →ₗ[ℚ] V := LinearMap.id - S

noncomputable def L : V →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun _ => 1

theorem phi_zero (f : V) : φ f 0 = f 0 := by
  simp [φ, S, Finsupp.mapDomain_of_notMem_range]

theorem phi_succ (f : V) (i : ℕ) : φ f (i + 1) = f (i + 1) - f i := by
  simp [φ, S, Finsupp.mapDomain_apply Nat.succ_injective]

theorem F_zero : F 0 = ⊤ := by simp [F]

theorem F_anti : Antitone F := fun _ _ h => Finsupp.supported_mono (Set.Ici_subset_Ici.2 h)

theorem E_le (k : ℕ) : E k ≤ F k := by
  rintro _ ⟨a, rfl⟩
  exact mem_F.2 fun i hi => by simp [hi.ne']

theorem E_sup (k : ℕ) : E k ⊔ F (k + 1) = F k :=
  le_antisymm (sup_le (E_le k) (F_anti k.le_succ)) fun f hf => Submodule.mem_sup.2
    ⟨_, ⟨f k, rfl⟩, _, mem_F.2 fun i hi => by
      rw [mem_F] at hf; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · simp
      · simp [hf _ h, h.ne'], add_sub_cancel _ _⟩

theorem E_disj (k : ℕ) : Disjoint (E k) (F (k + 1)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨a, rfl⟩ h
  simpa using mem_F.1 h k

theorem E_internal : DirectSum.IsInternal E :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_range_lsingle _ _ _, Finsupp.iSup_lsingle_range⟩

theorem pres (k : ℕ) (v : V) (hv : v ∈ F k) : φ v ∈ F k := by
  rw [mem_F] at hv ⊢
  rintro (_ | j) hi
  · rw [phi_zero, hv 0 hi]
  · rw [phi_succ, hv _ hi, hv j (by omega), sub_zero]

theorem strict (k : ℕ) (v : V) (hv : v ∈ F k) (h : φ v ∈ F (k + 1)) : v ∈ F (k + 1) := by
  rw [mem_F] at hv h ⊢
  rintro (_ | j) hi
  · simpa [phi_zero] using h 0 hi
  · rcases Nat.lt_or_ge (j + 1) k with h' | h'
    · exact hv _ h'
    · simpa [phi_succ, hv j (by omega)] using h _ hi

theorem approx (k : ℕ) (w : V) (hw : w ∈ F k) : ∃ v ∈ F k, w - φ v ∈ F (k + 1) := by
  rw [mem_F] at hw
  refine ⟨Finsupp.single k (w k), mem_F.2 fun i hi => by simp [hi.ne'], mem_F.2 ?_⟩
  rintro (_ | j) hi
  · rcases k with _ | k <;> simp [phi_zero, hw 0]
  · rw [Finsupp.sub_apply, phi_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · simp [← h]
    · simp [Finsupp.single_apply, hw _ h, h.ne']; omega

theorem L_phi (f : V) : L (φ f) = 0 := by
  simp [φ, L, S, Finsupp.linearCombination_mapDomain, Function.comp_def]

end MO273275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273275.main) := by
  intro h
  open MO273275 in
  have hE : ∃ E : ℕ → Submodule ℚ V, (∀ k, E k ≤ F k ∧ E k ⊔ F (k + 1) = F k ∧
      Disjoint (E k) (F (k + 1))) ∧ DirectSum.IsInternal E :=
    ⟨E, fun k => ⟨E_le k, E_sup k, E_disj k⟩, E_internal⟩
  open MO273275 in
  obtain ⟨f, hf⟩ := (h ℚ V V F F F_zero F_anti F_zero F_anti hE hE φ pres strict approx).2
    (Finsupp.single 0 1)
  simpa [hf, MO273275.L] using MO273275.L_phi f
