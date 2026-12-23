import OMAStatements.S_mo_374940
import Mathlib
namespace OMA.S_mo_374940
open CategoryTheory Set Filter Topology

abbrev Xs (n : ℕ) : Type := Set.Ici (n : ℕ∞)

theorem ici_open (n : ℕ) : IsOpen (Set.Ici (n : ℕ∞)) := by
  rcases n with _ | k
  · simp
  · have : Set.Ici ((k + 1 : ℕ) : ℕ∞) = Set.Ioi (k : ℕ∞) := by
      ext x
      simp only [mem_Ici, mem_Ioi]
      push_cast
      exact Order.add_one_le_iff_of_not_isMax (by simp)
    rw [this]; exact isOpen_Ioi

instance cpt (n : ℕ) : CompactSpace (Xs n) :=
  isCompact_iff_compactSpace.mp isClosed_Ici.isCompact

def ff {i j : ℕ} (h : i ≤ j) (x : Xs j) : Xs i :=
  ⟨x.1, show (i : ℕ∞) ≤ x.1 from le_trans (by exact_mod_cast h) x.2⟩

theorem ff_open (i j : ℕ) (h : i ≤ j) : IsOpenMap (ff h) := by
  intro V hV
  have e : ff h '' V = (Subtype.val : Xs i → ℕ∞) ⁻¹' ((Subtype.val : Xs j → ℕ∞) '' V) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext hxy⟩
  rw [e]
  exact ((ici_open j).isOpenMap_subtype_val V hV).preimage continuous_subtype_val

theorem top_not_open : ¬ IsOpen ({⊤} : Set ℕ∞) := by
  intro h
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (h.mem_nhds rfl) ⟨0, by simp⟩
  lift l to ℕ using hl.ne
  have : ((l + 1 : ℕ) : ℕ∞) ∈ Set.Ioc (l : ℕ∞) ⊤ := ⟨by exact_mod_cast Nat.lt_succ_self l, le_top⟩
  have := hsub this
  simp at this

end OMA.S_mo_374940

open CategoryTheory Set OMA.S_mo_374940 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374940.main) := by
  intro H
  have := @H ℕ _ _ _ Xs (fun _ => inferInstance) cpt (fun _ => inferInstance)
    (fun {i j} h x => ff h x) (fun i => rfl) (fun i j k hij hjk => rfl)
    (fun i j hij => by unfold ff; exact Continuous.subtype_mk continuous_subtype_val _)
    ff_open (fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)) (fun _ _ _ _ => rfl) ⊤ 0
  set L := {x : ∀ i, Xs i // ∀ i j (hij : i ≤ j), ff hij (x j) = x i}
  have himg : (fun (x : L) => x.val 0) '' (⊤ : TopologicalSpace.Opens L).1 = {⟨⊤, Set.mem_Ici.2 le_top⟩} := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      simp only [mem_singleton_iff]
      apply Subtype.ext
      show (x.val 0).1 = ⊤
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have h1 := congrArg Subtype.val (x.2 0 m (Nat.zero_le m))
      have h2 := (x.val m).2
      unfold ff at h1
      simp only at h1
      rw [← h1]
      exact h2
    · rintro rfl
      exact ⟨⟨fun i => ⟨⊤, Set.mem_Ici.2 le_top⟩, fun i j hij => rfl⟩, trivial, rfl⟩
  rw [himg] at this
  have h2 := (ici_open 0).isOpenMap_subtype_val _ this
  have h3 : (Subtype.val : Xs 0 → ℕ∞) '' {⟨⊤, Set.mem_Ici.2 le_top⟩} = {⊤} := by simp
  rw [h3] at h2
  exact top_not_open h2
