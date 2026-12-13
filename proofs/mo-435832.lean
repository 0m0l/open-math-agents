import OMAStatements.S_mo_435832
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

open OMA.S_mo_435832

namespace OMA.P_mo_435832

def cylinder (s : List ℕ) : Set (ℕ → ℕ) :=
  (↑(Finset.range s.length) : Set ℕ).pi fun i => {s.getD i 0}

theorem mem_cylinder {s : List ℕ} {f : ℕ → ℕ} :
    f ∈ cylinder s ↔ ∀ i < s.length, f i = s.getD i 0 := by
  simp [cylinder, Set.mem_pi]

theorem extend {N : Set (ℕ → ℕ)} (hN : interior (closure N) = ∅) (s : List ℕ) :
    ∃ t : {l : List ℕ // l ≠ []}, cylinder (s ++ t.val) ⊆ (closure N)ᶜ := by
  classical
  have ho : IsOpen (cylinder s) :=
    isOpen_set_pi (Finset.range s.length).finite_toSet fun i _ => isOpen_discrete _
  have hn : (cylinder s).Nonempty := ⟨fun i => s.getD i 0, mem_cylinder.mpr fun _ _ => rfl⟩
  obtain ⟨f, hfs, hf⟩ :=
    (interior_eq_empty_iff_dense_compl.mp hN).inter_open_nonempty _ ho hn
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp isClosed_closure.isOpen_compl f hf
  let t : List ℕ := List.ofFn (n := I.sup id + 1) fun j => f (s.length + j.val)
  have ht : t.length = I.sup id + 1 := by simp [t]
  refine ⟨⟨t, List.length_pos_iff_ne_nil.mp (by omega)⟩, ?_⟩
  intro g hg
  apply hsub
  intro i hi
  have hI : i ≤ I.sup id := Finset.le_sup (f := id) hi
  have hgi := mem_cylinder.mp hg i (by simp only [List.length_append, ht]; omega)
  have heq : g i = f i := by
    by_cases h : i < s.length
    · rw [hgi, List.getD_append _ _ _ _ h, mem_cylinder.mp hfs i h]
    · have hle : s.length ≤ i := by omega
      have hj : i - s.length < t.length := by omega
      rw [hgi, List.getD_append_right _ _ _ _ hle, List.getD_eq_getElem t 0 hj]
      simp only [t, List.getElem_ofFn, Nat.add_sub_of_le hle]
  rw [heq]
  exact (hu i hi).2

variable (p : ℕ → {l : List ℕ // l ≠ []})
  (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []})

theorem prefix_grows (n : ℕ) :
    (playPrefix p σ n).length + 1 ≤ (playPrefix p σ (n + 1)).length := by
  have hp := List.length_pos_iff_ne_nil.mpr (p n).property
  simp only [playPrefix, List.length_append]
  omega

theorem prefix_length_mono : Monotone (fun n => (playPrefix p σ n).length) :=
  monotone_nat_of_le_succ fun n => (Nat.le_succ _).trans (prefix_grows p σ n)

theorem prefix_length (n : ℕ) : n ≤ (playPrefix p σ n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (Nat.succ_le_succ ih).trans (prefix_grows p σ n)

theorem prefix_getD {a b k : ℕ} (hab : a ≤ b) (hk : k < (playPrefix p σ a).length) :
    (playPrefix p σ b).getD k 0 = (playPrefix p σ a).getD k 0 := by
  induction hab with
  | refl => rfl
  | @step b hab ih =>
    have hb : k < (playPrefix p σ b).length := lt_of_lt_of_le hk (prefix_length_mono p σ hab)
    have hb' : k < (playPrefix p σ b ++ (p b).val).length := by
      simp only [List.length_append]
      omega
    rw [playPrefix, List.getD_append _ _ _ _ hb', List.getD_append _ _ _ _ hb, ih]

theorem outcome_mem (n : ℕ) : playOutcome p σ ∈ cylinder (playPrefix p σ n) := by
  apply mem_cylinder.mpr
  intro k hk
  have hk' : k < (playPrefix p σ (k + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self k) (prefix_length p σ (k + 1))
  exact (prefix_getD p σ (le_max_left (k + 1) n) hk').symm.trans
    (prefix_getD p σ (le_max_right (k + 1) n) hk)

end OMA.P_mo_435832

open OMA.P_mo_435832

theorem OMA.solution : type_of% @OMA.S_mo_435832.main := by
  classical
  rintro A ⟨N, hN, hA⟩
  let σ := fun n s => (extend (hN n) s).choose
  refine ⟨σ, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hA hp)
  have havoid := (extend (hN n) (playPrefix p σ n ++ (p n).val)).choose_spec
  exact (havoid (outcome_mem p σ (n + 1))) (subset_closure hn)
