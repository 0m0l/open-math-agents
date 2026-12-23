import OMAStatements.S_opg_what_are_hyperfuncoids_isomorphic_to
import Mathlib.Logic.Equiv.Fin.Basic

open OMA.S_opg_what_are_hyperfuncoids_isomorphic_to

namespace HyperfuncoidCounterexample

lemma box_mem_gamma {ι : Type} {A : ι → Type} (B : ∀ i, Set (A i)) :
    Set.univ.pi B ∈ Gamma A := by
  refine ⟨1, fun _ => B, ?_⟩
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.mpr ⟨0, hx⟩
  · intro hx
    obtain ⟨_, hx⟩ := Set.mem_iUnion.mp hx
    exact hx

lemma inter_mem_gamma {ι : Type} {A : ι → Type} {S T : Set (∀ i, A i)}
    (hS : S ∈ Gamma A) (hT : T ∈ Gamma A) : S ∩ T ∈ Gamma A := by
  obtain ⟨m, B, rfl⟩ := hS
  obtain ⟨n, C, rfl⟩ := hT
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  refine ⟨m * n, fun k i => B (e.symm k).1 i ∩ C (e.symm k).2 i, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hxC⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxC
    apply Set.mem_iUnion.mpr
    refine ⟨e (j, k), Set.mem_univ_pi.mpr ?_⟩
    intro i
    have hi : x i ∈ B j i ∩ C k i :=
      ⟨Set.mem_univ_pi.mp hj i, Set.mem_univ_pi.mp hk i⟩
    simpa only [Equiv.symm_apply_apply] using hi
  · intro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    refine ⟨Set.mem_iUnion.mpr ⟨(e.symm k).1, Set.mem_univ_pi.mpr ?_⟩,
      Set.mem_iUnion.mpr ⟨(e.symm k).2, Set.mem_univ_pi.mpr ?_⟩⟩
    · exact fun i => (Set.mem_univ_pi.mp hk i).1
    · exact fun i => (Set.mem_univ_pi.mp hk i).2

def zeroSequence : ℕ → Bool := fun _ => false

def zeroPrefix (n : ℕ) : Set (ℕ → Bool) :=
  {x | ∀ i < n, x i = false}

lemma prefix_mem_gamma (n : ℕ) : zeroPrefix n ∈ Gamma (fun _ : ℕ => Bool) := by
  have h : zeroPrefix n = Set.univ.pi (fun i => if i < n then {false} else Set.univ) := by
    ext x
    rw [Set.mem_univ_pi]
    change (∀ i < n, x i = false) ↔ _
    constructor
    · intro hx i
      by_cases hi : i < n
      · simpa [hi] using hx i hi
      · simp [hi]
    · intro hx i hi
      simpa [hi] using hx i
  rw [h]
  exact box_mem_gamma _

lemma singleton_mem_gamma : {zeroSequence} ∈ Gamma (fun _ : ℕ => Bool) := by
  have h : ({zeroSequence} : Set (ℕ → Bool)) =
      Set.univ.pi (fun _ => ({false} : Set Bool)) := by
    ext x
    rw [Set.mem_singleton_iff, Set.mem_univ_pi]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [h]
  exact box_mem_gamma _

lemma univ_mem_gamma : Set.univ ∈ Gamma (fun _ : ℕ => Bool) := by
  have h : Set.univ.pi (fun _ : ℕ => (Set.univ : Set Bool)) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ_pi.mpr fun _ => Set.mem_univ _⟩
  rw [← h]
  exact box_mem_gamma _

def principal : Hyperfuncoid (fun _ : ℕ => Bool) where
  sets := {S | S ∈ Gamma (fun _ : ℕ => Bool) ∧ zeroSequence ∈ S}
  subset_gamma := fun _ h => h.1
  univ_mem := ⟨univ_mem_gamma, Set.mem_univ _⟩
  inter_mem := fun hS hT => ⟨inter_mem_gamma hS.1 hT.1, ⟨hS.2, hT.2⟩⟩
  upward := fun hS hT hST => ⟨hT, hST hS.2⟩

def prefixFilter : Hyperfuncoid (fun _ : ℕ => Bool) where
  sets := {S | S ∈ Gamma (fun _ : ℕ => Bool) ∧ ∃ n, zeroPrefix n ⊆ S}
  subset_gamma := fun _ h => h.1
  univ_mem := ⟨univ_mem_gamma, ⟨0, fun _ _ => Set.mem_univ _⟩⟩
  inter_mem := by
    rintro S T ⟨hS, m, hm⟩ ⟨hT, n, hn⟩
    refine ⟨inter_mem_gamma hS hT, max m n, ?_⟩
    intro x hx
    change ∀ i < max m n, x i = false at hx
    exact ⟨hm (fun i hi => hx i (lt_of_lt_of_le hi (le_max_left m n))),
      hn (fun i hi => hx i (lt_of_lt_of_le hi (le_max_right m n)))⟩
  upward := fun ⟨_, n, hn⟩ hT hST => ⟨hT, n, hn.trans hST⟩

lemma zero_singleton_mem_principal : {zeroSequence} ∈ principal.sets :=
  ⟨singleton_mem_gamma, Set.mem_singleton _⟩

lemma principal_ne_prefixFilter : principal ≠ prefixFilter := by
  intro h
  have hmem : {zeroSequence} ∈ prefixFilter.sets := h ▸ zero_singleton_mem_principal
  obtain ⟨_, n, hn⟩ := hmem
  let x : ℕ → Bool := fun i => if i = n then true else false
  have hx : x ∈ zeroPrefix n := by
    intro i hi
    simp [x, ne_of_lt hi]
  have hx0 : x = zeroSequence := Set.mem_singleton_iff.mp (hn hx)
  have hAtN : x n = zeroSequence n := congrFun hx0 n
  simp [x, zeroSequence] at hAtN

lemma mem_meet_principal (L : ℕ → Set Bool) :
    L ∈ meetFCD principal ↔ zeroSequence ∈ Set.univ.pi L := by
  constructor
  · intro h
    obtain ⟨x, hx, hx0⟩ := h {zeroSequence} zero_singleton_mem_principal
    simpa only [Set.mem_singleton_iff.mp hx0] using hx
  · intro h S hS
    exact ⟨zeroSequence, h, hS.2⟩

lemma mem_meet_prefixFilter (L : ℕ → Set Bool) :
    L ∈ meetFCD prefixFilter ↔ zeroSequence ∈ Set.univ.pi L := by
  constructor
  · intro h
    apply Set.mem_univ_pi.mpr
    intro i
    obtain ⟨x, hx, hp⟩ := h (zeroPrefix (i + 1)) ⟨prefix_mem_gamma _, i + 1, Set.Subset.rfl⟩
    have hxi : x i = false := hp i (Nat.lt_succ_self i)
    simpa only [hxi, zeroSequence] using Set.mem_univ_pi.mp hx i
  · intro h S hS
    obtain ⟨_, n, hn⟩ := hS
    have hz : zeroSequence ∈ zeroPrefix n := fun _ _ => rfl
    exact ⟨zeroSequence, h, hn hz⟩

lemma meet_not_injective : ¬ Function.Injective (meetFCD (A := fun _ : ℕ => Bool)) := by
  intro h
  apply principal_ne_prefixFilter
  apply h
  ext L
  exact (mem_meet_principal L).trans (mem_meet_prefixFilter L).symm

end HyperfuncoidCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_what_are_hyperfuncoids_isomorphic_to.main) := by
  intro h
  rcases h ℕ (fun _ => Bool) with hPre | hStar | hComp
  · exact HyperfuncoidCounterexample.meet_not_injective hPre.1
  · exact HyperfuncoidCounterexample.meet_not_injective hStar.1
  · exact HyperfuncoidCounterexample.meet_not_injective hComp.1
