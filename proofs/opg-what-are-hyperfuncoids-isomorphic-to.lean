import OMAStatements.S_opg_what_are_hyperfuncoids_isomorphic_to
import Mathlib.Data.Set.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

open OMA.S_opg_what_are_hyperfuncoids_isomorphic_to

namespace OMA.P_opg_what_are_hyperfuncoids_isomorphic_to

abbrev G := Gamma (fun _ : ℕ => ℕ)

lemma box_mem (B : ℕ → Set ℕ) : Set.univ.pi B ∈ G := by
  refine ⟨1, fun _ => B, ?_⟩
  ext x
  simp

lemma univ_mem_G : Set.univ ∈ G := by
  simpa only [Set.pi_univ] using box_mem (fun _ => Set.univ)

lemma inter_mem_G {S T : Set (ℕ → ℕ)} (hs : S ∈ G) (ht : T ∈ G) :
    S ∩ T ∈ G := by
  obtain ⟨n, B, rfl⟩ := hs
  obtain ⟨m, C, rfl⟩ := ht
  let e := Fintype.equivFin (Fin n × Fin m)
  refine ⟨Fintype.card (Fin n × Fin m),
    fun k i => B (e.symm k).1 i ∩ C (e.symm k).2 i, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨e (j,k), ?_⟩
    rw [e.symm_apply_apply]
    exact Set.mem_pi.mpr fun i hi =>
      ⟨Set.mem_pi.mp hj i hi, Set.mem_pi.mp hk i hi⟩
  · rintro ⟨l, hl⟩
    exact ⟨⟨(e.symm l).1, Set.mem_pi.mpr fun i hi =>
        (Set.mem_pi.mp hl i hi).1⟩,
      ⟨(e.symm l).2, Set.mem_pi.mpr fun i hi =>
        (Set.mem_pi.mp hl i hi).2⟩⟩

def z : ℕ → ℕ := fun _ => 0

def cyl (n : ℕ) : Set (ℕ → ℕ) :=
  Set.univ.pi (fun i => if i < n then {0} else Set.univ)

lemma cyl_mem_G (n : ℕ) : cyl n ∈ G := box_mem _

lemma mem_cyl (x : ℕ → ℕ) (n : ℕ) :
    x ∈ cyl n ↔ ∀ i < n, x i = 0 := by
  simp only [cyl, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i < n
    · simpa [hi] using h i hi
    · simp [hi]

lemma z_mem_cyl (n : ℕ) : z ∈ cyl n := (mem_cyl z n).mpr fun _ _ => rfl

def H₁ : Hyperfuncoid (fun _ : ℕ => ℕ) where
  sets := {S | S ∈ G ∧ z ∈ S}
  subset_gamma := fun _ h => h.1
  univ_mem := ⟨univ_mem_G, trivial⟩
  inter_mem := fun hs ht => ⟨inter_mem_G hs.1 ht.1, ⟨hs.2, ht.2⟩⟩
  upward := fun hs ht hst => ⟨ht, hst hs.2⟩

def H₂ : Hyperfuncoid (fun _ : ℕ => ℕ) where
  sets := {S | S ∈ G ∧ ∃ n, cyl n ⊆ S}
  subset_gamma := fun _ h => h.1
  univ_mem := ⟨univ_mem_G, 0, Set.subset_univ _⟩
  inter_mem := by
    rintro S T ⟨hs, n, hn⟩ ⟨ht, m, hm⟩
    refine ⟨inter_mem_G hs ht, max n m, ?_⟩
    intro x hx
    exact ⟨hn ((mem_cyl x n).mpr fun i hi =>
      (mem_cyl x (max n m)).mp hx i (lt_of_lt_of_le hi (le_max_left _ _))),
      hm ((mem_cyl x m).mpr fun i hi =>
      (mem_cyl x (max n m)).mp hx i (lt_of_lt_of_le hi (le_max_right _ _)))⟩
  upward := by
    rintro S T ⟨_, n, hn⟩ ht hst
    exact ⟨ht, n, hn.trans hst⟩

lemma singleton_mem_G : ({z} : Set (ℕ → ℕ)) ∈ G := by
  rw [← Set.univ_pi_singleton z]
  exact box_mem _

lemma H_ne : H₁ ≠ H₂ := by
  intro h
  have h₁ : ({z} : Set (ℕ → ℕ)) ∈ H₁.sets := ⟨singleton_mem_G, rfl⟩
  rw [h] at h₁
  obtain ⟨_, n, hn⟩ := h₁
  let x : ℕ → ℕ := fun i => if i = n then 1 else 0
  have hx : x ∈ cyl n := (mem_cyl x n).mpr fun i hi => by
    simp [x, ne_of_lt hi]
  have he : x = z := hn hx
  have hh := congrFun he n
  simp [x, z] at hh

lemma same_meet : meetFCD H₁ = meetFCD H₂ := by
  ext L
  change (∀ S ∈ H₁.sets, (Set.univ.pi L ∩ S).Nonempty) ↔
    (∀ S ∈ H₂.sets, (Set.univ.pi L ∩ S).Nonempty)
  constructor
  · intro h S hS
    obtain ⟨hG, n, hn⟩ := hS
    exact h S ⟨hG, hn (z_mem_cyl n)⟩
  · intro h S hS
    refine ⟨z, Set.mem_pi.mpr ?_, hS.2⟩
    intro i _
    obtain ⟨x, hxL, hxc⟩ := h (cyl (i+1))
      ⟨cyl_mem_G _, i+1, Set.Subset.rfl⟩
    have hxi := (mem_cyl x (i+1)).mp hxc i (Nat.lt_succ_self i)
    have hx := Set.mem_pi.mp hxL i (Set.mem_univ i)
    simpa [hxi, z] using hx

end OMA.P_opg_what_are_hyperfuncoids_isomorphic_to

open OMA.P_opg_what_are_hyperfuncoids_isomorphic_to

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_what_are_hyperfuncoids_isomorphic_to.main) := by
  intro h
  rcases h ℕ (fun _ => ℕ) with h | h | h
  · exact H_ne (h.1 same_meet)
  · exact H_ne (h.1 same_meet)
  · exact H_ne (h.1 same_meet)
