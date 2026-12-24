import OMAStatements.S_mo_233317
import Mathlib

namespace OMA.P233317

inductive Pt : Type
  | nat : ℕ → Pt
  | inf : Pt
  | p : Pt

open Pt

instance : TopologicalSpace Pt where
  IsOpen W := (inf ∈ W → ∃ N, ∀ n, N ≤ n → nat n ∈ W) ∧ (p ∈ W → ∀ n, nat n ∈ W)
  isOpen_univ := ⟨fun _ => ⟨0, fun _ _ => trivial⟩, fun _ _ => trivial⟩
  isOpen_inter := by
    rintro s t ⟨hs1, hs2⟩ ⟨ht1, ht2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨N1, hN1⟩ := hs1 h1
      obtain ⟨N2, hN2⟩ := ht1 h2
      exact ⟨max N1 N2, fun n hn => ⟨hN1 n (le_trans (le_max_left _ _) hn),
        hN2 n (le_trans (le_max_right _ _) hn)⟩⟩
    · rintro ⟨h1, h2⟩ n
      exact ⟨hs2 h1 n, ht2 h2 n⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hsS, hs⟩
      obtain ⟨N, hN⟩ := (hS s hsS).1 hs
      exact ⟨N, fun n hn => ⟨s, hsS, hN n hn⟩⟩
    · rintro ⟨s, hsS, hs⟩ n
      exact ⟨s, hsS, (hS s hsS).2 hs n⟩

lemma isOpen_iff (W : Set Pt) : IsOpen W ↔
    (inf ∈ W → ∃ N, ∀ n, N ≤ n → nat n ∈ W) ∧ (p ∈ W → ∀ n, nat n ∈ W) := Iff.rfl

def U : Set Pt := {y | y ≠ p}

def V : Set Pt := {y | y ≠ inf}

lemma U_open : IsOpen U := by
  rw [isOpen_iff]
  refine ⟨fun _ => ⟨0, fun n _ => ?_⟩, fun h => ?_⟩
  · simp [U]
  · simp [U] at h

lemma V_open : IsOpen V := by
  rw [isOpen_iff]
  refine ⟨fun h => ?_, fun _ n => ?_⟩
  · simp [V] at h
  · simp [V]

lemma single_open (n : ℕ) : IsOpen ({nat n} : Set Pt) := by
  rw [isOpen_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp at h
  · simp at h

lemma compl_open (n : ℕ) : IsOpen ({y | y ≠ nat n ∧ y ≠ p} : Set Pt) := by
  rw [isOpen_iff]
  refine ⟨fun _ => ⟨n + 1, fun m hm => ?_⟩, fun h => ?_⟩
  · simp
    omega
  · simp at h

lemma key (u v : Set Pt) (hu : IsOpen u) (hv : IsOpen v) (hp : p ∈ u) (hne : v.Nonempty) :
    (u ∩ v).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  have hall := ((isOpen_iff u).1 hu).2 hp
  cases z with
  | nat n => exact ⟨nat n, hall n, hz⟩
  | inf =>
    obtain ⟨N, hN⟩ := ((isOpen_iff v).1 hv).1 hz
    exact ⟨nat N, hall N, hN N le_rfl⟩
  | p => exact ⟨p, hp, hz⟩

instance : PreconnectedSpace Pt := ⟨by
  intro u v hu hv huv hnu hnv
  rw [Set.univ_inter] at *
  rcases huv (Set.mem_univ p) with h | h
  · exact key u v hu hv h hnv
  · rw [Set.inter_comm]
    exact key v u hv hu h hnu⟩

lemma not_lc : ¬ LocallyConnectedSpace Pt := by
  intro hlc
  have hU : U ∈ nhds inf := U_open.mem_nhds (by simp [U])
  obtain ⟨W, ⟨hWo, hxW, hWc⟩, hWU⟩ :=
    (LocallyConnectedSpace.open_connected_basis inf).mem_iff.1 hU
  obtain ⟨N, hN⟩ := ((isOpen_iff W).1 hWo).1 hxW
  have hpre := hWc.isPreconnected
  have hcov : W ⊆ {nat N} ∪ {y | y ≠ nat N ∧ y ≠ p} := by
    intro z hz
    by_cases h : z = nat N
    · left
      exact h
    · right
      have hzU : z ∈ U := hWU hz
      exact ⟨h, hzU⟩
  have h3 := hpre {nat N} {y | y ≠ nat N ∧ y ≠ p} (single_open N) (compl_open N) hcov
    ⟨nat N, hN N le_rfl, rfl⟩ ⟨inf, hxW, by simp⟩
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := h3
  exact hz2 hz1

lemma sep (n : ℕ) (hu : nat n ∈ U) (hi : inf ∈ U) :
    (ConnectedComponents.mk (⟨nat n, hu⟩ : U)) ≠ ConnectedComponents.mk ⟨inf, hi⟩ := by
  intro h
  have h' := ConnectedComponents.coe_eq_coe'.1 h.symm
  have hcl : IsClopen ({u : U | u.1 = nat n} : Set U) := by
    refine ⟨⟨?_⟩, ?_⟩
    · have h1 : IsOpen ((Subtype.val : U → Pt) ⁻¹' {y | y ≠ nat n ∧ y ≠ p}) :=
        (compl_open n).preimage continuous_subtype_val
      convert h1 using 1
      ext u
      have hu2 : u.1 ≠ p := u.2
      simp [hu2]
    · have h1 : IsOpen ((Subtype.val : U → Pt) ⁻¹' {nat n}) :=
        (single_open n).preimage continuous_subtype_val
      convert h1 using 1
      ext u
      simp
  have h2 := hcl.connectedComponent_subset (x := ⟨nat n, hu⟩) rfl h'
  have h3 : inf = nat n := h2
  cases h3

end OMA.P233317

open OMA.P233317 in
theorem OMA.solution : type_of% @OMA.S_mo_233317.main := by
  classical
  have hi : Pt.inf ∈ U := by simp [U]
  refine ⟨Pt, inferInstance, not_lc, U, V, U_open, V_open, ?_,
    fun c => if c = ConnectedComponents.mk ⟨Pt.inf, hi⟩ then true else false,
    fun _ => false, ?_, ?_⟩
  · exact Set.eq_univ_of_forall (fun z => by cases z <;> simp [U, V])
  · intro y hu hv
    cases y with
    | nat n => exact if_neg (sep n hu hi)
    | inf => exact absurd rfl hv
    | p => exact absurd rfl hu
  · rintro ⟨h, h1, h2⟩
    have e1 := h1 ⟨Pt.inf, hi⟩
    have hv0 : Pt.nat 0 ∈ V := by simp [V]
    have e2 := h2 ⟨Pt.nat 0, hv0⟩
    have e3 : (ConnectedComponents.mk Pt.inf : ConnectedComponents Pt) =
        ConnectedComponents.mk (Pt.nat 0) := by
      rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    simp only at e1 e2
    rw [if_pos trivial] at e1
    rw [e3, e2] at e1
    exact Bool.false_ne_true e1
