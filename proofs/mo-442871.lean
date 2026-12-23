import OMAStatements.S_mo_442871

open OMA.S_mo_442871

namespace OMA.P_mo_442871

def Good (N : ℕ) (x : Fin N → Fin 3) : Prop :=
  ∃ i j : ℕ, ∃ (_hi : 0 < i) (hij : i < j) (hjN : 2 * j < N),
    (block x i (by omega)).Sublist (block x j (by omega))

def restr (N : ℕ) (y : ℕ → Fin 3) : Fin N → Fin 3 := fun k => y k.1

def S (N : ℕ) : Set (ℕ → Fin 3) := {y | ¬ Good N (restr N y)}

lemma S_anti (N : ℕ) : S (N + 1) ⊆ S N := by
  intro y hy hg
  apply hy
  obtain ⟨i, j, hi, hij, hjN, h⟩ := hg
  exact ⟨i, j, hi, hij, by omega, h⟩

lemma S_closed (N : ℕ) : IsClosed (S N) := by
  have hc : Continuous (restr N) := continuous_pi (fun k => continuous_apply _)
  exact (isClosed_discrete {x : Fin N → Fin 3 | ¬ Good N x}).preimage hc

end OMA.P_mo_442871

open OMA.P_mo_442871 in
theorem OMA.solution : type_of% @OMA.S_mo_442871.main := by
  by_contra hcon
  push_neg at hcon
  have hne : ∀ N, (S N).Nonempty := by
    intro N
    obtain ⟨x, hx⟩ := hcon N
    refine ⟨fun n => if h : n < N then x ⟨n, h⟩ else 0, ?_⟩
    have hr : restr N (fun n => if h : n < N then x ⟨n, h⟩ else 0) = x := by
      funext k
      simp [restr, k.2]
    show ¬ Good N _
    rw [hr]
    rintro ⟨i, j, hi, hij, hjN, h⟩
    exact hx i j hi hij hjN h
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    S_anti hne (S_closed 0).isCompact S_closed
  rw [Set.mem_iInter] at hy
  have hpwo : (Set.univ : Set (Fin 3)).PartiallyWellOrderedOn (· = ·) :=
    Set.finite_univ.partiallyWellOrderedOn
  have hH := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (fun a b : Fin 3 => a = b) hpwo
  obtain ⟨m, n, hmn, hsub⟩ := hH.exists_lt
    (f := fun n => List.ofFn (fun k : Fin (n + 2) => y (n + 1 + k.1))) (fun _ _ _ => trivial)
  rw [List.sublistForall₂_iff] at hsub
  obtain ⟨l, hl, hls⟩ := hsub
  rw [List.forall₂_eq_eq_eq] at hl
  subst hl
  apply hy (2 * n + 3)
  exact ⟨m + 1, n + 1, by omega, by omega, by omega, hls⟩
