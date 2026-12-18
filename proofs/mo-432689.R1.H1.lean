import OMAReductions.R_mo_432689_R1
import Mathlib

/-! A legal move empties one occupied vertex and keeps the other occupied, so it lowers the number of
occupied vertices by exactly one. A winning play starts with all `n` vertices occupied and ends with
only the target occupied, hence it has `n - 1` moves. Each move adds two unary labels of length at
most `n` to the certificate, so the certificate has length at most `(n - 1) * (2 * n) ≤ 2 * n * n`. -/

namespace MO432689

open OMA.S_mo_432689

/-- The number of occupied vertices. -/
def occ {n : ℕ} (f : State n) : ℕ := (Finset.univ.filter (fun v => 0 < f v)).card

theorem step {n : ℕ} (G : SimpleGraph (Fin n)) (f : State n) (p : Move n) (h : legal G f p) :
    occ (afterMove f p) + 1 = occ f := by
  obtain ⟨hne, ha, hb, -⟩ := h
  have hset : Finset.univ.filter (fun v => 0 < afterMove f p v) =
      (Finset.univ.filter (fun v => 0 < f v)).erase p.1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, afterMove,
      Function.update_apply]
    split_ifs with h1 h2
    · subst h1
      exact ⟨fun _ => ⟨hne.symm, hb⟩, fun _ => by omega⟩
    · simp [h2]
    · simp [h2]
  have hmem : p.1 ∈ Finset.univ.filter (fun v => 0 < f v) := by simp [ha]
  have hpos := Finset.card_pos.mpr ⟨p.1, hmem⟩
  unfold occ
  rw [hset, Finset.card_erase_of_mem hmem]
  omega

theorem fold {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (w : List (Move n)) (f : State n), legalWord G f w →
      occ (w.foldl afterMove f) + w.length = occ f := by
  intro w
  induction w with
  | nil => intro f _; simp
  | cons p ps ih =>
    intro f hf
    simp only [legalWord] at hf
    obtain ⟨h1, h2⟩ := hf
    have := ih (afterMove f p) h2
    have hs := step G f p h1
    simp only [List.foldl_cons, List.length_cons]
    omega

end MO432689

open OMA.S_mo_432689 in
theorem OMA.solution : OMA.R_mo_432689_R1.H1 := by
  intro n G r w hw
  unfold wins at hw
  obtain ⟨hleg, hfin⟩ := hw
  have hn : 0 < n := Fin.pos r
  have hcount := MO432689.fold G w (fun _ => 1) hleg
  rw [hfin] at hcount
  have hstart : MO432689.occ (n := n) (fun _ => 1) = n := by
    unfold MO432689.occ
    simp
  have hend : MO432689.occ (goal r) = 1 := by
    unfold MO432689.occ
    have hset : Finset.univ.filter (fun v => 0 < goal r v) = {r} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton]
      by_cases h : v = r
      · subst h
        simp [goal, hn]
      · simp [goal, h]
    rw [hset, Finset.card_singleton]
  rw [hstart, hend] at hcount
  have hlen' : w.length = n - 1 := by omega
  refine ⟨hlen', ?_⟩
  have hlen : (certificate w).length ≤ w.length * (2 * n) := by
    unfold certificate
    rw [List.length_flatMap]
    have hb : ∀ x ∈ w.map (fun p => (unary p.1.val ++ unary p.2.val).length), x ≤ 2 * n := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have := List.sum_le_card_nsmul _ _ hb
    simpa using this
  calc (certificate w).length ≤ w.length * (2 * n) := hlen
    _ ≤ n * (2 * n) := Nat.mul_le_mul (by omega) le_rfl
    _ = 2 * (n * n) := by ring
