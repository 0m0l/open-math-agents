import OMAReductions.R_oeis_a395528_R1_H2_R1

-- Credit: @manolosake

open OMA.S_oeis_a395528

namespace BurningFibres

private theorem carry {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {x : Fin k → V} (hx : IsBurningSequence G x) :
    IsBurningSequence H (fun i => e (x i)) := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  obtain ⟨i, reach, time⟩ := hx v
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  have shorten : H.dist (e (x i)) (e v) ≤ G.dist (x i) v := by
    change H.dist (e.toHom (x i)) (e.toHom v) ≤ G.dist (x i) v
    simpa only [SimpleGraph.Walk.length_map, hp] using SimpleGraph.dist_le (p.map e.toHom)
  exact ⟨i, SimpleGraph.Iso.reachable_iff.mpr reach,
    lt_of_le_of_lt (Nat.add_le_add_right shorten i.val) time⟩

private theorem iso_number {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : burningNumber G = burningNumber H := by
  unfold burningNumber
  congr 1
  ext k
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, carry e hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, carry e.symm hx⟩

private noncomputable def classNumber (n : ℕ) : UnlabeledTree n → ℕ :=
  Quot.lift (fun G : Tree n => burningNumber G.1) (fun _ _ ⟨e⟩ => iso_number e)

private theorem represents {n : ℕ} (c : UnlabeledTree n) (P : ℕ → Prop) :
    (∃ G : Tree n, Quot.mk _ G = c ∧ P (burningNumber G.1)) ↔ P (classNumber n c) := by
  constructor
  · rintro ⟨G, rfl, h⟩
    exact h
  · induction c using Quot.inductionOn with
    | h G => exact fun h => ⟨G, rfl, h⟩

private theorem positive_number {n : ℕ} (hn : 0 < n) (G : Tree n) : 0 < burningNumber G.1 := by
  have from_all : IsBurningSequence G.1 (id : Fin n → Fin n) := by
    intro v
    exact ⟨v, G.2.connected _ _, by simp⟩
  have achieved : ∃ x : Fin (burningNumber G.1) → Fin n, IsBurningSequence G.1 x :=
    Nat.sInf_mem (s := {k : ℕ | ∃ x : Fin k → Fin n, IsBurningSequence G.1 x}) ⟨n, id, from_all⟩
  obtain ⟨x, hx⟩ := achieved
  obtain ⟨i, _, _⟩ := hx ⟨0, hn⟩
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

end BurningFibres

open BurningFibres

theorem OMA.solution : OMA.R_oeis_a395528_R1_H2_R1.H1 := by
  intro n B hn
  classical
  let _ : Fintype (UnlabeledTree n) := Fintype.ofFinite _
  have count (P : ℕ → Prop) [D : DecidablePred (fun c => P (classNumber n c))] :
      Nat.card {c : UnlabeledTree n // ∃ G : Tree n, Quot.mk _ G = c ∧ P (burningNumber G.1)} =
      (@Finset.filter _ (fun c => P (classNumber n c)) D Finset.univ).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun c => represents c P)),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  have positive (c : UnlabeledTree n) : 0 < classNumber n c := by
    induction c using Quot.inductionOn with
    | h G => exact positive_number hn G
  calc
    ∑ k ∈ Finset.Icc 1 B, T n k =
        ∑ k ∈ Finset.Icc 1 B, (Finset.univ.filter fun c => classNumber n c = k).card := by
      apply Finset.sum_congr rfl
      intro k _
      simpa only [T] using count (· = k)
    _ = (Finset.univ.filter fun c => classNumber n c ∈ Finset.Icc 1 B).card :=
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.Icc 1 B) (classNumber n)
    _ = (Finset.univ.filter fun c => classNumber n c ≤ B).card := by
      congr 1
      apply Finset.filter_congr
      intro c _
      exact Finset.mem_Icc.trans ⟨And.right, fun h => ⟨positive c, h⟩⟩
    _ = Nat.card {c : UnlabeledTree n // ∃ G : Tree n, Quot.mk _ G = c ∧ burningNumber G.1 ≤ B} :=
      (count (· ≤ B)).symm
