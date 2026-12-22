import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# Order bound for the unique-square cubic step

If no walk `r-a-x-b-r` exists, the universal claim is empty. If one does, the
square, `r`'s third neighbour, and the third neighbours of the two opposite
corners are seven distinct vertices. A cycle through `r` of length `2 ^ k - 1`
or `2 ^ k - 2` stays open when such a square exists.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: ec5dca0a-b2ff-403e-8170-18aea365a4a8
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1

open SimpleGraph Finset

/-- No square through `r` of the form `r-a-x-b`. The near-power cycle stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    (¬ ∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x) →
    ∀ a x b : V, G.Adj r a → G.Adj a x → G.Adj x b → G.Adj b r → a ≠ b → r ≠ x →
    (∀ a2 x2 b2 : V, G.Adj r a2 → G.Adj a2 x2 → G.Adj x2 b2 → G.Adj b2 r → a2 ≠ b2 → r ≠ x2 →
      x2 = x ∧ ((a2 = a ∧ b2 = b) ∨ (a2 = b ∧ b2 = a))) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

/-- A square `r-a-x-b` exists, so the graph has at least 7 vertices. The cycle stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    (∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x) →
    7 ≤ Fintype.card V →
    ∀ a x b : V, G.Adj r a → G.Adj a x → G.Adj x b → G.Adj b r → a ≠ b → r ≠ x →
    (∀ a2 x2 b2 : V, G.Adj r a2 → G.Adj a2 x2 → G.Adj x2 b2 → G.Adj b2 r → a2 ≠ b2 → r ≠ x2 →
      x2 = x ∧ ((a2 = a ∧ b2 = b) ∨ (a2 = b ∧ b2 = a))) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

lemma third {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (u a b : V)
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∃ p, G.Adj u p ∧ p ≠ a ∧ p ≠ b := by
  classical
  have ha : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
  have hb : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hub
  have hbN : b ∈ (G.neighborFinset u).erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hM : (((G.neighborFinset u).erase a).erase b).card = 1 := by
    rw [card_erase_of_mem hbN, card_erase_of_mem ha, card_neighborFinset_eq_degree, hdeg u]
  obtain ⟨p, hp⟩ := card_eq_one.mp hM
  have hpM : p ∈ ((G.neighborFinset u).erase a).erase b := by
    rw [hp]
    exact mem_singleton_self p
  have hpb : p ≠ b := (mem_erase.mp hpM).1
  have hpN : p ∈ (G.neighborFinset u).erase a := (mem_erase.mp hpM).2
  have hpa : p ≠ a := (mem_erase.mp hpN).1
  exact ⟨p, (G.mem_neighborFinset u p).mp (mem_of_mem_erase hpN), hpa, hpb⟩

lemma card_ge_7 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hdeg : ∀ v, G.degree v = 3)
    (havoid : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c)
    (hthrough : ∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c)
    (hsq : ∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x) :
    7 ≤ Fintype.card V := by
  classical
  obtain ⟨a, x, b, hra, hax, hxb, hbr, hab, hrx⟩ := hsq
  have hrb : G.Adj r b := hbr.symm
  have no3 (v w : V) (hrv : G.Adj r v) (hvw : G.Adj v w) (hwr : G.Adj w r) : False := by
    obtain ⟨c, hc⟩ :=
      OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2.tri r v w hrv hvw hwr
    exact havoid 3 (Or.inl rfl) c hc
  have hnot_rx : ¬ G.Adj r x := by
    intro h
    exact no3 a x hra hax h.symm
  have hnot_ab : ¬ G.Adj a b := by
    intro h
    exact no3 a b hra h hbr
  obtain ⟨p, hrp, hpa, hpb⟩ := third G hdeg r a b hra hrb hab
  obtain ⟨s, has, hsr, hsx⟩ := third G hdeg a r x hra.symm hax hrx
  obtain ⟨t, hbt, htr, htx⟩ := third G hdeg b r x hbr hxb.symm hrx
  have hpx : p ≠ x := by
    intro h
    exact hnot_rx (h ▸ hrp)
  have hsb : s ≠ b := by
    intro h
    exact hnot_ab (h ▸ has)
  have hsp : s ≠ p := by
    intro h
    exact no3 a p hra (h ▸ has) hrp.symm
  have hta : t ≠ a := by
    intro h
    exact hnot_ab (h ▸ hbt).symm
  have htp : t ≠ p := by
    intro h
    exact no3 b p hrb (h ▸ hbt) hrp.symm
  have hts : t ≠ s := by
    intro h
    have hbs : G.Adj b s := h ▸ hbt
    obtain ⟨c, hc⟩ :=
      OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2.sq a s b x has hbs.symm hxb.symm hax.symm hab hsx
    have hr : r ∈ Set.range c := hthrough 2 (by omega) c
    rcases hc r hr with rfl | rfl | rfl | rfl
    · exact absurd rfl hra.ne
    · exact absurd rfl hsr.symm
    · exact absurd rfl hrb.ne
    · exact absurd rfl hrx
  have hseven : ({r, a, x, b, p, s, t} : Finset V).card = 7 := by
    have dr : r ∉ ({a, x, b, p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hra.ne
      · exact absurd rfl hrx
      · exact absurd rfl hrb.ne
      · exact absurd rfl hrp.ne
      · exact absurd rfl hsr.symm
      · exact absurd rfl htr.symm
    have da : a ∉ ({x, b, p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hax.ne
      · exact absurd rfl hab
      · exact absurd rfl hpa.symm
      · exact absurd rfl has.ne
      · exact absurd rfl hta.symm
    have dx : x ∉ ({b, p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd rfl hxb.ne
      · exact absurd rfl hpx.symm
      · exact absurd rfl hsx.symm
      · exact absurd rfl htx.symm
    have db : b ∉ ({p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact absurd rfl hpb.symm
      · exact absurd rfl hsb.symm
      · exact absurd rfl hbt.ne
    have dp : p ∉ ({s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact absurd rfl hsp.symm
      · exact absurd rfl htp.symm
    have ds : s ∉ ({t} : Finset V) := by
      intro h
      simp only [mem_singleton] at h
      exact absurd h hts.symm
    rw [card_insert_of_notMem dr, card_insert_of_notMem da, card_insert_of_notMem dx,
      card_insert_of_notMem db, card_insert_of_notMem dp, card_insert_of_notMem ds, card_singleton]
  have hle := Finset.card_le_univ ({r, a, x, b, p, s, t} : Finset V)
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2.H1 := by
  classical
  intro hNone hSome V G _ _ r hconn hdeg hbridge havoid hthrough
  by_cases hsq : ∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x
  · have h7 : 7 ≤ Fintype.card V := card_ge_7 G r hdeg havoid hthrough hsq
    exact hSome V G r hconn hdeg hbridge havoid hthrough hsq h7
  · exact hNone V G r hconn hdeg hbridge havoid hthrough hsq

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
