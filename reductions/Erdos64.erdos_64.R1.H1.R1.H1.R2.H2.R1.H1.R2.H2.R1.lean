import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# Order bound for the twin-neighbourhood cubic step

If no vertex has the same neighbourhood as `r`, the universal claim is empty.
If a twin `z` exists, then `r`, `z`, their three common neighbours, and the
three outer neighbours of those corners are eight distinct vertices: repeating
an outer neighbour would give a 4-cycle that misses `r`. A cycle through `r`
of length `2 ^ k - 1` or `2 ^ k - 2` stays open when a twin exists.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 00cb5914-55e7-4df5-8897-b0adaed7c76c
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1

open SimpleGraph Finset

/-- No vertex has the same neighbourhood as `r`. The near-power cycle stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) →
    (¬ ∃ z : V, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v) →
    ∀ z : V, z ≠ r → (∀ v, G.Adj r v ↔ G.Adj z v) →
    (∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2^k) ⊑ G) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

/-- A twin of `r` exists, so the graph has at least 8 vertices. The cycle stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) →
    (∃ z : V, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v) →
    8 ≤ Fintype.card V →
    ∀ z : V, z ≠ r → (∀ v, G.Adj r v ↔ G.Adj z v) →
    (∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2^k) ⊑ G) →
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

lemma card_ge_8 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hdeg : ∀ v, G.degree v = 3)
    (havoid : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c)
    (h4 : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    (z : V) (hz : z ≠ r) (hsame : ∀ v, G.Adj r v ↔ G.Adj z v) :
    8 ≤ Fintype.card V := by
  classical
  have hrz : r ≠ z := hz.symm
  have hnot_rz : ¬ G.Adj r z := by
    intro h
    exact ((hsame z).mp h).ne rfl
  have hN : (G.neighborFinset r).card = 3 := by
    rw [card_neighborFinset_eq_degree, hdeg r]
  obtain ⟨a, b, c, hab, hac, hbc, hNeq⟩ := card_eq_three.mp hN
  have ha : a ∈ G.neighborFinset r := by
    rw [hNeq]
    simp
  have hb : b ∈ G.neighborFinset r := by
    rw [hNeq]
    simp
  have hc : c ∈ G.neighborFinset r := by
    rw [hNeq]
    simp
  have hra : G.Adj r a := (G.mem_neighborFinset r a).mp ha
  have hrb : G.Adj r b := (G.mem_neighborFinset r b).mp hb
  have hrc : G.Adj r c := (G.mem_neighborFinset r c).mp hc
  have hza : G.Adj z a := (hsame a).mp hra
  have hzb : G.Adj z b := (hsame b).mp hrb
  have hzc : G.Adj z c := (hsame c).mp hrc
  have hz_ne (w : V) (hrw : G.Adj r w) : z ≠ w := by
    intro h
    exact hnot_rz (h.symm ▸ hrw)
  have no3 (v w : V) (hrv : G.Adj r v) (hvw : G.Adj v w) (hwr : G.Adj w r) : False := by
    obtain ⟨c3, hc3⟩ :=
      OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2.tri r v w hrv hvw hwr
    exact havoid 3 (Or.inl rfl) c3 hc3
  have hnot_ab : ¬ G.Adj a b := fun h => no3 a b hra h hrb.symm
  have hnot_ac : ¬ G.Adj a c := fun h => no3 a c hra h hrc.symm
  have hnot_bc : ¬ G.Adj b c := fun h => no3 b c hrb h hrc.symm
  obtain ⟨ap, haa, hapr, hapz⟩ := third G hdeg a r z hra.symm hza.symm hrz
  obtain ⟨bp, hbb, hbpr, hbpz⟩ := third G hdeg b r z hrb.symm hzb.symm hrz
  obtain ⟨cp, hcc, hcpr, hcpz⟩ := third G hdeg c r z hrc.symm hzc.symm hrz
  have hapb : ap ≠ b := fun h => hnot_ab (h ▸ haa)
  have hapc : ap ≠ c := fun h => hnot_ac (h ▸ haa)
  have hbpa : bp ≠ a := fun h => hnot_ab (h ▸ hbb).symm
  have hbpc : bp ≠ c := fun h => hnot_bc (h ▸ hbb)
  have hcpa : cp ≠ a := fun h => hnot_ac (h ▸ hcc).symm
  have hcpb : cp ≠ b := fun h => hnot_bc (h ▸ hcc).symm
  have forbid (u v up : V) (hru : G.Adj r u) (hrv : G.Adj r v) (huv : u ≠ v)
      (hu : G.Adj u up) (hupz : up ≠ z) (hupr : up ≠ r) (vp : V)
      (hv : G.Adj v vp) (heq : up = vp) : False := by
    obtain ⟨c4, hc4⟩ :=
      OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2.sq u z v up
        ((hsame u).mp hru).symm ((hsame v).mp hrv) (heq ▸ hv) hu.symm huv hupz.symm
    rcases hc4 r (h4 c4) with rfl | rfl | rfl | rfl
    · exact absurd rfl hru.ne
    · exact absurd rfl hrz
    · exact absurd rfl hrv.ne
    · exact absurd rfl hupr.symm
  have hza_ne : z ≠ a := hz_ne a hra
  have hzb_ne : z ≠ b := hz_ne b hrb
  have hzc_ne : z ≠ c := hz_ne c hrc
  have hapbp : ap ≠ bp := fun h => forbid a b ap hra hrb hab haa hapz hapr bp hbb h
  have hapcp : ap ≠ cp := fun h => forbid a c ap hra hrc hac haa hapz hapr cp hcc h
  have hbpcp : bp ≠ cp := fun h => forbid b c bp hrb hrc hbc hbb hbpz hbpr cp hcc h
  have height : ({r, z, a, b, c, ap, bp, cp} : Finset V).card = 8 := by
    have dr : r ∉ ({z, a, b, c, ap, bp, cp} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hrz
      · exact absurd rfl hra.ne
      · exact absurd rfl hrb.ne
      · exact absurd rfl hrc.ne
      · exact absurd rfl hapr.symm
      · exact absurd rfl hbpr.symm
      · exact absurd rfl hcpr.symm
    have dz : z ∉ ({a, b, c, ap, bp, cp} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hza_ne
      · exact absurd rfl hzb_ne
      · exact absurd rfl hzc_ne
      · exact absurd rfl hapz.symm
      · exact absurd rfl hbpz.symm
      · exact absurd rfl hcpz.symm
    have da : a ∉ ({b, c, ap, bp, cp} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact absurd rfl hac
      · exact absurd rfl haa.ne
      · exact absurd rfl hbpa.symm
      · exact absurd rfl hcpa.symm
    have db : b ∉ ({c, ap, bp, cp} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd rfl hbc
      · exact absurd rfl hapb.symm
      · exact absurd rfl hbb.ne
      · exact absurd rfl hcpb.symm
    have dc : c ∉ ({ap, bp, cp} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact absurd rfl hapc.symm
      · exact absurd rfl hbpc.symm
      · exact absurd rfl hcc.ne
    have dap : ap ∉ ({bp, cp} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact absurd rfl hapbp
      · exact absurd rfl hapcp
    have dbp : bp ∉ ({cp} : Finset V) := by
      intro h
      simp only [mem_singleton] at h
      exact absurd h hbpcp
    rw [card_insert_of_notMem dr, card_insert_of_notMem dz, card_insert_of_notMem da,
      card_insert_of_notMem db, card_insert_of_notMem dc, card_insert_of_notMem dap,
      card_insert_of_notMem dbp, card_singleton]
  have hle := Finset.card_le_univ ({r, z, a, b, c, ap, bp, cp} : Finset V)
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2.H2 := by
  classical
  intro hNone hSome V G _ _ r hconn hdeg hbridge havoid h4
  by_cases htw : ∃ z : V, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v
  · have h8 : 8 ≤ Fintype.card V := by
      obtain ⟨z, hz, hsame⟩ := htw
      exact card_ge_8 G r hdeg havoid h4 z hz hsame
    exact hSome V G r hconn hdeg hbridge havoid h4 htw h8
  · exact hNone V G r hconn hdeg hbridge havoid h4 htw

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1
