import OMAStatements.S_arxiv_2303_10615

/-!
# Handshaking, θ-graph base case, and 3-edge-colorability split for CDCs (arXiv:2303.10615)

Reduces `OMA.S_arxiv_2303_10615.main` by:
1. Proving the cubic handshaking identity `2 * Fintype.card E = 3 * Fintype.card V`
   (hence `Even (Fintype.card V)`).
2. Proving finiteness of `{C | IsCDC ends C}` (every circuit has multiplicity `≤ 2`).
3. Completely resolving `Fintype.card V = 0` (empty multigraph) and `Fintype.card V = 2`
   (the 3-edge theta graph, with explicit 3-circuit double cover).
4. Splitting `4 ≤ Fintype.card V` into 3-edge-colorable cubic graphs (`H1`) and snarks (`H2`).
-/

namespace OMA.R_arxiv_2303_10615_R1

open OMA.S_arxiv_2303_10615

private lemma sym2_card_filter_eq_two {V : Type} [Fintype V] [DecidableEq V]
    {z : Sym2 V} (hz : ¬ z.IsDiag) :
    (Finset.univ.filter (fun v : V => v ∈ z)).card = 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      intro h; subst h; exact hz rfl
    have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]

private lemma cubic_handshaking {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : Loopless ends) (hcub : Cubic ends) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have h1 : ∑ v : V, deg ends Finset.univ v = 3 * Fintype.card V := by
    calc ∑ v : V, deg ends Finset.univ v
        = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hcub v)
      _ = 3 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ v : V, deg ends Finset.univ v =
      ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
  have h3 : ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card = 2 * Fintype.card E := by
    calc ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card
        = ∑ _e : E, 2 := Finset.sum_congr rfl (fun e _ => sym2_card_filter_eq_two (hloop e))
      _ = 2 * Fintype.card E := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

private lemma isCDC_finite {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) : {C : Multiset (Finset E) | IsCDC ends C}.Finite := by
  let U : Multiset (Finset E) := (Finset.univ : Finset (Finset E)).val +
    (Finset.univ : Finset (Finset E)).val
  refine (U.powerset.toFinset.finite_toSet).subset ?_
  intro C hC
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro S
  by_cases hS : S ∈ C
  · obtain ⟨e, he⟩ := (hC.1 S hS).1
    have hcnt : C.count S ≤ (C.filter fun T => e ∈ T).card := by
      have h1 : C.count S ≤ (C.filter fun T => e ∈ T).count S := by
        rw [Multiset.count_filter]; simp [he]
      exact h1.trans (Multiset.count_le_card _ _)
    have h2 : (C.filter fun T => e ∈ T).card = 2 := hC.2 e
    have hU1 : (Finset.univ : Finset (Finset E)).val.count S = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ S)
    have hU : U.count S = 2 := by
      simp [U, Multiset.count_add, hU1]
    omega
  · simp [Multiset.count_eq_zero.mpr hS]

private lemma one_le_nu_of_exists {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (C : Multiset (Finset E)) (hC : IsCDC ends C) :
    1 ≤ nu ends := by
  unfold nu
  exact Nat.succ_le_of_lt ((Set.ncard_pos (isCDC_finite ends)).mpr ⟨C, hC⟩)

private lemma nu_card_two {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : Loopless ends) (hcub : Cubic ends)
    (hV : Fintype.card V = 2) :
    1 ≤ nu ends := by
  have hE : Fintype.card E = 3 := by
    have := cubic_handshaking hloop hcub
    omega
  obtain ⟨v0, v1, hv01, hVset⟩ := Finset.card_eq_two.mp (by simpa using hV : (Finset.univ : Finset V).card = 2)
  have hVmem : ∀ v : V, v = v0 ∨ v = v1 := by
    intro v
    have hv : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
    rw [hVset] at hv
    simpa using hv
  have h_ends : ∀ e : E, ends e = s(v0, v1) := by
    intro e
    induction he : ends e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        intro h; subst h; exact hloop e (by rw [he]; rfl)
      rcases hVmem a with rfl | rfl <;> rcases hVmem b with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · rw [Sym2.eq_swap]
      · exact absurd rfl hab
  have hpair : ∀ e f : E, e ≠ f → IsCircuit ends {e, f} := by
    intro e f hef
    refine ⟨⟨e, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · intro v
      have hsub : ∀ x ∈ ({e, f} : Finset E), v ∈ ends x := by
        intro x hx
        rw [h_ends x]
        rcases hVmem v with rfl | rfl <;> simp [Sym2.mem_iff]
      have hcard : ({e, f} : Finset E).card = 2 := Finset.card_pair hef
      right
      unfold deg
      rw [Finset.filter_true_of_mem hsub, hcard]
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Relation.ReflTransGen.refl
      · rw [Finset.mem_singleton] at hy'; subst hy'
        exact Relation.ReflTransGen.single ⟨hx, hy, v0, by rw [h_ends x]; simp, by rw [h_ends y]; simp⟩
      · rw [Finset.mem_singleton] at hx'; subst hx'
        exact Relation.ReflTransGen.single ⟨hx, hy, v0, by rw [h_ends x]; simp, by rw [h_ends y]; simp⟩
      · rw [Finset.mem_singleton] at hx' hy'; subst hx' hy'
        exact Relation.ReflTransGen.refl
  obtain ⟨e0, e1, e2, h01, h02, h12, hEset⟩ :
      ∃ e0 e1 e2 : E, e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 ∧ ∀ e : E, e = e0 ∨ e = e1 ∨ e = e2 := by
    obtain ⟨e0, e1, e2, h01, h02, h12, hset⟩ :=
      Finset.card_eq_three.mp (by simpa using hE : (Finset.univ : Finset E).card = 3)
    refine ⟨e0, e1, e2, h01, h02, h12, fun e => ?_⟩
    have he : e ∈ (Finset.univ : Finset E) := Finset.mem_univ e
    rw [hset] at he
    simpa using he
  let C : Multiset (Finset E) := {e0, e1} ::ₘ {e1, e2} ::ₘ {e2, e0} ::ₘ 0
  refine one_le_nu_of_exists ends C ⟨?_, ?_⟩
  · intro S hS
    simp only [C, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hS
    rcases hS with rfl | rfl | rfl
    · exact hpair e0 e1 h01
    · exact hpair e1 e2 h12
    · exact hpair e2 e0 h02.symm
  · intro e
    rcases hEset e with rfl | rfl | rfl <;>
      simp [C, Multiset.filter_singleton, h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- Bridgeless 3-edge-colorable cubic graphs with `4 ≤ Fintype.card V`. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V),
    4 ≤ Fintype.card V → Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
    (∀ e : E, ConnectedWithout ends {e}) →
    (∃ c : E → Fin 3, ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) →
    2 ^ (Fintype.card V / 2 - 1) ≤ nu ends

/-- Bridgeless non-3-edge-colorable cubic graphs (snarks) with `4 ≤ Fintype.card V`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V),
    4 ≤ Fintype.card V → Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
    (∀ e : E, ConnectedWithout ends {e}) →
    ¬ (∃ c : E → Fin 3, ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) →
    2 ^ (Fintype.card V / 2 - 1) ≤ nu ends

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_10615.main := by
  intro h1 h2 V E _ _ _ _ ends hloop hcub hconn hbridge
  have heven : Even (Fintype.card V) := by
    have hhs := cubic_handshaking hloop hcub
    have h2dvd : 2 ∣ 3 * Fintype.card V := ⟨Fintype.card E, by omega⟩
    have hcop : Nat.Coprime 2 3 := by decide
    exact even_iff_two_dvd.mpr (hcop.dvd_of_dvd_mul_left h2dvd)
  obtain ⟨m, hm⟩ := heven
  by_cases hm0 : m = 0
  · have hV0 : Fintype.card V = 0 := by omega
    have hpow : 2 ^ (Fintype.card V / 2 - 1) = 1 := by rw [hV0]; decide
    rw [hpow]
    refine one_le_nu_of_exists ends 0 ⟨fun _ h => by simp at h, fun e => ?_⟩
    have hE0 : Fintype.card E = 0 := by
      have := cubic_handshaking hloop hcub
      omega
    exact (Fintype.card_eq_zero_iff.mp hE0).elim e
  · by_cases hm1 : m = 1
    · have hV2 : Fintype.card V = 2 := by omega
      have hpow : 2 ^ (Fintype.card V / 2 - 1) = 1 := by rw [hV2]; decide
      rw [hpow]
      exact nu_card_two ends hloop hcub hV2
    · have hV4 : 4 ≤ Fintype.card V := by omega
      by_cases hc : (∃ c : E → Fin 3, ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
      · exact h1 V E ends hV4 hloop hcub hconn hbridge hc
      · exact h2 V E ends hV4 hloop hcub hconn hbridge hc

end OMA.R_arxiv_2303_10615_R1
