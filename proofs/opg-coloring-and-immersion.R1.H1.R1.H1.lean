import OMAReductions.R_opg_coloring_and_immersion_R1_H1_R1

/-!
# Dirac's K₄-Immersion Theorem (δ(G) ≥ 3 ⇒ G immerses K₄)

Proves `OMA.R_opg_coloring_and_immersion_R1_H1_R1.H1` via Pósa rotation on a longest simple
path maximizing the earliest neighbor index of its endpoint.
-/

-- Credit: @scipher888

namespace OMA.P_opg_coloring_and_immersion_R1_H1_R1_H1

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open scoped Classical

/-- A simple path of length `L` in `G`, encoded as an injective map `Fin (L + 1) → V`. -/
private structure SPath {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  v : Fin (L + 1) → V
  inj : Function.Injective v
  adj : ∀ i : Fin L, G.Adj (v i.castSucc) (v i.succ)

/-- Build a `G.Walk` forward along `p` from index `a` to `a + d`. -/
private def walkFwd {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (a d : ℕ) (h : a + d ≤ L), G.Walk (p.v ⟨a, by omega⟩) (p.v ⟨a + d, by omega⟩)
  | a, 0, _ => Walk.nil
  | a, d + 1, h =>
    have hstep : G.Adj (p.v ⟨a, by omega⟩) (p.v ⟨a + 1, by omega⟩) :=
      p.adj ⟨a, by omega⟩
    Walk.cons hstep
      (Walk.copy (walkFwd p (a + 1) d (by omega)) rfl (by congr 1; apply Fin.ext; dsimp; omega))

/-- Build a `G.Walk` backward along `p` from index `w + d` down to `w`. -/
private def walkBwd {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (w d : ℕ) (h : w + d ≤ L), G.Walk (p.v ⟨w + d, by omega⟩) (p.v ⟨w, by omega⟩)
  | w, 0, _ => Walk.nil
  | w, d + 1, h =>
    have hstep : G.Adj (p.v ⟨w + (d + 1), by omega⟩) (p.v ⟨w + d, by omega⟩) :=
      (p.adj ⟨w + d, by omega⟩).symm
    Walk.cons hstep (walkBwd p w d (by omega))

private lemma walkFwd_support_subset {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (a d : ℕ) (h : a + d ≤ L) (u : V),
      u ∈ (walkFwd p a d h).support → ∃ k : Fin (L + 1), a ≤ k.val ∧ k.val ≤ a + d ∧ p.v k = u
  | a, 0, h, u, hu => by
    simp only [walkFwd, Walk.support_nil, List.mem_singleton] at hu
    exact ⟨⟨a, by omega⟩, le_rfl, le_rfl, hu.symm⟩
  | a, d + 1, h, u, hu => by
    simp only [walkFwd, Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨⟨a, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
    · rw [Walk.support_copy] at hu'
      obtain ⟨k, hk1, hk2, hku⟩ := walkFwd_support_subset p (a + 1) d (by omega) u hu'
      exact ⟨k, by omega, by omega, hku⟩

private lemma walkFwd_isPath {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (a d : ℕ) (h : a + d ≤ L), (walkFwd p a d h).IsPath
  | a, 0, _ => Walk.IsPath.nil
  | a, d + 1, h => by
    dsimp only [walkFwd]
    refine Walk.IsPath.cons ?_ ?_
    · rw [Walk.isPath_copy]
      exact walkFwd_isPath p (a + 1) d (by omega)
    · rw [Walk.support_copy]
      intro hmem
      obtain ⟨k, hk1, _, hkeq⟩ := walkFwd_support_subset p (a + 1) d (by omega) _ hmem
      have := congrArg Fin.val (p.inj hkeq)
      dsimp only at this
      omega

private lemma walkFwd_edges {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (a d : ℕ) (h : a + d ≤ L) (e : Sym2 V),
      e ∈ (walkFwd p a d h).edges →
      ∃ k : Fin L, a ≤ k.val ∧ k.val < a + d ∧ e = s(p.v k.castSucc, p.v k.succ)
  | a, 0, _, e, he => by simp [walkFwd] at he
  | a, d + 1, h, e, he => by
    simp only [walkFwd, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨⟨a, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
    · rw [Walk.edges_copy] at he'
      obtain ⟨k, hk1, hk2, hke⟩ := walkFwd_edges p (a + 1) d (by omega) e he'
      exact ⟨k, by omega, by omega, hke⟩

private lemma walkBwd_support_subset {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (w d : ℕ) (h : w + d ≤ L) (u : V),
      u ∈ (walkBwd p w d h).support → ∃ k : Fin (L + 1), w ≤ k.val ∧ k.val ≤ w + d ∧ p.v k = u
  | w, 0, h, u, hu => by
    simp only [walkBwd, Walk.support_nil, List.mem_singleton] at hu
    exact ⟨⟨w, by omega⟩, le_rfl, le_rfl, hu.symm⟩
  | w, d + 1, h, u, hu => by
    simp only [walkBwd, Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨⟨w + (d + 1), by omega⟩, by dsimp; omega, le_rfl, rfl⟩
    · obtain ⟨k, hk1, hk2, hku⟩ := walkBwd_support_subset p w d (by omega) u hu'
      exact ⟨k, hk1, by omega, hku⟩

private lemma walkBwd_isPath {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (w d : ℕ) (h : w + d ≤ L), (walkBwd p w d h).IsPath
  | w, 0, _ => Walk.IsPath.nil
  | w, d + 1, h => by
    dsimp only [walkBwd]
    refine Walk.IsPath.cons (walkBwd_isPath p w d (by omega)) ?_
    intro hmem
    obtain ⟨k, _, hk2, hkeq⟩ := walkBwd_support_subset p w d (by omega) _ hmem
    have := congrArg Fin.val (p.inj hkeq)
    dsimp only at this
    omega

private lemma walkBwd_edges {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L) :
    ∀ (w d : ℕ) (h : w + d ≤ L) (e : Sym2 V),
      e ∈ (walkBwd p w d h).edges →
      ∃ k : Fin L, w ≤ k.val ∧ k.val < w + d ∧ e = s(p.v k.castSucc, p.v k.succ)
  | w, 0, _, e, he => by simp [walkBwd] at he
  | w, d + 1, h, e, he => by
    simp only [walkBwd, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨⟨w + d, by omega⟩, by dsimp; omega, by dsimp; omega, Sym2.eq_swap⟩
    · obtain ⟨k, hk1, hk2, hke⟩ := walkBwd_edges p w d (by omega) e he'
      exact ⟨k, hk1, by omega, hke⟩

/-- Append a single chord `p(w) — p(z)` to `walkBwd p w d` (where `w + d < z`). -/
private lemma walkBwd_append_chord_isPath {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (p : SPath G L) (w d : ℕ) (hwd : w + d ≤ L) (z : Fin (L + 1)) (hdz : w + d < z.val)
    (hadj : G.Adj (p.v ⟨w, by omega⟩) (p.v z)) :
    ((walkBwd p w d hwd).append (Walk.cons hadj Walk.nil)).IsPath := by
  rw [Walk.isPath_def]
  have hsup : ((walkBwd p w d hwd).append (Walk.cons hadj Walk.nil)).support =
      (walkBwd p w d hwd).support ++ [p.v z] := by
    rw [Walk.support_append]
    simp
  rw [hsup, List.nodup_append]
  refine ⟨(walkBwd_isPath p w d hwd).support_nodup, List.nodup_singleton _, ?_⟩
  intro u hu b hb heq
  subst heq
  have huz : u = p.v z := List.mem_singleton.mp hb
  subst huz
  obtain ⟨k, _, hk2, hkeq⟩ := walkBwd_support_subset p w d hwd _ hu
  have := congrArg Fin.val (p.inj hkeq)
  omega

/-- A chain edge `s(p k, p (k+1))` equals another `s(p k', p (k'+1))` iff `k = k'`. -/
private lemma chain_edge_eq_iff {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L)
    (k₁ k₂ : Fin L) :
    s(p.v k₁.castSucc, p.v k₁.succ) = s(p.v k₂.castSucc, p.v k₂.succ) ↔ k₁ = k₂ := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val (p.inj h1))
    · have e1 := congrArg Fin.val (p.inj h1)
      have e2 := congrArg Fin.val (p.inj h2)
      simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
      omega
  · rintro rfl; rfl

/-- A chord edge `s(p a, p b)` with `a + 1 < b` never equals a chain edge `s(p k, p (k+1))`. -/
private lemma chord_ne_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L)
    (a b : Fin (L + 1)) (hab : a.val + 1 < b.val) (k : Fin L) :
    s(p.v a, p.v b) ≠ s(p.v k.castSucc, p.v k.succ) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := congrArg Fin.val (p.inj h1)
    have e2 := congrArg Fin.val (p.inj h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    omega
  · have e1 := congrArg Fin.val (p.inj h1)
    have e2 := congrArg Fin.val (p.inj h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    omega

/-- Two chords with distinct unordered index pairs are distinct edges. -/
private lemma chord_ne_chord {V : Type*} {G : SimpleGraph V} {L : ℕ} (p : SPath G L)
    (a₁ b₁ a₂ b₂ : Fin (L + 1)) (h1 : a₁.val < b₁.val) (h2 : a₂.val < b₂.val)
    (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    s(p.v a₁, p.v b₁) ≠ s(p.v a₂, p.v b₂) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne.elim (fun h' => h' (p.inj ha)) (fun h' => h' (p.inj hb))
  · have ea := congrArg Fin.val (p.inj ha)
    have eb := congrArg Fin.val (p.inj hb)
    omega

/-- Every neighbor of the endpoint of a longest path lies on the path. -/
private lemma endpoint_nbr_on_longest {V : Type} [Fintype V] {G : SimpleGraph V} {L : ℕ}
    (hmaxL : ∀ L', Nonempty (SPath G L') → L' ≤ L)
    (p : SPath G L) {u : V} (hadj : G.Adj (p.v (Fin.last L)) u) :
    ∃ j : Fin (L + 1), p.v j = u := by
  by_contra hnot
  push Not at hnot
  let v' : Fin (L + 2) → V := fun i =>
    if h : i.val ≤ L then p.v ⟨i.val, by omega⟩ else u
  have hv'_inj : Function.Injective v' := by
    intro i j heq
    dsimp only [v'] at heq
    by_cases hi : i.val ≤ L <;> by_cases hj : j.val ≤ L
    · rw [dif_pos hi, dif_pos hj] at heq
      have := congrArg Fin.val (p.inj heq)
      exact Fin.ext this
    · rw [dif_pos hi, dif_neg hj] at heq
      exact absurd heq (hnot _)
    · rw [dif_neg hi, dif_pos hj] at heq
      exact absurd heq.symm (hnot _)
    · exact Fin.ext (by omega)
  have hv'_adj : ∀ i : Fin (L + 1), G.Adj (v' i.castSucc) (v' i.succ) := by
    intro i
    dsimp only [v', Fin.val_castSucc, Fin.val_succ]
    by_cases hi : i.val + 1 ≤ L
    · rw [dif_pos (by omega), dif_pos hi]
      exact p.adj ⟨i.val, by omega⟩
    · rw [dif_pos (by omega), dif_neg hi]
      have hlast : (⟨i.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp; omega)
      rw [hlast]
      exact hadj
  have hle := hmaxL (L + 1) ⟨⟨v', hv'_inj, hv'_adj⟩⟩
  omega

/-- Pósa rotation of `p` at neighbor `y` of `p(L)` (with `y < L`). -/
private def posaRotate {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (p : SPath G L) (y : ℕ) (hyL : y < L)
    (hyadj : G.Adj (p.v ⟨y, by omega⟩) (p.v (Fin.last L))) : SPath G L where
  v := fun i => if h : i.val ≤ y then p.v ⟨i.val, by omega⟩ else p.v ⟨L + y + 1 - i.val, by omega⟩
  inj := by
    intro i j heq
    by_cases hi : i.val ≤ y <;> by_cases hj : j.val ≤ y
    · simp only [dif_pos hi, dif_pos hj] at heq
      exact Fin.ext (congrArg Fin.val (p.inj heq))
    · simp only [dif_pos hi, dif_neg hj] at heq
      have := congrArg Fin.val (p.inj heq); dsimp only at this; omega
    · simp only [dif_neg hi, dif_pos hj] at heq
      have := congrArg Fin.val (p.inj heq); dsimp only at this; omega
    · simp only [dif_neg hi, dif_neg hj] at heq
      have := congrArg Fin.val (p.inj heq); dsimp only at this; exact Fin.ext (by omega)
  adj := by
    intro i
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hi : i.val < y
    · rw [dif_pos (by omega), dif_pos (by omega)]
      exact p.adj i
    · by_cases hieq : i.val = y
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have h1 : (⟨i.val, by omega⟩ : Fin (L + 1)) = ⟨y, by omega⟩ := Fin.ext hieq
        have h2 : (⟨L + y + 1 - (i.val + 1), by omega⟩ : Fin (L + 1)) = Fin.last L :=
          Fin.ext (by simp; omega)
        rw [h1, h2]
        exact hyadj
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have hk : L + y - i.val < L := by omega
        have hstep := (p.adj ⟨L + y - i.val, hk⟩).symm
        have h1 : (⟨L + y - i.val, hk⟩ : Fin L).succ = ⟨L + y + 1 - i.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨L + y - i.val, hk⟩ : Fin L).castSucc = ⟨L + y + 1 - (i.val + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2] at hstep
        exact hstep

/-- Package 4 injective vertices, 6 simple paths, and 15 pairwise edge-disjointness proofs
into `ImmersesComplete G 4`. -/
private lemma mkImmerses4 {V : Type} {G : SimpleGraph V}
    (φ : Fin 4 → V) (hφ : Function.Injective φ)
    (P01 : G.Walk (φ 0) (φ 1)) (P02 : G.Walk (φ 0) (φ 2)) (P03 : G.Walk (φ 0) (φ 3))
    (P12 : G.Walk (φ 1) (φ 2)) (P13 : G.Walk (φ 1) (φ 3)) (P23 : G.Walk (φ 2) (φ 3))
    (hp01 : P01.IsPath) (hp02 : P02.IsPath) (hp03 : P03.IsPath)
    (hp12 : P12.IsPath) (hp13 : P13.IsPath) (hp23 : P23.IsPath)
    (d01_02 : P01.edges.Disjoint P02.edges) (d01_03 : P01.edges.Disjoint P03.edges)
    (d01_12 : P01.edges.Disjoint P12.edges) (d01_13 : P01.edges.Disjoint P13.edges)
    (d01_23 : P01.edges.Disjoint P23.edges) (d12_02 : P12.edges.Disjoint P02.edges)
    (d12_03 : P12.edges.Disjoint P03.edges) (d12_13 : P12.edges.Disjoint P13.edges)
    (d12_23 : P12.edges.Disjoint P23.edges) (d23_02 : P23.edges.Disjoint P02.edges)
    (d23_03 : P23.edges.Disjoint P03.edges) (d23_13 : P23.edges.Disjoint P13.edges)
    (d03_02 : P03.edges.Disjoint P02.edges) (d03_13 : P03.edges.Disjoint P13.edges)
    (d13_02 : P13.edges.Disjoint P02.edges) :
    ImmersesComplete G 4 := by
  let P : ∀ i j : Fin 4, G.Walk (φ i) (φ j) := fun i j =>
    match i, j with
    | 0, 1 => P01
    | 0, 2 => P02
    | 0, 3 => P03
    | 1, 2 => P12
    | 1, 3 => P13
    | 2, 3 => P23
    | 0, 0 => Walk.nil
    | 1, 1 => Walk.nil
    | 2, 2 => Walk.nil
    | 3, 3 => Walk.nil
    | 1, 0 => P01.reverse
    | 2, 0 => P02.reverse
    | 3, 0 => P03.reverse
    | 2, 1 => P12.reverse
    | 3, 1 => P13.reverse
    | 3, 2 => P23.reverse
  have hpair : ∀ (a b : Fin 4), a < b →
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by decide
  refine ⟨φ, hφ, P, ?_, ?_⟩
  · intro i j hij
    rcases hpair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp01
    · exact hp02
    · exact hp03
    · exact hp12
    · exact hp13
    · exact hp23
  · intro i j i' j' hij hij' hne
    rcases hpair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hpair i' j' hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact (hne rfl).elim
      | exact d01_02 | exact d01_02.symm
      | exact d01_03 | exact d01_03.symm
      | exact d01_12 | exact d01_12.symm
      | exact d01_13 | exact d01_13.symm
      | exact d01_23 | exact d01_23.symm
      | exact d12_02 | exact d12_02.symm
      | exact d12_03 | exact d12_03.symm
      | exact d12_13 | exact d12_13.symm
      | exact d12_23 | exact d12_23.symm
      | exact d23_02 | exact d23_02.symm
      | exact d23_03 | exact d23_03.symm
      | exact d23_13 | exact d23_13.symm
      | exact d03_02 | exact d03_02.symm
      | exact d03_13 | exact d03_13.symm
      | exact d13_02 | exact d13_02.symm

end OMA.P_opg_coloring_and_immersion_R1_H1_R1_H1

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open OMA.P_opg_coloring_and_immersion_R1_H1_R1_H1
open scoped Classical

theorem OMA.solution : OMA.R_opg_coloring_and_immersion_R1_H1_R1.H1 := by
  intro V _ G hne hdeg
  -- Step 1: Maximum path length `L`
  let lengths : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun l => Nonempty (SPath G l)
  have h0_mem : 0 ∈ lengths := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    obtain ⟨v₀⟩ := hne
    exact ⟨⟨fun _ => v₀, fun i j _ => Fin.ext (by omega), fun i => i.elim0⟩⟩
  have hmax_ex := lengths.exists_max_image id ⟨0, h0_mem⟩
  obtain ⟨L, hL_mem, hL_max⟩ := hmax_ex
  have hmaxL : ∀ L', Nonempty (SPath G L') → L' ≤ L := by
    intro L' ⟨p'⟩
    have hL'_le : L' + 1 ≤ Fintype.card V := by
      have := Fintype.card_le_of_injective p'.v p'.inj
      simpa using this
    exact hL_max L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨p'⟩⟩)
  -- Step 2: Among longest paths of length L, maximize earliest neighbor index of endpoint
  let earliest (p : SPath G L) : ℕ :=
    ((Finset.univ.filter fun j : Fin (L + 1) => G.Adj (p.v j) (p.v (Fin.last L))).image Fin.val).min' (by
      have h3 := hdeg (p.v (Fin.last L))
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset V).filter (G.Adj (p.v (Fin.last L)))).card)
      have hadj : G.Adj (p.v (Fin.last L)) u := (Finset.mem_filter.mp hu).2
      obtain ⟨j, rfl⟩ := endpoint_nbr_on_longest hmaxL p hadj
      exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩⟩)
  have hearliest_adj : ∀ p : SPath G L,
      ∃ hx : earliest p < L + 1, G.Adj (p.v ⟨earliest p, hx⟩) (p.v (Fin.last L)) := by
    intro p
    have hmem : earliest p ∈ (Finset.univ.filter fun j : Fin (L + 1) => G.Adj (p.v j) (p.v (Fin.last L))).image Fin.val :=
      Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    refine ⟨hjeq ▸ j.isLt, ?_⟩
    have hfin : (⟨earliest p, hjeq ▸ j.isLt⟩ : Fin (L + 1)) = j := Fin.ext hjeq.symm
    rw [hfin]
    exact (Finset.mem_filter.mp hj).2
  have hearliest_le : ∀ (p : SPath G L) (j : Fin (L + 1)),
      G.Adj (p.v j) (p.v (Fin.last L)) → earliest p ≤ j.val := by
    intro p j hj
    exact Finset.min'_le _ j.val (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
  let earVals : Finset ℕ := (Finset.range (L + 1)).filter fun e => ∃ p : SPath G L, earliest p = e
  have hearVals_ne : earVals.Nonempty := by
    obtain ⟨p₀⟩ := (Finset.mem_filter.mp hL_mem).2
    obtain ⟨hx, _⟩ := hearliest_adj p₀
    exact ⟨earliest p₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, p₀, rfl⟩⟩
  obtain ⟨x, hx_mem, hx_max⟩ := earVals.exists_max_image id hearVals_ne
  obtain ⟨p, hpx⟩ := (Finset.mem_filter.mp hx_mem).2
  have hx_lt : x < L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hx_mem).1
  have hx_adj : G.Adj (p.v ⟨x, hx_lt⟩) (p.v (Fin.last L)) := by
    obtain ⟨hx', hadj⟩ := hearliest_adj p
    have : (⟨x, hx_lt⟩ : Fin (L + 1)) = ⟨earliest p, hx'⟩ := Fin.ext hpx.symm
    rw [this]; exact hadj
  -- Step 3: Endpoint p(L) has ≥ 3 distinct neighbors in Fin L, so L ≥ 3 and there is a middle neighbor y
  let nbrIdx : Finset (Fin (L + 1)) :=
    Finset.univ.filter fun j : Fin (L + 1) => G.Adj (p.v j) (p.v (Fin.last L))
  have hnbr_card : 3 ≤ nbrIdx.card := by
    have hsub : ((Finset.univ : Finset V).filter (G.Adj (p.v (Fin.last L)))) ⊆ nbrIdx.image p.v := by
      intro u hu
      have hadj : G.Adj (p.v (Fin.last L)) u := (Finset.mem_filter.mp hu).2
      obtain ⟨j, rfl⟩ := endpoint_nbr_on_longest hmaxL p hadj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.inj] at hle
    exact le_trans (hdeg (p.v (Fin.last L))) hle
  have hnbr_lt : ∀ j ∈ nbrIdx, j.val < L := by
    intro j hj
    have hadj := (Finset.mem_filter.mp hj).2
    have hne : j ≠ Fin.last L := fun h => hadj.ne (congrArg p.v h)
    have hlt := j.isLt
    have hne_val : j.val ≠ L := fun h => hne (Fin.ext (by simp [h]))
    omega
  have hL3 : 3 ≤ L := by
    have hsub : nbrIdx.image Fin.val ⊆ Finset.range L := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (hnbr_lt j hj)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hle
    omega
  have hx_lt_L : x < L := hnbr_lt ⟨x, hx_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_adj⟩)
  -- Find a middle neighbor y with x < y < L - 1
  have hmid_ex : ∃ j ∈ nbrIdx, x < j.val ∧ j.val < L - 1 := by
    let ends : Finset (Fin (L + 1)) := {⟨x, hx_lt⟩, ⟨L - 1, by omega⟩}
    have hends_card : ends.card ≤ 2 := Finset.card_le_two
    have hdiff_pos : 0 < (nbrIdx \ ends).card := by
      have := Finset.card_sdiff_add_card_inter nbrIdx ends
      have := Finset.card_le_card (Finset.inter_subset_right : nbrIdx ∩ ends ⊆ ends)
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hdiff_pos
    rcases Finset.mem_sdiff.mp hj with ⟨hjN, hjE⟩
    have hj_ge : x ≤ j.val := hpx ▸ hearliest_le p j (Finset.mem_filter.mp hjN).2
    have hj_lt : j.val < L := hnbr_lt j hjN
    have hj_nex : j.val ≠ x := fun h => hjE (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hj_nel : j.val ≠ L - 1 := fun h =>
      hjE (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
    exact ⟨j, hjN, by omega, by omega⟩
  obtain ⟨yFin, hyN, hxy, hyL1⟩ := hmid_ex
  let y : ℕ := yFin.val
  have hy_adj : G.Adj (p.v ⟨y, by omega⟩) (p.v (Fin.last L)) := (Finset.mem_filter.mp hyN).2
  let z : ℕ := y + 1
  -- Step 4: Pósa rotation at y gives a longest path q with endpoint p(z) and earliest(q) ≤ x
  let q : SPath G L := posaRotate p y (by omega) hy_adj
  have hq_ear_le : earliest q ≤ x := by
    obtain ⟨hqx, _⟩ := hearliest_adj q
    exact hx_max (earliest q) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqx, q, rfl⟩)
  let w : ℕ := earliest q
  have hw_le_x : w ≤ x := hq_ear_le
  have hwz_adj : G.Adj (p.v ⟨w, by omega⟩) (p.v ⟨z, by omega⟩) := by
    obtain ⟨hwlt, hqadj⟩ := hearliest_adj q
    have hqw : q.v ⟨w, hwlt⟩ = p.v ⟨w, by omega⟩ := by
      dsimp only [q, posaRotate]
      rw [dif_pos (by omega)]
    have hqL : q.v (Fin.last L) = p.v ⟨z, by omega⟩ := by
      dsimp only [q, posaRotate]
      rw [dif_neg (by simp; omega)]
      congr 1; apply Fin.ext; simp [z]; omega
    rw [hqw, hqL] at hqadj
    exact hqadj
  -- Step 5: Assemble the 4 branch vertices and 6 edge-disjoint simple paths!
  let idx4 : Fin 4 → Fin (L + 1) := ![⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, Fin.last L]
  have hidx4_inj : Function.Injective idx4 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals (exfalso; have h := congrArg Fin.val hab; dsimp [idx4, z] at h; omega)
  let φ : Fin 4 → V := fun i => p.v (idx4 i)
  have hφ_inj : Function.Injective φ := p.inj.comp hidx4_inj
  -- The 6 paths for i < j:
  let P01 : G.Walk (φ 0) (φ 1) :=
    (walkFwd p x (y - x) (by omega)).copy rfl (by simp [φ, idx4]; congr 1; apply Fin.ext; dsimp; omega)
  let P12 : G.Walk (φ 1) (φ 2) :=
    Walk.cons (show G.Adj (φ 1) (φ 2) from p.adj ⟨y, by omega⟩) Walk.nil
  let P23 : G.Walk (φ 2) (φ 3) :=
    (walkFwd p z (L - z) (by omega)).copy rfl (by simp [φ, idx4]; congr 1; apply Fin.ext; simp; omega)
  let P03 : G.Walk (φ 0) (φ 3) :=
    Walk.cons (show G.Adj (φ 0) (φ 3) from hx_adj) Walk.nil
  let P13 : G.Walk (φ 1) (φ 3) :=
    Walk.cons (show G.Adj (φ 1) (φ 3) from hy_adj) Walk.nil
  let P02 : G.Walk (φ 0) (φ 2) :=
    ((walkBwd p w (x - w) (by omega)).append (Walk.cons hwz_adj Walk.nil)).copy
      (by simp [φ, idx4]; congr 1; apply Fin.ext; dsimp; omega) rfl
  -- Edge characterizations for the 6 paths
  have hE01 : ∀ e ∈ P01.edges, ∃ k : Fin L, x ≤ k.val ∧ k.val < y ∧ e = s(p.v k.castSucc, p.v k.succ) := by
    intro e he
    have he' : e ∈ (walkFwd p x (y - x) (by omega)).edges := by
      have hcopy := Walk.edges_copy (walkFwd p x (y - x) (by omega))
        (rfl : p.v ⟨x, by omega⟩ = φ 0)
        (by simp [φ, idx4]; congr 1; apply Fin.ext; dsimp; omega : p.v ⟨x + (y - x), by omega⟩ = φ 1)
      exact hcopy ▸ he
    obtain ⟨k, h1, h2, h3⟩ := walkFwd_edges p x (y - x) (by omega) e he'
    exact ⟨k, h1, by omega, h3⟩
  have hE12 : ∀ e ∈ P12.edges, e = s(p.v (⟨y, by omega⟩ : Fin L).castSucc, p.v (⟨y, by omega⟩ : Fin L).succ) := by
    intro e he; simp [P12, φ, idx4, z] at he; exact he
  have hE23 : ∀ e ∈ P23.edges, ∃ k : Fin L, z ≤ k.val ∧ k.val < L ∧ e = s(p.v k.castSucc, p.v k.succ) := by
    intro e he
    have he' : e ∈ (walkFwd p z (L - z) (by omega)).edges := by
      have hcopy := Walk.edges_copy (walkFwd p z (L - z) (by omega))
        (rfl : p.v ⟨z, by omega⟩ = φ 2)
        (by simp [φ, idx4]; congr 1; apply Fin.ext; simp; omega : p.v ⟨z + (L - z), by omega⟩ = φ 3)
      exact hcopy ▸ he
    obtain ⟨k, h1, h2, h3⟩ := walkFwd_edges p z (L - z) (by omega) e he'
    exact ⟨k, h1, by omega, h3⟩
  have hE03 : ∀ e ∈ P03.edges, e = s(p.v ⟨x, by omega⟩, p.v (Fin.last L)) := by
    intro e he; simp [P03, φ, idx4] at he; exact he
  have hE13 : ∀ e ∈ P13.edges, e = s(p.v ⟨y, by omega⟩, p.v (Fin.last L)) := by
    intro e he; simp [P13, φ, idx4] at he; exact he
  have hE02 : ∀ e ∈ P02.edges,
      (∃ k : Fin L, w ≤ k.val ∧ k.val < x ∧ e = s(p.v k.castSucc, p.v k.succ)) ∨
      e = s(p.v ⟨w, by omega⟩, p.v ⟨z, by omega⟩) := by
    intro e he
    have he' : e ∈ (walkBwd p w (x - w) (by omega)).edges ∨
        e ∈ (Walk.cons hwz_adj Walk.nil).edges := by
      have hcopy := Walk.edges_copy ((walkBwd p w (x - w) (by omega)).append (Walk.cons hwz_adj Walk.nil))
        (by simp [φ, idx4]; congr 1; apply Fin.ext; dsimp; omega : p.v ⟨w + (x - w), by omega⟩ = φ 0)
        (rfl : p.v ⟨z, by omega⟩ = φ 2)
      have h1 : e ∈ ((walkBwd p w (x - w) (by omega)).append (Walk.cons hwz_adj Walk.nil)).edges :=
        hcopy ▸ he
      rwa [Walk.edges_append, List.mem_append] at h1
    rcases he' with h1 | h2
    · obtain ⟨k, hk1, hk2, hke⟩ := walkBwd_edges p w (x - w) (by omega) e h1
      exact Or.inl ⟨k, hk1, by omega, hke⟩
    · simp at h2; exact Or.inr h2
  -- Helper: any two of the 6 paths are edge-disjoint
  have hD_01_12 : P01.edges.Disjoint P12.edges := fun e h1 h2 => by
    obtain ⟨k, _, hk2, rfl⟩ := hE01 e h1
    have h := congrArg Fin.val ((chain_edge_eq_iff p k ⟨y, by omega⟩).mp (hE12 _ h2))
    dsimp only [y] at h; omega
  have hD_01_23 : P01.edges.Disjoint P23.edges := fun e h1 h2 => by
    obtain ⟨k1, _, hk1, rfl⟩ := hE01 e h1
    obtain ⟨k2, hk2, _, heq⟩ := hE23 _ h2
    have := congrArg Fin.val ((chain_edge_eq_iff p k1 k2).mp heq); omega
  have hD_01_03 : P01.edges.Disjoint P03.edges := fun e h1 h2 => by
    obtain ⟨k, _, _, rfl⟩ := hE01 e h1
    exact chord_ne_chain p ⟨x, by omega⟩ (Fin.last L) (by simp; omega) k (hE03 _ h2).symm
  have hD_01_13 : P01.edges.Disjoint P13.edges := fun e h1 h2 => by
    obtain ⟨k, _, _, rfl⟩ := hE01 e h1
    exact chord_ne_chain p ⟨y, by omega⟩ (Fin.last L) (by simp; omega) k (hE13 _ h2).symm
  have hD_01_02 : P01.edges.Disjoint P02.edges := fun e h1 h2 => by
    obtain ⟨k1, hk1, _, rfl⟩ := hE01 e h1
    rcases hE02 _ h2 with ⟨k2, _, hk2, heq⟩ | heq
    · have := congrArg Fin.val ((chain_edge_eq_iff p k1 k2).mp heq); omega
    · exact chord_ne_chain p ⟨w, by omega⟩ ⟨z, by omega⟩ (by simp [z]; omega) k1 heq.symm
  have hD_12_23 : P12.edges.Disjoint P23.edges := fun e h1 h2 => by
    have h1' := hE12 e h1; subst h1'
    obtain ⟨k2, hk2, _, heq⟩ := hE23 _ h2
    have := congrArg Fin.val ((chain_edge_eq_iff p ⟨y, by omega⟩ k2).mp heq); dsimp [z] at *; omega
  have hD_12_03 : P12.edges.Disjoint P03.edges := fun e h1 h2 => by
    have h1' := hE12 e h1; subst h1'
    exact chord_ne_chain p ⟨x, by omega⟩ (Fin.last L) (by simp; omega) ⟨y, by omega⟩ (hE03 _ h2).symm
  have hD_12_13 : P12.edges.Disjoint P13.edges := fun e h1 h2 => by
    have h1' := hE12 e h1; subst h1'
    exact chord_ne_chain p ⟨y, by omega⟩ (Fin.last L) (by simp; omega) ⟨y, by omega⟩ (hE13 _ h2).symm
  have hD_12_02 : P12.edges.Disjoint P02.edges := fun e h1 h2 => by
    have h1' := hE12 e h1; subst h1'
    rcases hE02 _ h2 with ⟨k2, _, hk2, heq⟩ | heq
    · have h := congrArg Fin.val ((chain_edge_eq_iff p ⟨y, by omega⟩ k2).mp heq)
      dsimp only [y] at h; omega
    · exact chord_ne_chain p ⟨w, by omega⟩ ⟨z, by omega⟩ (by simp [z]; omega) ⟨y, by omega⟩ heq.symm
  have hD_23_03 : P23.edges.Disjoint P03.edges := fun e h1 h2 => by
    obtain ⟨k, _, _, rfl⟩ := hE23 e h1
    exact chord_ne_chain p ⟨x, by omega⟩ (Fin.last L) (by simp; omega) k (hE03 _ h2).symm
  have hD_23_13 : P23.edges.Disjoint P13.edges := fun e h1 h2 => by
    obtain ⟨k, _, _, rfl⟩ := hE23 e h1
    exact chord_ne_chain p ⟨y, by omega⟩ (Fin.last L) (by simp; omega) k (hE13 _ h2).symm
  have hD_23_02 : P23.edges.Disjoint P02.edges := fun e h1 h2 => by
    obtain ⟨k1, hk1, _, rfl⟩ := hE23 e h1
    rcases hE02 _ h2 with ⟨k2, _, hk2, heq⟩ | heq
    · have := congrArg Fin.val ((chain_edge_eq_iff p k1 k2).mp heq); omega
    · exact chord_ne_chain p ⟨w, by omega⟩ ⟨z, by omega⟩ (by simp [z]; omega) k1 heq.symm
  have hD_03_13 : P03.edges.Disjoint P13.edges := fun e h1 h2 => by
    have h1' := hE03 e h1; subst h1'
    exact chord_ne_chord p ⟨x, by omega⟩ (Fin.last L) ⟨y, by omega⟩ (Fin.last L)
      (by simp; omega) (by simp; omega)
      (Or.inl (fun h => by have h' := congrArg Fin.val h; dsimp only [y] at h'; omega)) (hE13 _ h2)
  have hD_03_02 : P03.edges.Disjoint P02.edges := fun e h1 h2 => by
    have h1' := hE03 e h1; subst h1'
    rcases hE02 _ h2 with ⟨k2, _, _, heq⟩ | heq
    · exact chord_ne_chain p ⟨x, by omega⟩ (Fin.last L) (by simp; omega) k2 heq
    · exact chord_ne_chord p ⟨x, by omega⟩ (Fin.last L) ⟨w, by omega⟩ ⟨z, by omega⟩
        (by simp; omega) (by simp [z]; omega)
        (Or.inr (fun h => by have := congrArg Fin.val h; simp [z] at this; omega)) heq
  have hD_13_02 : P13.edges.Disjoint P02.edges := fun e h1 h2 => by
    have h1' := hE13 e h1; subst h1'
    rcases hE02 _ h2 with ⟨k2, _, _, heq⟩ | heq
    · exact chord_ne_chain p ⟨y, by omega⟩ (Fin.last L) (by simp; omega) k2 heq
    · exact chord_ne_chord p ⟨y, by omega⟩ (Fin.last L) ⟨w, by omega⟩ ⟨z, by omega⟩
        (by simp; omega) (by simp [z]; omega)
        (Or.inr (fun h => by have := congrArg Fin.val h; simp [z] at this; omega)) heq
  exact mkImmerses4 φ hφ_inj P01 P02 P03 P12 P13 P23
    ((Walk.isPath_copy ..).mpr (walkFwd_isPath p x (y - x) (by omega)))
    ((Walk.isPath_copy ..).mpr (walkBwd_append_chord_isPath p w (x - w) (by omega) ⟨z, by omega⟩ (by simp [z]; omega) hwz_adj))
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hφ_inj.ne (by decide : (0 : Fin 4) ≠ 3)]))
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hφ_inj.ne (by decide : (1 : Fin 4) ≠ 2)]))
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hφ_inj.ne (by decide : (1 : Fin 4) ≠ 3)]))
    ((Walk.isPath_copy ..).mpr (walkFwd_isPath p z (L - z) (by omega)))
    hD_01_02 hD_01_03 hD_01_12 hD_01_13 hD_01_23
    hD_12_02 hD_12_03 hD_12_13 hD_12_23
    hD_23_02 hD_23_03 hD_23_13
    hD_03_02 hD_03_13 hD_13_02
