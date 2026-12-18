import OMAReductions.R_opg_coloring_and_immersion_R1_H2_R2
import Mathlib

-- Credit: @longvvy

namespace OMA.P_opg_coloring_and_immersion_R1_H2_R2_H2

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open scoped Classical

/-- Transport an immersion of `K_t` along an injective graph homomorphism. -/
lemma imm_of_hom {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (f : G →g J) (hf : Function.Injective f) {t : ℕ}
    (h : ImmersesComplete G t) : ImmersesComplete J t := by
  obtain ⟨φ, hinj, P, hpath, hdisj⟩ := h
  refine ⟨f ∘ φ, hf.comp hinj, fun i j => (P i j).map f, ?_, ?_⟩
  · intro i j hij
    exact (hpath i j hij).map hf
  · intro i j i' j' hij hij' hne
    rw [Walk.edges_map, Walk.edges_map]
    exact (hdisj i j i' j' hij hij' hne).map (Sym2.map.injective hf)

lemma imm_of_le {V : Type} {G G' : SimpleGraph V} (hle : G ≤ G') {t : ℕ}
    (h : ImmersesComplete G t) : ImmersesComplete G' t :=
  imm_of_hom (Hom.ofLE hle) (fun _ _ h => h) h

lemma imm_one {V : Type} [Nonempty V] (G : SimpleGraph V) : ImmersesComplete G 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, fun _ _ => Walk.nil, ?_, ?_⟩
  · intro i j hij; omega
  · intro i j _ _ hij; omega

/-- A finite loopless multigraph on `Fin n`. -/
structure MGraph (n : ℕ) where
  mul : Fin n → Fin n → ℕ
  symm : ∀ u v, mul u v = mul v u
  loopless : ∀ v, mul v v = 0

namespace MGraph

noncomputable def ofSimple {n : ℕ} (G : SimpleGraph (Fin n)) : MGraph n where
  mul u v := if G.Adj u v then 1 else 0
  symm u v := by simp only [G.adj_comm]
  loopless v := if_neg (G.loopless.irrefl v)

def toSimple {n : ℕ} (M : MGraph n) : SimpleGraph (Fin n) where
  Adj u v := 0 < M.mul u v
  symm := ⟨fun u v h => by rw [M.symm]; exact h⟩
  loopless := ⟨fun v h => by rw [M.loopless] at h; omega⟩

def deg {n : ℕ} (M : MGraph n) (v : Fin n) : ℕ :=
  ∑ u : Fin n, M.mul v u

lemma deg_ofSimple {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (ofSimple G).deg v = ((univ : Finset (Fin n)).filter (G.Adj v)).card := by
  unfold deg ofSimple
  rw [Finset.card_filter]

def LE {n : ℕ} (M₁ M₂ : MGraph n) : Prop :=
  ∀ u v, M₁.mul u v ≤ M₂.mul u v

/-- `M` is immersed in the simple graph `G` if its edges can be realized as pairwise edge-disjoint
walks in `G`. -/
def Immerses {n : ℕ} (M : MGraph n) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ P : ∀ (u v : Fin n), u < v → Fin (M.mul u v) → G.Walk u v,
    ∀ u₁ v₁ (h₁ : u₁ < v₁) k₁ u₂ v₂ (h₂ : u₂ < v₂) k₂,
      (u₁, v₁, k₁.val) ≠ (u₂, v₂, k₂.val) →
      (P u₁ v₁ h₁ k₁).edges.Disjoint (P u₂ v₂ h₂ k₂).edges

lemma immerses_self {n : ℕ} (G : SimpleGraph (Fin n)) : Immerses (ofSimple G) G := by
  refine ⟨fun u v _ k => Walk.cons (by
    have hk := k.isLt; simp only [ofSimple] at hk; split_ifs at hk with h; exact h; omega) Walk.nil, ?_⟩
  intro u₁ v₁ h₁ k₁ u₂ v₂ h₂ k₂ hne e he₁ he₂
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₁ he₂
  subst he₁
  have hk1 : k₁.val = 0 := by
    have := k₁.isLt; simp only [ofSimple] at this; split_ifs at this <;> omega
  have hk2 : k₂.val = 0 := by
    have := k₂.isLt; simp only [ofSimple] at this; split_ifs at this <;> omega
  rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (by simp [hk1, hk2])
  · exact (lt_asymm h₁ h₂).elim

lemma immerses_of_le {n : ℕ} {M₁ M₂ : MGraph n} {G : SimpleGraph (Fin n)}
    (hle : LE M₁ M₂) (h : Immerses M₂ G) : Immerses M₁ G := by
  obtain ⟨P, hdisj⟩ := h
  refine ⟨fun u v huv k => P u v huv (Fin.castLE (hle u v) k), ?_⟩
  intro u₁ v₁ h₁ k₁ u₂ v₂ h₂ k₂ hne
  exact hdisj u₁ v₁ h₁ _ u₂ v₂ h₂ _ hne

/-- Helper: given a walk family `P` on `u < v`, get an oriented walk between any `x ≠ y`. -/
private def orientWalk {n : ℕ} {M : MGraph n} {G : SimpleGraph (Fin n)}
    (P : ∀ (u v : Fin n), u < v → Fin (M.mul u v) → G.Walk u v)
    (x y : Fin n) (hxy : x ≠ y) (k : Fin (M.mul x y)) : G.Walk x y :=
  if h : x < y then
    P x y h k
  else
    (P y x (lt_of_le_of_ne (not_lt.mp h) hxy.symm) (k.cast (M.symm x y))).reverse

private lemma orientWalk_edges {n : ℕ} {M : MGraph n} {G : SimpleGraph (Fin n)}
    (P : ∀ (u v : Fin n), u < v → Fin (M.mul u v) → G.Walk u v)
    (x y : Fin n) (hxy : x ≠ y) (k : Fin (M.mul x y)) (e : Sym2 (Fin n)) :
    e ∈ (orientWalk P x y hxy k).edges ↔
      if h : x < y then e ∈ (P x y h k).edges
      else e ∈ (P y x (lt_of_le_of_ne (not_lt.mp h) hxy.symm) (k.cast (M.symm x y))).edges := by
  unfold orientWalk
  split_ifs with h
  · rfl
  · rw [Walk.edges_reverse, List.mem_reverse]

/-- Lift a walk in `M.toSimple` to a walk in `G` using copy `0` of each edge. -/
private def liftSimpleWalk {n : ℕ} {M : MGraph n} {G : SimpleGraph (Fin n)}
    (P : ∀ (u v : Fin n), u < v → Fin (M.mul u v) → G.Walk u v) :
    ∀ {a b : Fin n}, M.toSimple.Walk a b → G.Walk a b
  | _, _, Walk.nil => Walk.nil
  | x, _, Walk.cons (v := y) hxy rest =>
      (orientWalk P x y (M.toSimple.ne_of_adj hxy) ⟨0, hxy⟩).append (liftSimpleWalk P rest)

private lemma liftSimpleWalk_edges {n : ℕ} {M : MGraph n} {G : SimpleGraph (Fin n)}
    (P : ∀ (u v : Fin n), u < v → Fin (M.mul u v) → G.Walk u v) :
    ∀ {a b : Fin n} (w : M.toSimple.Walk a b) (e : Sym2 (Fin n)),
      e ∈ (liftSimpleWalk P w).edges →
      ∃ x y : Fin n, ∃ (hxy : x < y) (hm : 0 < M.mul x y),
        s(x, y) ∈ w.edges ∧ e ∈ (P x y hxy ⟨0, hm⟩).edges
  | _, _, Walk.nil, e, he => by simp [liftSimpleWalk] at he
  | x, _, Walk.cons (v := y) hxy rest, e, he => by
      simp only [liftSimpleWalk, Walk.edges_append, List.mem_append] at he
      rcases he with h1 | h2
      · rw [orientWalk_edges] at h1
        split_ifs at h1 with hlt
        · exact ⟨x, y, hlt, hxy, by simp, h1⟩
        · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) (M.toSimple.ne_of_adj hxy).symm
          have hm : 0 < M.mul y x := by rwa [M.symm]
          refine ⟨y, x, hgt, hm, ?_, ?_⟩
          · simp [Sym2.eq_swap]
          · exact h1
      · obtain ⟨u, v, huv, hm, hmem, heP⟩ := liftSimpleWalk_edges P rest e h2
        exact ⟨u, v, huv, hm, List.mem_cons_of_mem _ hmem, heP⟩

/-- If `M` immerses in `G` and `M.toSimple` immerses `K_t`, then `G` immerses `K_t`. -/
lemma immersesComplete_of_immerses {n t : ℕ} {M : MGraph n} {G : SimpleGraph (Fin n)}
    (hMG : Immerses M G) (hKt : ImmersesComplete M.toSimple t) : ImmersesComplete G t := by
  obtain ⟨P, hdisj⟩ := hMG
  obtain ⟨φ, hinj, Q, _, hQdisj⟩ := hKt
  refine ⟨φ, hinj, fun i j => (liftSimpleWalk P (Q i j)).bypass, fun _ _ _ => Walk.bypass_isPath _, ?_⟩
  intro i j i' j' hij hij' hne e he1 he2
  have h1 := Walk.edges_bypass_subset_edges _ he1
  have h2 := Walk.edges_bypass_subset_edges _ he2
  obtain ⟨x₁, y₁, hlt₁, hm₁, hmem₁, heP₁⟩ := liftSimpleWalk_edges P (Q i j) e h1
  obtain ⟨x₂, y₂, hlt₂, hm₂, hmem₂, heP₂⟩ := liftSimpleWalk_edges P (Q i' j') e h2
  have hneq : (x₁, y₁, (0 : ℕ)) ≠ (x₂, y₂, (0 : ℕ)) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, _⟩ := heq
    exact hQdisj i j i' j' hij hij' hne hmem₁ hmem₂
  exact hdisj x₁ y₁ hlt₁ ⟨0, hm₁⟩ x₂ y₂ hlt₂ ⟨0, hm₂⟩ hneq heP₁ heP₂

/-- Transitivity of immersion for simple graphs: if `M` immerses in `H` and `H` immerses in `G`,
then `M` immerses in `G`. -/
lemma immerses_trans {n : ℕ} {M₁ M₂ : MGraph n} {G : SimpleGraph (Fin n)}
    (h12 : Immerses M₁ M₂.toSimple) (h2G : Immerses M₂ G) : Immerses M₁ G := by
  obtain ⟨P₁, hd₁⟩ := h12
  obtain ⟨P₂, hd₂⟩ := h2G
  refine ⟨fun u v huv k => (liftSimpleWalk P₂ (P₁ u v huv k)).bypass, ?_⟩
  intro u₁ v₁ h₁ k₁ u₂ v₂ h₂ k₂ hne e he1 he2
  obtain ⟨x₁, y₁, hlt₁, hm₁, hmem₁, heP₁⟩ := liftSimpleWalk_edges P₂ _ e (Walk.edges_bypass_subset_edges _ he1)
  obtain ⟨x₂, y₂, hlt₂, hm₂, hmem₂, heP₂⟩ := liftSimpleWalk_edges P₂ _ e (Walk.edges_bypass_subset_edges _ he2)
  have hneq : (x₁, y₁, (0 : ℕ)) ≠ (x₂, y₂, (0 : ℕ)) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, _⟩ := heq
    exact hd₁ u₁ v₁ h₁ k₁ u₂ v₂ h₂ k₂ hne hmem₁ hmem₂
  exact hd₂ x₁ y₁ hlt₁ ⟨0, hm₁⟩ x₂ y₂ hlt₂ ⟨0, hm₂⟩ hneq heP₁ heP₂

/-- Split off one pair of edges `(u, v)` and `(v, w)` at vertex `v` (deleting loops if `u = w`). -/
def splitOff {n : ℕ} (M : MGraph n) (u v w : Fin n) : MGraph n where
  mul x y :=
    if u = w then
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then M.mul x y - 2 else M.mul x y
    else
      M.mul x y
        - (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0)
        - (if (x = v ∧ y = w) ∨ (x = w ∧ y = v) then 1 else 0)
        + (if (x = u ∧ y = w) ∨ (x = w ∧ y = u) then 1 else 0)
  symm x y := by
    have hsw : ∀ a b : Fin n, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by
      intro a b
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
             fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    by_cases huw : u = w
    · simp only [huw, ↓reduceIte, hsw w v, M.symm x y]
    · simp only [huw, ↓reduceIte, hsw u v, hsw v w, hsw u w, M.symm x y]
  loopless x := by
    by_cases huw : u = w
    · simp only [huw, ↓reduceIte, M.loopless]; split_ifs <;> omega
    · simp only [huw, ↓reduceIte, M.loopless]
      have h3 : ¬ ((x = u ∧ x = w) ∨ (x = w ∧ x = u)) := by
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩); exact huw h; exact huw h.symm
      rw [if_neg h3]; omega

lemma immerses_splitOff {n : ℕ} {M : MGraph n} {G : SimpleGraph (Fin n)}
    (hMG : Immerses M G) (u v w : Fin n) (huv : u ≠ v) (hvw : v ≠ w)
    (h1 : 1 ≤ M.mul u v) (h2 : 1 ≤ M.mul v w) (h12 : u = w → 2 ≤ M.mul u v) :
    Immerses (splitOff M u v w) G := by
  by_cases huw : u = w
  · subst huw
    refine immerses_of_le ?_ hMG
    intro x y
    dsimp only [splitOff]
    rw [if_pos rfl]
    split_ifs <;> omega
  · obtain ⟨P, hdisj⟩ := hMG
    have hmul_uv : M.mul u v = M.mul v u := M.symm u v
    have hmul_vw : M.mul v w = M.mul w v := M.symm v w
    let p1 : G.Walk u v := orientWalk P u v huv ⟨M.mul u v - 1, by omega⟩
    let p2 : G.Walk v w := orientWalk P v w hvw ⟨M.mul v w - 1, by omega⟩
    let pNew : G.Walk (min u w) (max u w) :=
      if h : u < w then
        have hmin : min u w = u := min_eq_left h.le
        have hmax : max u w = w := max_eq_right h.le
        (p1.append p2).copy hmin.symm hmax.symm
      else
        have hgt : w < u := lt_of_le_of_ne (not_lt.mp h) (Ne.symm huw)
        have hmin : min u w = w := min_eq_right hgt.le
        have hmax : max u w = u := max_eq_left hgt.le
        (p1.append p2).reverse.copy hmin.symm hmax.symm
    -- Helper: classify whether a triple `(x, y, k)` with `x < y` is the newly added edge
    have hnew_idx : ∀ x y : Fin n, x < y →
        (splitOff M u v w).mul x y =
          if (x = u ∧ y = w) ∨ (x = w ∧ y = u) then M.mul x y + 1
          else if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then M.mul x y - 1
          else if (x = v ∧ y = w) ∨ (x = w ∧ y = v) then M.mul x y - 1
          else M.mul x y := by
      intro x y hxy
      dsimp only [splitOff]
      rw [if_neg huw]
      have hne1 : ¬ (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ ((x = v ∧ y = w) ∨ (x = w ∧ y = v))) := by
        rintro ⟨⟨h1a, h1b⟩ | ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩
        · exact huv (h1a.symm.trans h2a)
        · exact huw (h1a.symm.trans h2a)
        · exact huw (h1b.symm.trans h2b)
        · exact hvw (h1a.symm.trans h2a)
      have hne2 : ¬ (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) := by
        rintro ⟨⟨h1a, h1b⟩ | ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩
        · exact hvw (h1b.symm.trans h2b)
        · exact huw (h1a.symm.trans h2a)
        · exact huv (h2a.symm.trans h1a)
        · exact hvw (h1a.symm.trans h2a)
      have hne3 : ¬ (((x = v ∧ y = w) ∨ (x = w ∧ y = v)) ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) := by
        rintro ⟨⟨h1a, h1b⟩ | ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩
        · exact huv (h2a.symm.trans h1a)
        · exact hvw (h1a.symm.trans h2a)
        · exact hvw (h1b.symm.trans h2b)
        · exact huv (h2b.symm.trans h1b)
      split_ifs <;> omega
    -- Map each `(x, y, k)` in `splitOff` to either an old walk `P x y hxy k` or `pNew`
    let Q : ∀ (x y : Fin n), x < y → Fin ((splitOff M u v w).mul x y) → G.Walk x y :=
      fun x y hxy k =>
        if hk : k.val < M.mul x y then
          P x y hxy ⟨k.val, hk⟩
        else
          have huw_xy : (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
            by_contra hnot
            have hle := hnew_idx x y hxy
            rw [if_neg hnot] at hle
            have := k.isLt
            split_ifs at hle <;> omega
          have hxmin : min u w = x := by
            rcases huw_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact min_eq_left hxy.le
            · exact min_eq_right hxy.le
          have hymax : max u w = y := by
            rcases huw_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact max_eq_right hxy.le
            · exact max_eq_left hxy.le
          pNew.copy hxmin hymax
    -- Note that every old index `(x, y, k)` used by `Q` is distinct from the two consumed indices
    have hold_ne_p1 : ∀ x y (hxy : x < y) (k : Fin ((splitOff M u v w).mul x y)),
        k.val < M.mul x y →
        (x, y, k.val) ≠ (min u v, max u v, M.mul u v - 1) := by
      intro x y hxy k hk heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hx, hy, hkval⟩ := heq
      have hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        rcases lt_or_gt_of_ne huv with h | h
        · rw [min_eq_left h.le] at hx; rw [max_eq_right h.le] at hy; exact Or.inl ⟨hx, hy⟩
        · rw [min_eq_right h.le] at hx; rw [max_eq_left h.le] at hy; exact Or.inr ⟨hx, hy⟩
      have hmul_eq : M.mul x y = M.mul u v := by
        rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']
        · rw [h1', h2', M.symm]
      have hnot_uw : ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) := by
        rintro (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) <;> rcases hpair with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact hvw (h2b.symm.trans h1b)
        · exact huv (h1a.symm.trans h2a)
        · exact huw (h2a.symm.trans h1a)
        · exact hvw (h2a.symm.trans h1a)
      have hsp := hnew_idx x y hxy
      rw [if_neg hnot_uw, if_pos hpair] at hsp
      have := k.isLt
      omega
    have hold_ne_p2 : ∀ x y (hxy : x < y) (k : Fin ((splitOff M u v w).mul x y)),
        k.val < M.mul x y →
        (x, y, k.val) ≠ (min v w, max v w, M.mul v w - 1) := by
      intro x y hxy k hk heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hx, hy, hkval⟩ := heq
      have hpair : (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
        rcases lt_or_gt_of_ne hvw with h | h
        · rw [min_eq_left h.le] at hx; rw [max_eq_right h.le] at hy; exact Or.inl ⟨hx, hy⟩
        · rw [min_eq_right h.le] at hx; rw [max_eq_left h.le] at hy; exact Or.inr ⟨hx, hy⟩
      have hmul_eq : M.mul x y = M.mul v w := by
        rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']
        · rw [h1', h2', M.symm]
      have hnot_uw : ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) := by
        rintro (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) <;> rcases hpair with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact huv (h1a.symm.trans h2a)
        · exact hvw (h2b.symm.trans h1b)
        · exact hvw (h2a.symm.trans h1a)
        · exact huv (h1b.symm.trans h2b)
      have hnot_uv : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
        rintro (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) <;> rcases hpair with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact huv (h1a.symm.trans h2a)
        · exact huw (h1a.symm.trans h2a)
        · exact huw (h1b.symm.trans h2b)
        · exact hvw (h1a.symm.trans h2a)
      have hsp := hnew_idx x y hxy
      rw [if_neg hnot_uw, if_neg hnot_uv, if_pos hpair] at hsp
      have := k.isLt
      omega
    have hpNew_edges : ∀ e : Sym2 (Fin n), e ∈ pNew.edges →
        e ∈ p1.edges ∨ e ∈ p2.edges := by
      intro e he
      dsimp only [pNew] at he
      split_ifs at he with h
      · rw [Walk.edges_copy, Walk.edges_append, List.mem_append] at he; exact he
      · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append] at he
        exact he
    have hp1_disj : ∀ x y (hxy : x < y) (k : Fin ((splitOff M u v w).mul x y)),
        (hk : k.val < M.mul x y) → (P x y hxy ⟨k.val, hk⟩).edges.Disjoint p1.edges := by
      intro x y hxy k hk e he1 he2
      have hne := hold_ne_p1 x y hxy k hk
      dsimp only [p1] at he2
      rw [orientWalk_edges] at he2
      split_ifs at he2 with hlt
      · apply hdisj x y hxy ⟨k.val, hk⟩ u v hlt ⟨M.mul u v - 1, by omega⟩ _ he1 he2
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hne
        exact hne
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
        apply hdisj x y hxy ⟨k.val, hk⟩ v u hgt ⟨M.mul u v - 1, by omega⟩ _ he1 he2
        rw [min_eq_right hgt.le, max_eq_left hgt.le] at hne
        exact hne
    have hp2_disj : ∀ x y (hxy : x < y) (k : Fin ((splitOff M u v w).mul x y)),
        (hk : k.val < M.mul x y) → (P x y hxy ⟨k.val, hk⟩).edges.Disjoint p2.edges := by
      intro x y hxy k hk e he1 he2
      have hne := hold_ne_p2 x y hxy k hk
      dsimp only [p2] at he2
      rw [orientWalk_edges] at he2
      split_ifs at he2 with hlt
      · apply hdisj x y hxy ⟨k.val, hk⟩ v w hlt ⟨M.mul v w - 1, by omega⟩ _ he1 he2
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hne
        exact hne
      · have hgt : w < v := lt_of_le_of_ne (not_lt.mp hlt) hvw.symm
        apply hdisj x y hxy ⟨k.val, hk⟩ w v hgt ⟨M.mul v w - 1, by omega⟩ _ he1 he2
        rw [min_eq_right hgt.le, max_eq_left hgt.le] at hne
        exact hne
    refine ⟨Q, ?_⟩
    intro x₁ y₁ h₁ k₁ x₂ y₂ h₂ k₂ hne e he1 he2
    dsimp only [Q] at he1 he2
    by_cases hk1 : k₁.val < M.mul x₁ y₁ <;> by_cases hk2 : k₂.val < M.mul x₂ y₂
    · rw [dif_pos hk1] at he1; rw [dif_pos hk2] at he2
      exact hdisj x₁ y₁ h₁ ⟨k₁.val, hk1⟩ x₂ y₂ h₂ ⟨k₂.val, hk2⟩ hne he1 he2
    · rw [dif_pos hk1] at he1; rw [dif_neg hk2, Walk.edges_copy] at he2
      rcases hpNew_edges e he2 with h | h
      · exact hp1_disj x₁ y₁ h₁ k₁ hk1 he1 h
      · exact hp2_disj x₁ y₁ h₁ k₁ hk1 he1 h
    · rw [dif_neg hk1, Walk.edges_copy] at he1; rw [dif_pos hk2] at he2
      rcases hpNew_edges e he1 with h | h
      · exact hp1_disj x₂ y₂ h₂ k₂ hk2 he2 h
      · exact hp2_disj x₂ y₂ h₂ k₂ hk2 he2 h
    · have hpair1 : (x₁ = u ∧ y₁ = w) ∨ (x₁ = w ∧ y₁ = u) := by
        by_contra hnot; have hsp := hnew_idx x₁ y₁ h₁; rw [if_neg hnot] at hsp
        have := k₁.isLt; split_ifs at hsp <;> omega
      have hpair2 : (x₂ = u ∧ y₂ = w) ∨ (x₂ = w ∧ y₂ = u) := by
        by_contra hnot; have hsp := hnew_idx x₂ y₂ h₂; rw [if_neg hnot] at hsp
        have := k₂.isLt; split_ifs at hsp <;> omega
      have hxy_eq : x₁ = x₂ ∧ y₁ = y₂ := by
        rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact (lt_asymm h₁ h₂).elim
        · exact (lt_asymm h₁ h₂).elim
        · exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hxy_eq
      have hsp := hnew_idx x₁ y₁ h₁
      rw [if_pos hpair1] at hsp
      have hlt1 := k₁.isLt; have hlt2 := k₂.isLt
      have hk_eq : k₁.val = k₂.val := by omega
      exact hne (by simp [hk_eq])

lemma deg_splitOff {n : ℕ} (M : MGraph n) (u v w : Fin n) (huv : u ≠ v) (hvw : v ≠ w)
    (h1 : 1 ≤ M.mul u v) (h2 : 1 ≤ M.mul v w) (h12 : u = w → 2 ≤ M.mul u v) (x : Fin n) :
    (splitOff M u v w).deg x = if x = v then M.deg v - 2 else if x = u ∧ u = w then M.deg u - 2 else M.deg x := by
  unfold deg
  by_cases huw : u = w
  · subst huw
    have hsum : ∀ y : Fin n, (splitOff M u v u).mul x y =
        if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then M.mul x y - 2 else M.mul x y := fun y => by
      dsimp only [splitOff]; rw [if_pos rfl]
    simp_rw [hsum]
    by_cases hxv : x = v
    · subst hxv; rw [if_pos rfl]
      have hge : 2 ≤ M.mul x u := by rw [M.symm]; exact h12 rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
      have hrest : ∑ y ∈ Finset.univ.erase u,
          (if (x = u ∧ y = x) ∨ (x = x ∧ y = u) then M.mul x y - 2 else M.mul x y) =
          ∑ y ∈ Finset.univ.erase u, M.mul x y :=
        Finset.sum_congr rfl fun y hy => if_neg (by
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact huv h1.symm
          · exact Finset.ne_of_mem_erase hy h2)
      rw [hrest]; omega
    · rw [if_neg hxv]
      by_cases hxu : x = u
      · subst hxu; rw [if_pos (by simp)]
        have hge : 2 ≤ M.mul x v := h12 rfl
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        have hrest : ∑ y ∈ Finset.univ.erase v,
            (if (x = x ∧ y = v) ∨ (x = v ∧ y = x) then M.mul x y - 2 else M.mul x y) =
            ∑ y ∈ Finset.univ.erase v, M.mul x y :=
          Finset.sum_congr rfl fun y hy => if_neg (by
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact Finset.ne_of_mem_erase hy h2
            · exact huv h1)
        rw [hrest]; omega
      · rw [if_neg (by rintro ⟨h, _⟩; exact hxu h)]
        refine Finset.sum_congr rfl fun y _ => if_neg ?_
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hxu h
        · exact hxv h
  · have hsum : ∀ y : Fin n, (splitOff M u v w).mul x y =
        M.mul x y
          - (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0)
          - (if (x = v ∧ y = w) ∨ (x = w ∧ y = v) then 1 else 0)
          + (if (x = u ∧ y = w) ∨ (x = w ∧ y = u) then 1 else 0) := fun y => by
      dsimp only [splitOff]; rw [if_neg huw]
    simp_rw [hsum]
    by_cases hxv : x = v
    · subst hxv; rw [if_pos rfl]
      have hvu : 1 ≤ M.mul x u := by rwa [M.symm]
      have hmemw : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hmemw]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hmemw]
      have hrest : ∑ y ∈ (Finset.univ.erase u).erase w,
          (M.mul x y - (if (x = u ∧ y = x) ∨ (x = x ∧ y = u) then 1 else 0)
            - (if (x = x ∧ y = w) ∨ (x = w ∧ y = x) then 1 else 0)
            + (if (x = u ∧ y = w) ∨ (x = w ∧ y = u) then 1 else 0)) =
          ∑ y ∈ (Finset.univ.erase u).erase w, M.mul x y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyw : y ≠ w := Finset.ne_of_mem_erase hy
        have hyu : y ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
        simp [hyu, hyw, huv.symm, hvw]
      rw [hrest]
      simp [huv.symm, hvw, huw, Ne.symm huw]
      omega
    · rw [if_neg hxv, if_neg (by tauto)]
      by_cases hxu : x = u
      · subst hxu
        have hmemw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ hmemw]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ hmemw]
        have hrest : ∑ y ∈ (Finset.univ.erase v).erase w,
            (M.mul x y - (if (x = x ∧ y = v) ∨ (x = v ∧ y = x) then 1 else 0)
              - (if (x = v ∧ y = w) ∨ (x = w ∧ y = v) then 1 else 0)
              + (if (x = x ∧ y = w) ∨ (x = w ∧ y = x) then 1 else 0)) =
            ∑ y ∈ (Finset.univ.erase v).erase w, M.mul x y := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyw : y ≠ w := Finset.ne_of_mem_erase hy
          have hyv : y ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
          simp [hyv, hyw, huv, huw]
        rw [hrest]
        simp [huv, huw, hvw, Ne.symm hvw]
        omega
      · by_cases hxw : x = w
        · subst hxw
          have hwv : 1 ≤ M.mul x v := by rwa [M.symm]
          have hmemu : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ hmemu]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ hmemu]
          have hrest : ∑ y ∈ (Finset.univ.erase v).erase u,
              (M.mul x y - (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0)
                - (if (x = v ∧ y = x) ∨ (x = x ∧ y = v) then 1 else 0)
                + (if (x = u ∧ y = x) ∨ (x = x ∧ y = u) then 1 else 0)) =
              ∑ y ∈ (Finset.univ.erase v).erase u, M.mul x y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyu : y ≠ u := Finset.ne_of_mem_erase hy
            have hyv : y ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
            simp [hyu, hyv, Ne.symm huw, Ne.symm hvw]
          rw [hrest]
          simp [huv, huv.symm, huw, hvw, Ne.symm huw, Ne.symm hvw]
          omega
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp [hxu, hxv, hxw]

end MGraph

/-! ### Explicit cyclic proper edge-coloring of `K_s` with `s` colors -/

/-- Explicit proper edge-coloring of `K_s` (`Fin s`) using at most `s` colors (`Fin s`). -/
def cyclicEdgeColor (s : ℕ) (i j : Fin s) : Fin s :=
  if hodd : s % 2 = 1 then
    ⟨(i.val + j.val) % s, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩
  else if hne : s ≤ 1 then
    i
  else
    have hs1 : 0 < s - 1 := by omega
    if i.val = s - 1 then
      ⟨(2 * j.val) % (s - 1), (Nat.mod_lt _ hs1).trans (by omega)⟩
    else if j.val = s - 1 then
      ⟨(2 * i.val) % (s - 1), (Nat.mod_lt _ hs1).trans (by omega)⟩
    else
      ⟨(i.val + j.val) % (s - 1), (Nat.mod_lt _ hs1).trans (by omega)⟩

private lemma eq_of_add_mod_eq {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  by_cases h1 : a + b < m <;> by_cases h2 : a + c < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma eq_of_two_mul_mod_eq {m b c : ℕ} (hm : m % 2 = 1) (hb : b < m) (hc : c < m)
    (h : (2 * b) % m = (2 * c) % m) : b = c := by
  by_cases h1 : 2 * b < m <;> by_cases h2 : 2 * c < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

lemma cyclicEdgeColor_symm (s : ℕ) (i j : Fin s) :
    cyclicEdgeColor s i j = cyclicEdgeColor s j i := by
  unfold cyclicEdgeColor
  by_cases hodd : s % 2 = 1
  · simp only [dif_pos hodd]; exact Fin.ext (by dsimp only; rw [add_comm])
  · simp only [dif_neg hodd]
    by_cases hne : s ≤ 1
    · simp only [dif_pos hne]; exact Fin.ext (by omega)
    · simp only [dif_neg hne]
      by_cases hi : i.val = s - 1 <;> by_cases hj : j.val = s - 1
      · simp only [hi, hj, ↓reduceIte]
      · simp only [hi, hj, ↓reduceIte]
      · simp only [hi, hj, ↓reduceIte]
      · simp only [hi, hj, ↓reduceIte]; exact Fin.ext (by dsimp only; rw [add_comm])

lemma cyclicEdgeColor_proper (s : ℕ) (i j k : Fin s) (hij : i ≠ j) (hik : i ≠ k)
    (heq : cyclicEdgeColor s i j = cyclicEdgeColor s i k) : j = k := by
  have hval := congrArg Fin.val heq
  unfold cyclicEdgeColor at hval
  by_cases hodd : s % 2 = 1
  · simp only [dif_pos hodd] at hval
    exact Fin.ext (eq_of_add_mod_eq i.isLt j.isLt k.isLt hval)
  · simp only [dif_neg hodd] at hval
    by_cases hne : s ≤ 1
    · exact Fin.ext (by omega)
    · simp only [dif_neg hne] at hval
      by_cases hi : i.val = s - 1
      · simp only [if_pos hi] at hval
        have hj : j.val ≠ s - 1 := fun h => hij (Fin.ext (by omega))
        have hk : k.val ≠ s - 1 := fun h => hik (Fin.ext (by omega))
        exact Fin.ext (eq_of_two_mul_mod_eq (by omega) (by omega) (by omega) hval)
      · simp only [if_neg hi] at hval
        by_cases hj : j.val = s - 1 <;> by_cases hk : k.val = s - 1
        · exact Fin.ext (by omega)
        · simp only [if_pos hj, if_neg hk] at hval
          have h1 : (i.val + i.val) % (s - 1) = (i.val + k.val) % (s - 1) := by simpa [two_mul] using hval
          exact absurd (Fin.ext (eq_of_add_mod_eq (by omega) (by omega) (by omega) h1)) hik
        · simp only [if_neg hj, if_pos hk] at hval
          have h1 : (i.val + j.val) % (s - 1) = (i.val + i.val) % (s - 1) := by simpa [two_mul] using hval
          exact absurd (Fin.ext (eq_of_add_mod_eq (by omega) (by omega) (by omega) h1).symm) hij
        · simp only [if_neg hj, if_neg hk] at hval
          exact Fin.ext (eq_of_add_mod_eq (by omega) (by omega) (by omega) hval)

/-- Complete bipartite graph `K_{s, s}` between disjoint sets `A, B` (each of size `s`) yields
edge-disjoint 2-paths on `A` using only edges between `A` and `B`. -/
lemma bip_clique_paths {V : Type} (G : SimpleGraph V) (s : ℕ)
    (a b : Fin s → V) (ha : Function.Injective a) (hb : Function.Injective b)
    (hdisj : ∀ i j, a i ≠ b j) (hadj : ∀ i j, G.Adj (a i) (b j)) :
    ∃ P : ∀ i j : Fin s, G.Walk (a i) (a j),
      (∀ i j, i < j → (P i j).IsPath) ∧
      (∀ i j, i < j → ∀ e ∈ (P i j).edges, ∃ x y, e = s(a x, b y)) ∧
      (∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') → (P i j).edges.Disjoint (P i' j').edges) := by
  let P : ∀ i j : Fin s, G.Walk (a i) (a j) := fun i j =>
    let c := cyclicEdgeColor s i j
    Walk.cons (hadj i c) (Walk.cons (hadj j c).symm Walk.nil)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [P, Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hdisj i _, fun h => hij.ne (ha h)⟩, (hdisj j _).symm⟩
  · intro i j _ e he
    simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨i, cyclicEdgeColor s i j, rfl⟩
    · exact ⟨j, cyclicEdgeColor s i j, Sym2.eq_swap⟩
  · intro i j i' j' hij hij' hne e he1 he2
    simp only [P, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
    have hpair_eq : ∀ x y x' y' : Fin s, s(a x, b y) = s(a x', b y') → x = x' ∧ y = y' := by
      intro x y x' y' h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ha h1, hb h2⟩
      · exact absurd h1 (hdisj x y')
    rcases he1 with rfl | rfl <;> rcases he2 with h | h
    · obtain ⟨rfl, hc⟩ := hpair_eq _ _ _ _ h
      have := cyclicEdgeColor_proper s i j j' hij.ne hij'.ne hc
      subst this; exact hne rfl
    · rw [Sym2.eq_swap (a := b _)] at h
      obtain ⟨rfl, hc⟩ := hpair_eq _ _ _ _ h
      rw [cyclicEdgeColor_symm s i' i] at hc
      have := cyclicEdgeColor_proper s i j i' hij.ne hij'.ne.symm hc
      subst this; exact (lt_asymm hij hij').elim
    · rw [Sym2.eq_swap (a := b _)] at h
      obtain ⟨rfl, hc⟩ := hpair_eq _ _ _ _ h
      rw [cyclicEdgeColor_symm s i j] at hc
      have := cyclicEdgeColor_proper s j i j' hij.ne.symm hij'.ne hc
      subst this; exact (lt_asymm hij hij').elim
    · rw [Sym2.eq_swap (a := b _), Sym2.eq_swap (a := b _)] at h
      obtain ⟨rfl, hc⟩ := hpair_eq _ _ _ _ h
      rw [cyclicEdgeColor_symm s i j, cyclicEdgeColor_symm s i' j] at hc
      have := cyclicEdgeColor_proper s j i i' hij.ne.symm hij'.ne.symm hc
      subst this; exact hne rfl

/-- Dvořák–Yepremyan Lemma 6: Every nonempty complete multipartite graph with minimum degree at least
`t` contains an immersion of `K_t`. -/
lemma imm_complete_multipartite {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (t : ℕ)
    (ht : 1 ≤ t)
    (hmulti : ∀ u v w : V, ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w)
    (hdeg : ∀ v : V, t ≤ ((univ : Finset V).filter (G.Adj v)).card) :
    ImmersesComplete G t := by
  induction t using Nat.strong_induction_on generalizing V with
  | _ t ih =>
    by_cases ht1 : t = 1
    · subst ht1; exact imm_one G
    · obtain ⟨v0⟩ := ‹Nonempty V›
      let V1 : Finset V := univ.filter (fun u => ¬ G.Adj v0 u)
      let Rest : Finset V := univ.filter (fun u => G.Adj v0 u)
      have hv0_V1 : v0 ∈ V1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.loopless.irrefl v0⟩
      have hV1_pos : 1 ≤ V1.card := Finset.card_pos.mpr ⟨v0, hv0_V1⟩
      have hRest_ge : t ≤ Rest.card := hdeg v0
      have hdisj_VR : Disjoint V1 Rest := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hadj_VR : ∀ u ∈ V1, ∀ w ∈ Rest, G.Adj u w := by
        intro u hu w hw
        by_contra hnot
        have h1 : ¬ G.Adj v0 u := (Finset.mem_filter.mp hu).2
        have h2 : G.Adj v0 w := (Finset.mem_filter.mp hw).2
        exact hmulti v0 u w h1 hnot h2
      by_cases hs : t ≤ V1.card
      · -- `|V1| ≥ t` and `|Rest| ≥ t`: `K_{t, t}` subgraph gives `K_t` immersion via `bip_clique_paths`!
        obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hs
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hRest_ge
        let eA : Fin t ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
        let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
        let a : Fin t → V := fun i => (eA i).1
        let b : Fin t → V := fun i => (eB i).1
        have ha : Function.Injective a := fun i j h => eA.injective (Subtype.ext h)
        have hb : Function.Injective b := fun i j h => eB.injective (Subtype.ext h)
        have hdisj_ab : ∀ i j, a i ≠ b j := fun i j h =>
          Finset.disjoint_left.mp hdisj_VR (hAsub (eA i).2) (by change a i ∈ Rest; rw [h]; exact hBsub (eB j).2)
        have hadj_ab : ∀ i j, G.Adj (a i) (b j) := fun i j =>
          hadj_VR _ (hAsub (eA i).2) _ (hBsub (eB j).2)
        obtain ⟨P, hPpath, _, hPdisj⟩ := bip_clique_paths G t a b ha hb hdisj_ab hadj_ab
        exact ⟨a, ha, P, hPpath, hPdisj⟩
      · -- `1 ≤ s = |V1| < t`: apply IH to `G[Rest]` (min degree `≥ t - s`), then add `V1` via `B ⊆ Rest \ U`!
        set s := V1.card
        have hs_lt : s < t := Nat.lt_of_not_ge hs
        have hts_pos : 1 ≤ t - s := by omega
        have hRest_ne : Nonempty {w : V // w ∈ Rest} := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Rest.card)
          exact ⟨⟨w, hw⟩⟩
        let G' : SimpleGraph {w : V // w ∈ Rest} := G.induce {w : V | w ∈ Rest}
        have hmulti' : ∀ u v w : {w : V // w ∈ Rest}, ¬ G'.Adj u v → ¬ G'.Adj v w → ¬ G'.Adj u w :=
          fun u v w h1 h2 => hmulti u.1 v.1 w.1 h1 h2
        have hdeg' : ∀ w : {w : V // w ∈ Rest},
            t - s ≤ ((univ : Finset {w : V // w ∈ Rest}).filter (G'.Adj w)).card := by
          intro ⟨w, hw⟩
          have hsub : (univ.filter (G.Adj w)) ⊆ V1 ∪ Rest.filter (G.Adj w) := by
            intro x hx
            rw [Finset.mem_union]
            by_cases h : G.Adj v0 x
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, (Finset.mem_filter.mp hx).2⟩)
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hcard_le : (univ.filter (G.Adj w)).card ≤ s + (Rest.filter (G.Adj w)).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have heq_f : (Rest.filter (G.Adj w)).card =
              ((univ : Finset {x : V // x ∈ Rest}).filter (G'.Adj ⟨w, hw⟩)).card := by
            refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
            · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
            · intro ⟨x, hx⟩ hmem
              exact ⟨x, Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
          have hdw := hdeg w
          omega
        obtain ⟨φ1, hφ1_inj, Q1, hQ1_path, hQ1_disj⟩ := ih (t - s) (by omega) G' hts_pos hmulti' hdeg'
        -- Embed `G'` into `G`
        let fEmb : G' →g G := ⟨Subtype.val, fun h => h⟩
        have hfEmb_inj : Function.Injective fEmb := Subtype.val_injective
        let u1 : Fin (t - s) → V := fun i => (φ1 i).1
        have hu1_inj : Function.Injective u1 := hfEmb_inj.comp hφ1_inj
        have hu1_Rest : ∀ i, u1 i ∈ Rest := fun i => (φ1 i).2
        let U : Finset V := univ.image u1
        have hU_card : U.card = t - s := by
          rw [Finset.card_image_of_injective _ hu1_inj, Finset.card_univ, Fintype.card_fin]
        have hU_sub : U ⊆ Rest := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hu1_Rest i
        have hB_avail : s ≤ (Rest \ U).card := by
          rw [Finset.card_sdiff_of_subset hU_sub]; omega
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hB_avail
        let eA : Fin s ≃ V1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let eB : Fin s ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
        let a : Fin s → V := fun i => (eA i).1
        let b : Fin s → V := fun i => (eB i).1
        have ha : Function.Injective a := fun i j h => eA.injective (Subtype.ext h)
        have hb : Function.Injective b := fun i j h => eB.injective (Subtype.ext h)
        have ha_V1 : ∀ i, a i ∈ V1 := fun i => (eA i).2
        have hb_Rest : ∀ i, b i ∈ Rest := fun i => (Finset.mem_sdiff.mp (hBsub (eB i).2)).1
        have hb_notU : ∀ i, b i ∉ U := fun i => (Finset.mem_sdiff.mp (hBsub (eB i).2)).2
        have hdisj_ab : ∀ i j, a i ≠ b j := fun i j h =>
          Finset.disjoint_left.mp hdisj_VR (ha_V1 i) (h ▸ hb_Rest j)
        have hadj_ab : ∀ i j, G.Adj (a i) (b j) := fun i j => hadj_VR _ (ha_V1 i) _ (hb_Rest j)
        obtain ⟨P2, hP2_path, hP2_edges, hP2_disj⟩ := bip_clique_paths G s a b ha hb hdisj_ab hadj_ab
        -- Combine `a : Fin s → V` and `u1 : Fin (t - s) → V` into `φ : Fin t → V`
        let φ : Fin t → V := fun i =>
          if hi : i.val < s then a ⟨i.val, hi⟩ else u1 ⟨i.val - s, by omega⟩
        have hφ_inj : Function.Injective φ := by
          intro i j hij
          dsimp only [φ] at hij
          by_cases hi : i.val < s <;> by_cases hj : j.val < s
          · rw [dif_pos hi, dif_pos hj] at hij
            exact Fin.ext (by have := congrArg Fin.val (ha hij); exact this)
          · rw [dif_pos hi, dif_neg hj] at hij
            exact absurd (hij ▸ ha_V1 _) (fun h => Finset.disjoint_left.mp hdisj_VR h (hu1_Rest _))
          · rw [dif_neg hi, dif_pos hj] at hij
            exact absurd (hij.symm ▸ ha_V1 _) (fun h => Finset.disjoint_left.mp hdisj_VR h (hu1_Rest _))
          · rw [dif_neg hi, dif_neg hj] at hij
            have hval : i.val - s = j.val - s := congrArg Fin.val (hu1_inj hij)
            exact Fin.ext (by omega)
        -- Build walks between all pairs `i, j : Fin t`
        let mkWalk : ∀ (i j : Fin t), G.Walk (φ i) (φ j) := fun i j =>
          if hi : i.val < s then
            if hj : j.val < s then
              (P2 ⟨i.val, hi⟩ ⟨j.val, hj⟩).copy (by simp [φ, hi]) (by simp [φ, hj])
            else
              (Walk.cons (hadj_VR _ (ha_V1 ⟨i.val, hi⟩) _ (hu1_Rest ⟨j.val - s, by omega⟩)) Walk.nil).copy
                (by simp [φ, hi]) (by simp [φ, hj])
          else
            if hj : j.val < s then
              (Walk.cons (hadj_VR _ (ha_V1 ⟨j.val, hj⟩) _ (hu1_Rest ⟨i.val - s, by omega⟩)).symm Walk.nil).copy
                (by simp [φ, hi]) (by simp [φ, hj])
            else
              ((Q1 ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩).map fEmb).copy
                (by simp only [φ, dif_neg hi]; rfl) (by simp only [φ, dif_neg hj]; rfl)
        refine ⟨φ, hφ_inj, mkWalk, ?_, ?_⟩
        · intro i j hij
          dsimp only [mkWalk]
          by_cases hi : i.val < s <;> by_cases hj : j.val < s
          · rw [dif_pos hi, dif_pos hj]
            exact (Walk.isPath_copy _ _ _).mpr (hP2_path ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by show i.val < j.val; exact hij))
          · rw [dif_pos hi, dif_neg hj]
            refine (Walk.isPath_copy _ _ _).mpr ?_
            simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
              List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
            exact fun h => Finset.disjoint_left.mp hdisj_VR (ha_V1 _) (by rw [h]; exact hu1_Rest _)
          · exfalso; omega
          · rw [dif_neg hi, dif_neg hj]
            exact (Walk.isPath_copy _ _ _).mpr ((hQ1_path ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩ (by show i.val - s < j.val - s; omega)).map hfEmb_inj)
        · have hB_ne_U : ∀ x y, b x ≠ u1 y := fun x y h => hb_notU x (h ▸ Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
          have hV1_ne_R : ∀ x y, x ∈ V1 → y ∈ Rest → x ≠ y := fun x y hx hy h =>
            Finset.disjoint_left.mp hdisj_VR hx (h ▸ hy)
          intro i j i' j' hij hij' hne e he1 he2
          dsimp only [mkWalk] at he1 he2
          by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> by_cases hi' : i'.val < s <;> by_cases hj' : j'.val < s
          · rw [dif_pos hi, dif_pos hj, Walk.edges_copy] at he1
            rw [dif_pos hi', dif_pos hj', Walk.edges_copy] at he2
            apply hP2_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨i'.val, hi'⟩ ⟨j'.val, hj'⟩
              (by show i.val < j.val; exact hij) (by show i'.val < j'.val; exact hij')
              (fun h => hne (by
                simp only [Prod.mk.injEq, Fin.ext_iff] at h
                exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))) he1 he2
          · rw [dif_pos hi, dif_pos hj, Walk.edges_copy] at he1
            rw [dif_pos hi', dif_neg hj', Walk.edges_copy] at he2
            obtain ⟨x, y, rfl⟩ := hP2_edges ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by show i.val < j.val; exact hij) e he1
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
            rcases Sym2.eq_iff.mp he2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hB_ne_U y _ h2
            · exact hV1_ne_R _ _ (ha_V1 x) (hu1_Rest _) h1
          · exfalso; omega
          · rw [dif_pos hi, dif_pos hj, Walk.edges_copy] at he1
            rw [dif_neg hi', dif_neg hj', Walk.edges_copy] at he2
            obtain ⟨x, y, rfl⟩ := hP2_edges ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by show i.val < j.val; exact hij) e he1
            rw [Walk.edges_map, List.mem_map] at he2
            obtain ⟨e', _, he'eq⟩ := he2
            rcases e' with ⟨p, q⟩
            rcases Sym2.eq_iff.mp he'eq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hV1_ne_R _ _ (ha_V1 x) p.2 h1.symm
            · exact hV1_ne_R _ _ (ha_V1 x) q.2 h2.symm
          · rw [dif_pos hi, dif_neg hj, Walk.edges_copy] at he1
            rw [dif_pos hi', dif_pos hj', Walk.edges_copy] at he2
            obtain ⟨x, y, rfl⟩ := hP2_edges ⟨i'.val, hi'⟩ ⟨j'.val, hj'⟩ (by show i'.val < j'.val; exact hij') e he2
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1
            rcases Sym2.eq_iff.mp he1 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hB_ne_U y _ h2
            · exact hV1_ne_R _ _ (ha_V1 x) (hu1_Rest _) h1
          · rw [dif_pos hi, dif_neg hj, Walk.edges_copy] at he1
            rw [dif_pos hi', dif_neg hj', Walk.edges_copy] at he2
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1 he2
            subst he1
            rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have hi_eq : i = i' := Fin.ext (by have h := congrArg Fin.val (ha h1); dsimp only at h; exact h)
              have hj_eq : j = j' := Fin.ext (by have h := congrArg Fin.val (hu1_inj h2); dsimp only at h; omega)
              exact hne (Prod.ext hi_eq hj_eq)
            · exact hV1_ne_R _ _ (ha_V1 _) (hu1_Rest _) h1
          · exfalso; omega
          · rw [dif_pos hi, dif_neg hj, Walk.edges_copy] at he1
            rw [dif_neg hi', dif_neg hj', Walk.edges_copy] at he2
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1
            subst he1
            rw [Walk.edges_map, List.mem_map] at he2
            obtain ⟨e', _, he'eq⟩ := he2
            rcases e' with ⟨p, q⟩
            rcases Sym2.eq_iff.mp he'eq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hV1_ne_R _ _ (ha_V1 _) p.2 h1.symm
            · exact hV1_ne_R _ _ (ha_V1 _) q.2 h2.symm
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
          · rw [dif_neg hi, dif_neg hj, Walk.edges_copy] at he1
            rw [dif_pos hi', dif_pos hj', Walk.edges_copy] at he2
            obtain ⟨x, y, rfl⟩ := hP2_edges ⟨i'.val, hi'⟩ ⟨j'.val, hj'⟩ (by show i'.val < j'.val; exact hij') e he2
            rw [Walk.edges_map, List.mem_map] at he1
            obtain ⟨e', _, he'eq⟩ := he1
            rcases e' with ⟨p, q⟩
            rcases Sym2.eq_iff.mp he'eq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hV1_ne_R _ _ (ha_V1 x) p.2 h1.symm
            · exact hV1_ne_R _ _ (ha_V1 x) q.2 h2.symm
          · rw [dif_neg hi, dif_neg hj, Walk.edges_copy] at he1
            rw [dif_pos hi', dif_neg hj', Walk.edges_copy] at he2
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
            subst he2
            rw [Walk.edges_map, List.mem_map] at he1
            obtain ⟨e', _, he'eq⟩ := he1
            rcases e' with ⟨p, q⟩
            rcases Sym2.eq_iff.mp he'eq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hV1_ne_R _ _ (ha_V1 _) p.2 h1.symm
            · exact hV1_ne_R _ _ (ha_V1 _) q.2 h2.symm
          · exfalso; omega
          · rw [dif_neg hi, dif_neg hj, Walk.edges_copy, Walk.edges_map] at he1
            rw [dif_neg hi', dif_neg hj', Walk.edges_copy, Walk.edges_map] at he2
            have hne' : (⟨i.val - s, by omega⟩, ⟨j.val - s, by omega⟩) ≠
                ((⟨i'.val - s, by omega⟩, ⟨j'.val - s, by omega⟩) : Fin (t - s) × Fin (t - s)) := by
              intro h
              have h1 : i.val - s = i'.val - s := congrArg (fun p => p.1.val) h
              have h2 : j.val - s = j'.val - s := congrArg (fun p => p.2.val) h
              have hi_eq : i = i' := Fin.ext (by omega)
              have hj_eq : j = j' := Fin.ext (by omega)
              exact hne (Prod.ext hi_eq hj_eq)
            exact (hQ1_disj _ _ _ _ (by show i.val - s < j.val - s; omega)
              (by show i'.val - s < j'.val - s; omega) hne').map (Sym2.map.injective hfEmb_inj) he1 he2

/-- Greedy 2-path linking (zero Häggkvist–Janssen!): if disjoint `A, B` satisfy `|A| ≥ t` and every
pair of distinct vertices in `A` has at least `2 * t - 1` common neighbors in `B`, then `G`
immerses `K_t`. -/
lemma imm_of_common_neighbors {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (t : ℕ)
    (A B : Finset V) (hAB : Disjoint A B) (hAt : t ≤ A.card)
    (hcn : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      2 * t - 1 ≤ (B.filter (fun w => G.Adj u w ∧ G.Adj v w)).card) :
    ImmersesComplete G t := by
  obtain ⟨v_def⟩ := ‹Nonempty V›
  obtain ⟨A0, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq hAt
  have heq : Fintype.card A0 = t := by rw [Fintype.card_coe, hA0card]
  let eA : Fin t ≃ A0 := (Fintype.equivFinOfCardEq heq).symm
  let φ : Fin t → V := fun i => (eA i).1
  have hφ_inj : Function.Injective φ := fun i j h => eA.injective (Subtype.ext h)
  have hφ_mem : ∀ i, φ i ∈ A := fun i => hA0sub (eA i).2
  let pairs : Finset (Fin t × Fin t) := (univ ×ˢ univ).filter (fun p => p.1 < p.2)
  have hex : ∀ S : Finset (Fin t × Fin t), S ⊆ pairs →
      ∃ f : Fin t × Fin t → V,
        (∀ p ∈ S, f p ∈ B ∧ G.Adj (φ p.1) (f p) ∧ G.Adj (φ p.2) (f p)) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → f p ≠ f q) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => v_def, by simp, by simp⟩
    | @insert p S hpS ihS =>
      intro hsub
      have hp_pairs : p ∈ pairs := hsub (Finset.mem_insert_self p S)
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_pairs).2
      obtain ⟨f, hf_cn, hf_disj⟩ := ihS (Finset.Subset.trans (Finset.subset_insert p S) hsub)
      let inc := S.filter (fun q => p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2)
      let used := inc.image f
      -- Count `inc.card ≤ 2 * (t - 1) - 1` (each endpoint of `p` has at most `t - 2` other pairs in `S`)
      have hinc_le : inc.card ≤ 2 * (t - 2) := by
        let inc1 := S.filter (fun q => p.1 = q.1 ∨ p.1 = q.2)
        let inc2 := S.filter (fun q => p.2 = q.1 ∨ p.2 = q.2)
        have hcov : inc ⊆ inc1 ∪ inc2 := by
          intro q hq
          obtain ⟨hqS, h⟩ := Finset.mem_filter.mp hq
          rw [Finset.mem_union]
          rcases h with h | h | h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨hqS, Or.inl h⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨hqS, Or.inr h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hqS, Or.inl h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hqS, Or.inr h⟩)
        have h1 : inc1.card ≤ t - 2 := by
          let g : Fin t × Fin t → Fin t := fun q => if q.1 = p.1 then q.2 else q.1
          have hmaps : Set.MapsTo g ↑inc1 ↑((univ : Finset (Fin t)).erase p.1 |>.erase p.2) := by
            intro q hq
            obtain ⟨hqS, h1'⟩ := Finset.mem_filter.mp hq
            have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hqS))).2
            have hq_ne : q ≠ p := fun h => hpS (h ▸ hqS)
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, g]
            split_ifs with heq
            · refine ⟨fun h => hq_ne (Prod.ext heq h), fun h => hq_lt.ne (heq.trans h.symm)⟩
            · have hq2 : q.2 = p.1 := by rcases h1' with h | h; exact absurd h.symm heq; exact h.symm
              exact ⟨fun h => by have := congrArg Fin.val h; have := congrArg Fin.val hq2; omega,
                     fun h => hq_lt.ne (h.trans hq2.symm)⟩
          have hinj : Set.InjOn g ↑inc1 := by
            intro q₁ hq₁ q₂ hq₂ heq
            obtain ⟨hq1S, h1a⟩ := Finset.mem_filter.mp hq₁
            obtain ⟨hq2S, h2a⟩ := Finset.mem_filter.mp hq₂
            have hlt1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hq1S))).2
            have hlt2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hq2S))).2
            dsimp only [g] at heq
            by_cases ha : q₁.1 = p.1 <;> by_cases hb : q₂.1 = p.1
            · rw [if_pos ha, if_pos hb] at heq; exact Prod.ext (ha.trans hb.symm) heq
            · rw [if_pos ha, if_neg hb] at heq
              have h2b : q₂.2 = p.1 := by rcases h2a with h | h; exact absurd h.symm hb; exact h.symm
              have := congrArg Fin.val ha; have := congrArg Fin.val h2b; have := congrArg Fin.val heq; omega
            · rw [if_neg ha, if_pos hb] at heq
              have h1b : q₁.2 = p.1 := by rcases h1a with h | h; exact absurd h.symm ha; exact h.symm
              have := congrArg Fin.val hb; have := congrArg Fin.val h1b; have := congrArg Fin.val heq; omega
            · rw [if_neg ha, if_neg hb] at heq
              have h1b : q₁.2 = p.1 := by rcases h1a with h | h; exact absurd h.symm ha; exact h.symm
              have h2b : q₂.2 = p.1 := by rcases h2a with h | h; exact absurd h.symm hb; exact h.symm
              exact Prod.ext heq (h1b.trans h2b.symm)
          calc inc1.card ≤ (((univ : Finset (Fin t)).erase p.1).erase p.2).card :=
                Finset.card_le_card_of_injOn g hmaps hinj
            _ = t - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_lt.ne.symm, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                omega
        have h2 : inc2.card ≤ t - 2 := by
          let g : Fin t × Fin t → Fin t := fun q => if q.1 = p.2 then q.2 else q.1
          have hmaps : Set.MapsTo g ↑inc2 ↑((univ : Finset (Fin t)).erase p.1 |>.erase p.2) := by
            intro q hq
            obtain ⟨hqS, h2'⟩ := Finset.mem_filter.mp hq
            have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hqS))).2
            have hq_ne : q ≠ p := fun h => hpS (h ▸ hqS)
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, g]
            split_ifs with heq
            · refine ⟨fun h => hq_lt.ne (heq.trans h.symm), fun h => by omega⟩
            · have hq2 : q.2 = p.2 := by rcases h2' with h | h; exact absurd h.symm heq; exact h.symm
              exact ⟨fun h => hq_lt.ne (h.trans hq2.symm), fun h => hq_ne (Prod.ext h hq2)⟩
          have hinj : Set.InjOn g ↑inc2 := by
            intro q₁ hq₁ q₂ hq₂ heq
            obtain ⟨hq1S, h1a⟩ := Finset.mem_filter.mp hq₁
            obtain ⟨hq2S, h2a⟩ := Finset.mem_filter.mp hq₂
            have hlt1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hq1S))).2
            have hlt2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hq2S))).2
            dsimp only [g] at heq
            by_cases ha : q₁.1 = p.2 <;> by_cases hb : q₂.1 = p.2
            · rw [if_pos ha, if_pos hb] at heq; exact Prod.ext (ha.trans hb.symm) heq
            · rw [if_pos ha, if_neg hb] at heq
              have h2b : q₂.2 = p.2 := by rcases h2a with h | h; exact absurd h.symm hb; exact h.symm
              have := congrArg Fin.val ha; have := congrArg Fin.val h2b; have := congrArg Fin.val heq; omega
            · rw [if_neg ha, if_pos hb] at heq
              have h1b : q₁.2 = p.2 := by rcases h1a with h | h; exact absurd h.symm ha; exact h.symm
              have := congrArg Fin.val hb; have := congrArg Fin.val h1b; have := congrArg Fin.val heq; omega
            · rw [if_neg ha, if_neg hb] at heq
              have h1b : q₁.2 = p.2 := by rcases h1a with h | h; exact absurd h.symm ha; exact h.symm
              have h2b : q₂.2 = p.2 := by rcases h2a with h | h; exact absurd h.symm hb; exact h.symm
              exact Prod.ext heq (h1b.trans h2b.symm)
          calc inc2.card ≤ (((univ : Finset (Fin t)).erase p.1).erase p.2).card :=
                Finset.card_le_card_of_injOn g hmaps hinj
            _ = t - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_lt.ne.symm, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                omega
        exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (by omega))
      let CN := B.filter (fun w => G.Adj (φ p.1) w ∧ G.Adj (φ p.2) w)
      have hCN_card : 2 * t - 1 ≤ CN.card := hcn _ (hφ_mem p.1) _ (hφ_mem p.2) (fun h => hp_lt.ne (hφ_inj h))
      have ht2 : 2 ≤ t := by have := p.2.isLt; omega
      have hne_avail : (CN \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub' : CN ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have h1 : CN.card ≤ used.card := Finset.card_le_card hsub'
        have h2 : used.card ≤ inc.card := Finset.card_image_le
        omega
      obtain ⟨w, hw⟩ := hne_avail
      obtain ⟨hwCN, hwNotUsed⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hwB, hwAdj1, hwAdj2⟩ := Finset.mem_filter.mp hwCN
      refine ⟨fun q => if q = p then w else f q, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · dsimp only; rw [if_pos rfl]; exact ⟨hwB, hwAdj1, hwAdj2⟩
        · dsimp only; rw [if_neg (fun h => hpS (by rwa [← h]))]; exact hf_cn q hqS
      · intro q₁ hq₁ q₂ hq₂ hne hshare
        rcases Finset.mem_insert.mp hq₁ with rfl | hq1S <;> rcases Finset.mem_insert.mp hq₂ with rfl | hq2S
        · exact absurd rfl hne
        · dsimp only; rw [if_pos rfl, if_neg (fun h => hpS (by rwa [← h]))]
          intro heq
          apply hwNotUsed
          exact Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hq2S, hshare⟩, heq.symm⟩
        · dsimp only; rw [if_neg (fun h => hpS (by rwa [← h])), if_pos rfl]
          intro heq
          apply hwNotUsed
          exact Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hq1S, by tauto⟩, heq⟩
        · dsimp only; rw [if_neg (fun h => hpS (by rwa [← h])), if_neg (fun h => hpS (by rwa [← h]))]
          exact hf_disj q₁ hq1S q₂ hq2S hne hshare
  obtain ⟨f, hf_cn, hf_disj⟩ := hex pairs (Finset.Subset.refl _)
  refine ⟨φ, hφ_inj, fun i j =>
    if h : i < j then
      let w := f (i, j)
      have hw := hf_cn (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩)
      Walk.cons hw.2.1 (Walk.cons hw.2.2.symm Walk.nil)
    else if h' : j < i then
      have hw := hf_cn (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h'⟩)
      Walk.cons hw.2.2 (Walk.cons hw.2.1.symm Walk.nil)
    else Walk.nil.copy rfl (congrArg φ (le_antisymm (not_lt.mp h') (not_lt.mp h))), ?_, ?_⟩
  · intro i j hij
    simp only [dif_pos hij, Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    have hw := hf_cn (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩)
    have hne1 : φ i ≠ f (i, j) := fun h => Finset.disjoint_left.mp hAB (hφ_mem i) (h ▸ hw.1)
    have hne2 : f (i, j) ≠ φ j := fun h => Finset.disjoint_left.mp hAB (hφ_mem j) (h.symm ▸ hw.1)
    exact ⟨⟨hne1, fun h => hij.ne (hφ_inj h)⟩, hne2⟩
  · intro i j i' j' hij hij' hne e he1 he2
    simp only [dif_pos hij, dif_pos hij', Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he1 he2
    have hmem1 : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    have hmem2 : (i', j') ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij'⟩
    have hw1 := hf_cn (i, j) hmem1
    have hw2 := hf_cn (i', j') hmem2
    have hAB_ne : ∀ x w, w ∈ B → φ x ≠ w := fun x w hw h => Finset.disjoint_left.mp hAB (hφ_mem x) (h ▸ hw)
    rcases he1 with rfl | rfl <;> rcases he2 with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hf_disj _ hmem1 _ hmem2 hne (Or.inl (hφ_inj h1)) h2
      · exact hAB_ne i _ hw2.1 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hAB_ne i _ hw2.1 h1
      · exact hf_disj _ hmem1 _ hmem2 hne (Or.inr (Or.inl (hφ_inj h1))) h2
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hAB_ne i' _ hw1.1 h1.symm)
      · exact hf_disj _ hmem1 _ hmem2 hne (Or.inr (Or.inr (Or.inl (hφ_inj h2)))) h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hf_disj _ hmem1 _ hmem2 hne (Or.inr (Or.inr (Or.inr (hφ_inj h2)))) h1
      · exact (hAB_ne j' _ hw1.1 h1.symm)

/-- A perfect matching of `G` as a fixed-point-free adjacency involution. -/
def HasPerfectMatching {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ m : V → V, (∀ v, m (m v) = v) ∧ (∀ v, G.Adj v (m v))

/-- A graph `G` is hypomatchable if deleting any single vertex leaves a graph with a perfect matching. -/
def IsHypomatchable {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, HasPerfectMatching (G.induce {x : V | x ≠ v})

/-- Any finite type of even cardinality admits a fixed-point-free involution. -/
lemma exists_involution_of_even {V : Type} [Fintype V] (heven : Fintype.card V % 2 = 0) :
    ∃ m : V → V, (∀ v, m (m v) = v) ∧ (∀ v, m v ≠ v) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : Fin (Fintype.card V) → Fin (Fintype.card V) := fun i =>
    if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hf_inv : ∀ i, f (f i) = i := fun i => by
    dsimp only [f]
    by_cases h1 : i.val % 2 = 0
    · rw [dif_pos h1]
      have h2 : ¬ ((⟨i.val + 1, by omega⟩ : Fin (Fintype.card V)).val % 2 = 0) := by dsimp only; omega
      rw [dif_neg h2]; exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg h1]
      have h2 : (⟨i.val - 1, by omega⟩ : Fin (Fintype.card V)).val % 2 = 0 := by dsimp only; omega
      rw [dif_pos h2]; exact Fin.ext (by dsimp only; omega)
  have hf_ne : ∀ i, f i ≠ i := fun i h => by
    have hv := congrArg Fin.val h
    dsimp only [f] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  refine ⟨fun v => e.symm (f (e v)), fun v => by simp [hf_inv], fun v h => hf_ne (e v) (by
    have := congrArg e h; simpa using this)⟩

/-- Number of odd connected components of `G - T`. -/
noncomputable def oddCompCount {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) : ℕ :=
  let H := G.induce {v : V | v ∉ T}
  (univ.filter fun c : H.ConnectedComponent =>
    (univ.filter fun x : {v : V | v ∉ T} => H.connectedComponentMk x = c).card % 2 = 1).card

/-- Total number of connected components of `G - T`. -/
noncomputable def compCount {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) : ℕ :=
  Fintype.card (G.induce {v : V | v ∉ T}).ConnectedComponent

lemma oddCompCount_le_compCount {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    oddCompCount G T ≤ compCount G T := by
  unfold oddCompCount compCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

lemma oddCompCount_parity {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    oddCompCount G T % 2 = (Fintype.card V - T.card) % 2 := by
  let H := G.induce {v : V | v ∉ T}
  have hsum : ∑ c : H.ConnectedComponent,
      (univ.filter fun x : {v : V | v ∉ T} => H.connectedComponentMk x = c).card =
      Fintype.card {v : V | v ∉ T} := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)]
  have hcard_sub : Fintype.card {v : V | v ∉ T} = Fintype.card V - T.card := by
    have h1 : Fintype.card {v : V | v ∉ T} = (univ.filter fun v : V => v ∉ T).card :=
      Fintype.card_subtype _
    rw [h1]
    have h2 : (univ.filter fun v : V => v ∉ T) = Tᶜ := by ext v; simp
    rw [h2, Finset.card_compl]
  rw [hcard_sub] at hsum
  have hmod : ∀ s : Finset H.ConnectedComponent,
      (∑ c ∈ s, (univ.filter fun x : {v : V | v ∉ T} => H.connectedComponentMk x = c).card) % 2 =
      (s.filter fun c => (univ.filter fun x : {v : V | v ∉ T} => H.connectedComponentMk x = c).card % 2 = 1).card % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      split_ifs with hodd
      · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        omega
      · omega
  have h := hmod univ
  rw [hsum] at h
  exact h.symm

/-- Adding edges can only decrease the number of odd connected components of `G - T`. -/
lemma oddCompCount_anti {V : Type} [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (T : Finset V) : oddCompCount G₂ T ≤ oddCompCount G₁ T := by
  let H₁ := G₁.induce {v : V | v ∉ T}
  let H₂ := G₂.induce {v : V | v ∉ T}
  let f : H₁ →g H₂ := Hom.ofLE (fun _ _ h => hle h)
  let g : H₁.ConnectedComponent → H₂.ConnectedComponent := ConnectedComponent.map f
  let O₁ := univ.filter fun c : H₁.ConnectedComponent =>
    (univ.filter fun x : {v : V | v ∉ T} => H₁.connectedComponentMk x = c).card % 2 = 1
  let O₂ := univ.filter fun c : H₂.ConnectedComponent =>
    (univ.filter fun x : {v : V | v ∉ T} => H₂.connectedComponentMk x = c).card % 2 = 1
  change O₂.card ≤ O₁.card
  -- Every odd component `c₂ ∈ O₂` is a disjoint union of fibers in `H₁`, so at least one old component `c₁` mapping to `c₂` is odd!
  have hex : ∀ c₂ ∈ O₂, ∃ c₁ ∈ O₁, g c₁ = c₂ := by
    intro c₂ hc₂
    have hc2_odd : (univ.filter fun x : {v : V | v ∉ T} => H₂.connectedComponentMk x = c₂).card % 2 = 1 :=
      (Finset.mem_filter.mp hc₂).2
    let fib := univ.filter fun c₁ : H₁.ConnectedComponent => g c₁ = c₂
    have hsum : (univ.filter fun x : {v : V | v ∉ T} => H₂.connectedComponentMk x = c₂).card =
        ∑ c₁ ∈ fib, (univ.filter fun x : {v : V | v ∉ T} => H₁.connectedComponentMk x = c₁).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := H₁.connectedComponentMk) (t := fib)]
      · refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hg : g c₁ = c₂ := (Finset.mem_filter.mp hc₁).2
        constructor
        · exact And.right
        · intro hx
          refine ⟨?_, hx⟩
          have : g (H₁.connectedComponentMk x) = H₂.connectedComponentMk x := rfl
          rw [← this, hx, hg]
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
    by_contra hall
    push Not at hall
    have heven : ∀ c₁ ∈ fib,
        (univ.filter fun x : {v : V | v ∉ T} => H₁.connectedComponentMk x = c₁).card % 2 = 0 := by
      intro c₁ hc₁
      have hg : g c₁ = c₂ := (Finset.mem_filter.mp hc₁).2
      have hnot : c₁ ∉ O₁ := fun h => hall c₁ h hg
      have hne1 : (univ.filter fun x : {v : V | v ∉ T} => H₁.connectedComponentMk x = c₁).card % 2 ≠ 1 :=
        fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hsum_even : ∀ s : Finset H₁.ConnectedComponent,
        (∀ c₁ ∈ s, (univ.filter fun x : {v : V | v ∉ T} => H₁.connectedComponentMk x = c₁).card % 2 = 0) →
        (∑ c₁ ∈ s, (univ.filter fun x : {v : V | v ∉ T} => H₁.connectedComponentMk x = c₁).card) % 2 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih (fun c hc => hs c (Finset.mem_insert_of_mem hc))
        omega
    have := hsum_even fib heven
    omega
  choose hsel hsel_mem hsel_eq using hex
  let φ : H₂.ConnectedComponent → H₁.ConnectedComponent :=
    fun c₂ => if h : c₂ ∈ O₂ then hsel c₂ h else H₁.connectedComponentMk c₂.out
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro c₂ hc₂
    have hc2' : c₂ ∈ O₂ := Finset.mem_coe.mp hc₂
    rw [Finset.mem_coe]
    dsimp only [φ]
    rw [dif_pos hc2']
    exact hsel_mem c₂ hc2'
  · intro c₂ hc₂ c₂' hc₂' heq
    have h1 : c₂ ∈ O₂ := Finset.mem_coe.mp hc₂
    have h2 : c₂' ∈ O₂ := Finset.mem_coe.mp hc₂'
    dsimp only [φ] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    rw [← hsel_eq c₂ h1, ← hsel_eq c₂' h2, heq]

/-- Shortest non-adjacent pair in a connected component of `H` gives an induced `P_3` (`a - b - c`, `a ≁ c`). -/
lemma exists_induced_P3 {V : Type} [Fintype V] (H : SimpleGraph V)
    (hnot : ∃ x y : V, H.Reachable x y ∧ x ≠ y ∧ ¬ H.Adj x y) :
    ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ a ≠ c ∧ ¬ H.Adj a c := by
  have hex : ∃ n : ℕ, ∃ x y : V, ∃ w : H.Walk x y, w.length = n ∧ x ≠ y ∧ ¬ H.Adj x y := by
    obtain ⟨x, y, hreach, hne, hnadj⟩ := hnot
    obtain ⟨w⟩ := hreach
    exact ⟨w.length, x, y, w, rfl, hne, hnadj⟩
  let n0 := Nat.find hex
  obtain ⟨x, y, w, hlen, hne, hnadj⟩ := Nat.find_spec hex
  have hmin : ∀ m < n0, ¬ ∃ u v : V, ∃ p : H.Walk u v, p.length = m ∧ u ≠ v ∧ ¬ H.Adj u v :=
    fun m hm => Nat.find_min hex hm
  cases w with
  | nil => exact absurd rfl hne
  | cons hab w1 =>
    cases w1 with
    | nil => exact absurd hab hnadj
    | cons hbc w2 =>
      rename_i b c
      by_cases hac_eq : x = c
      · subst hac_eq
        exact absurd ⟨x, y, w2, rfl, hne, hnadj⟩ (hmin w2.length (by simp only [Walk.length_cons] at hlen; omega))
      · by_cases hac : H.Adj x c
        · exact absurd ⟨x, y, Walk.cons hac w2, rfl, hne, hnadj⟩
            (hmin (Walk.cons hac w2).length (by simp only [Walk.length_cons] at hlen ⊢; omega))
        · exact ⟨x, b, c, hab, hbc, hac_eq, hac⟩

/-- Core alternating-cycle surgery of Lovász (1975): given two fixed-point-free involutions
`m₁, m₂` on `V` where `m₁` uses edge `a — c` (all other edges in `G`), `m₂` uses edge `b — d`
(all other edges in `G`), and `a — b — c` is a path in `G` with `b ∉ {a, c, d}`, there is a
perfect matching of `G`. -/
lemma lovasz_alternating_surgery {V : Type} [Fintype V] (G : SimpleGraph V)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (_hac : a ≠ c)
    (hdb : d ≠ b) (hda : d ≠ a) (hdc : d ≠ c)
    (m₁ m₂ : V → V)
    (hm1_inv : ∀ v, m₁ (m₁ v) = v) (hm2_inv : ∀ v, m₂ (m₂ v) = v)
    (hm1_ne : ∀ v, m₁ v ≠ v) (hm2_ne : ∀ v, m₂ v ≠ v)
    (hm1_ac : m₁ a = c) (hm2_bd : m₂ b = d)
    (hm1_adj : ∀ v, v ≠ a → v ≠ c → G.Adj v (m₁ v))
    (hm2_adj : ∀ v, v ≠ b → v ≠ d → G.Adj v (m₂ v)) :
    HasPerfectMatching G := by
  have hm1_ca : m₁ c = a := by rw [← hm1_ac, hm1_inv]
  have hm2_db : m₂ d = b := by rw [← hm2_bd, hm2_inv]
  have hba : b ≠ a := hab.ne.symm
  have hbc_ne : b ≠ c := hbc.ne
  -- Define the alternating permutation `τ` on `V × Bool` and the flip involution `fl`.
  let τFun : V × Bool → V × Bool := fun p => if p.2 then (m₂ p.1, false) else (m₁ p.1, true)
  let τInv : V × Bool → V × Bool := fun p => if p.2 then (m₁ p.1, false) else (m₂ p.1, true)
  let τ : Equiv.Perm (V × Bool) :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun ⟨v, s⟩ => by cases s <;> simp [τFun, τInv, hm1_inv, hm2_inv]
      right_inv := fun ⟨v, s⟩ => by cases s <;> simp [τFun, τInv, hm1_inv, hm2_inv] }
  let fl : V × Bool → V × Bool := fun p => (p.1, !p.2)
  have hτ_fl : ∀ p, τ (fl p) = fl (τ.symm p) := fun ⟨v, s⟩ => by cases s <;> rfl
  have hτ_pow_fl : ∀ k : ℤ, ∀ p, (τ ^ k) (fl p) = fl ((τ ^ (-k)) p) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hτ_fl]
      have : -(1 + (n : ℤ)) = -1 + (-↑n : ℤ) := by omega
      rw [this, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]; rfl
    | pred n ih =>
      intro p
      have h1 : (-(↑n : ℤ) - 1) = (-1 : ℤ) + (-(↑n : ℤ)) := by omega
      have h2 : -(-(↑n : ℤ) - 1) = (1 : ℤ) + (↑n : ℤ) := by omega
      rw [h2, h1, zpow_add, Equiv.Perm.mul_apply, ih, zpow_neg_one, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have : τ.symm (fl ((τ ^ (n : ℤ)) p)) = fl (τ ((τ ^ (n : ℤ)) p)) := by
        apply τ.injective; rw [Equiv.apply_symm_apply, hτ_fl, Equiv.symm_apply_apply]
      rw [neg_neg]; exact this
  -- Minimal positive period `L` of `(b, false)` under `τ`.
  have hper_ex : ∃ L : ℕ, 0 < L ∧ (τ ^ L) (b, false) = (b, false) := by
    have hfin : ∃ i j : ℕ, i < j ∧ (τ ^ i) (b, false) = (τ ^ j) (b, false) := by
      obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (τ ^ k) (b, false))
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, heq⟩
      · exact ⟨j, i, h, heq.symm⟩
    obtain ⟨i, j, hij, heq⟩ := hfin
    refine ⟨j - i, by omega, ?_⟩
    have hmul : (τ ^ i) ((τ ^ (j - i)) (b, false)) = (τ ^ i) (b, false) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, ← heq]
    exact (τ ^ i).injective hmul
  let L := Nat.find hper_ex
  have hL_pos : 0 < L := (Nat.find_spec hper_ex).1
  have hL_eq : (τ ^ L) (b, false) = (b, false) := (Nat.find_spec hper_ex).2
  have hL_min : ∀ k : ℕ, 0 < k → k < L → (τ ^ k) (b, false) ≠ (b, false) := fun k hk1 hk2 =>
    fun heq => Nat.find_min hper_ex hk2 ⟨hk1, heq⟩
  -- Parity of second coordinate of `(τ ^ k) (b, false)`
  have hbool : ∀ k : ℕ, ((τ ^ k) (b, false)).2 = decide (k % 2 = 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hstep : ∀ p : V × Bool, (τ p).2 = !p.2 := fun ⟨_, s⟩ => by cases s <;> rfl
      rw [hstep, ih]
      by_cases h : k % 2 = 1 <;> simp [h] <;> omega
  have hL_even : L % 2 = 0 := by
    have h := congrArg Prod.snd hL_eq
    rw [hbool L] at h
    simp only [decide_eq_false_iff_not] at h
    omega
  -- Define vertices `f k = ((τ ^ k) (b, false)).1`
  let f : ℕ → V := fun k => ((τ ^ k) (b, false)).1
  have hf_even : ∀ k, k % 2 = 0 → f (k + 1) = m₁ (f k) := by
    intro k hk
    dsimp only [f]
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hb : ((τ ^ k) (b, false)).2 = false := by rw [hbool k]; simp [hk]
    change (τFun ((τ ^ k) (b, false))).1 = m₁ ((τ ^ k) (b, false)).1
    dsimp only [τFun]; rw [hb]; simp
  have hf_odd : ∀ k, k % 2 = 1 → f (k + 1) = m₂ (f k) := by
    intro k hk
    dsimp only [f]
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hb : ((τ ^ k) (b, false)).2 = true := by rw [hbool k]; simp [hk]
    change (τFun ((τ ^ k) (b, false))).1 = m₂ ((τ ^ k) (b, false)).1
    dsimp only [τFun]; rw [hb]; simp
  have hf_0 : f 0 = b := rfl
  have hf_L : f L = b := congrArg Prod.fst hL_eq
  have hf_last : f (L - 1) = d := by
    have h1 : f L = m₂ (f (L - 1)) := by
      have := hf_odd (L - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    rw [hf_L] at h1
    have := congrArg m₂ h1
    rw [hm2_inv, hm2_bd] at this
    exact this.symm
  -- All `L` vertices `f 0, ..., f (L - 1)` are pairwise distinct!
  have hf_inj : ∀ i j : ℕ, i < L → j < L → f i = f j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    by_cases hpar : i % 2 = j % 2
    · have hpair : (τ ^ i) (b, false) = (τ ^ j) (b, false) :=
        Prod.ext heq (by rw [hbool i, hbool j, hpar])
      have hper : (τ ^ (j - i)) (b, false) = (b, false) := by
        apply (τ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hpair]
      exact hL_min (j - i) (by omega) (by omega) hper
    · have hfl : (τ ^ j) (b, false) = fl ((τ ^ i) (b, false)) := by
        refine Prod.ext heq.symm ?_
        dsimp only [fl]
        rw [hbool j, hbool i]
        by_cases h1 : i % 2 = 1 <;> by_cases h2 : j % 2 = 1 <;> simp_all
      have hsum_odd : (i + j) % 2 = 1 := by omega
      set m := (i + j) / 2
      have hij_eq : i + j = 2 * m + 1 := by omega
      have h1 : (τ ^ ((i + j : ℕ) : ℤ)) (b, false) = (b, true) := by
        have hstep1 : (τ ^ (j : ℤ)) (b, false) = fl ((τ ^ (i : ℤ)) (b, false)) := by
          simpa only [zpow_natCast] using hfl
        have hstep2 : (τ ^ (i : ℤ)) ((τ ^ (j : ℤ)) (b, false)) = (b, true) := by
          rw [hstep1, hτ_pow_fl]
          have : (τ ^ (-(i : ℤ))) ((τ ^ (i : ℤ)) (b, false)) = (b, false) := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
          rw [this]; rfl
        rw [← Equiv.Perm.mul_apply, ← zpow_add] at hstep2
        simpa [Nat.cast_add] using hstep2
      have hmid : τ ((τ ^ m) (b, false)) = fl ((τ ^ m) (b, false)) := by
        have h2 : (τ ^ ((1 : ℤ) + (m : ℤ))) (b, false) = (τ ^ (-(m : ℤ))) (b, true) := by
          rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add]
          have hexp : (1 : ℤ) + (m : ℤ) = -(m : ℤ) + ((i + j : ℕ) : ℤ) := by omega
          rw [hexp]
        have h3 : (τ ^ (-(m : ℤ))) (b, true) = fl ((τ ^ (m : ℤ)) (b, false)) := by
          have := hτ_pow_fl (-(m : ℤ)) (b, false)
          simp only [neg_neg] at this
          exact this
        rw [h3, zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_natCast] at h2
        simpa only [zpow_natCast] using h2
      rcases hq : (τ ^ m) (b, false) with ⟨v, s⟩
      rw [hq] at hmid
      cases s
      · have hv := congrArg Prod.fst hmid; exact hm1_ne v hv
      · have hv := congrArg Prod.fst hmid; exact hm2_ne v hv
  -- Define the cycle vertex set `C = {f 0, ..., f (L - 1)}`.
  let C : Finset V := (Finset.range L).image f
  have hC_m1 : ∀ v ∈ C, m₁ v ∈ C := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hk
    by_cases hpar : k % 2 = 0
    · rw [← hf_even k hpar]
      exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hk_pos : 0 < k := by omega
      have hprev := hf_even (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk_pos] at hprev
      have : m₁ (f k) = f (k - 1) := by rw [hprev, hm1_inv]
      rw [this]
      exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hC_m2 : ∀ v ∈ C, m₂ v ∈ C := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hf_0, hm2_bd, ← hf_last]
      exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hpar : k % 2 = 1
      · by_cases hlast : k = L - 1
        · subst hlast; rw [hf_last, hm2_db, ← hf_0]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, rfl⟩
        · rw [← hf_odd k hpar]
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hprev := hf_odd (k - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hprev
        have : m₂ (f k) = f (k - 1) := by rw [hprev, hm2_inv]
        rw [this]
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hb_C : b ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, hf_0⟩
  have hd_C : d ∈ C := Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), hf_last⟩
  -- Case 1: `a ∉ C` (hence also `c = m₁ a ∉ C`). Flip `m₂` to `m₁` on `C`!
  by_cases haC : a ∈ C
  · -- Case 2: `a ∈ C`, say `a = f k` with `0 < k < L`.
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.mp haC
    rw [Finset.mem_range] at hk_mem
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      subst this; exact hba (hf_0.symm.trans hk_eq)
    -- Regardless of parity of `k`, let `p` be the even index of `{a, c}` (so `2p` and `2p + 1` are `{a, c}`).
    -- Let `x := f (2p + 1) ∈ {a, c}` so `G.Adj b x`!
    set idx_odd : ℕ := if k % 2 = 0 then k + 1 else k
    have hidx_odd : idx_odd % 2 = 1 := by dsimp only [idx_odd]; split_ifs <;> omega
    have hidx_lt : idx_odd < L := by dsimp only [idx_odd]; split_ifs <;> omega
    have hpair_ac : (f (idx_odd - 1) = a ∧ f idx_odd = c) ∨ (f (idx_odd - 1) = c ∧ f idx_odd = a) := by
      dsimp only [idx_odd]
      split_ifs with hpar
      · refine Or.inl ⟨by simpa using hk_eq, ?_⟩
        rw [hf_even k hpar, hk_eq, hm1_ac]
      · refine Or.inr ⟨?_, hk_eq⟩
        have h1 := hf_even (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk_pos, hk_eq] at h1
        have := congrArg m₁ h1
        rw [hm1_inv, hm1_ac] at this
        exact this.symm
    have hbx : G.Adj b (f idx_odd) := by
      rcases hpair_ac with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact hbc
      · rw [h]; exact hab.symm
    -- Define the 3 segments of `C`:
    --   S0 = {b, f idx_odd} (paired with each other via `hbx`)
    --   S1 = {f 1, ..., f (idx_odd - 1)} (paired via `m₂`, avoiding `b` and `d`)
    --   S2 = {f (idx_odd + 1), ..., f (L - 1)} (paired via `m₁`, avoiding `a` and `c`)
    --   Outside C: paired via `m₂` (avoiding `b` and `d`)
    let S1 : Finset V := (Finset.Icc 1 (idx_odd - 1)).image f
    let S2 : Finset V := (Finset.Icc (idx_odd + 1) (L - 1)).image f
    have hS1_m2 : ∀ v ∈ S1, m₂ v ∈ S1 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_Icc] at hj
      by_cases hpar : j % 2 = 1
      · rw [← hf_odd j hpar]
        exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr (by omega), rfl⟩
      · have hprev := hf_odd (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hprev
        have : m₂ (f j) = f (j - 1) := by rw [hprev, hm2_inv]
        rw [this]
        exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_Icc.mpr (by omega), rfl⟩
    have hS2_m1 : ∀ v ∈ S2, m₁ v ∈ S2 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_Icc] at hj
      by_cases hpar : j % 2 = 0
      · rw [← hf_even j hpar]
        exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr (by omega), rfl⟩
      · have hprev := hf_even (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hprev
        have : m₁ (f j) = f (j - 1) := by rw [hprev, hm1_inv]
        rw [this]
        exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_Icc.mpr (by omega), rfl⟩
    have hb_not_S1 : b ∉ S1 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      have := hf_inj j 0 (by omega) hL_pos (hfeq.trans hf_0.symm); omega
    have hb_not_S2 : b ∉ S2 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      have := hf_inj j 0 (by omega) hL_pos (hfeq.trans hf_0.symm); omega
    have hx_not_S1 : f idx_odd ∉ S1 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      have := hf_inj j idx_odd (by omega) hidx_lt hfeq; omega
    have hx_not_S2 : f idx_odd ∉ S2 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      have := hf_inj j idx_odd (by omega) hidx_lt hfeq; omega
    have hS1_S2 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j2, hj2, hfeq⟩ := Finset.mem_image.mp h2
      rw [Finset.mem_Icc] at hj1 hj2
      have := hf_inj j2 j1 (by omega) (by omega) hfeq; omega
    have hd_not_S1 : d ∉ S1 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      have := hf_inj j (L - 1) (by omega) (by omega) (hfeq.trans hf_last.symm); omega
    have ha_not_S2 : a ∉ S2 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      rcases hpair_ac with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hf_inj j (idx_odd - 1) (by omega) (by omega) (hfeq.trans h1.symm); omega
      · have := hf_inj j idx_odd (by omega) hidx_lt (hfeq.trans h2.symm); omega
    have hc_not_S2 : c ∉ S2 := by
      intro h; obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hj
      rcases hpair_ac with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := hf_inj j idx_odd (by omega) hidx_lt (hfeq.trans h2.symm); omega
      · have := hf_inj j (idx_odd - 1) (by omega) (by omega) (hfeq.trans h1.symm); omega
    have hS2_sub_C : S2 ⊆ C := by
      intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    let m' : V → V := fun v =>
      if v = b then f idx_odd
      else if v = f idx_odd then b
      else if v ∈ S2 then m₁ v
      else m₂ v
    refine ⟨m', ?_, ?_⟩
    · intro v
      dsimp only [m']
      by_cases hvb : v = b
      · subst hvb; simp [hbx.ne.symm]
      · by_cases hvx : v = f idx_odd
        · subst hvx; simp [hbx.ne.symm]
        · by_cases hv2 : v ∈ S2
          · have hm1_2 : m₁ v ∈ S2 := hS2_m1 v hv2
            have hm1_neb : m₁ v ≠ b := fun h => hb_not_S2 (h ▸ hm1_2)
            have hm1_nex : m₁ v ≠ f idx_odd := fun h => hx_not_S2 (h ▸ hm1_2)
            simp [hvb, hvx, hv2, hm1_neb, hm1_nex, hm1_2, hm1_inv]
          · -- `v ∉ {b, f idx_odd}` and `v ∉ S2`: either `v ∈ S1` or `v ∉ C`.
            by_cases hv1 : v ∈ S1
            · have hm2_1 : m₂ v ∈ S1 := hS1_m2 v hv1
              have hm2_neb : m₂ v ≠ b := fun h => hb_not_S1 (h ▸ hm2_1)
              have hm2_nex : m₂ v ≠ f idx_odd := fun h => hx_not_S1 (h ▸ hm2_1)
              have hm2_not2 : m₂ v ∉ S2 := Finset.disjoint_left.mp hS1_S2 hm2_1
              simp [hvb, hvx, hv2, hm2_neb, hm2_nex, hm2_not2, hm2_inv]
            · have hv_notC : v ∉ C := by
                intro hC
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
                rw [Finset.mem_range] at hj
                by_cases hj0 : j = 0
                · subst hj0; exact hvb hf_0
                · by_cases hjx : j = idx_odd
                  · subst hjx; exact hvx rfl
                  · by_cases hlt : j < idx_odd
                    · exact hv1 (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr (by omega), rfl⟩)
                    · exact hv2 (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr (by omega), rfl⟩)
              have hm2_notC : m₂ v ∉ C := fun h => hv_notC (by rw [← hm2_inv v]; exact hC_m2 _ h)
              have hm2_neb : m₂ v ≠ b := fun h => hm2_notC (h ▸ hb_C)
              have hm2_nex : m₂ v ≠ f idx_odd := fun h => hm2_notC (h ▸ Finset.mem_image.mpr ⟨idx_odd, Finset.mem_range.mpr hidx_lt, rfl⟩)
              have hm2_not2 : m₂ v ∉ S2 := fun h => hm2_notC (hS2_sub_C h)
              simp [hvb, hvx, hv2, hm2_neb, hm2_nex, hm2_not2, hm2_inv]
    · intro v
      dsimp only [m']
      split_ifs with hvb hvx hv2
      · subst hvb; exact hbx
      · subst hvx; exact hbx.symm
      · exact hm1_adj v (fun h => ha_not_S2 (h ▸ hv2)) (fun h => hc_not_S2 (h ▸ hv2))
      · have hvd : v ≠ d := by
          intro h; subst h
          by_cases hlast : idx_odd = L - 1
          · exact hvx (hf_last.symm.trans (congrArg f hlast.symm))
          · exact hv2 (Finset.mem_image.mpr ⟨L - 1, Finset.mem_Icc.mpr (by omega), hf_last⟩)
        exact hm2_adj v hvb hvd
  · -- Case 1: `a ∉ C` (hence `c = m₁ a ∉ C`). Use `m₁` on `C`, `m₂` outside `C`.
    have hcC : c ∉ C := fun h => haC (by rw [← hm1_ca]; exact hC_m1 c h)
    refine ⟨fun v => if v ∈ C then m₁ v else m₂ v, ?_, ?_⟩
    · intro v; dsimp only
      by_cases hv : v ∈ C
      · rw [if_pos hv, if_pos (hC_m1 v hv), hm1_inv]
      · have hm2_notC : m₂ v ∉ C := fun h => hv (by rw [← hm2_inv v]; exact hC_m2 _ h)
        rw [if_neg hv, if_neg hm2_notC, hm2_inv]
    · intro v; dsimp only
      by_cases hv : v ∈ C
      · rw [if_pos hv]
        exact hm1_adj v (fun h => haC (h ▸ hv)) (fun h => hcC (h ▸ hv))
      · rw [if_neg hv]
        exact hm2_adj v (fun h => hv (h ▸ hb_C)) (fun h => hv (h ▸ hd_C))

/-- **Tutte's 1-Factor Theorem (1947)** via Lovász's (1975) short proof. -/
theorem tutte_perfect_matching {V : Type} [Fintype V] (G : SimpleGraph V)
    (htutte : ∀ T : Finset V, oddCompCount G T ≤ T.card) :
    HasPerfectMatching G := by
  -- Strong induction on the number of non-edges of `G`.
  let nonEdges (G' : SimpleGraph V) : ℕ :=
    ((univ ×ˢ univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ ¬ G'.Adj p.1 p.2).card
  suffices hmain : ∀ m : ℕ, ∀ G' : SimpleGraph V, nonEdges G' = m →
      (∀ T : Finset V, oddCompCount G' T ≤ T.card) → HasPerfectMatching G' by
    exact hmain (nonEdges G) G rfl htutte
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm hT
    -- Helper: adding any missing edge `u ≠ v` yields a perfect matching.
    have hadd_pm : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        HasPerfectMatching (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
      intro u v huv hnadj
      let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hle : G ≤ G' := le_sup_left
      have hlt : nonEdges G' < m := by
        rw [← hm]
        dsimp only [nonEdges]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (hle h)⟩
        · intro hsub
          have hmem : (u, v) ∈ (univ ×ˢ univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨huv, hnadj⟩
          have hmem' := hsub hmem
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem'
          have hadj' : G'.Adj u v := Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _, huv⟩)
          exact hmem'.2 hadj'
      exact ih (nonEdges G') hlt G' rfl (fun T => (oddCompCount_anti hle T).trans (hT T))
    -- Universal vertices `U`.
    let U : Finset V := univ.filter fun v : V => ∀ w : V, w ≠ v → G.Adj v w
    let H := G.induce {v : V | v ∉ U}
    by_cases hclique : ∀ x y : {v : V | v ∉ U}, H.Reachable x y → x ≠ y → H.Adj x y
    · -- Case 1: every component of `G - U` is a clique!
      -- Check `Fintype.card V` is even (from `oddCompCount G ∅ ≤ 0`).
      have hV_even : Fintype.card V % 2 = 0 := by
        have h0 := hT ∅
        have hp := oddCompCount_parity G ∅
        simp only [Finset.card_empty, Nat.sub_zero, Nat.le_zero] at h0 hp
        rw [h0] at hp; omega
      let OddC := univ.filter fun c : H.ConnectedComponent =>
        (univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c).card % 2 = 1
      have hOdd_le : OddC.card ≤ U.card := hT U
      -- Pick a distinguished vertex `rep c` in every odd component `c ∈ OddC`.
      have hrep_ex : ∀ c : H.ConnectedComponent, c ∈ OddC →
          ∃ x : {v : V | v ∉ U}, H.connectedComponentMk x = c := by
        intro c hc
        have hpos : 0 < (univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c).card := by
          have := (Finset.mem_filter.mp hc).2; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_filter.mp hx).2⟩
      choose rep hrep_eq using hrep_ex
      -- Embed `OddC` injectively into `U`.
      obtain ⟨U0, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq hOdd_le
      let eOU : OddC ≃ U0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).trans
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU0_card])).symm
      -- Match each component's remaining vertices (always even!) internally using non-dependent `fComp : H.ConnectedComponent → V → V`.
      have hcomp_match : ∀ c : H.ConnectedComponent,
          let S : Finset V := univ.filter fun v : V =>
            ∃ hv : v ∉ U, H.connectedComponentMk ⟨v, hv⟩ = c ∧ ∀ hc : c ∈ OddC, (⟨v, hv⟩ : {u : V | u ∉ U}) ≠ rep c hc
          ∃ f : V → V, (∀ v ∈ S, f v ∈ S) ∧ (∀ v ∈ S, f (f v) = v) ∧ (∀ v ∈ S, f v ≠ v) := by
        intro c S
        let S' : Finset {u : V | u ∉ U} := univ.filter fun x : {u : V | u ∉ U} =>
          H.connectedComponentMk x = c ∧ ∀ hc : c ∈ OddC, x ≠ rep c hc
        have hScard : S.card = S'.card := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.choose⟩) ?_ ?_ ?_
          · intro v hv
            have h := (Finset.mem_filter.mp hv).2.choose_spec
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
          · intro ⟨v, hv⟩ hx
            have h := (Finset.mem_filter.mp hx).2
            exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, h⟩, rfl⟩
        have hS_even : Fintype.card S % 2 = 0 := by
          rw [Fintype.card_coe, hScard]
          by_cases hc : c ∈ OddC
          · have hfull : (univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c).card % 2 = 1 :=
              (Finset.mem_filter.mp hc).2
            have hSeq : S' = (univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c).erase (rep c hc) := by
              ext x
              simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2 hc, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun _ => h1⟩⟩
            have hmem_rep : rep c hc ∈ univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_eq c hc⟩
            rw [hSeq, Finset.card_erase_of_mem hmem_rep]
            omega
          · have hfull : (univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c).card % 2 = 0 := by
              have hne1 : (univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c).card % 2 ≠ 1 :=
                fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              omega
            have hSeq : S' = univ.filter fun x : {v : V | v ∉ U} => H.connectedComponentMk x = c := by
              ext x
              simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨And.left, fun h => ⟨h, fun h' => absurd h' hc⟩⟩
            rw [hSeq]; exact hfull
        obtain ⟨g, hg_inv, hg_ne⟩ := exists_involution_of_even hS_even
        refine ⟨fun v => if hv : v ∈ S then (g ⟨v, hv⟩).1 else v, ?_, ?_, ?_⟩
        · intro v hv; dsimp only; rw [dif_pos hv]; exact (g ⟨v, hv⟩).2
        · intro v hv; dsimp only
          rw [dif_pos hv, dif_pos (g ⟨v, hv⟩).2]
          exact congrArg Subtype.val (hg_inv ⟨v, hv⟩)
        · intro v hv; dsimp only
          rw [dif_pos hv]
          exact fun h => hg_ne ⟨v, hv⟩ (Subtype.ext h)
      choose fComp hfComp_mem hfComp_inv hfComp_ne using hcomp_match
      -- Match leftover vertices `U \ U0` (even in number, all universal!).
      let Urem := U \ U0
      have hUrem_even : Fintype.card Urem % 2 = 0 := by
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset hU0_sub, hU0_card]
        have hp := oddCompCount_parity G U
        change OddC.card % 2 = (Fintype.card V - U.card) % 2 at hp
        have hU_le : U.card ≤ Fintype.card V := Finset.card_le_univ U
        omega
      obtain ⟨fRem, hfRem_inv, hfRem_ne⟩ := exists_involution_of_even hUrem_even
      -- Assemble global matching `m : V → V`!
      let m : V → V := fun v =>
        if hvU : v ∈ U then
          if hv0 : v ∈ U0 then (rep (eOU.symm ⟨v, hv0⟩).1 (eOU.symm ⟨v, hv0⟩).2).1
          else (fRem ⟨v, Finset.mem_sdiff.mpr ⟨hvU, hv0⟩⟩).1
        else
          let x : {u : V | u ∉ U} := ⟨v, hvU⟩
          let c := H.connectedComponentMk x
          if hc : c ∈ OddC then
            if x = rep c hc then (eOU ⟨c, hc⟩).1
            else fComp c v
          else
            fComp c v
      refine ⟨m, ?_, ?_⟩
      · intro v
        by_cases hvU : v ∈ U
        · by_cases hv0 : v ∈ U0
          · set oc := eOU.symm ⟨v, hv0⟩
            have hmv : m v = (rep oc.1 oc.2).1 := by dsimp only [m]; rw [dif_pos hvU, dif_pos hv0]
            rw [hmv]; dsimp only [m]
            have hnotU : (rep oc.1 oc.2).1 ∉ U := (rep oc.1 oc.2).2
            rw [dif_neg hnotU]
            have hc_eq : H.connectedComponentMk (rep oc.1 oc.2) = oc.1 := hrep_eq oc.1 oc.2
            have hc_mem : H.connectedComponentMk (rep oc.1 oc.2) ∈ OddC := by rw [hc_eq]; exact oc.2
            rw [dif_pos hc_mem]
            have hrep_ext : ∀ c₁ c₂ h₁ h₂, c₁ = c₂ → rep c₁ h₁ = rep c₂ h₂ := by rintro c _ h₁ h₂ rfl; rfl
            have hreq : (⟨(rep oc.1 oc.2).1, hnotU⟩ : {u : V | u ∉ U}) = rep (H.connectedComponentMk (rep oc.1 oc.2)) hc_mem :=
              hrep_ext _ _ _ _ hc_eq.symm
            rw [if_pos hreq]
            have : (⟨H.connectedComponentMk (rep oc.1 oc.2), hc_mem⟩ : OddC) = oc := Subtype.ext hc_eq
            rw [this, Equiv.apply_symm_apply]
          · set w := fRem ⟨v, Finset.mem_sdiff.mpr ⟨hvU, hv0⟩⟩
            have hmv : m v = w.1 := by dsimp only [m]; rw [dif_pos hvU, dif_neg hv0]
            rw [hmv]; dsimp only [m]
            have hwU : w.1 ∈ U := (Finset.mem_sdiff.mp w.2).1
            have hw0 : w.1 ∉ U0 := (Finset.mem_sdiff.mp w.2).2
            rw [dif_pos hwU, dif_neg hw0]
            exact congrArg Subtype.val (hfRem_inv ⟨v, Finset.mem_sdiff.mpr ⟨hvU, hv0⟩⟩)
        · set x : {u : V | u ∉ U} := ⟨v, hvU⟩
          set c := H.connectedComponentMk x
          by_cases hc : c ∈ OddC
          · by_cases hxr : x = rep c hc
            · have hmv : m v = (eOU ⟨c, hc⟩).1 := by
                dsimp only [m]; rw [dif_neg hvU, dif_pos hc, if_pos hxr]
              rw [hmv]; dsimp only [m]
              have hw0 : (eOU ⟨c, hc⟩).1 ∈ U0 := (eOU ⟨c, hc⟩).2
              have hwU : (eOU ⟨c, hc⟩).1 ∈ U := hU0_sub hw0
              rw [dif_pos hwU, dif_pos hw0]
              have heq_s : eOU.symm ⟨(eOU ⟨c, hc⟩).1, hw0⟩ = ⟨c, hc⟩ := eOU.symm_apply_apply ⟨c, hc⟩
              rw [heq_s]
              exact congrArg Subtype.val hxr.symm
            · have hmv : m v = fComp c v := by
                dsimp only [m]; rw [dif_neg hvU, dif_pos hc, if_neg hxr]
              rw [hmv]; dsimp only [m]
              have hvS : v ∈ univ.filter fun u : V =>
                  ∃ hu : u ∉ U, H.connectedComponentMk ⟨u, hu⟩ = c ∧ ∀ hc' : c ∈ OddC, (⟨u, hu⟩ : {w : V | w ∉ U}) ≠ rep c hc' :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, rfl, fun _ => hxr⟩
              have hfvS := hfComp_mem c v hvS
              obtain ⟨hfv_notU, hfv_c, hfv_ne⟩ := (Finset.mem_filter.mp hfvS).2
              rw [dif_neg hfv_notU]
              have hfv_mem : H.connectedComponentMk ⟨fComp c v, hfv_notU⟩ ∈ OddC := by rw [hfv_c]; exact hc
              rw [dif_pos hfv_mem]
              have hfv_ne' : (⟨fComp c v, hfv_notU⟩ : {w : V | w ∉ U}) ≠ rep (H.connectedComponentMk ⟨fComp c v, hfv_notU⟩) hfv_mem := by
                have hrep_ext : ∀ c₁ c₂ h₁ h₂, c₁ = c₂ → rep c₁ h₁ = rep c₂ h₂ := by rintro c _ h₁ h₂ rfl; rfl
                intro h; exact hfv_ne hc (h.trans (hrep_ext _ _ _ _ hfv_c))
              rw [if_neg hfv_ne', hfv_c]
              exact hfComp_inv c v hvS
          · have hmv : m v = fComp c v := by
              dsimp only [m]; rw [dif_neg hvU, dif_neg hc]
            rw [hmv]; dsimp only [m]
            have hvS : v ∈ univ.filter fun u : V =>
                ∃ hu : u ∉ U, H.connectedComponentMk ⟨u, hu⟩ = c ∧ ∀ hc' : c ∈ OddC, (⟨u, hu⟩ : {w : V | w ∉ U}) ≠ rep c hc' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, rfl, fun h => absurd h hc⟩
            have hfvS := hfComp_mem c v hvS
            obtain ⟨hfv_notU, hfv_c, _⟩ := (Finset.mem_filter.mp hfvS).2
            rw [dif_neg hfv_notU]
            have hfv_notmem : H.connectedComponentMk ⟨fComp c v, hfv_notU⟩ ∉ OddC := by rw [hfv_c]; exact hc
            rw [dif_neg hfv_notmem, hfv_c]
            exact hfComp_inv c v hvS
      · intro v
        dsimp only [m]
        by_cases hvU : v ∈ U
        · have hv_univ : ∀ w : V, w ≠ v → G.Adj v w := (Finset.mem_filter.mp hvU).2
          simp only [dif_pos hvU]
          by_cases hv0 : v ∈ U0
          · simp only [dif_pos hv0]
            exact hv_univ _ (fun h => (rep _ _).2 (h ▸ hvU))
          · simp only [dif_neg hv0]
            exact hv_univ _ (fun h => hfRem_ne ⟨v, Finset.mem_sdiff.mpr ⟨hvU, hv0⟩⟩ (Subtype.ext h))
        · simp only [dif_neg hvU]
          set x : {u : V | u ∉ U} := ⟨v, hvU⟩
          set c := H.connectedComponentMk x
          by_cases hc : c ∈ OddC
          · simp only [dif_pos hc]
            by_cases hxr : x = rep c hc
            · simp only [if_pos hxr]
              have hwU : (eOU ⟨c, hc⟩).1 ∈ U := hU0_sub (eOU ⟨c, hc⟩).2
              exact ((Finset.mem_filter.mp hwU).2 v (fun h => hvU (h ▸ hwU))).symm
            · simp only [if_neg hxr]
              have hvS : v ∈ univ.filter fun u : V =>
                  ∃ hu : u ∉ U, H.connectedComponentMk ⟨u, hu⟩ = c ∧ ∀ hc' : c ∈ OddC, (⟨u, hu⟩ : {w : V | w ∉ U}) ≠ rep c hc' :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, rfl, fun _ => hxr⟩
              obtain ⟨hfv_notU, hfv_c, _⟩ := (Finset.mem_filter.mp (hfComp_mem c v hvS)).2
              have hreach : H.Reachable x ⟨fComp c v, hfv_notU⟩ := ConnectedComponent.exact hfv_c.symm
              have hne : x ≠ ⟨fComp c v, hfv_notU⟩ := fun h => hfComp_ne c v hvS (congrArg Subtype.val h).symm
              exact hclique x ⟨fComp c v, hfv_notU⟩ hreach hne
          · simp only [dif_neg hc]
            have hvS : v ∈ univ.filter fun u : V =>
                ∃ hu : u ∉ U, H.connectedComponentMk ⟨u, hu⟩ = c ∧ ∀ hc' : c ∈ OddC, (⟨u, hu⟩ : {w : V | w ∉ U}) ≠ rep c hc' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, rfl, fun h => absurd h hc⟩
            obtain ⟨hfv_notU, hfv_c, _⟩ := (Finset.mem_filter.mp (hfComp_mem c v hvS)).2
            have hreach : H.Reachable x ⟨fComp c v, hfv_notU⟩ := ConnectedComponent.exact hfv_c.symm
            have hne : x ≠ ⟨fComp c v, hfv_notU⟩ := fun h => hfComp_ne c v hvS (congrArg Subtype.val h).symm
            exact hclique x ⟨fComp c v, hfv_notU⟩ hreach hne
    · -- Case 2: some component of `G - U` is NOT a clique -> induced `P_3` -> Lovász surgery!
      push Not at hclique
      obtain ⟨a', b', c', hab, hbc, hac, hnadj_ac⟩ := exists_induced_P3 H hclique
      set a := a'.1; set b := b'.1; set c := c'.1
      have hac' : a ≠ c := fun h => hac (Subtype.ext h)
      have hb_notU : b ∉ U := b'.2
      have hd_ex : ∃ d : V, d ≠ b ∧ ¬ G.Adj b d := by
        by_contra hall; push Not at hall
        exact hb_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨d, hdb, hnadj_bd⟩ := hd_ex
      have hda : d ≠ a := fun h => hnadj_bd (h ▸ hab.symm)
      have hdc : d ≠ c := fun h => hnadj_bd (h ▸ hbc)
      obtain ⟨m₁, hm1_inv, hm1_adj⟩ := hadd_pm a c hac' hnadj_ac
      obtain ⟨m₂, hm2_inv, hm2_adj⟩ := hadd_pm b d hdb.symm hnadj_bd
      by_cases h1 : m₁ a = c
      · by_cases h2 : m₂ b = d
        · refine lovasz_alternating_surgery G hab hbc hac' hdb hda hdc m₁ m₂ hm1_inv hm2_inv
            (fun v h => (G ⊔ fromEdgeSet {s(a, c)}).loopless.irrefl v (by have := hm1_adj v; rwa [h] at this))
            (fun v h => (G ⊔ fromEdgeSet {s(b, d)}).loopless.irrefl v (by have := hm2_adj v; rwa [h] at this))
            h1 h2 ?_ ?_
          · intro v hva hvc
            rcases hm1_adj v with h | h
            · exact h
            · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact absurd rfl hva; exact absurd rfl hvc
          · intro v hvb hvd
            rcases hm2_adj v with h | h
            · exact h
            · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact absurd rfl hvb; exact absurd rfl hvd
        · refine ⟨m₂, hm2_inv, fun v => ?_⟩
          rcases hm2_adj v with h | h
          · exact h
          · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
            rcases h.1 with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
            · exact absurd h' h2
            · exact absurd (by rw [← h', hm2_inv]) h2
      · refine ⟨m₁, hm1_inv, fun v => ?_⟩
        rcases hm1_adj v with h | h
        · exact h
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h.1 with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
          · exact absurd h' h1
          · exact absurd (by rw [← h', hm1_inv]) h1

/-- Consequence of Tutte's theorem: if a graph `H` neither has a perfect matching nor is
hypomatchable, then there exists `T ⊆ V` such that `H - T` has at least `max 2 (|T| + 1)`
connected components. -/
lemma exists_tutte_cut_of_not_pm_not_hypo {V : Type} [Fintype V] (H : SimpleGraph V)
    (hpm : ¬ HasPerfectMatching H) (hhypo : ¬ IsHypomatchable H) :
    ∃ T : Finset V, 2 ≤ compCount H T ∧ T.card < compCount H T := by
  by_cases heven : Fintype.card V % 2 = 0
  · have hnot : ¬ ∀ T : Finset V, oddCompCount H T ≤ T.card := fun h => hpm (tutte_perfect_matching H h)
    push Not at hnot
    obtain ⟨T, hT⟩ := hnot
    have hp := oddCompCount_parity H T
    have hT_le : T.card ≤ Fintype.card V := Finset.card_le_univ T
    have hge2 : T.card + 2 ≤ oddCompCount H T := by omega
    have hle := oddCompCount_le_compCount H T
    exact ⟨T, by omega, by omega⟩
  · -- `|V|` is odd and `¬ IsHypomatchable H`: pick `v` so `H - v` has no perfect matching!
    unfold IsHypomatchable at hhypo
    push Not at hhypo
    obtain ⟨v, hv_pm⟩ := hhypo
    let H' := H.induce {x : V | x ≠ v}
    have hnot : ¬ ∀ T' : Finset {x : V | x ≠ v}, oddCompCount H' T' ≤ T'.card :=
      fun h => hv_pm (tutte_perfect_matching H' h)
    push Not at hnot
    obtain ⟨T', hT'⟩ := hnot
    have hV'_even : Fintype.card {x : V | x ≠ v} % 2 = 0 := by
      have h1 : Fintype.card {x : V | x ≠ v} = (univ.erase v).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; rfl
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    have hp' := oddCompCount_parity H' T'
    have hT'_le : T'.card ≤ Fintype.card {x : V | x ≠ v} := Finset.card_le_univ T'
    have hge2' : T'.card + 2 ≤ oddCompCount H' T' := by omega
    -- Lift `T'` plus `v` to `T : Finset V`!
    let T : Finset V := insert v (T'.image Subtype.val)
    have hv_not : v ∉ T'.image Subtype.val := by
      intro h; obtain ⟨⟨x, hx⟩, _, hxv⟩ := Finset.mem_image.mp h; exact hx hxv
    have hT_card : T.card = T'.card + 1 := by
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ Subtype.val_injective]
    -- The induced graphs `H.induce {x | x ∉ T}` and `H'.induce {y | y ∉ T'}` are isomorphic!
    let eIso : H.induce {x : V | x ∉ T} ≃g H'.induce {y : {x : V | x ≠ v} | y ∉ T'} :=
      { toFun := fun ⟨x, hx⟩ =>
          have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self v _)
          ⟨⟨x, hxv⟩, fun h => hx (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨x, hxv⟩, h, rfl⟩))⟩
        invFun := fun ⟨⟨x, hxv⟩, hx'⟩ =>
          ⟨x, fun h => by
            rcases Finset.mem_insert.mp h with rfl | hmem
            · exact hxv rfl
            · obtain ⟨⟨y, hyv⟩, hyT', hyx⟩ := Finset.mem_image.mp hmem
              dsimp only at hyx; subst hyx; exact hx' hyT'⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    let eCC : (H.induce {x : V | x ∉ T}).ConnectedComponent ≃
        (H'.induce {y : {x : V | x ≠ v} | y ∉ T'}).ConnectedComponent :=
      { toFun := ConnectedComponent.map eIso.toHom
        invFun := ConnectedComponent.map eIso.symm.toHom
        left_inv := fun c => by
          induction c using ConnectedComponent.ind with
          | h x => change (H.induce {x : V | x ∉ T}).connectedComponentMk (eIso.symm (eIso x)) = _; simp
        right_inv := fun c => by
          induction c using ConnectedComponent.ind with
          | h x => change (H'.induce {y : {x : V | x ≠ v} | y ∉ T'}).connectedComponentMk (eIso (eIso.symm x)) = _; simp }
    have hcc_eq : compCount H T = compCount H' T' := by
      unfold compCount
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      exact Nat.card_congr eCC
    have hle' := oddCompCount_le_compCount H' T'
    exact ⟨T, by omega, by omega⟩

/-- Dvořák–Yepremyan Lemma 8 / Gauthier–Le–Wollan Proposition 2:
If `H` contains no complete multipartite subgraph of minimum degree `≥ t`, and `Hᶜ` neither has a
perfect matching nor is hypomatchable, then there exist disjoint `W, L : Finset V` with:
- `1 ≤ W.card` and `W.card ≤ t - 1`,
- `Fintype.card V ≤ L.card + 2 * W.card`,
- for every `v ∈ W`, `(univ.filter (fun u => u ≠ v ∧ ¬ H.Adj v u)).card ≤ W.card`,
- for every `u ∈ W` and `v ∈ L`, `H.Adj u v`. -/
lemma lemma_match {V : Type} [Fintype V] (H : SimpleGraph V) (t : ℕ)
    (hno_multi : ∀ (S : Finset V), S.Nonempty → ∀ (G' : SimpleGraph S),
      (∀ u v : S, G'.Adj u v → H.Adj u.1 v.1) →
      (∀ u v w : S, ¬ G'.Adj u v → ¬ G'.Adj v w → ¬ G'.Adj u w) →
      (∀ v : S, t ≤ ((univ : Finset S).filter (G'.Adj v)).card) → False)
    (hno_pm : ¬ HasPerfectMatching Hᶜ)
    (hno_hypo : ¬ IsHypomatchable Hᶜ) :
    ∃ (W L : Finset V), Disjoint W L ∧ 1 ≤ W.card ∧ W.card ≤ t - 1 ∧
      Fintype.card V ≤ L.card + 2 * W.card ∧
      (∀ v ∈ W, (univ.filter (fun u => u ≠ v ∧ ¬ H.Adj v u)).card ≤ W.card) ∧
      (∀ u ∈ W, ∀ v ∈ L, H.Adj u v) := by
  obtain ⟨T, hge2, hT_lt⟩ := exists_tutte_cut_of_not_pm_not_hypo Hᶜ hno_pm hno_hypo
  let S : Finset V := univ \ T
  let K := Hᶜ.induce {v : V | v ∉ T}
  let G' : SimpleGraph S :=
    { Adj := fun u v => K.connectedComponentMk ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩ ≠
        K.connectedComponentMk ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hG'_sub : ∀ u v : S, G'.Adj u v → H.Adj u.1 v.1 := by
    intro u v huv
    have hne : u.1 ≠ v.1 := fun h => huv (congrArg K.connectedComponentMk (Subtype.ext h))
    have hnot : ¬ K.Adj ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩ :=
      fun hadj => huv (ConnectedComponent.eq.mpr hadj.reachable)
    have hnotc : ¬ Hᶜ.Adj u.1 v.1 := hnot
    rw [SimpleGraph.compl_adj] at hnotc
    by_contra hna; exact hnotc ⟨hne, hna⟩
  have hG'_multi : ∀ u v w : S, ¬ G'.Adj u v → ¬ G'.Adj v w → ¬ G'.Adj u w := by
    intro u v w h1 h2; dsimp only [G'] at h1 h2 ⊢; push Not at h1 h2 ⊢; exact h1.trans h2
  have hS_ne : S.Nonempty := by
    have hcc_pos : 0 < Fintype.card K.ConnectedComponent := by
      unfold compCount at hge2
      dsimp only [K]
      rw [Fintype.card_eq_nat_card] at hge2 ⊢
      omega
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp hcc_pos
    obtain ⟨⟨x, hx⟩, _⟩ := c.exists_rep
    exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hnot_deg : ¬ ∀ v : S, t ≤ ((univ : Finset S).filter (G'.Adj v)).card :=
    fun h => hno_multi S hS_ne G' hG'_sub hG'_multi (fun v => by convert h v)
  push Not at hnot_deg
  obtain ⟨v0, hv0_deg⟩ := hnot_deg
  let c0 : K.ConnectedComponent := K.connectedComponentMk ⟨v0.1, (Finset.mem_sdiff.mp v0.2).2⟩
  let L : Finset V := S.filter fun u => ∃ hu : u ∉ T, K.connectedComponentMk ⟨u, hu⟩ = c0
  let W : Finset V := S \ L
  have hdisj_WL : Disjoint W L := Finset.sdiff_disjoint
  -- `W.card = deg_{G'}(v0) < t`
  have hW_eq_deg : W.card = ((univ : Finset S).filter (G'.Adj v0)).card := by
    refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_sdiff.mp hu).1⟩) ?_ ?_ ?_
    · intro u hu
      have huS := (Finset.mem_sdiff.mp hu).1
      have huL := (Finset.mem_sdiff.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      exact huL (Finset.mem_filter.mpr ⟨huS, (Finset.mem_sdiff.mp huS).2, heq.symm⟩)
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro u hu
      have huv0 : G'.Adj v0 u := (Finset.mem_filter.mp hu).2
      refine ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, fun hL => ?_⟩, Subtype.ext rfl⟩
      obtain ⟨_, huT, heq⟩ := Finset.mem_filter.mp hL
      exact huv0 heq.symm
  have hW_lt_t : W.card < t := hW_eq_deg.symm ▸ hv0_deg
  -- Component counting: for every component `c ≠ c0`, choose a vertex in `W`.
  let CompW : Finset K.ConnectedComponent := univ.erase c0
  have hCompW_card : CompW.card = compCount Hᶜ T - 1 := by
    unfold compCount
    rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ,
      Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  have hrep_ex : ∀ c : K.ConnectedComponent, ∃ x : {v : V | v ∉ T}, K.connectedComponentMk x = c :=
    fun c => c.exists_rep
  let rep : K.ConnectedComponent → V := fun c => (Classical.choose (hrep_ex c)).1
  have hrep_notT : ∀ c, rep c ∉ T := fun c => (Classical.choose (hrep_ex c)).2
  have hrep_mk : ∀ c, K.connectedComponentMk ⟨rep c, hrep_notT c⟩ = c :=
    fun c => Classical.choose_spec (hrep_ex c)
  have hrep_inj : Function.Injective rep := by
    intro c1 c2 h
    rw [← hrep_mk c1, ← hrep_mk c2]
    exact congrArg K.connectedComponentMk (Subtype.ext h)
  have hrep_in_W : ∀ c ∈ CompW, rep c ∈ W := by
    intro c hc
    have hne : c ≠ c0 := Finset.ne_of_mem_erase hc
    have hmemS : rep c ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrep_notT c⟩
    refine Finset.mem_sdiff.mpr ⟨hmemS, fun hL => ?_⟩
    obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp hL
    exact hne (by rw [← hrep_mk c]; exact heq)
  have hCompW_le_W : CompW.card ≤ W.card := by
    calc CompW.card = (CompW.image rep).card := (Finset.card_image_of_injective _ hrep_inj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.image_subset_iff.mpr hrep_in_W)
  have hW_pos : 1 ≤ W.card := by omega
  have hT_le_W : T.card ≤ W.card := by omega
  -- `|V| = |T| + |L| + |W| ≤ |L| + 2 * |W|`
  have hL_sub_S : L ⊆ S := Finset.filter_subset _ _
  have hcard_V : Fintype.card V ≤ L.card + 2 * W.card := by
    have hS_card : S.card = Fintype.card V - T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
    have hW_card' : W.card = S.card - L.card := Finset.card_sdiff_of_subset hL_sub_S
    have hL_le_S : L.card ≤ S.card := Finset.card_le_card hL_sub_S
    have hT_le_V : T.card ≤ Fintype.card V := Finset.card_le_univ T
    omega
  refine ⟨W, L, hdisj_WL, hW_pos, by omega, hcard_V, ?_, ?_⟩
  · -- Non-degree bound: `∀ v ∈ W, |{u : u ≠ v ∧ ¬ H.Adj v u}| ≤ |W|`
    intro v hvW
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hvW).1
    have hvT : v ∉ T := (Finset.mem_sdiff.mp hvS).2
    let cv : K.ConnectedComponent := K.connectedComponentMk ⟨v, hvT⟩
    have hcv_ne : cv ≠ c0 := by
      intro heq
      exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨hvS, hvT, heq⟩)
    let Cv : Finset V := W.filter fun u => ∃ hu : u ∉ T, K.connectedComponentMk ⟨u, hu⟩ = cv
    have hv_Cv : v ∈ Cv := Finset.mem_filter.mpr ⟨hvW, hvT, rfl⟩
    let nonN : Finset V := univ.filter fun u => u ≠ v ∧ ¬ H.Adj v u
    have hnonN_sub : nonN ⊆ T ∪ Cv.erase v := by
      intro u hu
      obtain ⟨huv, hna⟩ := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_union]
      by_cases huT : u ∈ T
      · exact Or.inl huT
      · right
        refine Finset.mem_erase.mpr ⟨huv, Finset.mem_filter.mpr ⟨?_, huT, ?_⟩⟩
        · have hadjK : K.Adj ⟨v, hvT⟩ ⟨u, huT⟩ := ⟨huv.symm, hna⟩
          have hcu : K.connectedComponentMk ⟨u, huT⟩ = cv :=
            (ConnectedComponent.eq.mpr hadjK.reachable).symm
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huT⟩, fun hL => ?_⟩
          obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp hL
          exact hcv_ne (hcu.symm.trans heq)
        · have hadjK : K.Adj ⟨v, hvT⟩ ⟨u, huT⟩ := ⟨huv.symm, hna⟩
          exact (ConnectedComponent.eq.mpr hadjK.reachable).symm
    -- Other components `CompW.erase cv` inject into `W \ Cv` via `rep`.
    let OtherC : Finset K.ConnectedComponent := CompW.erase cv
    have hcv_CompW : cv ∈ CompW := Finset.mem_erase.mpr ⟨hcv_ne, Finset.mem_univ _⟩
    have hOtherC_card : OtherC.card = CompW.card - 1 := Finset.card_erase_of_mem hcv_CompW
    have hrep_other : ∀ c ∈ OtherC, rep c ∈ W \ Cv := by
      intro c hc
      have hcW : c ∈ CompW := Finset.mem_of_mem_erase hc
      have hccv : c ≠ cv := Finset.ne_of_mem_erase hc
      refine Finset.mem_sdiff.mpr ⟨hrep_in_W c hcW, fun hCv => ?_⟩
      obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp hCv
      exact hccv (by rw [← hrep_mk c]; exact heq)
    have hOther_le : OtherC.card ≤ (W \ Cv).card := by
      calc OtherC.card = (OtherC.image rep).card := (Finset.card_image_of_injective _ hrep_inj).symm
        _ ≤ (W \ Cv).card := Finset.card_le_card (Finset.image_subset_iff.mpr hrep_other)
    have hCv_sub : Cv ⊆ W := Finset.filter_subset _ _
    have hW_split : W.card = Cv.card + (W \ Cv).card := by
      rw [Finset.card_sdiff_of_subset hCv_sub]; have := Finset.card_le_card hCv_sub; omega
    have hnonN_le : nonN.card ≤ T.card + (Cv.card - 1) := by
      calc nonN.card ≤ (T ∪ Cv.erase v).card := Finset.card_le_card hnonN_sub
        _ ≤ T.card + (Cv.erase v).card := Finset.card_union_le _ _
        _ = T.card + (Cv.card - 1) := by rw [Finset.card_erase_of_mem hv_Cv]
    have hCv_pos : 1 ≤ Cv.card := Finset.card_pos.mpr ⟨v, hv_Cv⟩
    change nonN.card ≤ W.card
    omega
  · -- Complete bipartite adjacency between `W` and `L`
    intro u huW v hvL
    have huS := (Finset.mem_sdiff.mp huW).1
    have hvS := (Finset.mem_filter.mp hvL).1
    obtain ⟨_, hvT, hvc0⟩ := Finset.mem_filter.mp hvL
    apply hG'_sub ⟨u, huS⟩ ⟨v, hvS⟩
    intro heq
    exact (Finset.mem_sdiff.mp huW).2 (Finset.mem_filter.mpr ⟨huS, (Finset.mem_sdiff.mp huS).2, heq.trans hvc0⟩)

/-! ### Part 3: Tree Parity Lemma, Win's Spanning Tree Theorem (Fürer–Raghavachari 1994), and Edge-Connectivity -/

/-- Number of directed adjacencies `{(u, v) | G.Adj u v}` (equals `2 * |E(G)|`). -/
noncomputable def dirEdges {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card

/-- Degree of vertex `v` in `G`. -/
noncomputable def gdeg {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter (G.Adj v)).card

lemma dirEdges_eq_sum_gdeg {V : Type} [Fintype V] (G : SimpleGraph V) :
    dirEdges G = ∑ v : V, gdeg G v := by
  unfold dirEdges gdeg
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_filter]

lemma dirEdges_mono {V : Type} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    dirEdges G₁ ≤ dirEdges G₂ :=
  Finset.card_le_card fun _ hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h (Finset.mem_filter.mp hp).2⟩

lemma eq_of_le_of_dirEdges_eq {V : Type} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (heq : dirEdges G₁ = dirEdges G₂) : G₁ = G₂ := by
  have hsub : ((univ ×ˢ univ : Finset (V × V)).filter fun p => G₁.Adj p.1 p.2) ⊆
      ((univ ×ˢ univ : Finset (V × V)).filter fun p => G₂.Adj p.1 p.2) :=
    fun _ hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hle (Finset.mem_filter.mp hp).2⟩
  have hset := Finset.eq_of_subset_of_card_le hsub heq.ge
  ext u v
  constructor
  · exact fun h => hle h
  · intro h
    have hmem : (u, v) ∈ (univ ×ˢ univ : Finset (V × V)).filter fun p => G₂.Adj p.1 p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩
    rw [← hset] at hmem
    exact (Finset.mem_filter.mp hmem).2

/-- Delete a single undirected edge `{a, b}` from `G`. -/
def delEdge {V : Type} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ s(a, b)
  symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

/-- Add a single undirected edge `{a, b}` (with `a ≠ b`) to `G`. -/
def addEdge {V : Type} (G : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ s(u, v) = s(a, b)
  symm := ⟨fun u v h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun u h => h.elim (G.loopless.irrefl u) (fun h2 => by
    rcases Sym2.eq_iff.mp h2 with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact hab h'
    · exact hab h'.symm)⟩

@[simp] lemma delEdge_adj {V : Type} (G : SimpleGraph V) (a b u v : V) :
    (delEdge G a b).Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(a, b) := Iff.rfl

@[simp] lemma addEdge_adj {V : Type} (G : SimpleGraph V) (a b : V) (hab : a ≠ b) (u v : V) :
    (addEdge G a b hab).Adj u v ↔ G.Adj u v ∨ s(u, v) = s(a, b) := Iff.rfl

lemma dirEdges_delEdge {V : Type} [Fintype V] (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    dirEdges (delEdge G a b) + 2 = dirEdges G := by
  have hne : a ≠ b := hab.ne
  unfold dirEdges
  set E := (univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2
  set E' := (univ ×ˢ univ : Finset (V × V)).filter fun p => (delEdge G a b).Adj p.1 p.2
  have heq : E' = (E.erase (a, b)).erase (b, a) := by
    ext ⟨u, v⟩
    simp only [E', E, delEdge, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, Prod.mk.injEq, Sym2.eq_iff]
    tauto
  have hmem1 : (a, b) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab⟩
  have hmem2 : (b, a) ∈ E.erase (a, b) :=
    Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h).symm,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab.symm⟩⟩
  rw [heq, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]
  have hge2 : 2 ≤ E.card := by
    have hsub : ({(a, b), (b, a)} : Finset (V × V)) ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmem1
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_of_mem_erase hmem2
    calc 2 = ({(a, b), (b, a)} : Finset (V × V)).card :=
          (Finset.card_pair (fun h => hne (congrArg Prod.fst h))).symm
      _ ≤ E.card := Finset.card_le_card hsub
  omega

lemma dirEdges_addEdge {V : Type} [Fintype V] (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) :
    dirEdges (addEdge G a b hab) = dirEdges G + 2 := by
  have hdel : delEdge (addEdge G a b hab) a b = G := by
    ext u v
    simp only [delEdge, addEdge]
    constructor
    · rintro ⟨h1 | h2, hne⟩
      · exact h1
      · exact absurd h2 hne
    · intro h
      refine ⟨Or.inl h, fun heq => ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj h
      · exact hnadj h.symm
  have h := dirEdges_delEdge (addEdge G a b hab) (Or.inr rfl)
  rw [hdel] at h
  omega

/-- Every finite acyclic graph with at least one edge has a vertex of degree 1. -/
lemma exists_deg_one_of_isAcyclic {V : Type} [Fintype V] {F : SimpleGraph V}
    (hacyc : F.IsAcyclic) (hedge : ∃ u v : V, F.Adj u v) :
    ∃ u w : V, F.Adj u w ∧ ∀ x : V, F.Adj u x → x = w := by
  let P : ℕ → Prop := fun k => ∃ u v : V, ∃ p : F.Walk u v, p.IsPath ∧ p.length = k
  have hP1 : P 1 := by
    obtain ⟨u, v, huv⟩ := hedge
    exact ⟨u, v, Walk.cons huv Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]), rfl⟩
  have hP_bdd : ∀ k, P k → k ≤ Fintype.card V := by
    rintro k ⟨u, v, p, hp, rfl⟩
    have hnd : p.support.Nodup := hp.support_nodup
    have hlen : p.support.length ≤ Fintype.card V := hnd.length_le_card
    have hsupp := p.length_support
    omega
  -- Choose maximum path length `m`
  have hex_max : ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k => P k
    have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_bdd 1 hP1; omega), hP1⟩⟩
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id hSne
    refine ⟨m, (Finset.mem_filter.mp hmS).2, fun k hk => ?_⟩
    exact hmax k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_bdd k hk; omega), hk⟩)
  obtain ⟨m, ⟨u, v, p, hp, hplen⟩, hmax⟩ := hex_max
  have hm_pos : 1 ≤ m := hmax 1 hP1
  cases p with
  | nil => simp at hplen; omega
  | @cons _ w _ hadj q =>
    refine ⟨u, w, hadj, fun x hux => ?_⟩
    by_contra hxw
    have hq_path : q.IsPath := hp.of_cons
    have hu_not_q : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases hx_mem : x ∈ q.support
    · -- Cycle: `u -> w -> ... -> x -> u`!
      let q' : F.Walk w x := q.takeUntil x hx_mem
      have hq'_path : q'.IsPath := hq_path.takeUntil hx_mem
      have hu_not_q' : u ∉ q'.support := fun h => hu_not_q (Walk.support_takeUntil_subset_support q hx_mem h)
      let cyc : F.Walk u u := Walk.cons hadj (q'.concat hux.symm)
      have hcyc : cyc.IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · -- `IsTrail`
          have hpath_uq' : (Walk.cons hadj q').IsPath := Walk.IsPath.cons hq'_path hu_not_q'
          have hnot_edge : s(x, u) ∉ (Walk.cons hadj q').edges := by
            rw [Walk.edges_cons, List.mem_cons]
            rintro (he | he)
            · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hux.ne h1.symm
              · exact hxw h1
            · exact hu_not_q' (Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap] at he))
          have htr : (Walk.cons hadj q').IsTrail := hpath_uq'.isTrail
          rw [Walk.isTrail_def, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
          have heq_e : (Walk.cons hadj q').edges = s(u, w) :: q'.edges := rfl
          rw [Walk.isTrail_def, heq_e] at htr
          rw [heq_e] at hnot_edge
          rw [← List.cons_append, List.nodup_append]
          refine ⟨htr, List.nodup_singleton _, fun e1 he1 e2 he2 => ?_⟩
          rw [List.mem_singleton.mp he2]
          intro heq; subst heq; exact hnot_edge he1
        · intro h; have := congrArg Walk.length h; simp [cyc] at this
        · -- `cyc.support.tail.Nodup`
          have hsupp : cyc.support.tail = q'.support ++ [u] := by
            simp only [cyc, Walk.support_cons, Walk.support_concat, List.tail_cons]
          rw [hsupp, List.nodup_append]
          exact ⟨hq'_path.support_nodup, List.nodup_singleton _,
            fun a ha b hb hab => by rw [List.mem_singleton.mp hb] at hab; subst hab; exact hu_not_q' ha⟩
      exact hacyc cyc hcyc
    · -- Longer path `x -> u -> w -> ... -> v`!
      have hx_not_p : x ∉ (Walk.cons hadj q).support := by
        rw [Walk.support_cons, List.mem_cons]
        rintro (rfl | h)
        · exact hux.ne rfl
        · exact hx_mem h
      have hlong : P (m + 1) :=
        ⟨x, v, Walk.cons hux.symm (Walk.cons hadj q), Walk.IsPath.cons hp hx_not_p, by simp [hplen]⟩
      have := hmax (m + 1) hlong
      omega

/-- Every finite connected graph has a spanning tree. -/
lemma exists_spanning_tree {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree := by
  suffices ∀ n : ℕ, ∀ H : SimpleGraph V, H ≤ G → H.Connected → dirEdges H = n →
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree from
    this (dirEdges G) G le_rfl hconn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hHG hHconn hHn
    by_cases hacyc : H.IsAcyclic
    · exact ⟨H, hHG, ⟨hHconn, hacyc⟩⟩
    · unfold SimpleGraph.IsAcyclic at hacyc
      push Not at hacyc
      obtain ⟨v, c, hc⟩ := hacyc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ w _ hvw q =>
        let H' := delEdge H v w
        have hH'le : H' ≤ H := fun _ _ h => h.1
        have hH'lt : dirEdges H' < n := by
          have := dirEdges_delEdge H hvw
          change dirEdges (delEdge H v w) < n; omega
        have hvw_reach : H'.Reachable v w := by
          have hq_not_e : s(v, w) ∉ q.edges := by
            have hnd := hc.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hq_in : ∀ e ∈ q.edges, e ∈ H'.edgeSet := by
            intro e he
            have heH : e ∈ H.edgeSet := Walk.edges_subset_edgeSet q he
            rcases e with ⟨a, b⟩
            exact ⟨heH, fun h => hq_not_e (h ▸ he)⟩
          exact (q.transfer H' hq_in).reachable.symm
        have hH'conn : H'.Connected :=
          { preconnected := fun x y => by
              obtain ⟨p⟩ := hHconn.preconnected x y
              induction p with
              | nil => exact Reachable.refl _
              | @cons a b c hab _ ihp =>
                by_cases he : s(a, b) = s(v, w)
                · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hvw_reach.trans ihp
                  · exact hvw_reach.symm.trans ihp
                · exact (Adj.reachable (show H'.Adj a b from ⟨hab, he⟩)).trans ihp
            nonempty := hHconn.nonempty }
        exact ih (dirEdges H') hH'lt H' (hH'le.trans hHG) hH'conn rfl

/-- A path between two vertices `≠ u` cannot pass through a degree-1 vertex `u`. -/
lemma not_mem_path_of_deg_one {V : Type} {G : SimpleGraph V} {u w : V}
    (huniq : ∀ z, G.Adj u z → z = w) :
    ∀ {x y : V} (p : G.Walk x y), p.IsPath → x ≠ u → y ≠ u → u ∉ p.support := by
  intro x y p
  induction p with
  | nil =>
    intro _ hxu _ hu
    rw [Walk.support_nil, List.mem_singleton] at hu
    exact hxu hu.symm
  | @cons a b c hab q ih =>
    intro hp hau hcu hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | huq
    · exact hau rfl
    · by_cases hbu : b = u
      · subst b
        have haw : a = w := huniq a hab.symm
        cases q with
        | nil => exact hcu rfl
        | @cons _ d _ hud q' =>
          have hdw : d = w := huniq d hud
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
          apply hnd.1
          rw [List.mem_cons]
          right
          rw [haw, ← hdw]
          exact Walk.start_mem_support q'
      · exact ih hp.of_cons hbu hcu huq

lemma not_reachable_of_iso {V : Type} {H' : SimpleGraph V} {u x : V}
    (hiso : ∀ y, ¬ H'.Adj u y) (hne : u ≠ x) : ¬ H'.Reachable u x := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | cons h _ => exact hiso _ h

/-- Forest edge-component formula: `dirEdges F + 2 * card(F.ConnectedComponent) = 2 * card V`. -/
lemma forest_dirEdges_add_comp {V : Type} [Fintype V] (F : SimpleGraph V) (hacyc : F.IsAcyclic) :
    dirEdges F + 2 * Fintype.card F.ConnectedComponent = 2 * Fintype.card V := by
  suffices ∀ n : ℕ, ∀ H : SimpleGraph V, H.IsAcyclic → dirEdges H = n →
      dirEdges H + 2 * Fintype.card H.ConnectedComponent = 2 * Fintype.card V from
    this (dirEdges F) F hacyc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hHacyc hHn
    by_cases hedge : ∃ u v : V, H.Adj u v
    · obtain ⟨u, w, huw, huniq⟩ := exists_deg_one_of_isAcyclic hHacyc hedge
      let H' := delEdge H u w
      have hH'le : H' ≤ H := fun _ _ h => h.1
      have hH'acyc : H'.IsAcyclic := fun _ c hc => hHacyc (c.map (Hom.ofLE hH'le)) (hc.map (fun _ _ h => h))
      have hdel := dirEdges_delEdge H huw
      have hH'lt : dirEdges H' < n := by
        change dirEdges (delEdge H u w) < n; omega
      have hu_iso : ∀ x, ¬ H'.Adj u x := fun x ⟨h1, h2⟩ => h2 (by rw [huniq x h1])
      have hreach_ne : ∀ x y : V, x ≠ u → y ≠ u → (H'.Reachable x y ↔ H.Reachable x y) := by
        intro x y hxu hyu
        constructor
        · exact fun h => h.mono hH'le
        · intro h
          obtain ⟨p, hp⟩ := h.exists_isPath
          have hu_not : u ∉ p.support := not_mem_path_of_deg_one huniq p hp hxu hyu
          refine (p.transfer H' ?_).reachable
          intro e he
          have heH : e ∈ H.edgeSet := Walk.edges_subset_edgeSet p he
          rcases e with ⟨a, b⟩
          refine ⟨heH, fun heq => hu_not ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Walk.fst_mem_support_of_mem_edges p he
          · exact Walk.snd_mem_support_of_mem_edges p he
      have hcard_cc : Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent + 1 := by
        let cu : H'.ConnectedComponent := H'.connectedComponentMk u
        let e : {c : H'.ConnectedComponent // c ≠ cu} ≃ H.ConnectedComponent :=
          { toFun := fun c => ConnectedComponent.map (Hom.ofLE hH'le) c.1
            invFun := fun d =>
              if hd : d = H.connectedComponentMk u then
                ⟨H'.connectedComponentMk w, fun h =>
                  not_reachable_of_iso hu_iso huw.ne (ConnectedComponent.exact h).symm⟩
              else
                let x := d.exists_rep.choose
                have hx_mk : H.connectedComponentMk x = d := d.exists_rep.choose_spec
                have hxu : x ≠ u := fun h => hd (by rw [← hx_mk, h])
                ⟨H'.connectedComponentMk x, fun h =>
                  not_reachable_of_iso hu_iso hxu.symm (ConnectedComponent.exact h).symm⟩
            left_inv := by
              rintro ⟨c, hc⟩
              obtain ⟨x, rfl⟩ := c.exists_rep
              have hxu : x ≠ u := fun h => hc (by rw [h]; rfl)
              apply Subtype.ext
              dsimp only [ConnectedComponent.map_mk]
              split_ifs with hd
              · have hxw : H.Reachable x w :=
                  (ConnectedComponent.exact hd).trans huw.reachable
                exact ConnectedComponent.eq.mpr ((hreach_ne x w hxu huw.ne.symm).mpr hxw).symm
              · set y := (H.connectedComponentMk x).exists_rep.choose
                have hy_mk : H.connectedComponentMk y = H.connectedComponentMk x :=
                  (H.connectedComponentMk x).exists_rep.choose_spec
                have hyu : y ≠ u := fun h => hd (hy_mk.symm.trans (by rw [h]))
                exact ConnectedComponent.eq.mpr ((hreach_ne y x hyu hxu).mpr (ConnectedComponent.exact hy_mk))
            right_inv := by
              intro d
              dsimp only
              split_ifs with hd
              · rw [hd, ConnectedComponent.map_mk]
                exact ConnectedComponent.eq.mpr huw.reachable.symm
              · rw [ConnectedComponent.map_mk]
                exact d.exists_rep.choose_spec }
        have h1 : Fintype.card {c : H'.ConnectedComponent // c ≠ cu} = Fintype.card H.ConnectedComponent := by
          rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]; exact Nat.card_congr e
        have h2 : Fintype.card {c : H'.ConnectedComponent // c ≠ cu} + 1 = Fintype.card H'.ConnectedComponent := by
          have hsub : (univ.erase cu : Finset H'.ConnectedComponent).card + 1 =
              Fintype.card H'.ConnectedComponent := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ cu), Finset.card_univ]
            have : 1 ≤ Fintype.card H'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cu⟩
            omega
          have hbij : Fintype.card {c : H'.ConnectedComponent // c ≠ cu} =
              (univ.erase cu : Finset H'.ConnectedComponent).card := by
            rw [← Fintype.card_coe]
            rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
            exact Nat.card_congr
              { toFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩
                invFun := fun ⟨c, hc⟩ => ⟨c, Finset.ne_of_mem_erase hc⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
          omega
        omega
      have hih := ih (dirEdges H') hH'lt H' hH'acyc rfl
      have hdel' : dirEdges H' + 2 = dirEdges H := hdel
      omega
    · -- Base case: no edges!
      push Not at hedge
      have h0 : dirEdges H = 0 := by
        unfold dirEdges; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ _; exact hedge u v
      have hcc : Fintype.card H.ConnectedComponent = Fintype.card V := by
        rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
        refine Nat.card_congr
          { toFun := fun c => c.exists_rep.choose
            invFun := H.connectedComponentMk
            left_inv := fun c => c.exists_rep.choose_spec
            right_inv := fun v => by
              by_contra hne
              exact not_reachable_of_iso (fun y => hedge _ y) hne
                (ConnectedComponent.exact (H.connectedComponentMk v).exists_rep.choose_spec) }
      omega

lemma tree_dirEdges {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    dirEdges T + 2 = 2 * Fintype.card V := by
  have h := forest_dirEdges_add_comp T hT.isAcyclic
  have hcc : Fintype.card T.ConnectedComponent = 1 := by
    have : Unique T.ConnectedComponent :=
      { default := T.connectedComponentMk hT.connected.nonempty.some
        uniq := fun c => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          exact ConnectedComponent.eq.mpr (hT.connected.preconnected _ _) }
    exact Fintype.card_unique
  omega

lemma isTree_of_connected_of_dirEdges {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hle : dirEdges G + 2 ≤ 2 * Fintype.card V) : G.IsTree := by
  obtain ⟨T, hTG, hT⟩ := exists_spanning_tree G hconn
  have hTdir := tree_dirEdges T hT
  have hmono := dirEdges_mono hTG
  have heq : T = G := eq_of_le_of_dirEdges_eq hTG (by omega)
  exact heq ▸ hT

/-- Dvořák–Yepremyan Lemma 9 (Tree Parity Lemma): on any finite tree `T` and any `f : V → Bool`
with an even number of `true` values, there exists a subgraph `H ≤ T` such that every vertex `v`
has `gdeg H v % 2 = if f v then 1 else 0`. -/
lemma lemma_parity {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (f : V → Bool) (heven : (univ.filter (fun v => f v = true)).card % 2 = 0) :
    ∃ H : SimpleGraph V, H ≤ T ∧ ∀ v : V, gdeg H v % 2 = if f v = true then 1 else 0 := by
  suffices ∀ n : ℕ, ∀ (W : Type) [Fintype W] (T' : SimpleGraph W), Fintype.card W = n →
      T'.IsTree → ∀ g : W → Bool, (univ.filter (fun v => g v = true)).card % 2 = 0 →
      ∃ H : SimpleGraph W, H ≤ T' ∧ ∀ v : W, gdeg H v % 2 = if g v = true then 1 else 0 from
    this (Fintype.card V) V T rfl hT f heven
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ T' hcard hT' g hgeven
    by_cases h1 : n ≤ 1
    · refine ⟨⊥, bot_le, fun v => ?_⟩
      have hg0 : g v = false := by
        by_contra h
        have htrue : g v = true := by cases hg : g v <;> simp_all
        have hge1 : 1 ≤ (univ.filter (fun x => g x = true)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩
        have hle1 : (univ.filter (fun x => g x = true)).card ≤ 1 := by
          have := Finset.card_le_univ (univ.filter (fun x => g x = true)); omega
        omega
      simp [gdeg, hg0]
    · have hge2 : 2 ≤ Fintype.card W := by omega
      have hedge : ∃ u v : W, T'.Adj u v := by
        obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card W by omega)
        obtain ⟨p⟩ := hT'.connected.preconnected u v
        cases p with
        | nil => exact absurd rfl huv
        | cons h _ => exact ⟨_, _, h⟩
      obtain ⟨u, w, huw, huniq⟩ := exists_deg_one_of_isAcyclic hT'.isAcyclic hedge
      let W' := {x : W // x ≠ u}
      let Tsub : SimpleGraph W' := T'.induce {x : W | x ≠ u}
      have hcard' : Fintype.card W' = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      have hTsub_acyc : Tsub.IsAcyclic := fun _ c hc =>
        hT'.isAcyclic (c.map ⟨Subtype.val, fun h => h⟩) (hc.map Subtype.val_injective)
      have hTsub_conn : Tsub.Connected :=
        { preconnected := fun x y => by
            obtain ⟨p, hp⟩ := (hT'.connected.preconnected x.1 y.1).exists_isPath
            have hu_not : u ∉ p.support := not_mem_path_of_deg_one huniq p hp x.2 y.2
            have hlift : ∀ {a b : W} (q : T'.Walk a b), u ∉ q.support →
                ∀ (ha : a ≠ u) (hb : b ≠ u), Tsub.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
              intro a b q hq ha hb
              induction q with
              | nil => exact Reachable.refl _
              | @cons x1 x2 x3 h12 q' ihq =>
                have hx2 : x2 ≠ u := fun h => hq (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support q'))
                have hq' : u ∉ q'.support := fun h => hq (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h)
                exact (Adj.reachable (show Tsub.Adj ⟨x1, ha⟩ ⟨x2, hx2⟩ from h12)).trans (ihq hq' hx2 hb)
            exact hlift p hu_not x.2 y.2
          nonempty := ⟨⟨w, huw.ne.symm⟩⟩ }
      -- Define `g' : W' → Bool` flipping `w` if `g u = true`
      let g' : W' → Bool := fun x => if x.1 = w then xor (g w) (g u) else g x.1
      have hg'_even : (univ.filter (fun x : W' => g' x = true)).card % 2 = 0 := by
        -- Compare parity of `{x : W' | g' x = true}` with `{x : W | g x = true}`.
        let S0 : Finset W' := (univ : Finset W').filter fun x => x.1 ≠ w ∧ g x.1 = true
        let Sw' : Finset W' := (univ : Finset W').filter fun x => g' x = true
        let Sw : Finset W := univ.filter fun x => g x = true
        have hS0_sub : S0 ⊆ Sw' := fun x hx => by
          obtain ⟨hxw, hxg⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g', hxw, hxg]⟩
        have hSw'_card : Sw'.card = S0.card + (if xor (g w) (g u) = true then 1 else 0) := by
          have hdiff : Sw' \ S0 = if xor (g w) (g u) = true then {⟨w, huw.ne.symm⟩} else ∅ := by
            ext x
            by_cases hxw : x.1 = w
            · have hxeq : x = ⟨w, huw.ne.symm⟩ := Subtype.ext hxw
              subst hxeq
              split_ifs with hx <;> simp [Sw', S0, g', hx]
            · have hne : x ≠ ⟨w, huw.ne.symm⟩ := fun h => hxw (congrArg Subtype.val h)
              split_ifs <;> simp [Sw', S0, g', hxw, hne]
          have h1 := Finset.card_sdiff_of_subset hS0_sub
          rw [hdiff] at h1
          have hle := Finset.card_le_card hS0_sub
          split_ifs at h1 ⊢ <;> simp_all
        -- Relate `Sw.card` to `S0.card`:
        let S0W : Finset W := S0.image Subtype.val
        have hS0W_card : S0W.card = S0.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hS0W_sub : S0W ⊆ Sw := by
          intro x hx
          obtain ⟨⟨y, hyu⟩, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩
        have hSw_diff : Sw \ S0W =
            (if g u = true then {u} else ∅) ∪ (if g w = true then {w} else ∅) := by
          ext x
          simp only [Sw, S0W, S0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_union]
          by_cases hxu : x = u
          · rw [hxu]
            cases hgu : g u <;> cases hgw : g w <;> simp [huw.ne]
          · by_cases hxw : x = w
            · rw [hxw]
              cases hgu : g u <;> cases hgw : g w <;> simp [huw.ne.symm]
            · cases hgu : g u <;> cases hgw : g w <;> simp [hxu, hxw]
        have hdisj_uw : Disjoint (if g u = true then ({u} : Finset W) else ∅)
            (if g w = true then ({w} : Finset W) else ∅) := by
          split_ifs <;> simp [huw.ne]
        have hSw_card : Sw.card = S0.card + (if g u = true then 1 else 0) + (if g w = true then 1 else 0) := by
          have h1 := Finset.card_sdiff_of_subset hS0W_sub
          rw [hSw_diff, Finset.card_union_of_disjoint hdisj_uw, hS0W_card] at h1
          have hle := Finset.card_le_card hS0W_sub; rw [hS0W_card] at hle
          cases hgu : g u <;> cases hgw : g w <;> (simp_all; try omega)
        have hSw_even : Sw.card % 2 = 0 := hgeven
        change Sw'.card % 2 = 0
        cases hgu : g u <;> cases hgw : g w <;> (simp_all; try omega)
      obtain ⟨H', hH'le, hH'deg⟩ := ih (n - 1) (by omega) W' Tsub hcard' ⟨hTsub_conn, hTsub_acyc⟩ g' hg'_even
      -- Extend `H'` to `H` on `W` by adding edge `u ~ w` iff `g u = true`.
      let H : SimpleGraph W :=
        { Adj := fun a b =>
            (∃ (ha : a ≠ u) (hb : b ≠ u), H'.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
            (g u = true ∧ s(a, b) = s(u, w))
          symm := ⟨fun a b h => h.elim
            (fun ⟨ha, hb, hadj⟩ => Or.inl ⟨hb, ha, hadj.symm⟩)
            (fun ⟨hgu, heq⟩ => Or.inr ⟨hgu, by rwa [Sym2.eq_swap]⟩)⟩
          loopless := ⟨fun a h => h.elim
            (fun ⟨ha, _, hadj⟩ => H'.loopless.irrefl ⟨a, ha⟩ hadj)
            (fun ⟨_, heq⟩ => by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
              · exact huw.ne h'
              · exact huw.ne h'.symm)⟩ }
      refine ⟨H, ?_, ?_⟩
      · intro a b hab
        rcases hab with ⟨ha, hb, h⟩ | ⟨_, heq⟩
        · exact hH'le h
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huw
          · exact huw.symm
      · intro v
        by_cases hvu : v = u
        · subst v
          have hfil : (univ.filter (H.Adj u)) = if g u = true then {w} else ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [H]
            split_ifs with hgu
            · rw [Finset.mem_singleton]
              constructor
              · rintro (⟨h, _, _⟩ | ⟨_, heq⟩)
                · exact absurd rfl h
                · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h, _⟩
                  · rfl
                  · exact absurd h.symm huw.ne.symm
              · rintro rfl; exact Or.inr ⟨hgu, rfl⟩
            · simp only [Finset.notMem_empty, iff_false]
              rintro (⟨h, _, _⟩ | ⟨h, _⟩)
              · exact h rfl
              · exact hgu h
          have hcard_eq : gdeg H u = (if g u = true then ({w} : Finset W) else ∅).card := by
            unfold gdeg; convert congrArg Finset.card hfil
          rw [hcard_eq]; split_ifs <;> simp
        · have hsub_eq : ((univ : Finset W).filter (H.Adj v)).card =
              gdeg H' ⟨v, hvu⟩ + (if v = w ∧ g u = true then 1 else 0) := by
            let N1 : Finset W := (univ.filter (H'.Adj ⟨v, hvu⟩)).image Subtype.val
            have hN1_card : N1.card = gdeg H' ⟨v, hvu⟩ :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have hu_not_N1 : u ∉ N1 := by
              intro h; obtain ⟨⟨x, hxu⟩, _, hxeq⟩ := Finset.mem_image.mp h; exact hxu hxeq
            have hfil : univ.filter (H.Adj v) =
                if v = w ∧ g u = true then insert u N1 else N1 := by
              ext x
              by_cases hcond : v = w ∧ g u = true
              · rw [if_pos hcond, Finset.mem_insert]
                simp only [H, N1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Sym2.eq_iff]
                constructor
                · rintro (⟨_, hxu, hadj⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩)
                  · exact Or.inr ⟨⟨x, hxu⟩, hadj, rfl⟩
                  · exact absurd h1 hvu
                  · exact Or.inl rfl
                · rintro (rfl | ⟨⟨y, hyu⟩, hadj, rfl⟩)
                  · exact Or.inr ⟨hcond.2, Or.inr ⟨hcond.1, rfl⟩⟩
                  · exact Or.inl ⟨hvu, hyu, hadj⟩
              · rw [if_neg hcond]
                simp only [H, N1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Sym2.eq_iff]
                constructor
                · rintro (⟨_, hxu, hadj⟩ | ⟨hgu, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
                  · exact ⟨⟨x, hxu⟩, hadj, rfl⟩
                  · exact absurd h1 hvu
                  · exact absurd ⟨h1, hgu⟩ hcond
                · rintro ⟨⟨y, hyu⟩, hadj, rfl⟩
                  exact Or.inl ⟨hvu, hyu, hadj⟩
            rw [hfil]
            split_ifs
            · rw [Finset.card_insert_of_notMem hu_not_N1, hN1_card]
            · exact hN1_card
          have hdeg' := hH'deg ⟨v, hvu⟩
          have hcard_eq : gdeg H v = gdeg H' ⟨v, hvu⟩ + (if v = w ∧ g u = true then 1 else 0) := by
            unfold gdeg at hsub_eq ⊢; convert hsub_eq
          rw [hcard_eq]
          dsimp only [g'] at hdeg'
          by_cases hvw : v = w
          · subst v
            simp only [↓reduceIte, true_and] at hdeg' ⊢
            cases hgu : g u <;> cases hgw : g w <;> simp [hgu, hgw] at hdeg' ⊢ <;> omega
          · simp [hvw] at hdeg' ⊢; omega

/-! ### Win's Spanning Tree Theorem (Fürer–Raghavachari 1994 Augmenting-Swap Proof) -/

/-- Number of connected components of `G - S` (matches Part 2 `compCount`). -/
noncomputable def compCountP3 {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Fintype.card (G.induce {v : V | v ∉ S}).ConnectedComponent

/-- If `T` is a tree, `C` is a connected vertex set of `T`, and `T₁` is a tree agreeing with `T`
on all pairs not both in `C`, then `T₁[C]` is connected. -/
lemma tree_induce_connected_of_agree_outside {V : Type} [Fintype V]
    {T T₁ : SimpleGraph V} (hT : T.IsTree) (hT₁ : T₁.IsTree)
    (C : Finset V) (hC_conn : (T.induce {v : V | v ∈ C}).Connected)
    (hagree : ∀ x y : V, ¬ (x ∈ C ∧ y ∈ C) → (T₁.Adj x y ↔ T.Adj x y)) :
    (T₁.induce {v : V | v ∈ C}).Connected := by
  refine { preconnected := fun x y => ?_, nonempty := hC_conn.nonempty }
  obtain ⟨p, hp⟩ := (hT₁.connected.preconnected x.1 y.1).exists_isPath
  -- Show every vertex of `p` lies in `C`.
  have hall_C : ∀ z ∈ p.support, z ∈ C := by
    by_contra hnot
    push Not at hnot
    -- Find first vertex of `p` outside `C`, and next vertex back in `C`!
    -- More simply: take an edge-minimal detour of `p` starting in `C`, leaving `C`, and returning to `C`.
    have hdetour : ∀ {a b : V} (q : T₁.Walk a b), q.IsPath → a ∈ C → b ∈ C →
        (∃ z ∈ q.support, z ∉ C) → False := by
      intro a b q
      induction q with
      | nil =>
        rintro _ ha _ ⟨z, hz, hzC⟩
        rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact hzC ha
      | @cons u v w huv q' ihq =>
        intro hq huC hwC ⟨z, hz, hzC⟩
        by_cases hvC : v ∈ C
        · refine ihq hq.of_cons hvC hwC ⟨z, ?_, hzC⟩
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | h
          · exact absurd huC hzC
          · exact h
        · -- `u ∈ C`, `v ∉ C`, `w ∈ C`! Find the FIRST vertex `d ∈ q'.support` with `d ∈ C`!
          have hex_d : ∃ d ∈ q'.support, d ∈ C := ⟨w, Walk.end_mem_support q', hwC⟩
          -- Induct along `q'` to extract prefix `r : T₁.Walk v d` with `d ∈ C` and all vertices before `d` outside `C`.
          have hfirst : ∀ {x1 x2 : V} (r : T₁.Walk x1 x2), r.IsPath → x1 ∉ C → x2 ∈ C →
              ∃ (d : V) (hd : d ∈ r.support), d ∈ C ∧
                (∀ y ∈ (r.takeUntil d hd).support.dropLast, y ∉ C) := by
            intro x1 x2 r
            induction r with
            | nil => intro _ h1 h2; exact absurd h2 h1
            | @cons a1 a2 a3 ha12 r' ihr =>
              intro hr ha1 ha3
              by_cases ha2 : a2 ∈ C
              · refine ⟨a2, ?_, ha2, ?_⟩
                · rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r')
                · intro y hy
                  have hne : a1 ≠ a2 := fun h => ha1 (h ▸ ha2)
                  have htk : (Walk.cons ha12 r').takeUntil a2
                      (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r')) =
                      Walk.cons ha12 Walk.nil := by
                    simp [Walk.takeUntil_cons, hne]
                  rw [htk] at hy
                  simp only [Walk.support_cons, Walk.support_nil, List.dropLast_cons_of_ne_nil
                    (List.cons_ne_nil _ _), List.dropLast_singleton, List.mem_singleton] at hy
                  subst hy; exact ha1
              · obtain ⟨d, hd, hdC, hdrop⟩ := ihr hr.of_cons ha2 ha3
                have hd_mem : d ∈ (Walk.cons ha12 r').support :=
                  by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hd
                have ha1d : a1 ≠ d := fun h => ha1 (h ▸ hdC)
                refine ⟨d, hd_mem, hdC, ?_⟩
                intro y hy
                have htk : (Walk.cons ha12 r').takeUntil d hd_mem = Walk.cons ha12 (r'.takeUntil d hd) := by
                  conv_lhs => unfold Walk.takeUntil; rw [dif_neg ha1d]
                rw [htk, Walk.support_cons,
                  List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _), List.mem_cons] at hy
                rcases hy with rfl | hy'
                · exact ha1
                · exact hdrop y hy'
          obtain ⟨d, hd_mem, hdC, hdrop⟩ := hfirst q' hq.of_cons hvC hwC
          let seg := (q'.takeUntil d hd_mem)
          have hseg_path : seg.IsPath := hq.of_cons.takeUntil hd_mem
          have hu_not_seg : u ∉ seg.support := fun h => by
            have hnd := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.support_takeUntil_subset_support q' hd_mem h)
          have hud_ne : u ≠ d := fun h => hu_not_seg (h ▸ Walk.end_mem_support seg)
          -- Every edge of `Walk.cons huv seg` has at least one endpoint outside `C`, hence lies in `T`!
          have hedge_in_T : ∀ e ∈ (Walk.cons huv seg).edges, e ∈ T.edgeSet := by
            intro e he
            rw [Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | he
            · exact (hagree u v (fun h => hvC h.2)).mp huv
            · have hle_seg : ∀ {x1 x2 : V} (s : T₁.Walk x1 x2),
                  (∀ y ∈ s.support.dropLast, y ∉ C) → ∀ e' ∈ s.edges, e' ∈ T.edgeSet := by
                intro x1 x2 s hs e' he'
                induction s with
                | nil => simp at he'
                | @cons b1 b2 b3 hb12 s' ihs =>
                  rw [Walk.edges_cons, List.mem_cons] at he'
                  have hb1_notC : b1 ∉ C := hs b1 (by
                    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
                    exact List.mem_cons_self)
                  rcases he' with rfl | he''
                  · exact (hagree b1 b2 (fun h => hb1_notC h.1)).mp hb12
                  · exact ihs (fun y hy => hs y (by
                      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
                      exact List.mem_cons_of_mem _ hy)) he''
              exact hle_seg seg hdrop e he
          let segT : T.Walk u d := (Walk.cons huv seg).transfer T hedge_in_T
          have hsegT_path : segT.IsPath := by
            rw [Walk.isPath_def, Walk.support_transfer]
            exact (Walk.IsPath.cons hseg_path hu_not_seg).support_nodup
          -- Meanwhile `T[C]` has a path `rC` from `d` to `u` staying entirely inside `C`!
          obtain ⟨rC, hrC_path⟩ := (hC_conn.preconnected ⟨d, hdC⟩ ⟨u, huC⟩).exists_isPath
          let rCT : T.Walk d u := rC.map ⟨Subtype.val, fun h => h⟩
          have hrCT_path : rCT.IsPath := hrC_path.map Subtype.val_injective
          have hrCT_inC : ∀ y ∈ rCT.support, y ∈ C := by
            intro y hy
            rw [Walk.support_map, List.mem_map] at hy
            obtain ⟨⟨y', hy'⟩, _, rfl⟩ := hy; exact hy'
          -- Concatenating `segT` and `rCT` is a closed walk of length ≥ 2 whose edges are disjoint!
          -- Wait: `segT` has internal vertices all outside `C`, while `rCT` has ALL vertices inside `C`,
          -- so `segT.append rCT` is a CYCLE in `T`!
          let cyc : T.Walk u u := segT.append rCT
          have hcyc : cyc.IsCycle := by
            rw [Walk.isCycle_def]
            refine ⟨?_, ?_, ?_⟩
            · -- `IsTrail`: `segT.edges` and `rCT.edges` are disjoint (every edge of `segT` has an endpoint ∉ C,
              -- every edge of `rCT` has BOTH endpoints ∈ C).
              rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
              refine ⟨hsegT_path.isTrail.edges_nodup, hrCT_path.isTrail.edges_nodup, fun e1 he1 e2 he2 heq => ?_⟩
              subst heq
              -- Every edge of `rCT` has both endpoints in `C`.
              have hbothC : ∀ a b, e1 = s(a, b) → a ∈ C ∧ b ∈ C := by
                intro a b hab
                rw [hab] at he2
                exact ⟨hrCT_inC a (Walk.fst_mem_support_of_mem_edges _ he2),
                  hrCT_inC b (Walk.snd_mem_support_of_mem_edges _ he2)⟩
              -- Every edge of `segT` has an endpoint outside `C`.
              have hnotbothC : ∀ {x1 x2 : V} (s : T₁.Walk x1 x2)
                  (hs : ∀ y ∈ s.support.dropLast, y ∉ C) (e' : Sym2 V),
                  e' ∈ s.edges → ∀ a b, e' = s(a, b) → ¬ (a ∈ C ∧ b ∈ C) := by
                intro x1 x2 s hs e' he' a b hab
                induction s with
                | nil => simp at he'
                | @cons b1 b2 b3 hb12 s' ihs =>
                  rw [Walk.edges_cons, List.mem_cons] at he'
                  have hb1 : b1 ∉ C := hs b1 (by
                    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
                    exact List.mem_cons_self)
                  rcases he' with rfl | he''
                  · rintro ⟨ha, hb⟩
                    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hb1 ha
                    · exact hb1 hb
                  · exact ihs (fun y hy => hs y (by
                      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
                      exact List.mem_cons_of_mem _ hy)) he''
              rw [Walk.edges_transfer] at he1
              rcases e1 with ⟨a, b⟩
              rw [Walk.edges_cons, List.mem_cons] at he1
              rcases he1 with he1 | he1
              · have ⟨ha, hb⟩ := hbothC a b rfl
                rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hvC hb
                · exact hvC ha
              · exact hnotbothC seg hdrop s(a, b) he1 a b rfl (hbothC a b rfl)
            · intro hnil
              have hlen := congrArg Walk.length hnil
              rw [Walk.length_append, Walk.length_transfer] at hlen
              simp at hlen
            · -- `cyc.support.tail.Nodup`:
              -- `segT.support = u :: seg.support`, where `seg.support.dropLast` are all ∉ C and last is `d`.
              -- `rCT.support = d :: rCT.support.tail`, all in C.
              have hsupp : cyc.support.tail = seg.support.dropLast ++ rCT.support := by
                have hs1 : segT.support = u :: seg.support := by
                  rw [Walk.support_transfer, Walk.support_cons]
                have hs2 : cyc.support = segT.support.dropLast ++ rCT.support := by
                  rw [Walk.support_append]
                  have hlast : segT.support = segT.support.dropLast ++ [d] := by
                    have := List.dropLast_append_getLast (Walk.support_ne_nil segT)
                    rw [Walk.getLast_support] at this; exact this.symm
                  cases hr_eq : rCT.support with
                  | nil => exact absurd hr_eq (Walk.support_ne_nil rCT)
                  | cons hd0 tl =>
                    have hhd : hd0 = d := by simpa [hr_eq] using Walk.head_support rCT
                    rw [List.tail_cons, hlast, List.append_assoc, List.singleton_append, hhd]; simp
                rw [hs2, hs1, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil seg), List.cons_append, List.tail_cons]
              rw [hsupp, List.nodup_append]
              refine ⟨hseg_path.support_nodup.sublist (List.dropLast_sublist _),
                hrCT_path.support_nodup, fun a ha b hb hab => ?_⟩
              subst hab
              exact hdrop a ha (hrCT_inC a hb)
          exact hT.isAcyclic cyc hcyc
    exact hdetour p hp x.2 y.2 hnot
  -- Lift `p` into `T₁.induce C`
  have hlift : ∀ {a b : V} (q : T₁.Walk a b), (∀ z ∈ q.support, z ∈ C) →
      ∀ (ha : a ∈ C) (hb : b ∈ C), (T₁.induce {v : V | v ∈ C}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q hq ha hb
    induction q with
    | nil => exact Reachable.refl _
    | @cons x1 x2 x3 h12 q' ihq =>
      have hx2 : x2 ∈ C := hq x2 (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
      have hq' : ∀ z ∈ q'.support, z ∈ C := fun z hz => hq z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
      exact (Adj.reachable (show (T₁.induce {v : V | v ∈ C}).Adj ⟨x1, ha⟩ ⟨x2, hx2⟩ from h12)).trans (ihq hq' hx2 hb)
  exact hlift p hall_C x.2 y.2

/-- Directed edges inside `C` of a tree `T` with `T[C]` connected equals `2 * (|C| - 1)`. -/
lemma tree_dirEdges_induce {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (C : Finset V) (hC_conn : (T.induce {v : V | v ∈ C}).Connected) :
    ((C ×ˢ C).filter fun p => T.Adj p.1 p.2).card + 2 = 2 * C.card := by
  let TC : SimpleGraph {v : V // v ∈ C} := T.induce {v : V | v ∈ C}
  have hTC_tree : TC.IsTree := ⟨hC_conn, fun _ c hc =>
    hT.isAcyclic (c.map ⟨Subtype.val, fun h => h⟩) (hc.map Subtype.val_injective)⟩
  have h := tree_dirEdges TC hTC_tree
  rw [Fintype.card_coe] at h
  have hbij : dirEdges TC = ((C ×ˢ C).filter fun p => T.Adj p.1 p.2).card := by
    unfold dirEdges
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, (Finset.mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
    · intro ⟨a, b⟩ hab
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, rfl⟩
  omega

/-- Splice two trees `T_u` and `T_v` that modify `T` inside disjoint connected sets `C_u`, `C_v`. -/
lemma tree_splice_disjoint {V : Type} [Fintype V] {G T Tu Tv : SimpleGraph V}
    (hT : T.IsTree) (hTu : Tu.IsTree) (hTv : Tv.IsTree)
    (hTG : T ≤ G) (hTuG : Tu ≤ G) (hTvG : Tv ≤ G)
    (Cu Cv : Finset V) (hdisj : Disjoint Cu Cv)
    (hCu_conn : (T.induce {v : V | v ∈ Cu}).Connected)
    (hCv_conn : (T.induce {v : V | v ∈ Cv}).Connected)
    (hTu_agree : ∀ x y, ¬ (x ∈ Cu ∧ y ∈ Cu) → (Tu.Adj x y ↔ T.Adj x y))
    (hTv_agree : ∀ x y, ¬ (x ∈ Cv ∧ y ∈ Cv) → (Tv.Adj x y ↔ T.Adj x y)) :
    ∃ Tuv : SimpleGraph V, Tuv ≤ G ∧ Tuv.IsTree ∧
      (∀ x y, (x ∈ Cu ∧ y ∈ Cu) → (Tuv.Adj x y ↔ Tu.Adj x y)) ∧
      (∀ x y, (x ∈ Cv ∧ y ∈ Cv) → (Tuv.Adj x y ↔ Tv.Adj x y)) ∧
      (∀ x y, ¬ (x ∈ Cu ∧ y ∈ Cu) → ¬ (x ∈ Cv ∧ y ∈ Cv) → (Tuv.Adj x y ↔ T.Adj x y)) := by
  let Tuv : SimpleGraph V :=
    { Adj := fun x y =>
        if x ∈ Cu ∧ y ∈ Cu then Tu.Adj x y
        else if x ∈ Cv ∧ y ∈ Cv then Tv.Adj x y
        else T.Adj x y
      symm := ⟨fun x y h => by
        split_ifs at h ⊢ with h1 h2 h3 h4 <;> try (exfalso; tauto)
        · exact h.symm
        · exact h.symm
        · exact h.symm⟩
      loopless := ⟨fun x h => by
        split_ifs at h
        · exact Tu.loopless.irrefl x h
        · exact Tv.loopless.irrefl x h
        · exact T.loopless.irrefl x h⟩ }
  have hTuv_Cu : ∀ x y, (x ∈ Cu ∧ y ∈ Cu) → (Tuv.Adj x y ↔ Tu.Adj x y) := by
    intro x y h; dsimp only [Tuv]; rw [if_pos h]
  have hTuv_Cv : ∀ x y, (x ∈ Cv ∧ y ∈ Cv) → (Tuv.Adj x y ↔ Tv.Adj x y) := by
    intro x y h
    have hnot : ¬ (x ∈ Cu ∧ y ∈ Cu) := fun h' => Finset.disjoint_left.mp hdisj h'.1 h.1
    dsimp only [Tuv]; rw [if_neg hnot, if_pos h]
  have hTuv_out : ∀ x y, ¬ (x ∈ Cu ∧ y ∈ Cu) → ¬ (x ∈ Cv ∧ y ∈ Cv) → (Tuv.Adj x y ↔ T.Adj x y) := by
    intro x y h1 h2; dsimp only [Tuv]; rw [if_neg h1, if_neg h2]
  have hTuv_G : Tuv ≤ G := by
    intro x y h; dsimp only [Tuv] at h; split_ifs at h
    · exact hTuG h
    · exact hTvG h
    · exact hTG h
  -- `Tuv` is connected because `Tu[Cu]` and `Tv[Cv]` are connected and all edges outside are unchanged!
  have hTu_Cu_conn := tree_induce_connected_of_agree_outside hT hTu Cu hCu_conn hTu_agree
  have hTv_Cv_conn := tree_induce_connected_of_agree_outside hT hTv Cv hCv_conn hTv_agree
  have hTuv_conn : Tuv.Connected :=
    { preconnected := fun x y => by
        obtain ⟨p⟩ := hT.connected.preconnected x y
        induction p with
        | nil => exact Reachable.refl _
        | @cons a b c hab _ ihp =>
          have hab_reach : Tuv.Reachable a b := by
            by_cases h1 : a ∈ Cu ∧ b ∈ Cu
            · obtain ⟨q⟩ := hTu_Cu_conn.preconnected ⟨a, h1.1⟩ ⟨b, h1.2⟩
              exact (q.map ⟨Subtype.val, fun {p1 p2} hp => (hTuv_Cu p1.1 p2.1 ⟨p1.2, p2.2⟩).mpr hp⟩).reachable
            · by_cases h2 : a ∈ Cv ∧ b ∈ Cv
              · obtain ⟨q⟩ := hTv_Cv_conn.preconnected ⟨a, h2.1⟩ ⟨b, h2.2⟩
                exact (q.map ⟨Subtype.val, fun {p1 p2} hp => (hTuv_Cv p1.1 p2.1 ⟨p1.2, p2.2⟩).mpr hp⟩).reachable
              · exact Adj.reachable ((hTuv_out a b h1 h2).mpr hab)
          exact hab_reach.trans ihp
      nonempty := hT.connected.nonempty }
  -- Count directed edges: `dirEdges Tuv = dirEdges T`!
  have hdir_eq : dirEdges Tuv = dirEdges T := by
    have hsplit : ∀ H : SimpleGraph V, dirEdges H =
        ((Cu ×ˢ Cu).filter fun p => H.Adj p.1 p.2).card +
        ((Cv ×ˢ Cv).filter fun p => H.Adj p.1 p.2).card +
        (((univ ×ˢ univ : Finset (V × V)) \ (Cu ×ˢ Cu ∪ Cv ×ˢ Cv)).filter fun p => H.Adj p.1 p.2).card := by
      intro H
      unfold dirEdges
      have hdisj1 : Disjoint (Cu ×ˢ Cu) (Cv ×ˢ Cv) := Finset.disjoint_product.mpr (Or.inl hdisj)
      have hsub : Cu ×ˢ Cu ∪ Cv ×ˢ Cv ⊆ (univ ×ˢ univ : Finset (V × V)) := Finset.subset_univ _
      have hunion : (univ ×ˢ univ : Finset (V × V)) =
          (Cu ×ˢ Cu ∪ Cv ×ˢ Cv) ∪ ((univ ×ˢ univ) \ (Cu ×ˢ Cu ∪ Cv ×ˢ Cv)) :=
        (Finset.union_sdiff_of_subset hsub).symm
      conv_lhs => rw [hunion]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter Finset.sdiff_disjoint.symm),
        Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj1)]
    rw [hsplit Tuv, hsplit T]
    have hCu_eq : ((Cu ×ˢ Cu).filter fun p => Tuv.Adj p.1 p.2).card =
        ((Cu ×ˢ Cu).filter fun p => T.Adj p.1 p.2).card := by
      have h1 : ((Cu ×ˢ Cu).filter fun p => Tuv.Adj p.1 p.2) =
          ((Cu ×ˢ Cu).filter fun p => Tu.Adj p.1 p.2) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨h, ha⟩ => ⟨h, (hTuv_Cu a b h).mp ha⟩, fun ⟨h, ha⟩ => ⟨h, (hTuv_Cu a b h).mpr ha⟩⟩
      rw [h1]
      have h2 := tree_dirEdges_induce hTu Cu hTu_Cu_conn
      have h3 := tree_dirEdges_induce hT Cu hCu_conn
      omega
    have hCv_eq : ((Cv ×ˢ Cv).filter fun p => Tuv.Adj p.1 p.2).card =
        ((Cv ×ˢ Cv).filter fun p => T.Adj p.1 p.2).card := by
      have h1 : ((Cv ×ˢ Cv).filter fun p => Tuv.Adj p.1 p.2) =
          ((Cv ×ˢ Cv).filter fun p => Tv.Adj p.1 p.2) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨h, ha⟩ => ⟨h, (hTuv_Cv a b h).mp ha⟩, fun ⟨h, ha⟩ => ⟨h, (hTuv_Cv a b h).mpr ha⟩⟩
      rw [h1]
      have h2 := tree_dirEdges_induce hTv Cv hTv_Cv_conn
      have h3 := tree_dirEdges_induce hT Cv hCv_conn
      omega
    have hout_eq : (((univ ×ˢ univ : Finset (V × V)) \ (Cu ×ˢ Cu ∪ Cv ×ˢ Cv)).filter fun p => Tuv.Adj p.1 p.2) =
        (((univ ×ˢ univ : Finset (V × V)) \ (Cu ×ˢ Cu ∪ Cv ×ˢ Cv)).filter fun p => T.Adj p.1 p.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_product, not_or]
      exact ⟨fun ⟨⟨h0, h1, h2⟩, ha⟩ => ⟨⟨h0, h1, h2⟩, (hTuv_out a b h1 h2).mp ha⟩,
        fun ⟨⟨h0, h1, h2⟩, ha⟩ => ⟨⟨h0, h1, h2⟩, (hTuv_out a b h1 h2).mpr ha⟩⟩
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · convert hCu_eq
    · convert hCv_eq
    · convert congrArg Finset.card hout_eq
  have hTuv_tree : Tuv.IsTree := isTree_of_connected_of_dirEdges Tuv hTuv_conn (by rw [hdir_eq, tree_dirEdges T hT])
  exact ⟨Tuv, hTuv_G, hTuv_tree, hTuv_Cu, hTuv_Cv, hTuv_out⟩

/-- Deleting edge `a ~ b` of a tree `T` and adding `u ~ v` across the cut yields a tree. -/
lemma tree_swap_edge {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b u v : V} (hab : T.Adj a b) (huv_ne : u ≠ v)
    (hu_side : (delEdge T a b).Reachable a u)
    (hv_side : (delEdge T a b).Reachable b v) :
    ¬ (delEdge T a b).Adj u v ∧ (addEdge (delEdge T a b) u v huv_ne).IsTree := by
  let T0 := delEdge T a b
  have hnot_ab : ¬ T0.Reachable a b := by
    intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    let pT : T.Walk a b := p.map (Hom.ofLE (show T0 ≤ T from fun _ _ h => h.1))
    have hpT_path : pT.IsPath := hp.map (fun _ _ h => h)
    have hnot_e : s(b, a) ∉ pT.edges := by
      rw [Walk.edges_map, List.mem_map]
      rintro ⟨e, he, heq⟩
      have he0 : e ∈ T0.edgeSet := Walk.edges_subset_edgeSet p he
      rcases e with ⟨x, y⟩
      have hne : s(x, y) ≠ s(a, b) := he0.2
      simp only [Sym2.map_mk, Hom.ofLE_apply] at heq
      exact hne (heq.trans Sym2.eq_swap)
    let cyc : T.Walk b b := Walk.cons hab.symm pT
    have hcyc : cyc.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, fun h => by have := congrArg Walk.length h; simp [cyc] at this, ?_⟩
      · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
        exact ⟨hnot_e, hpT_path.isTrail.edges_nodup⟩
      · rw [Walk.support_cons, List.tail_cons]; exact hpT_path.support_nodup
    exact hT.isAcyclic cyc hcyc
  have hnadj' : ¬ T0.Adj u v := fun h => hnot_ab (hu_side.trans ((Adj.reachable h).trans hv_side.symm))
  have hconn : (addEdge T0 u v huv_ne).Connected :=
    { preconnected := fun x y => by
        have hreach_ab : ∀ z : V, T0.Reachable a z ∨ T0.Reachable b z := by
          intro z
          obtain ⟨p, hp⟩ := (hT.connected.preconnected a z).exists_isPath
          by_cases he : s(a, b) ∈ p.edges
          · cases p with
            | nil => simp at he
            | @cons _ w _ haw q =>
              have hq_not : s(a, b) ∉ q.edges := by
                intro hq
                have ha_in : a ∈ q.support := Walk.fst_mem_support_of_mem_edges q hq
                have hnd := hp.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 ha_in
              rw [Walk.edges_cons, List.mem_cons] at he
              rcases he with he | he
              · have hwb : w = b := by
                  rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h.symm
                  · exact absurd h haw.ne
                subst hwb
                right
                exact (q.transfer T0 (fun e' he' => by
                  have h1 := Walk.edges_subset_edgeSet q he'
                  rcases e' with ⟨x1, x2⟩
                  exact ⟨h1, fun h => hq_not (h ▸ he')⟩)).reachable
              · exact absurd he hq_not
          · left
            exact (p.transfer T0 (fun e' he' => by
              have h1 := Walk.edges_subset_edgeSet p he'
              rcases e' with ⟨x1, x2⟩
              exact ⟨h1, fun h => he (h ▸ he')⟩)).reachable
        have hT0_le : T0 ≤ addEdge T0 u v huv_ne := fun _ _ h => Or.inl h
        have hab_new : (addEdge T0 u v huv_ne).Reachable a b :=
          (hu_side.mono hT0_le).trans ((Adj.reachable (Or.inr rfl)).trans (hv_side.symm.mono hT0_le))
        have hto_a : ∀ z : V, (addEdge T0 u v huv_ne).Reachable a z := fun z =>
          (hreach_ab z).elim (fun h => h.mono hT0_le) (fun h => hab_new.trans (h.mono hT0_le))
        exact (hto_a x).symm.trans (hto_a y)
      nonempty := hT.connected.nonempty }
  have hdir : dirEdges (addEdge T0 u v huv_ne) = dirEdges T := by
    rw [dirEdges_addEdge T0 huv_ne hnadj']
    exact dirEdges_delEdge T hab
  exact ⟨hnadj', isTree_of_connected_of_dirEdges _ hconn (by rw [hdir, tree_dirEdges T hT])⟩

lemma gdeg_delEdge {V : Type} [Fintype V] (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) (z : V) :
    gdeg (delEdge G a b) z = if z = a ∨ z = b then gdeg G z - 1 else gdeg G z := by
  unfold gdeg
  by_cases hza : z = a
  · subst z; rw [if_pos (Or.inl rfl)]
    have hfil : univ.filter ((delEdge G a b).Adj a) = (univ.filter (G.Adj a)).erase b := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, delEdge_adj, ne_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (Or.inl h), h1⟩
      · rintro ⟨hne, h1⟩; refine ⟨h1, ?_⟩
        rintro (h | ⟨h, _⟩)
        · exact hne h
        · exact hab.ne h
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)]
  · by_cases hzb : z = b
    · subst z; rw [if_pos (Or.inr rfl)]
      have hfil : univ.filter ((delEdge G a b).Adj b) = (univ.filter (G.Adj b)).erase a := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, delEdge_adj, ne_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (Or.inr h), h1⟩
        · rintro ⟨hne, h1⟩; refine ⟨h1, ?_⟩
          rintro (⟨h, _⟩ | h)
          · exact hab.ne.symm h
          · exact hne h
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩)]
    · rw [if_neg (by tauto)]
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, delEdge_adj, ne_eq, Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hza h1; exact hzb h1

lemma gdeg_addEdge {V : Type} [Fintype V] (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (z : V) :
    gdeg (addEdge G a b hab) z = if z = a ∨ z = b then gdeg G z + 1 else gdeg G z := by
  have hdel : delEdge (addEdge G a b hab) a b = G := by
    ext u v; simp only [delEdge, addEdge]
    constructor
    · rintro ⟨h1 | h2, hne⟩; exact h1; exact absurd h2 hne
    · intro h; refine ⟨Or.inl h, fun heq => ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnadj h; exact hnadj h.symm
  have h := gdeg_delEdge (addEdge G a b hab) (Or.inr rfl) z
  rw [hdel] at h
  split_ifs at h ⊢ with h1
  · have hpos : 1 ≤ gdeg (addEdge G a b hab) z := by
      rcases h1 with rfl | rfl
      · exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
      · exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr Sym2.eq_swap⟩⟩
    omega
  · exact h.symm

/-- Forest counting lower bound for Win's theorem: if `T` is a tree, `k ≥ 3`, `B` is nonempty
with every vertex of `B` having `deg_T ≥ k` and at least one vertex `h0 ∈ B` having `deg_T ≥ k + 1`,
then `compCountP3 T B ≥ (k - 2) * B.card + 3`. -/
lemma win_tree_count_lower {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (k : ℕ) (hk : 3 ≤ k) (B : Finset V) (hB_ne : B.Nonempty)
    (hB_deg : ∀ v ∈ B, k ≤ gdeg T v) (hH_ex : ∃ h0 ∈ B, k + 1 ≤ gdeg T h0) :
    (k - 2) * B.card + 3 ≤ compCountP3 T B := by
  let TB := T.induce {v : V | v ∉ B}
  let TBin := T.induce {v : V | v ∈ B}
  have hTB_acyc : TB.IsAcyclic := fun _ c hc =>
    hT.isAcyclic (c.map ⟨Subtype.val, fun h => h⟩) (hc.map Subtype.val_injective)
  have hTBin_acyc : TBin.IsAcyclic := fun _ c hc =>
    hT.isAcyclic (c.map ⟨Subtype.val, fun h => h⟩) (hc.map Subtype.val_injective)
  have hTB_form := forest_dirEdges_add_comp TB hTB_acyc
  have hTBin_form := forest_dirEdges_add_comp TBin hTBin_acyc
  have hT_form := tree_dirEdges T hT
  have hTBin_cc_pos : 1 ≤ Fintype.card TBin.ConnectedComponent := by
    obtain ⟨b0, hb0⟩ := hB_ne
    exact Fintype.card_pos_iff.mpr ⟨TBin.connectedComponentMk ⟨b0, hb0⟩⟩
  let eIn := ((B ×ˢ B).filter fun p => T.Adj p.1 p.2).card
  let eOut := (((univ \ B) ×ˢ (univ \ B)).filter fun p => T.Adj p.1 p.2).card
  let eCross1 := ((B ×ˢ (univ \ B)).filter fun p => T.Adj p.1 p.2).card
  let eCross2 := (((univ \ B) ×ˢ B).filter fun p => T.Adj p.1 p.2).card
  have heCross_eq : eCross1 = eCross2 := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hadj.symm⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hadj.symm⟩, rfl⟩
  have hsum_B : ∑ v ∈ B, gdeg T v = eIn + eCross1 := by
    have h1 : ∑ v ∈ B, gdeg T v = ((B ×ˢ univ).filter fun p => T.Adj p.1 p.2).card := by
      unfold gdeg; simp_rw [Finset.card_filter]; rw [Finset.sum_product]
    rw [h1]
    have hdisj : Disjoint (B ×ˢ B) (B ×ˢ (univ \ B)) := Finset.disjoint_product.mpr (Or.inr Finset.disjoint_sdiff)
    have hprod : B ×ˢ (univ : Finset V) = B ×ˢ B ∪ B ×ˢ (univ \ B) := by
      ext ⟨a, b⟩; simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hdir_split : dirEdges T = eIn + eCross1 + eCross2 + eOut := by
    unfold dirEdges
    have h1 : (univ ×ˢ univ : Finset (V × V)) =
        (B ×ˢ B ∪ B ×ˢ (univ \ B)) ∪ ((univ \ B) ×ˢ B ∪ (univ \ B) ×ˢ (univ \ B)) := by
      ext ⟨a, b⟩; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hd1 : Disjoint (B ×ˢ B) (B ×ˢ (univ \ B)) := Finset.disjoint_product.mpr (Or.inr Finset.disjoint_sdiff)
    have hd2 : Disjoint ((univ \ B) ×ˢ B) ((univ \ B) ×ˢ (univ \ B)) := Finset.disjoint_product.mpr (Or.inr Finset.disjoint_sdiff)
    have hd3 : Disjoint (B ×ˢ B ∪ B ×ˢ (univ \ B)) ((univ \ B) ×ˢ B ∪ (univ \ B) ×ˢ (univ \ B)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_sdiff] at h1 h2
      tauto
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd3),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
    omega
  have heIn_eq : dirEdges TBin = eIn := by
    unfold dirEdges
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, (Finset.mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp hab; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, rfl⟩
  have heOut_eq : dirEdges TB = eOut := by
    unfold dirEdges
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, p.1.2⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, p.2.2⟩⟩, (Finset.mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp hab; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact ⟨(⟨a, (Finset.mem_sdiff.mp ha).2⟩, ⟨b, (Finset.mem_sdiff.mp hb).2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩, rfl⟩
  have hsum_ge : k * B.card + 1 ≤ ∑ v ∈ B, gdeg T v := by
    obtain ⟨h0, hh0B, hdh0⟩ := hH_ex
    rw [← Finset.add_sum_erase _ _ hh0B]
    have hrest : k * (B.erase h0).card ≤ ∑ v ∈ B.erase h0, gdeg T v := by
      calc k * (B.erase h0).card = ∑ _v ∈ B.erase h0, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B.erase h0, gdeg T v := Finset.sum_le_sum fun v hv => hB_deg v (Finset.mem_of_mem_erase hv)
    have hcard_er : (B.erase h0).card + 1 = B.card := by
      rw [Finset.card_erase_of_mem hh0B]; have := Finset.card_pos.mpr hB_ne; omega
    have hmul : k * B.card = k * (B.erase h0).card + k := by
      rw [← hcard_er, Nat.mul_add, Nat.mul_one]
    omega
  have hcard_TB : Nat.card {v : V | v ∉ B} + B.card = Nat.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v ∈ B)
    have h2 : Fintype.card {v : V // v ∈ B} = B.card := Fintype.card_coe B
    have h3 : B.card ≤ Fintype.card V := Finset.card_le_univ B
    have h4 : Fintype.card {v : V // v ∉ B} + B.card = Fintype.card V := by omega
    have h5 : Nat.card {v : V // v ∉ B} + B.card = Nat.card V := by
      simpa only [Fintype.card_eq_nat_card] using h4
    exact h5
  have hcard_TBin : Nat.card {v : V | v ∈ B} = B.card := by
    rw [← Fintype.card_coe B, Fintype.card_eq_nat_card]; rfl
  rw [heIn_eq, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard_TBin] at hTBin_form
  rw [heOut_eq, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hTB_form
  rw [Fintype.card_eq_nat_card] at hT_form hTBin_cc_pos
  have hTB_cc : compCountP3 T B = Nat.card TB.ConnectedComponent := by
    unfold compCountP3; rw [Fintype.card_eq_nat_card]
  rw [hTB_cc]
  have hmul_k : (k - 2) * B.card + 2 * B.card = k * B.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- **Win's Spanning Tree Theorem (1989)** via Fürer–Raghavachari (1994) augmenting-swap proof:
If connected `G` satisfies `compCount G S ≤ (k - 2) * S.card + 2` for every nonempty `S`, with `k ≥ 3`,
then `G` has a spanning tree of maximum degree at most `k`. -/
lemma win_spanning_tree {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (k : ℕ) (hk : 3 ≤ k)
    (hwin : ∀ S : Finset V, S.Nonempty → compCountP3 G S ≤ (k - 2) * S.card + 2) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v : V, gdeg T v ≤ k := by
  have : Nonempty V := hconn.nonempty
  let maxDeg : SimpleGraph V → ℕ := fun T => (univ.image (gdeg T)).max' (Finset.univ_nonempty.image _)
  have hmaxDeg_ge : ∀ (T : SimpleGraph V) (v : V), gdeg T v ≤ maxDeg T := fun T v =>
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  have hmaxDeg_att : ∀ (T : SimpleGraph V), ∃ v : V, gdeg T v = maxDeg T := fun T => by
    have hmem := Finset.max'_mem (univ.image (gdeg T)) (Finset.univ_nonempty.image _)
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
    exact ⟨v, hv⟩
  let score : SimpleGraph V → ℕ := fun T =>
    maxDeg T * (Fintype.card V + 1) + (univ.filter fun v => gdeg T v = maxDeg T).card
  -- Pick a spanning tree `T` minimizing `score T`.
  have hex_score : ∃ s : ℕ, ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ score T = s := by
    obtain ⟨T0, hT0G, hT0⟩ := exists_spanning_tree G hconn
    exact ⟨score T0, T0, hT0G, hT0, rfl⟩
  let sMin := Nat.find hex_score
  obtain ⟨T, hTG, hT, hTscore⟩ := Nat.find_spec hex_score
  have hT_min : ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree → score T ≤ score T' := by
    intro T' hT'G hT'
    rw [hTscore]
    exact Nat.find_min' hex_score ⟨T', hT'G, hT', rfl⟩
  set d := maxDeg T
  by_cases hdk : d ≤ k
  · exact ⟨T, hTG, hT, fun v => (hmaxDeg_ge T v).trans hdk⟩
  -- Suppose `k + 1 ≤ d` (so `d ≥ 4`).
  exfalso
  have hd_gt : k + 1 ≤ d := by omega
  let H : Finset V := univ.filter fun v => gdeg T v = d
  let B0 : Finset V := univ.filter fun v => d - 1 ≤ gdeg T v
  have hH_ne : H.Nonempty := by
    obtain ⟨v, hv⟩ := hmaxDeg_att T
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hHB0 : H ⊆ B0 := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv).2; omega⟩
  -- Component of `x ∉ B` in `T - B`.
  let compOf : ∀ (B : Finset V) (x : V), x ∉ B → Finset V := fun B x hx =>
    univ.filter fun y => ∃ hy : y ∉ B, (T.induce {v : V | v ∉ B}).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  have hcomp_self : ∀ B x hx, x ∈ compOf B x hx := fun B x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, Reachable.refl _⟩
  have hcomp_disjB : ∀ B x hx, Disjoint (compOf B x hx) B := by
    intro B x hx
    rw [Finset.disjoint_left]
    intro y hy hyB
    obtain ⟨hy', _⟩ := (Finset.mem_filter.mp hy).2
    exact hy' hyB
  have hcomp_conn : ∀ B x hx, (T.induce {v : V | v ∈ compOf B x hx}).Connected := fun B x hx =>
    { preconnected := fun a b => by
        obtain ⟨haB, har⟩ := (Finset.mem_filter.mp a.2).2
        obtain ⟨hbB, hbr⟩ := (Finset.mem_filter.mp b.2).2
        obtain ⟨p⟩ := har.symm.trans hbr
        have hlift : ∀ {u1 u2 : {v : V | v ∉ B}} (q : (T.induce {v : V | v ∉ B}).Walk u1 u2),
            (T.induce {v : V | v ∉ B}).Reachable ⟨x, hx⟩ u1 →
            ∀ (hu1 : u1.1 ∈ compOf B x hx) (hu2 : u2.1 ∈ compOf B x hx),
            (T.induce {v : V | v ∈ compOf B x hx}).Reachable ⟨u1.1, hu1⟩ ⟨u2.1, hu2⟩ := by
          intro u1 u2 q hr1 hu1 hu2
          induction q with
          | nil => exact Reachable.refl _
          | @cons y1 y2 y3 h12 q' ihq =>
            have hr2 : (T.induce {v : V | v ∉ B}).Reachable ⟨x, hx⟩ y2 := hr1.trans (Adj.reachable h12)
            have hy2 : y2.1 ∈ compOf B x hx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y2.2, hr2⟩
            exact (Adj.reachable (show (T.induce {v : V | v ∈ compOf B x hx}).Adj ⟨y1.1, hu1⟩ ⟨y2.1, hy2⟩ from h12)).trans
              (ihq hr2 hy2 hu2)
        exact hlift p har a.2 b.2
      nonempty := ⟨⟨x, hcomp_self B x hx⟩⟩ }
  have hcomp_disj_or_eq : ∀ B u hu v hv, compOf B u hu ≠ compOf B v hv →
      Disjoint (compOf B u hu) (compOf B v hv) := by
    intro B u hu v hv hne
    rw [Finset.disjoint_left]
    intro y hyu hyv
    apply hne
    obtain ⟨hyB, hru⟩ := (Finset.mem_filter.mp hyu).2
    obtain ⟨_, hrv⟩ := (Finset.mem_filter.mp hyv).2
    have huv : (T.induce {z : V | z ∉ B}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hru.trans hrv.symm
    ext z
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hz, hr⟩ => ⟨hz, huv.symm.trans hr⟩, fun ⟨hz, hr⟩ => ⟨hz, huv.trans hr⟩⟩
  have hcomp_mono : ∀ {B1 B2 : Finset V} (hsub : B1 ⊆ B2) (x : V) (hx2 : x ∉ B2),
      compOf B2 x hx2 ⊆ compOf B1 x (fun h => hx2 (hsub h)) := by
    intro B1 B2 hsub x hx2 y hy
    obtain ⟨hy2, hr⟩ := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hy2 (hsub h), ?_⟩
    obtain ⟨p⟩ := hr
    have hmap : ∀ {a b : {v : V | v ∉ B2}} (q : (T.induce {v : V | v ∉ B2}).Walk a b),
        (T.induce {v : V | v ∉ B1}).Reachable ⟨a.1, fun h => a.2 (hsub h)⟩ ⟨b.1, fun h => b.2 (hsub h)⟩ := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons y1 y2 y3 h12 q' ihq =>
        have hadj1 : (T.induce {v : V | v ∉ B1}).Adj
            ⟨y1.1, fun h => y1.2 (hsub h)⟩ ⟨y2.1, fun h => y2.2 (hsub h)⟩ := h12
        exact (Adj.reachable hadj1).trans ihq
    exact hmap p
  -- Fürer–Raghavachari invariant `Good B`:
  let Good : Finset V → Prop := fun B =>
    H ⊆ B ∧ B ⊆ B0 ∧
    ∀ (x : V) (hx : x ∉ B), ∃ T' : SimpleGraph V, T' ≤ G ∧ T'.IsTree ∧
      (∀ a b, ¬ (a ∈ compOf B x hx ∧ b ∈ compOf B x hx) → (T'.Adj a b ↔ T.Adj a b)) ∧
      (∀ z ∈ compOf B x hx, gdeg T' z ≤ d - 1) ∧ gdeg T' x ≤ d - 2
  have hGood_B0 : Good B0 := by
    refine ⟨hHB0, Finset.Subset.refl _, fun x hx => ⟨T, hTG, hT, fun _ _ _ => Iff.rfl, ?_, ?_⟩⟩
    · intro z hz
      have hzB0 : z ∉ B0 := Finset.disjoint_left.mp (hcomp_disjB B0 x hx) hz
      have : ¬ (d - 1 ≤ gdeg T z) := fun h => hzB0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    · have : ¬ (d - 1 ≤ gdeg T x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  -- Choose `B` minimizing `B.card` among `Good B`.
  have hex_B : ∃ m : ℕ, ∃ B : Finset V, Good B ∧ B.card = m := ⟨B0.card, B0, hGood_B0, rfl⟩
  obtain ⟨B, ⟨hHB, hBB0, hB_inv⟩, hB_card⟩ := Nat.find_spec hex_B
  have hB_min : ∀ B' : Finset V, Good B' → B.card ≤ B'.card := fun B' hG' => by
    rw [hB_card]; exact Nat.find_min' hex_B ⟨B', hG', rfl⟩
  -- Key claim: no edge of `G` connects two distinct components of `T - B`!
  have hno_cross : ∀ u (hu : u ∉ B) v (hv : v ∉ B), G.Adj u v → compOf B u hu = compOf B v hv := by
    intro u hu v hv huv
    by_contra hdiff
    let Cu := compOf B u hu
    let Cv := compOf B v hv
    have hdisj_uv : Disjoint Cu Cv := hcomp_disj_or_eq B u hu v hv hdiff
    obtain ⟨Tu, hTuG, hTu, hTu_ag, hTu_deg, hTu_u⟩ := hB_inv u hu
    obtain ⟨Tv, hTvG, hTv, hTv_ag, hTv_deg, hTv_v⟩ := hB_inv v hv
    obtain ⟨Tuv, hTuvG, hTuv, hTuv_Cu, hTuv_Cv, hTuv_out⟩ :=
      tree_splice_disjoint hT hTu hTv hTG hTuG hTvG Cu Cv hdisj_uv
        (hcomp_conn B u hu) (hcomp_conn B v hv) hTu_ag hTv_ag
    -- Degree identities for `Tuv`:
    have hgdeg_Cu : ∀ z ∈ Cu, gdeg Tuv z = gdeg Tu z := by
      intro z hz; unfold gdeg; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y ∈ Cu
      · exact hTuv_Cu z y ⟨hz, hy⟩
      · have hyCv : ¬ (z ∈ Cv ∧ y ∈ Cv) := fun h => Finset.disjoint_left.mp hdisj_uv hz h.1
        rw [hTuv_out z y (fun h => hy h.2) hyCv, ← hTu_ag z y (fun h => hy h.2)]
    have hgdeg_Cv : ∀ z ∈ Cv, gdeg Tuv z = gdeg Tv z := by
      intro z hz; unfold gdeg; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y ∈ Cv
      · exact hTuv_Cv z y ⟨hz, hy⟩
      · have hyCu : ¬ (z ∈ Cu ∧ y ∈ Cu) := fun h => Finset.disjoint_left.mp hdisj_uv h.1 hz
        rw [hTuv_out z y hyCu (fun h => hy h.2), ← hTv_ag z y (fun h => hy h.2)]
    have hgdeg_out : ∀ z, z ∉ Cu → z ∉ Cv → gdeg Tuv z = gdeg T z := by
      intro z hzu hzv; unfold gdeg; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hTuv_out z y (fun h => hzu h.1) (fun h => hzv h.1)
    -- Take the path `p` in `T` from `u` to `v`.
    obtain ⟨p, hp⟩ := (hT.connected.preconnected u v).exists_isPath
    let W : Finset V := B.filter fun w => w ∈ p.support
    have hW_ne : W.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hp_avoid : ∀ z ∈ p.support, z ∉ B := fun z hz hzB => by
        have : z ∈ W := Finset.mem_filter.mpr ⟨hzB, hz⟩
        rw [hemp] at this; exact Finset.notMem_empty z this
      have hreach_uv : (T.induce {z : V | z ∉ B}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        have hlift : ∀ {a b : V} (q : T.Walk a b), (∀ z ∈ q.support, z ∉ B) →
            ∀ (ha : a ∉ B) (hb : b ∉ B), (T.induce {z : V | z ∉ B}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b q hq ha hb
          induction q with
          | nil => exact Reachable.refl _
          | @cons x1 x2 x3 h12 q' ihq =>
            have hx2 : x2 ∉ B := hq x2 (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
            have hq' : ∀ z ∈ q'.support, z ∉ B := fun z hz => hq z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
            exact (Adj.reachable (show (T.induce {z : V | z ∉ B}).Adj ⟨x1, ha⟩ ⟨x2, hx2⟩ from h12)).trans (ihq hq' hx2 hb)
        exact hlift p hp_avoid hu hv
      apply hdiff
      ext z; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hz, hr⟩ => ⟨hz, hreach_uv.symm.trans hr⟩, fun ⟨hz, hr⟩ => ⟨hz, hreach_uv.trans hr⟩⟩
    -- Helper: for any `w ∈ W`, find neighbor `b` of `w` on `p` (towards `u`) such that swapping `b ~ w` for `u ~ v` in `Tuv` yields a tree `T_new`!
    have hswap_w : ∀ w ∈ W, ∃ (b : V) (T_new : SimpleGraph V),
        b ∈ p.support ∧ Tuv.Adj b w ∧ T_new = addEdge (delEdge Tuv b w) u v huv.ne ∧
        T_new ≤ G ∧ T_new.IsTree ∧
        gdeg T_new w = gdeg T w - 1 ∧
        (∀ z ∈ Cu, gdeg T_new z ≤ d - 1) ∧
        (∀ z ∈ Cv, gdeg T_new z ≤ d - 1) ∧
        (∀ z, z ∉ Cu → z ∉ Cv → z ≠ w → gdeg T_new z ≤ gdeg T z) := by
      intro w hwW
      obtain ⟨hwB, hwp⟩ := Finset.mem_filter.mp hwW
      have hwu : w ≠ u := fun h => hu (h ▸ hwB)
      have hwv : w ≠ v := fun h => hv (h ▸ hwB)
      let p1 := p.takeUntil w hwp
      let p2 := p.dropUntil w hwp
      have hp_spec := Walk.take_spec p hwp
      cases hp1r : p1.reverse with
      | nil => exact absurd rfl hwu
      | @cons _ b _ hwb q1r =>
        have hbwT : T.Adj b w := hwb.symm
        have hb_p : b ∈ p.support := by
          have h1 : b ∈ p1.reverse.support := by rw [hp1r, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q1r)
          rw [Walk.support_reverse, List.mem_reverse] at h1
          exact Walk.support_takeUntil_subset_support p hwp h1
        have hw_notCu : w ∉ Cu := Finset.disjoint_right.mp (hcomp_disjB B u hu) hwB
        have hw_notCv : w ∉ Cv := Finset.disjoint_right.mp (hcomp_disjB B v hv) hwB
        have hbwTuv : Tuv.Adj b w := (hTuv_out b w (fun h => hw_notCu h.2) (fun h => hw_notCv h.2)).mpr hbwT
        -- Show `(delEdge Tuv b w).Reachable b u` and `(delEdge Tuv b w).Reachable w v`!
        have hTu_Cu_conn := tree_induce_connected_of_agree_outside hT hTu Cu (hcomp_conn B u hu) hTu_ag
        have hTv_Cv_conn := tree_induce_connected_of_agree_outside hT hTv Cv (hcomp_conn B v hv) hTv_ag
        have hstep_del : ∀ x y : V, T.Adj x y → s(x, y) ≠ s(b, w) → (delEdge Tuv b w).Reachable x y := by
          intro x y hxy hne
          by_cases h1 : x ∈ Cu ∧ y ∈ Cu
          · obtain ⟨q⟩ := hTu_Cu_conn.preconnected ⟨x, h1.1⟩ ⟨y, h1.2⟩
            refine (q.map ⟨Subtype.val, fun {a1 a2} ha => ?_⟩).reachable
            refine ⟨(hTuv_Cu a1.1 a2.1 ⟨a1.2, a2.2⟩).mpr ha, fun heq => ?_⟩
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hw_notCu a2.2
            · exact hw_notCu a1.2
          · by_cases h2 : x ∈ Cv ∧ y ∈ Cv
            · obtain ⟨q⟩ := hTv_Cv_conn.preconnected ⟨x, h2.1⟩ ⟨y, h2.2⟩
              refine (q.map ⟨Subtype.val, fun {a1 a2} ha => ?_⟩).reachable
              refine ⟨(hTuv_Cv a1.1 a2.1 ⟨a1.2, a2.2⟩).mpr ha, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hw_notCv a2.2
              · exact hw_notCv a1.2
            · exact Adj.reachable ⟨(hTuv_out x y h1 h2).mpr hxy, hne⟩
        have hwalk_del : ∀ {x y : V} (q : T.Walk x y), s(b, w) ∉ q.edges → (delEdge Tuv b w).Reachable x y := by
          intro x y q hq
          induction q with
          | nil => exact Reachable.refl _
          | @cons x1 x2 x3 h12 q' ihq =>
            rw [Walk.edges_cons, List.mem_cons, not_or] at hq
            exact (hstep_del x1 x2 h12 (Ne.symm hq.1)).trans (ihq hq.2)
        have hnd_e : (p1.append p2).edges.Nodup := hp_spec ▸ hp.isTrail.edges_nodup
        rw [Walk.edges_append, List.nodup_append] at hnd_e
        have hbw_in_p1 : s(b, w) ∈ p1.edges := by
          have : s(w, b) ∈ p1.reverse.edges := by rw [hp1r, Walk.edges_cons]; exact List.mem_cons_self
          rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at this; exact this
        have hbw_not_p2 : s(b, w) ∉ p2.edges := fun h => hnd_e.2.2 _ hbw_in_p1 _ h rfl
        have hbw_not_q1r : s(b, w) ∉ q1r.edges := by
          have hnd1 : p1.reverse.edges.Nodup := by rw [Walk.edges_reverse, List.nodup_reverse]; exact hnd_e.1
          rw [hp1r, Walk.edges_cons, List.nodup_cons] at hnd1
          simpa [Sym2.eq_swap] using hnd1.1
        have hbu : (delEdge Tuv b w).Reachable b u := hwalk_del q1r hbw_not_q1r
        have hwv_r : (delEdge Tuv b w).Reachable w v := hwalk_del p2 hbw_not_p2
        obtain ⟨hnadj_uv, hTnew_tree⟩ := tree_swap_edge hTuv hbwTuv huv.ne hbu hwv_r
        let T_new := addEdge (delEdge Tuv b w) u v huv.ne
        have hTnew_G : T_new ≤ G := by
          intro x y hxy
          rcases hxy with ⟨h1, _⟩ | h2
          · exact hTuvG h1
          · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv
            · exact huv.symm
        refine ⟨b, T_new, hb_p, hbwTuv, rfl, hTnew_G, hTnew_tree, ?_, ?_, ?_, ?_⟩
        · rw [gdeg_addEdge _ huv.ne hnadj_uv w, if_neg (by tauto),
            gdeg_delEdge Tuv hbwTuv w, if_pos (Or.inr rfl), hgdeg_out w hw_notCu hw_notCv]
        · intro z hz
          rw [gdeg_addEdge _ huv.ne hnadj_uv z, gdeg_delEdge Tuv hbwTuv z, hgdeg_Cu z hz]
          by_cases hzu : z = u
          · subst z
            have := hTu_u
            rw [if_pos (Or.inl rfl)]
            by_cases h1 : u = b ∨ u = w
            · rw [if_pos h1]; omega
            · rw [if_neg h1]; omega
          · have hzv : z ≠ v := fun h => Finset.disjoint_left.mp hdisj_uv hz (h ▸ hcomp_self B v hv)
            have h1 := hTu_deg z hz
            rw [if_neg (by intro h; rcases h with rfl | rfl; exact hzu rfl; exact hzv rfl)]
            by_cases h2 : z = b ∨ z = w
            · rw [if_pos h2]; omega
            · rw [if_neg h2]; omega
        · intro z hz
          rw [gdeg_addEdge _ huv.ne hnadj_uv z, gdeg_delEdge Tuv hbwTuv z, hgdeg_Cv z hz]
          by_cases hzv : z = v
          · subst z
            have := hTv_v
            rw [if_pos (Or.inr rfl)]
            by_cases h1 : v = b ∨ v = w
            · rw [if_pos h1]; omega
            · rw [if_neg h1]; omega
          · have hzu : z ≠ u := fun h => Finset.disjoint_left.mp hdisj_uv (h ▸ hcomp_self B u hu) hz
            have h1 := hTv_deg z hz
            rw [if_neg (by intro h; rcases h with rfl | rfl; exact hzu rfl; exact hzv rfl)]
            by_cases h2 : z = b ∨ z = w
            · rw [if_pos h2]; omega
            · rw [if_neg h2]; omega
        · intro z hzu hzv hzw
          have hzu' : z ≠ u := fun h => hzu (h ▸ hcomp_self B u hu)
          have hzv' : z ≠ v := fun h => hzv (h ▸ hcomp_self B v hv)
          rw [gdeg_addEdge _ huv.ne hnadj_uv z,
            if_neg (by intro h; rcases h with rfl | rfl; exact hzu' rfl; exact hzv' rfl),
            gdeg_delEdge Tuv hbwTuv z, hgdeg_out z hzu hzv]
          by_cases h2 : z = b ∨ z = w
          · rw [if_pos h2]; omega
          · rw [if_neg h2]
    -- Split on whether `W` hits `H` (`deg = d`) or not!
    by_cases hWH : ∃ w ∈ W, w ∈ H
    · -- Case A: `w ∈ W ∩ H` ⇒ `score T_new < score T`, contradicting minimality of `T`!
      obtain ⟨w, hwW, hwH⟩ := hWH
      obtain ⟨_, T_new, _, _, _, hTnewG, hTnew_tree, hdeg_w, hdeg_Cu, hdeg_Cv, hdeg_out⟩ := hswap_w w hwW
      have hdw : gdeg T w = d := (Finset.mem_filter.mp hwH).2
      have hdeg_le_d : ∀ z : V, gdeg T_new z ≤ d := by
        intro z
        by_cases h1 : z ∈ Cu
        · have := hdeg_Cu z h1; omega
        · by_cases h2 : z ∈ Cv
          · have := hdeg_Cv z h2; omega
          · by_cases h3 : z = w
            · subst h3; omega
            · exact (hdeg_out z h1 h2 h3).trans (hmaxDeg_ge T z)
      have hmax_le : maxDeg T_new ≤ d := by
        obtain ⟨z, hz⟩ := hmaxDeg_att T_new; rw [← hz]; exact hdeg_le_d z
      have hscore_lt : score T_new < score T := by
        by_cases hlt : maxDeg T_new < d
        · have hcard_le : (univ.filter fun z => gdeg T_new z = maxDeg T_new).card ≤ Fintype.card V :=
            Finset.card_le_univ _
          have h1 : maxDeg T_new + 1 ≤ d := hlt
          have hmul : (maxDeg T_new + 1) * (Fintype.card V + 1) ≤ d * (Fintype.card V + 1) :=
            Nat.mul_le_mul_right _ h1
          have hmul' : (maxDeg T_new + 1) * (Fintype.card V + 1) =
              maxDeg T_new * (Fintype.card V + 1) + (Fintype.card V + 1) := by ring
          dsimp only [score]; rw [show maxDeg T = d from rfl]; omega
        · have heq : maxDeg T_new = d := by omega
          have hssub : (univ.filter fun z => gdeg T_new z = d) ⊂ H := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => ?_, fun hEq => ?_⟩
            · have hdz : gdeg T_new z = d := (Finset.mem_filter.mp hz).2
              by_cases h1 : z ∈ Cu
              · have := hdeg_Cu z h1; omega
              · by_cases h2 : z ∈ Cv
                · have := hdeg_Cv z h2; omega
                · by_cases h3 : z = w
                  · subst h3; omega
                  · have hle := hdeg_out z h1 h2 h3
                    have hge := hmaxDeg_ge T z
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            · have : w ∈ univ.filter fun z => gdeg T_new z = d := hEq.symm ▸ hwH
              have := (Finset.mem_filter.mp this).2
              omega
          have hclt := Finset.card_lt_card hssub
          have hH_card : (univ.filter fun v => gdeg T v = d).card = H.card := rfl
          dsimp only [score]; rw [heq, show maxDeg T = d from rfl, hH_card]; omega
      have hmin := hT_min T_new hTnewG hTnew_tree
      omega
    · -- Case B: `W` is disjoint from `H` ⇒ unmark `W`, getting `Good (B \ W)` with smaller cardinality!
      push Not at hWH
      let B' : Finset V := B \ W
      have hB'_sub : B' ⊆ B := Finset.sdiff_subset
      have hHB' : H ⊆ B' := fun z hz => Finset.mem_sdiff.mpr ⟨hHB hz, fun hw => hWH z hw hz⟩
      have hB'_lt : B'.card < B.card := by
        have hW_sub : W ⊆ B := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hW_sub]
        have hpos : 1 ≤ W.card := Finset.card_pos.mpr hW_ne
        have hle := Finset.card_le_card hW_sub
        omega
      have hGood_B' : Good B' := by
        refine ⟨hHB', hB'_sub.trans hBB0, fun x hx' => ?_⟩
        by_cases hxB : x ∈ B
        · -- `x ∈ W`! Use `T_new` from `hswap_w x`!
          have hxW : x ∈ W := by
            by_contra hnot; exact hx' (Finset.mem_sdiff.mpr ⟨hxB, hnot⟩)
          obtain ⟨b, T_new, hb_p, hbxTuv, rfl, hTnewG, hTnew_tree, hdeg_x, hdeg_Cu, hdeg_Cv, hdeg_out⟩ :=
            hswap_w x hxW
          -- Every vertex on `p` (as well as `Cu` and `Cv`) lies in `compOf B' x hx'`!
          have hp_avoid' : ∀ z ∈ p.support, z ∉ B' := fun z hz hzB' => by
            obtain ⟨hzB, hzW⟩ := Finset.mem_sdiff.mp hzB'
            exact hzW (Finset.mem_filter.mpr ⟨hzB, hz⟩)
          have hp_in_comp : ∀ z ∈ p.support, z ∈ compOf B' x hx' := by
            intro z hz
            have hxp : x ∈ p.support := (Finset.mem_filter.mp hxW).2
            have hreach_p : ∀ {a1 a2 : V} (q : T.Walk a1 a2), (∀ y ∈ q.support, y ∉ B') →
                ∀ (ha1 : a1 ∉ B') (ha2 : a2 ∉ B'), (T.induce {v : V | v ∉ B'}).Reachable ⟨a1, ha1⟩ ⟨a2, ha2⟩ := by
              intro a1 a2 q hq ha1 ha2
              induction q with
              | nil => exact Reachable.refl _
              | @cons y1 y2 y3 h12 q' ihq =>
                have hy2 : y2 ∉ B' := hq y2 (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
                have hq' : ∀ y ∈ q'.support, y ∉ B' := fun y hy => hq y (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hy)
                exact (Adj.reachable (show (T.induce {v : V | v ∉ B'}).Adj ⟨y1, ha1⟩ ⟨y2, hy2⟩ from h12)).trans (ihq hq' hy2 ha2)
            have hux : (T.induce {v : V | v ∉ B'}).Reachable ⟨u, fun h => hu (hB'_sub h)⟩ ⟨x, hx'⟩ :=
              hreach_p (p.takeUntil x hxp) (fun y hy => hp_avoid' y (Walk.support_takeUntil_subset_support p hxp hy)) _ hx'
            have huz : (T.induce {v : V | v ∉ B'}).Reachable ⟨u, fun h => hu (hB'_sub h)⟩ ⟨z, hp_avoid' z hz⟩ :=
              hreach_p (p.takeUntil z hz) (fun y hy => hp_avoid' y (Walk.support_takeUntil_subset_support p hz hy)) _ (hp_avoid' z hz)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_avoid' z hz, hux.symm.trans huz⟩
          have hu_in : u ∈ compOf B' x hx' := hp_in_comp u (Walk.start_mem_support p)
          have hv_in : v ∈ compOf B' x hx' := hp_in_comp v (Walk.end_mem_support p)
          have hb_in : b ∈ compOf B' x hx' := hp_in_comp b hb_p
          have hx_in : x ∈ compOf B' x hx' := hcomp_self B' x hx'
          have hCu_sub : Cu ⊆ compOf B' x hx' := by
            intro z hz
            have hz' := hcomp_mono hB'_sub u hu hz
            obtain ⟨hzB', hruz⟩ := (Finset.mem_filter.mp hz').2
            obtain ⟨_, hrxu⟩ := (Finset.mem_filter.mp hu_in).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB', hrxu.trans hruz⟩
          have hCv_sub : Cv ⊆ compOf B' x hx' := by
            intro z hz
            have hz' := hcomp_mono hB'_sub v hv hz
            obtain ⟨hzB', hrvz⟩ := (Finset.mem_filter.mp hz').2
            obtain ⟨_, hrxv⟩ := (Finset.mem_filter.mp hv_in).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB', hrxv.trans hrvz⟩
          refine ⟨addEdge (delEdge Tuv b x) u v huv.ne, hTnewG, hTnew_tree, ?_, ?_, ?_⟩
          · intro y1 y2 hnot
            have hne_uv : s(y1, y2) ≠ s(u, v) := by
              intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot ⟨hu_in, hv_in⟩
              · exact hnot ⟨hv_in, hu_in⟩
            have hne_bx : s(y1, y2) ≠ s(b, x) := by
              intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot ⟨hb_in, hx_in⟩
              · exact hnot ⟨hx_in, hb_in⟩
            have hnot_Cu : ¬ (y1 ∈ Cu ∧ y2 ∈ Cu) := fun h => hnot ⟨hCu_sub h.1, hCu_sub h.2⟩
            have hnot_Cv : ¬ (y1 ∈ Cv ∧ y2 ∈ Cv) := fun h => hnot ⟨hCv_sub h.1, hCv_sub h.2⟩
            simp only [addEdge, delEdge, hne_uv, or_false, hne_bx, and_true, ne_eq, not_false_eq_true]
            exact hTuv_out y1 y2 hnot_Cu hnot_Cv
          · intro z hz
            by_cases h1 : z ∈ Cu
            · exact hdeg_Cu z h1
            · by_cases h2 : z ∈ Cv
              · exact hdeg_Cv z h2
              · by_cases h3 : z = x
                · subst z
                  have hx_le : gdeg T x ≤ d := hmaxDeg_ge T x
                  omega
                · have hzB' : z ∉ B' := Finset.disjoint_left.mp (hcomp_disjB B' x hx') hz
                  have hzH : z ∉ H := fun h => hzB' (hHB' h)
                  have hzd : gdeg T z ≠ d := fun h => hzH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  have hle := hdeg_out z h1 h2 h3
                  have hmax := hmaxDeg_ge T z
                  omega
          · have hxB0 : d - 1 ≤ gdeg T x := (Finset.mem_filter.mp (hBB0 hxB)).2
            have hxH : x ∉ H := hWH x hxW
            have hxd : gdeg T x ≠ d := fun h => hxH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hxmax := hmaxDeg_ge T x
            omega
        · -- `x ∉ B`: reuse `T_x` from `hB_inv x hxB` since `compOf B x hxB ⊆ compOf B' x hx'`!
          obtain ⟨Tx, hTxG, hTx, hTx_ag, hTx_deg, hTx_x⟩ := hB_inv x hxB
          have hsub_comp : compOf B x hxB ⊆ compOf B' x hx' := hcomp_mono hB'_sub x hxB
          refine ⟨Tx, hTxG, hTx, ?_, ?_, hTx_x⟩
          · intro y1 y2 hnot
            exact hTx_ag y1 y2 (fun h => hnot ⟨hsub_comp h.1, hsub_comp h.2⟩)
          · intro z hz
            by_cases hzC : z ∈ compOf B x hxB
            · exact hTx_deg z hzC
            · have hdeg_eq : gdeg Tx z = gdeg T z := by
                unfold gdeg; congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hTx_ag z y (fun h => hzC h.1)
              have hzB' : z ∉ B' := Finset.disjoint_left.mp (hcomp_disjB B' x hx') hz
              have hzH : z ∉ H := fun h => hzB' (hHB' h)
              have hzd : gdeg T z ≠ d := fun h => hzH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hmax := hmaxDeg_ge T z
              omega
      have := hB_min B' hGood_B'
      omega
  -- Now no edge of `G` bridges distinct components of `T - B`, so `compCountP3 G B = compCountP3 T B`!
  have hcc_eq : compCountP3 G B = compCountP3 T B := by
    let GB := G.induce {v : V | v ∉ B}
    let TB := T.induce {v : V | v ∉ B}
    have hreach_iff : ∀ x y : {v : V | v ∉ B}, GB.Reachable x y ↔ TB.Reachable x y := by
      intro x y
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact Reachable.refl _
        | @cons a b c hab _ ihp =>
          have hceq := hno_cross a.1 a.2 b.1 b.2 hab
          have hb_in : b.1 ∈ compOf B a.1 a.2 := by rw [hceq]; exact hcomp_self B b.1 b.2
          obtain ⟨_, hr_ab⟩ := (Finset.mem_filter.mp hb_in).2
          exact hr_ab.trans ihp
      · exact fun hr => hr.mono (fun _ _ h => hTG h)
    unfold compCountP3
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    refine Nat.card_congr
      { toFun := fun c => TB.connectedComponentMk c.exists_rep.choose
        invFun := fun c => GB.connectedComponentMk c.exists_rep.choose
        left_inv := fun c => by
          have hr1 : TB.Reachable (TB.connectedComponentMk c.exists_rep.choose).exists_rep.choose c.exists_rep.choose :=
            ConnectedComponent.exact (TB.connectedComponentMk c.exists_rep.choose).exists_rep.choose_spec
          have hr2 : GB.Reachable (TB.connectedComponentMk c.exists_rep.choose).exists_rep.choose c.exists_rep.choose :=
            (hreach_iff _ _).mpr hr1
          exact (ConnectedComponent.eq.mpr hr2).trans c.exists_rep.choose_spec
        right_inv := fun c => by
          have hr1 : GB.Reachable (GB.connectedComponentMk c.exists_rep.choose).exists_rep.choose c.exists_rep.choose :=
            ConnectedComponent.exact (GB.connectedComponentMk c.exists_rep.choose).exists_rep.choose_spec
          have hr2 : TB.Reachable (GB.connectedComponentMk c.exists_rep.choose).exists_rep.choose c.exists_rep.choose :=
            (hreach_iff _ _).mp hr1
          exact (ConnectedComponent.eq.mpr hr2).trans c.exists_rep.choose_spec }
  -- Count `compCountP3 T B` via `win_tree_count_lower`!
  have hB_ne : B.Nonempty := hH_ne.mono hHB
  have hlo : (k - 2) * B.card + 3 ≤ compCountP3 T B :=
    win_tree_count_lower T hT k hk B hB_ne
      (fun v hv => by have := (Finset.mem_filter.mp (hBB0 hv)).2; omega)
      (by obtain ⟨h0, hh0⟩ := hH_ne; exact ⟨h0, hHB hh0, by have := (Finset.mem_filter.mp hh0).2; omega⟩)
  have hwinB := hwin B hB_ne
  rw [hcc_eq] at hwinB
  omega

/-! ### Dvořák–Yepremyan Lemma 11 (Edge-Connected Subgraph with Small Boundary) -/

/-- Number of edges between `X` and `V \ X` in `G`. -/
noncomputable def cutSize {V : Type} [Fintype V] (G : SimpleGraph V) (X : Finset V) : ℕ :=
  ((X ×ˢ (univ \ X)).filter fun p => G.Adj p.1 p.2).card

/-- Number of edges between `X1` and `X2` in `G`. -/
noncomputable def crossEdges {V : Type} [Fintype V] (G : SimpleGraph V) (X1 X2 : Finset V) : ℕ :=
  ((X1 ×ˢ X2).filter fun p => G.Adj p.1 p.2).card

/-- Dvořák–Yepremyan Lemma 11: for even `d > 0` and nonempty `V`, there exists nonempty `X ⊆ V`
such that `cutSize G X < d` and every nonempty proper partition `X = X1 ∪ X2` has `d / 2 ≤ crossEdges G X1 X2`. -/
lemma lemma_connsg {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (hd_pos : 0 < d) (hd_even : d % 2 = 0) :
    ∃ X : Finset V, X.Nonempty ∧ cutSize G X < d ∧
      ∀ X1 : Finset V, X1.Nonempty → X1 ⊂ X → d / 2 ≤ crossEdges G X1 (X \ X1) := by
  have hex : ∃ m : ℕ, ∃ X : Finset V, X.Nonempty ∧ cutSize G X < d ∧ X.card = m := by
    refine ⟨Fintype.card V, univ, Finset.univ_nonempty, ?_, Finset.card_univ⟩
    unfold cutSize; simp [hd_pos]
  obtain ⟨X, hX_ne, hX_cut, hX_card⟩ := Nat.find_spec hex
  have hX_min : ∀ Y : Finset V, Y.Nonempty → cutSize G Y < d → X.card ≤ Y.card := fun Y hY1 hY2 => by
    rw [hX_card]; exact Nat.find_min' hex ⟨Y, hY1, hY2, rfl⟩
  refine ⟨X, hX_ne, hX_cut, fun X1 hX1_ne hX1_ssub => ?_⟩
  by_contra hlt
  push Not at hlt
  let X2 : Finset V := X \ X1
  have hX1_sub : X1 ⊆ X := hX1_ssub.subset
  have hX2_ne : X2.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hX1_ssub.ne (Finset.Subset.antisymm hX1_sub h))
  have hX1_lt : X1.card < X.card := Finset.card_lt_card hX1_ssub
  have hX2_lt : X2.card < X.card := by
    rw [Finset.card_sdiff_of_subset hX1_sub]
    have := Finset.card_pos.mpr hX1_ne
    have := Finset.card_le_card hX1_sub
    omega
  -- `cutSize G X1 + cutSize G X2 = cutSize G X + 2 * crossEdges G X1 X2`!
  have hcross_sym : crossEdges G X2 X1 = crossEdges G X1 X2 := by
    unfold crossEdges
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp hab; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hadj.symm⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp hab; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hadj.symm⟩, rfl⟩
  have hcut1 : cutSize G X1 = crossEdges G X1 (univ \ X) + crossEdges G X1 X2 := by
    unfold cutSize crossEdges
    have hunion : univ \ X1 = (univ \ X) ∪ X2 := by
      ext z; simp only [X2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun hz => by by_cases h : z ∈ X; exact Or.inr ⟨h, hz⟩; exact Or.inl h,
        fun h => h.elim (fun h1 h2 => h1 (hX1_sub h2)) (fun h1 => h1.2)⟩
    have hdisj : Disjoint (X1 ×ˢ (univ \ X)) (X1 ×ˢ X2) :=
      Finset.disjoint_product.mpr (Or.inr (Finset.disjoint_left.mpr fun z hz1 hz2 =>
        (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1))
    rw [hunion, Finset.product_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hcut2 : cutSize G X2 = crossEdges G X2 (univ \ X) + crossEdges G X2 X1 := by
    unfold cutSize crossEdges
    have hunion : univ \ X2 = (univ \ X) ∪ X1 := by
      ext z; simp only [X2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h1 : z ∈ X <;> by_cases h2 : z ∈ X1
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (hX1_sub h2) h1
      · simp [h1, h2]
    have hdisj : Disjoint (X2 ×ˢ (univ \ X)) (X2 ×ˢ X1) :=
      Finset.disjoint_product.mpr (Or.inr (Finset.disjoint_left.mpr fun z hz1 hz2 =>
        (Finset.mem_sdiff.mp hz1).2 (hX1_sub hz2)))
    rw [hunion, Finset.product_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hcutX : cutSize G X = crossEdges G X1 (univ \ X) + crossEdges G X2 (univ \ X) := by
    unfold cutSize crossEdges
    have hunion : X = X1 ∪ X2 := (Finset.union_sdiff_of_subset hX1_sub).symm
    have hdisj : Disjoint (X1 ×ˢ (univ \ X)) (X2 ×ˢ (univ \ X)) :=
      Finset.disjoint_product.mpr (Or.inl Finset.disjoint_sdiff)
    have hprod : X ×ˢ (univ \ X) = (X1 ×ˢ (univ \ X)) ∪ (X2 ×ˢ (univ \ X)) := by
      rw [← Finset.union_product, ← hunion]
    rw [hprod, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hlt' : crossEdges G X1 X2 < d / 2 := hlt
  have hd_half : d / 2 * 2 = d := by omega
  have hsum : cutSize G X1 + cutSize G X2 < 2 * d := by omega
  by_cases h1 : cutSize G X1 < d
  · have := hX_min X1 hX1_ne h1; omega
  · have h2 : cutSize G X2 < d := by omega
    have := hX_min X2 hX2_ne h2; omega

/-! ### Part 4A: Sequential Split-Offs, Near-Regularization (`lemma_nearreg`), Eulerian Reduction (`lemma_eul`), and Starting Vertex (`lemma_exstart`) -/

/-- Count occurrences of `x` as an endpoint of `(u, w)` (`0`, `1`, or `2`). -/
def countInPair {n : ℕ} (x : Fin n) (p : Fin n × Fin n) : ℕ :=
  (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)

def countInPairs {n : ℕ} (x : Fin n) (ps : List (Fin n × Fin n)) : ℕ :=
  (ps.map (countInPair x)).sum

def countUnordPair {n : ℕ} (x y : Fin n) (p : Fin n × Fin n) : ℕ :=
  if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0

def countUnordPairs {n : ℕ} (x y : Fin n) (ps : List (Fin n × Fin n)) : ℕ :=
  (ps.map (countUnordPair x y)).sum

/-- Sequentially split off each pair `(u, w)` at vertex `v`. -/
def splitOffList {n : ℕ} (M : MGraph n) (v : Fin n) : List (Fin n × Fin n) → MGraph n
  | [] => M
  | (u, w) :: ps => splitOffList (M.splitOff u v w) v ps

lemma card_filter_add_not {α : Type} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : p x <;> simp [h]

lemma list_map_toList_sum {α : Type} (s : Finset α) (g : α → ℕ) :
    (s.toList.map g).sum = ∑ x ∈ s, g x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

lemma gdeg_eq_of_equiv {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (v : V) :
    gdeg G v = gdeg H (e v) := by
  unfold gdeg
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he v u).mp (Finset.mem_filter.mp hu).2⟩
  · intro u1 _ u2 _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he v (e.symm w)).mpr ?_⟩, e.apply_symm_apply w⟩
    rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2

lemma gdeg_sub_graph {V : Type} [Fintype V] (G T' : SimpleGraph V) (hle : T' ≤ G) (v : V) :
    gdeg (G \ T') v = gdeg G v - gdeg T' v ∧ gdeg T' v ≤ gdeg G v := by
  have hsub : univ.filter (T'.Adj v) ⊆ univ.filter (G.Adj v) := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hu).2⟩
  have hdiff : gdeg (G \ T') v = (univ.filter (G.Adj v) \ univ.filter (T'.Adj v)).card := by
    unfold gdeg
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, sdiff_adj]
  rw [hdiff, Finset.card_sdiff_of_subset hsub]
  exact ⟨rfl, Finset.card_le_card hsub⟩

lemma mul_splitOff_at_v {n : ℕ} (M : MGraph n) (u v w x : Fin n)
    (huv : u ≠ v) (hvw : v ≠ w) (hxv : x ≠ v) :
    (M.splitOff u v w).mul v x = M.mul v x - countInPair x (u, w) := by
  dsimp only [MGraph.splitOff, countInPair]
  by_cases huw : u = w
  · subst huw; rw [if_pos rfl]
    by_cases hxu : u = x
    · subst hxu; rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_pos rfl]
    · rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact huv h.symm; exact hxu h.symm), if_neg hxu]; omega
  · rw [if_neg huw]
    have h3 : ¬ ((v = u ∧ x = w) ∨ (v = w ∧ x = u)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩); exact huv h.symm; exact hvw h
    rw [if_neg h3]
    by_cases h1 : u = x <;> by_cases h2 : w = x
    · exact absurd (h1.trans h2.symm) huw
    · subst h1
      rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h2 h.symm; exact hvw h),
        if_pos rfl, if_neg h2]; omega
    · subst h2
      rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact huv h.symm; exact h1 h.symm),
        if_pos (Or.inl ⟨rfl, rfl⟩), if_neg h1, if_pos rfl]; omega
    · rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact huv h.symm; exact h1 h.symm),
        if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h2 h.symm; exact hvw h),
        if_neg h1, if_neg h2]; omega

lemma mul_splitOff_off_v {n : ℕ} (M : MGraph n) (u v w x y : Fin n)
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) :
    (M.splitOff u v w).mul x y = M.mul x y + countUnordPair x y (u, w) := by
  dsimp only [MGraph.splitOff, countUnordPair]
  by_cases huw : u = w
  · subst huw; rw [if_pos rfl]
    have h1 : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hyv h; exact hxv h
    have h2 : ¬ ((u = x ∧ u = y) ∨ (u = y ∧ u = x)) := by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩); exact hxy h; exact hxy h.symm
    rw [if_neg h1, if_neg h2]; omega
  · rw [if_neg huw]
    have h1 : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hyv h; exact hxv h
    have h2 : ¬ ((x = v ∧ y = w) ∨ (x = w ∧ y = v)) := by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hxv h; exact hyv h
    rw [if_neg h1, if_neg h2]
    have heqv : ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) ↔ ((u = x ∧ w = y) ∨ (u = y ∧ w = x)) := by
      constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    by_cases h3 : (u = x ∧ w = y) ∨ (u = y ∧ w = x)
    · rw [if_pos (heqv.mpr h3), if_pos h3]; omega
    · rw [if_neg (fun h => h3 (heqv.mp h)), if_neg h3]; omega

lemma splitOffList_props {n : ℕ} (M : MGraph n) (G : SimpleGraph (Fin n)) (v : Fin n)
    (ps : List (Fin n × Fin n))
    (hMG : M.Immerses G)
    (hnev : ∀ p ∈ ps, p.1 ≠ v ∧ p.2 ≠ v)
    (hcap : ∀ x : Fin n, x ≠ v → countInPairs x ps ≤ M.mul v x) :
    (splitOffList M v ps).Immerses G ∧
    (∀ x, x ≠ v → (splitOffList M v ps).mul v x = M.mul v x - countInPairs x ps) ∧
    (∀ x y, x ≠ v → y ≠ v → x ≠ y → (splitOffList M v ps).mul x y = M.mul x y + countUnordPairs x y ps) ∧
    (∀ x, x ≠ v → (splitOffList M v ps).deg x = M.deg x - 2 * (ps.filter fun p => p.1 = x ∧ p.2 = x).length) ∧
    (splitOffList M v ps).deg v = M.deg v - 2 * ps.length := by
  induction ps generalizing M with
  | nil =>
    refine ⟨hMG, fun x _ => by simp [splitOffList, countInPairs],
      fun x y _ _ _ => by simp [splitOffList, countUnordPairs],
      fun x _ => by simp [splitOffList], by simp [splitOffList]⟩
  | cons p rest ih =>
    rcases p with ⟨u, w⟩
    have huv : u ≠ v := (hnev (u, w) List.mem_cons_self).1
    have hvw : v ≠ w := (hnev (u, w) List.mem_cons_self).2.symm
    have hu_cap := hcap u huv
    have hw_cap := hcap w hvw.symm
    have h1 : 1 ≤ M.mul u v := by
      rw [M.symm]; simp only [countInPairs, List.map_cons, List.sum_cons, countInPair] at hu_cap
      split_ifs at hu_cap <;> omega
    have h2 : 1 ≤ M.mul v w := by
      simp only [countInPairs, List.map_cons, List.sum_cons, countInPair] at hw_cap
      split_ifs at hw_cap <;> omega
    have h12 : u = w → 2 ≤ M.mul u v := by
      intro huw; subst huw; rw [M.symm]
      simp only [countInPairs, List.map_cons, List.sum_cons, countInPair] at hu_cap
      simp at hu_cap; omega
    let M1 := M.splitOff u v w
    have hM1G : M1.Immerses G := MGraph.immerses_splitOff hMG u v w huv hvw h1 h2 h12
    have hcap1 : ∀ x : Fin n, x ≠ v → countInPairs x rest ≤ M1.mul v x := by
      intro x hxv
      have hx := hcap x hxv
      simp only [countInPairs, List.map_cons, List.sum_cons] at hx ⊢
      rw [mul_splitOff_at_v M u v w x huv hvw hxv]; omega
    obtain ⟨hImm, hmul_v, hmul_off, hdeg_off, hdeg_v⟩ :=
      ih M1 hM1G (fun q hq => hnev q (List.mem_cons_of_mem _ hq)) hcap1
    refine ⟨hImm, ?_, ?_, ?_, ?_⟩
    · intro x hxv
      change (splitOffList M1 v rest).mul v x = _
      rw [hmul_v x hxv, mul_splitOff_at_v M u v w x huv hvw hxv]
      simp only [countInPairs, List.map_cons, List.sum_cons]; omega
    · intro x y hxv hyv hxy
      change (splitOffList M1 v rest).mul x y = _
      rw [hmul_off x y hxv hyv hxy, mul_splitOff_off_v M u v w x y hxv hyv hxy]
      simp only [countUnordPairs, List.map_cons, List.sum_cons]; omega
    · intro x hxv
      change (splitOffList M1 v rest).deg x = _
      rw [hdeg_off x hxv, MGraph.deg_splitOff M u v w huv hvw h1 h2 h12 x, if_neg hxv]
      simp only [List.filter_cons]
      by_cases hloop : u = x ∧ w = x
      · obtain ⟨rfl, rfl⟩ := hloop
        simp only [and_self, ↓reduceIte, decide_true, List.length_cons]; omega
      · have hnot1 : ¬ (x = u ∧ u = w) := by rintro ⟨rfl, rfl⟩; exact hloop ⟨rfl, rfl⟩
        have hnot2 : decide (u = x ∧ w = x) = false := decide_eq_false hloop
        rw [if_neg hnot1, hnot2]; simp
    · change (splitOffList M1 v rest).deg v = _
      rw [hdeg_v, MGraph.deg_splitOff M u v w huv hvw h1 h2 h12 v, if_pos rfl]
      simp only [List.length_cons]; omega

/-- Convert a perfect matching `m` on a graph on `S : Finset (Fin n)` into a list of pairs `(u, w)`
with `u < w` covering every vertex of `S` exactly once. -/
lemma pairs_of_perfect_matching {n : ℕ} (S : Finset (Fin n)) (H : SimpleGraph S)
    (hpm : HasPerfectMatching H) :
    ∃ ps : List (Fin n × Fin n),
      (∀ p ∈ ps, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧
        ∃ (h1 : p.1 ∈ S) (h2 : p.2 ∈ S), H.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩) ∧
      (∀ x : Fin n, countInPairs x ps = if x ∈ S then 1 else 0) ∧
      (∀ x y : Fin n, countUnordPairs x y ps ≤ 1) := by
  obtain ⟨m, hminv, hmadj⟩ := hpm
  let Small : Finset (Fin n) := S.filter fun u => ∃ hu : u ∈ S, u < (m ⟨u, hu⟩).1
  let pairOf : Fin n → Fin n × Fin n := fun u =>
    if hu : u ∈ S then (u, (m ⟨u, hu⟩).1) else (u, u)
  let ps : List (Fin n × Fin n) := Small.toList.map pairOf
  have hmem_ps : ∀ p, p ∈ ps ↔ ∃ (u : Fin n) (hu : u ∈ S), u < (m ⟨u, hu⟩).1 ∧ p = (u, (m ⟨u, hu⟩).1) := by
    intro p
    simp only [ps, List.mem_map, Finset.mem_toList, Small, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, _, hlt⟩, rfl⟩
      exact ⟨u, hu, hlt, by dsimp only [pairOf]; rw [dif_pos hu]⟩
    · rintro ⟨u, hu, hlt, rfl⟩
      exact ⟨u, ⟨hu, hu, hlt⟩, by dsimp only [pairOf]; rw [dif_pos hu]⟩
  have hsum_eq : ∀ f : Fin n × Fin n → ℕ, (ps.map f).sum = ∑ u ∈ Small, f (pairOf u) := fun f => by
    simp only [ps, List.map_map]; exact list_map_toList_sum Small (fun u => f (pairOf u))
  have hcnt : ∀ x : Fin n, countInPairs x ps = if x ∈ S then 1 else 0 := by
    intro x
    unfold countInPairs
    rw [hsum_eq (countInPair x)]
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
      set y := (m ⟨x, hxS⟩).1
      have hyS : y ∈ S := (m ⟨x, hxS⟩).2
      have hxy : x ≠ y := fun h => H.loopless.irrefl ⟨x, hxS⟩ (by
        have ha := hmadj ⟨x, hxS⟩; have heq : m ⟨x, hxS⟩ = ⟨x, hxS⟩ := Subtype.ext h.symm
        rwa [heq] at ha)
      have hmy : (m ⟨y, hyS⟩).1 = x := congrArg Subtype.val (hminv ⟨x, hxS⟩)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hxSm : x ∈ Small := Finset.mem_filter.mpr ⟨hxS, hxS, hlt⟩
        rw [← Finset.add_sum_erase _ _ hxSm]
        have h0 : ∑ u ∈ Small.erase x, countInPair x (pairOf u) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          have hux : u ≠ x := Finset.ne_of_mem_erase hu
          have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
          have hmu_ne : (m ⟨u, huS⟩).1 ≠ x := by
            intro h
            have hmu_eq : m ⟨u, huS⟩ = ⟨x, hxS⟩ := Subtype.ext h
            have hu_eq : (⟨u, huS⟩ : S) = m ⟨x, hxS⟩ := by rw [← hmu_eq, hminv]
            obtain ⟨_, hlt2⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
            have hy_lt : y < x := by
              have h1 : u = y := congrArg Subtype.val hu_eq
              rw [← h]; exact h1 ▸ hlt2
            exact lt_asymm hlt hy_lt
          dsimp only [pairOf, countInPair]; rw [dif_pos huS, if_neg hux, if_neg hmu_ne]; rfl
        rw [h0]; dsimp only [pairOf, countInPair]; rw [dif_pos hxS, if_pos rfl, if_neg hxy.symm]
      · have hySm : y ∈ Small := Finset.mem_filter.mpr ⟨hyS, hyS, by rw [hmy]; exact hgt⟩
        rw [← Finset.add_sum_erase _ _ hySm]
        have h0 : ∑ u ∈ Small.erase y, countInPair x (pairOf u) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          have huy : u ≠ y := Finset.ne_of_mem_erase hu
          have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
          have hux : u ≠ x := by
            rintro rfl
            obtain ⟨_, hlt2⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
            exact lt_asymm hgt hlt2
          have hmu_ne : (m ⟨u, huS⟩).1 ≠ x := by
            intro h
            have hmu_eq : m ⟨u, huS⟩ = ⟨x, hxS⟩ := Subtype.ext h
            have hu_eq : ⟨u, huS⟩ = m ⟨x, hxS⟩ := by rw [← hmu_eq, hminv]
            exact huy (congrArg Subtype.val hu_eq)
          dsimp only [pairOf, countInPair]; rw [dif_pos huS, if_neg hux, if_neg hmu_ne]; rfl
        rw [h0]; dsimp only [pairOf, countInPair]; rw [dif_pos hyS, if_neg hxy.symm, if_pos hmy]
    · rw [if_neg hxS]
      refine Finset.sum_eq_zero fun u hu => ?_
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hux : u ≠ x := fun h => hxS (h ▸ huS)
      have hmx : (m ⟨u, huS⟩).1 ≠ x := fun h => hxS (h ▸ (m ⟨u, huS⟩).2)
      dsimp only [pairOf, countInPair]; rw [dif_pos huS, if_neg hux, if_neg hmx]; rfl
  refine ⟨ps, ?_, hcnt, ?_⟩
  · intro p hp
    obtain ⟨u, hu, hlt, rfl⟩ := (hmem_ps p).mp hp
    exact ⟨hu, (m ⟨u, hu⟩).2, hlt, hu, (m ⟨u, hu⟩).2, hmadj ⟨u, hu⟩⟩
  · intro x y
    unfold countUnordPairs
    rw [hsum_eq (countUnordPair x y)]
    have hle : ∑ u ∈ Small, countUnordPair x y (pairOf u) ≤ ∑ u ∈ Small, countInPair x (pairOf u) :=
      Finset.sum_le_sum fun u _ => by
        dsimp only [countUnordPair, countInPair]
        by_cases h1 : (pairOf u).1 = x <;> by_cases h2 : (pairOf u).2 = x <;>
          by_cases h3 : (pairOf u).1 = y <;> by_cases h4 : (pairOf u).2 = y <;> simp_all
    calc ∑ u ∈ Small, countUnordPair x y (pairOf u)
        ≤ ∑ u ∈ Small, countInPair x (pairOf u) := hle
      _ = countInPairs x ps := (hsum_eq (countInPair x)).symm
      _ = if x ∈ S then 1 else 0 := hcnt x
      _ ≤ 1 := by split_ifs <;> omega

/-- Dvořák–Yepremyan Lemma 12: if `G` on `Fin n` (`n ≥ 1`) has minimum degree `≥ d` (`d ≥ 1`) and
does not immerse `K_t` (`t ≥ 1`), then `G` immerses a simple graph `G₁` supported on a nonempty
subset `X ⊆ Fin n` such that every `v ∈ X` has `d - 1 ≤ gdeg G₁ v ≤ d + t`. -/
lemma lemma_nearreg {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (t d : ℕ)
    (ht : 1 ≤ t) (hd : 1 ≤ d) (hdeg : ∀ v : Fin n, d ≤ gdeg G v)
    (hno : ¬ ImmersesComplete G t) :
    ∃ (X : Finset (Fin n)) (G1 : SimpleGraph (Fin n)), X.Nonempty ∧
      (MGraph.ofSimple G1).Immerses G ∧
      (∀ u v, G1.Adj u v → u ∈ X ∧ v ∈ X) ∧
      (∀ v ∈ X, d - 1 ≤ gdeg G1 v ∧ gdeg G1 v ≤ d + t) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- Pick edge-minimal `G0 ≤ G` with `∀ v, d ≤ gdeg G0 v`.
  have hex0 : ∃ m : ℕ, ∃ G0 : SimpleGraph (Fin n), G0 ≤ G ∧ (∀ v, d ≤ gdeg G0 v) ∧ dirEdges G0 = m :=
    ⟨dirEdges G, G, le_rfl, hdeg, rfl⟩
  obtain ⟨G0, hG0G, hG0_deg, hG0_dir⟩ := Nat.find_spec hex0
  have hG0_min : ∀ G' : SimpleGraph (Fin n), G' ≤ G → (∀ v, d ≤ gdeg G' v) → dirEdges G0 ≤ dirEdges G' :=
    fun G' h1 h2 => by rw [hG0_dir]; exact Nat.find_min' hex0 ⟨G', h1, h2, rfl⟩
  have hG0_edge : ∀ u v : Fin n, G0.Adj u v → gdeg G0 u = d ∨ gdeg G0 v = d := by
    intro u v huv
    by_contra hnot
    push Not at hnot
    have hdu : d + 1 ≤ gdeg G0 u := by have := hG0_deg u; omega
    have hdv : d + 1 ≤ gdeg G0 v := by have := hG0_deg v; omega
    let G' := delEdge G0 u v
    have hG'le : G' ≤ G := fun a b h => hG0G h.1
    have hG'deg : ∀ z, d ≤ gdeg G' z := fun z => by
      rw [gdeg_delEdge G0 huv z]; split_ifs with h
      · rcases h with rfl | rfl <;> omega
      · exact hG0_deg z
    have hlt : dirEdges G' + 2 = dirEdges G0 := dirEdges_delEdge G0 huv
    have hmin := hG0_min G' hG'le hG'deg
    omega
  let S : Finset (Fin n) := univ.filter fun v => d + t + 1 ≤ gdeg G0 v
  let X : Finset (Fin n) := univ \ S
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G0.Adj u v := by
    intro u hu v hv huv
    have hdu : d + t + 1 ≤ gdeg G0 u := (Finset.mem_filter.mp hu).2
    have hdv : d + t + 1 ≤ gdeg G0 v := (Finset.mem_filter.mp hv).2
    rcases hG0_edge u v huv with h | h <;> omega
  have hS_nbr : ∀ u ∈ S, ∀ v : Fin n, G0.Adj u v → v ∈ X ∧ gdeg G0 v = d := by
    intro u hu v huv
    have hdu : d + t + 1 ≤ gdeg G0 u := (Finset.mem_filter.mp hu).2
    have hdv : gdeg G0 v = d := by rcases hG0_edge u v huv with h | h; omega; exact h
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvS => ?_⟩, hdv⟩
    have := (Finset.mem_filter.mp hvS).2; omega
  have hX_ne : X.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty (Fin n)›
    by_cases hv0 : v0 ∈ S
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hG0_deg v0; unfold gdeg at this; omega : 0 < (univ.filter (G0.Adj v0)).card)
      exact ⟨w, (hS_nbr v0 hv0 w (Finset.mem_filter.mp hw).2).1⟩
    · exact ⟨v0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0⟩⟩
  -- Hall's marriage theorem: find injective `g : S → Fin n` with `G0.Adj v.1 (g v)`.
  have hHall : ∀ S' : Finset S, S'.card ≤ (S'.biUnion fun v : S => univ.filter (G0.Adj v.1)).card := by
    intro S'
    let S'V : Finset (Fin n) := S'.image Subtype.val
    let Y : Finset (Fin n) := S'.biUnion fun v : S => univ.filter (G0.Adj v.1)
    have hS'V_card : S'V.card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
    have h1 : (d + t + 1) * S'.card ≤ crossEdges G0 S'V Y := by
      have hsum_ge : (d + t + 1) * S'.card ≤ ∑ v ∈ S'V, gdeg G0 v := by
        calc (d + t + 1) * S'.card = ∑ _v ∈ S'V, (d + t + 1) := by
              rw [Finset.sum_const, hS'V_card, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ S'V, gdeg G0 v := Finset.sum_le_sum fun v hv => by
              obtain ⟨⟨v', hv'⟩, _, rfl⟩ := Finset.mem_image.mp hv
              exact (Finset.mem_filter.mp hv').2
      have hsum_eq : ∑ v ∈ S'V, gdeg G0 v = crossEdges G0 S'V Y := by
        unfold gdeg crossEdges
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨v', hv'S', rfl⟩ := Finset.mem_image.mp hv
        rw [← Finset.card_filter]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y, Finset.mem_biUnion]
        exact ⟨fun hadj => ⟨⟨v', hv'S', hadj⟩, hadj⟩, fun h => h.2⟩
      omega
    have h2 : crossEdges G0 S'V Y ≤ d * Y.card := by
      have hle_sum : crossEdges G0 S'V Y ≤ ∑ y ∈ Y, gdeg G0 y := by
        unfold crossEdges gdeg
        have hswap : ((S'V ×ˢ Y).filter fun p => G0.Adj p.1 p.2).card =
            ((Y ×ˢ S'V).filter fun p => G0.Adj p.1 p.2).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨a, b⟩ h; obtain ⟨hp, ha⟩ := Finset.mem_filter.mp h; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ha.symm⟩
          · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨a, b⟩ h; obtain ⟨hp, ha⟩ := Finset.mem_filter.mp h; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ha.symm⟩, rfl⟩
        rw [hswap, Finset.card_filter, Finset.sum_product]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.card_filter]
        exact Finset.card_le_card fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hsum_le : ∑ y ∈ Y, gdeg G0 y = d * Y.card := by
        calc ∑ y ∈ Y, gdeg G0 y = ∑ _y ∈ Y, d := Finset.sum_congr rfl fun y hy => by
              obtain ⟨v', _, hv'y⟩ := Finset.mem_biUnion.mp hy
              exact (hS_nbr v'.1 v'.2 y (Finset.mem_filter.mp hv'y).2).2
          _ = d * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hmul_le : (d + t + 1) * S'.card ≤ d * Y.card := h1.trans h2
    have h3 : d * S'.card ≤ (d + t + 1) * S'.card := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (h3.trans hmul_le) hd
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun v : S => univ.filter (G0.Adj v.1))).mp hHall
  have hg_adj : ∀ v : S, G0.Adj v.1 (g v) := fun v => (Finset.mem_filter.mp (hg_mem v)).2
  -- Eliminate vertices of `S` one by one along `S.toList`!
  have helim : ∀ (L : List (Fin n)), L.Nodup → (∀ v ∈ L, v ∈ S) →
      ∃ Gc : SimpleGraph (Fin n),
        (MGraph.ofSimple Gc).Immerses G ∧
        (∀ v ∈ S, v ∈ L → ∀ u, ¬ Gc.Adj v u) ∧
        (∀ v ∈ S, v ∉ L → ∀ u, Gc.Adj v u ↔ G0.Adj v u) ∧
        (∀ w ∈ X, gdeg Gc w ≤ gdeg G0 w ∧
          gdeg G0 w - (if ∃ v : S, v.1 ∈ L ∧ g v = w then 1 else 0) ≤ gdeg Gc w) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨G0, MGraph.immerses_of_le (fun u v => by
        dsimp only [MGraph.ofSimple]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hG0G h1) h2
        · omega
        · exact le_rfl) (MGraph.immerses_self G),
        fun _ _ h => absurd h List.not_mem_nil,
        fun _ _ _ _ => Iff.rfl,
        fun w _ => ⟨le_rfl, by simp⟩⟩
    | cons v rest ih =>
      intro hnd hsub
      have hvS : v ∈ S := hsub v List.mem_cons_self
      have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hnd).1
      obtain ⟨Gc, hGc_imm, hGc_iso, hGc_keep, hGc_degX⟩ :=
        ih (List.nodup_cons.mp hnd).2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      -- `v` still has exact `G0`-neighborhood `Nv ⊆ X` in `Gc`!
      let Nv : Finset (Fin n) := univ.filter (Gc.Adj v)
      have hNv_eq : Nv = univ.filter (G0.Adj v) := by
        ext u; simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hGc_keep v hvS hv_not_rest u
      have hNv_sub_X : Nv ⊆ X := fun u hu =>
        (hS_nbr v hvS u (Finset.mem_filter.mp (hNv_eq ▸ hu)).2).1
      have hv_not_Nv : v ∉ Nv := fun h => Gc.loopless.irrefl v (Finset.mem_filter.mp h).2
      have hNv_card : d + t + 1 ≤ Nv.card := by
        rw [hNv_eq]; exact (Finset.mem_filter.mp hvS).2
      let H : SimpleGraph Nv := Gc.induce {u : Fin n | u ∈ Nv}
      -- `H` has no complete multipartite subgraph of minimum degree `≥ t`.
      have hno_multi : ∀ (A : Finset Nv), A.Nonempty → ∀ (G' : SimpleGraph A),
          (∀ a b : A, G'.Adj a b → H.Adj a.1 b.1) →
          (∀ a b c : A, ¬ G'.Adj a b → ¬ G'.Adj b c → ¬ G'.Adj a c) →
          (∀ a : A, t ≤ ((univ : Finset A).filter (G'.Adj a)).card) → False := by
        intro A hAne G' hsub' hmulti' hdeg'
        have : Nonempty A := hAne.to_subtype
        have hKt : ImmersesComplete G' t := imm_complete_multipartite G' t ht hmulti' hdeg'
        let fEmb : G' →g (MGraph.ofSimple Gc).toSimple :=
          { toFun := fun a => a.1.1
            map_rel' := fun {a b} hab => by
              have hGc_ab : Gc.Adj a.1.1 b.1.1 := hsub' a b hab
              change 0 < (MGraph.ofSimple Gc).mul a.1.1 b.1.1
              dsimp only [MGraph.ofSimple]; rw [if_pos hGc_ab]; omega }
        have hf_inj : Function.Injective fEmb := fun a b h => Subtype.ext (Subtype.ext h)
        exact hno (MGraph.immersesComplete_of_immerses hGc_imm (imm_of_hom fEmb hf_inj hKt))
      -- Every vertex in `H` has degree `≤ d < |Nv| - t`, so `Hᶜ` has PM or is hypomatchable!
      have hH_pm_or_hypo : HasPerfectMatching Hᶜ ∨ IsHypomatchable Hᶜ := by
        by_contra hneither
        push Not at hneither
        obtain ⟨W, _, _, hW_pos, hW_lt, _, hW_nondeg, _⟩ :=
          lemma_match H t hno_multi hneither.1 hneither.2
        obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        have hnondeg := hW_nondeg w hwW
        -- Count neighbors + non-neighbors + `{w}` = `Nv.card`:
        have hdeg_H_le : ((univ : Finset Nv).filter (H.Adj w)).card ≤ d := by
          have h1 : ((univ : Finset Nv).filter (H.Adj w)).card ≤ gdeg Gc w.1 := by
            unfold gdeg
            calc ((univ : Finset Nv).filter (H.Adj w)).card
                = (((univ : Finset Nv).filter (H.Adj w)).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ (univ.filter (Gc.Adj w.1)).card := Finset.card_le_card fun x hx => by
                    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
          have h2 := (hGc_degX w.1 (hNv_sub_X w.2)).1
          have hw_G0 : G0.Adj v w.1 := (Finset.mem_filter.mp (by rw [← hNv_eq]; exact w.2)).2
          have h3 := (hS_nbr v hvS w.1 hw_G0).2
          omega
        have hpart : ((univ : Finset Nv).filter (H.Adj w)).card +
            ((univ : Finset Nv).filter (fun u => u ≠ w ∧ ¬ H.Adj w u)).card + 1 = Nv.card := by
          have hdisj : Disjoint ((univ : Finset Nv).filter (H.Adj w))
              ((univ : Finset Nv).filter (fun u => u ≠ w ∧ ¬ H.Adj w u)) :=
            Finset.disjoint_filter.mpr fun u _ h1 h2 => h2.2 h1
          have hunion : ((univ : Finset Nv).filter (H.Adj w)) ∪
              ((univ : Finset Nv).filter (fun u => u ≠ w ∧ ¬ H.Adj w u)) = (univ : Finset Nv).erase w := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases huw : u = w
            · subst huw; simp
            · by_cases ha : H.Adj w u <;> simp [huw, ha]
          have hcard_u := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_coe] at hcard_u
          have hpos : 1 ≤ Nv.card := by omega
          omega
        have hnondeg' : ((univ : Finset Nv).filter (fun u => u ≠ w ∧ ¬ H.Adj w u)).card ≤ W.card := by convert hnondeg
        omega
      -- Choose subset `Sub ⊆ Nv` to pair off (`Sub = Nv` if PM, or `Sub = Nv.erase (g ⟨v, hvS⟩)` if hypomatchable).
      let gv : Fin n := g ⟨v, hvS⟩
      have hgv_Nv : gv ∈ Nv := by rw [hNv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_adj ⟨v, hvS⟩⟩
      have hex_sub : ∃ (Sub : Finset (Fin n)) (ps : List (Fin n × Fin n)),
          (Sub = Nv ∨ Sub = Nv.erase gv) ∧
          (∀ p ∈ ps, p.1 ∈ Sub ∧ p.2 ∈ Sub ∧ p.1 < p.2 ∧ ¬ Gc.Adj p.1 p.2) ∧
          (∀ x : Fin n, countInPairs x ps = if x ∈ Sub then 1 else 0) ∧
          (∀ x y : Fin n, countUnordPairs x y ps ≤ 1) := by
        rcases hH_pm_or_hypo with hpm | hhypo
        · obtain ⟨ps, hps_mem, hps_cnt, hps_unord⟩ := pairs_of_perfect_matching Nv Hᶜ hpm
          refine ⟨Nv, ps, Or.inl rfl, fun p hp => ?_, hps_cnt, hps_unord⟩
          obtain ⟨h1, h2, hlt, h1', h2', hadj⟩ := hps_mem p hp
          exact ⟨h1, h2, hlt, hadj.2⟩
        · have hpm_sub := hhypo ⟨gv, hgv_Nv⟩
          let Sub : Finset (Fin n) := Nv.erase gv
          let Hsub : SimpleGraph Sub := (Gc.induce {u : Fin n | u ∈ Sub})ᶜ
          -- Transport `hpm_sub` from `Hᶜ.induce {x | x ≠ ⟨gv, hgv_Nv⟩}` to `Hsub`!
          let eSub : {x : Nv // x ≠ ⟨gv, hgv_Nv⟩} ≃ Sub :=
            { toFun := fun ⟨x, hx⟩ => ⟨x.1, Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩⟩
              invFun := fun ⟨u, hu⟩ => ⟨⟨u, Finset.mem_of_mem_erase hu⟩, fun h => Finset.ne_of_mem_erase hu (congrArg Subtype.val h)⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          have hpm_Hsub : HasPerfectMatching Hsub := by
            obtain ⟨m, hminv, hmadj⟩ := hpm_sub
            refine ⟨fun x => eSub (m (eSub.symm x)), fun x => by simp [hminv], fun x => ?_⟩
            have ha := hmadj (eSub.symm x)
            refine ⟨fun h => ha.1 (congrArg Subtype.val (eSub.injective (by simpa using h))), fun hadj => ha.2 hadj⟩
          obtain ⟨ps, hps_mem, hps_cnt, hps_unord⟩ := pairs_of_perfect_matching Sub Hsub hpm_Hsub
          refine ⟨Sub, ps, Or.inr rfl, fun p hp => ?_, hps_cnt, hps_unord⟩
          obtain ⟨h1, h2, hlt, h1', h2', hadj⟩ := hps_mem p hp
          exact ⟨h1, h2, hlt, hadj.2⟩
      obtain ⟨Sub, ps, hSub_eq, hps_mem, hps_cnt, hps_unord⟩ := hex_sub
      have hSub_sub_Nv : Sub ⊆ Nv := by rcases hSub_eq with rfl | rfl; exact Finset.Subset.refl _; exact Finset.erase_subset _ _
      -- Split off `ps` at `v` in `MGraph.ofSimple Gc`!
      let M0 := MGraph.ofSimple Gc
      have hnev : ∀ p ∈ ps, p.1 ≠ v ∧ p.2 ≠ v := fun p hp =>
        ⟨fun h => hv_not_Nv (h ▸ hSub_sub_Nv (hps_mem p hp).1),
         fun h => hv_not_Nv (h ▸ hSub_sub_Nv (hps_mem p hp).2.1)⟩
      have hcap : ∀ x : Fin n, x ≠ v → countInPairs x ps ≤ M0.mul v x := by
        intro x _
        rw [hps_cnt x]; dsimp only [M0, MGraph.ofSimple]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Finset.mem_filter.mp (hSub_sub_Nv h1)).2 h2
        · omega
        · exact le_rfl
      obtain ⟨hM1_imm, hM1_v, hM1_off, hM1_deg_off, _⟩ := splitOffList_props M0 G v ps hGc_imm hnev hcap
      let M1 := splitOffList M0 v ps
      -- Define `Gc' : SimpleGraph (Fin n)` by dropping any remaining edge incident to `v` (`v — gv` if hypomatchable)!
      let Gc' : SimpleGraph (Fin n) :=
        { Adj := fun a b => a ≠ v ∧ b ≠ v ∧ 0 < M1.mul a b
          symm := ⟨fun a b ⟨h1, h2, h3⟩ => ⟨h2, h1, by rw [M1.symm]; exact h3⟩⟩
          loopless := ⟨fun a ⟨_, _, h⟩ => by rw [M1.loopless] at h; omega⟩ }
      have hM1_le1 : ∀ a b, a ≠ v → b ≠ v → M1.mul a b ≤ 1 := by
        intro a b hav hbv
        by_cases hab : a = b
        · subst hab; rw [M1.loopless]; omega
        · rw [hM1_off a b hav hbv hab]
          by_cases hadj : Gc.Adj a b
          · have h0 : countUnordPairs a b ps = 0 := by
              unfold countUnordPairs
              rw [List.sum_eq_zero_iff]
              intro c hc
              rw [List.mem_map] at hc
              obtain ⟨p, hp, rfl⟩ := hc
              dsimp only [countUnordPair]
              rw [if_neg]
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact (hps_mem p hp).2.2.2 hadj
              · exact (hps_mem p hp).2.2.2 hadj.symm
            dsimp only [M0, MGraph.ofSimple]; rw [if_pos hadj, h0]
          · dsimp only [M0, MGraph.ofSimple]; rw [if_neg hadj]
            have := hps_unord a b; omega
      have hGc'_imm : (MGraph.ofSimple Gc').Immerses G := by
        refine MGraph.immerses_of_le ?_ hM1_imm
        intro a b; dsimp only [MGraph.ofSimple, Gc']
        split_ifs with h
        · exact h.2.2
        · omega
      -- Compute `M1.mul a b` vs `Gc'.Adj a b`: for `a ≠ v, b ≠ v`, `M1.mul a b = if Gc'.Adj a b then 1 else 0`!
      have hGc'_deg_off : ∀ x : Fin n, x ≠ v → gdeg Gc' x = M1.deg x - M1.mul x v := by
        intro x hxv
        unfold gdeg MGraph.deg
        rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hnotv : ¬ Gc'.Adj x v := fun h => h.2.1 rfl
        rw [if_neg hnotv, zero_add, Nat.add_sub_cancel_left]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyv : y ≠ v := Finset.ne_of_mem_erase hy
        have hle := hM1_le1 x y hxv hyv
        by_cases h : Gc'.Adj x y
        · rw [if_pos h]; have hpos : 0 < M1.mul x y := h.2.2; omega
        · rw [if_neg h]; have : ¬ (0 < M1.mul x y) := fun hpos => h ⟨hxv, hyv, hpos⟩; omega
      have hno_loops : ∀ x, (ps.filter fun p => p.1 = x ∧ p.2 = x).length = 0 := by
        intro x; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp h; simp only [decide_eq_true_eq] at h
        have hlt := (hps_mem p hp).2.2.1
        rw [h.1, h.2] at hlt; exact lt_irrefl _ hlt
      refine ⟨Gc', hGc'_imm, ?_, ?_, ?_⟩
      · intro u huS huL x
        rcases List.mem_cons.mp huL with rfl | hrest
        · exact fun h => h.1 rfl
        · intro h
          have huv : u ≠ v := fun heq => hv_not_rest (heq ▸ hrest)
          have hxv : x ≠ v := h.2.1
          by_cases hux : u = x
          · subst hux; exact Gc'.loopless.irrefl u h
          · have hmul_pos := h.2.2
            rw [hM1_off u x huv hxv hux] at hmul_pos
            have h0 : countUnordPairs u x ps = 0 := by
              unfold countUnordPairs; rw [List.sum_eq_zero_iff]
              intro c hc; rw [List.mem_map] at hc; obtain ⟨p, hp, rfl⟩ := hc
              dsimp only [countUnordPair]; rw [if_neg]
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
              · exact (Finset.mem_sdiff.mp (hNv_sub_X (hSub_sub_Nv (hps_mem p hp).1))).2 huS
              · exact (Finset.mem_sdiff.mp (hNv_sub_X (hSub_sub_Nv (hps_mem p hp).2.1))).2 huS
            rw [h0] at hmul_pos
            dsimp only [M0, MGraph.ofSimple] at hmul_pos
            split_ifs at hmul_pos with hadj
            · exact hGc_iso u huS hrest x hadj
            · omega
      · intro u huS huNotL x
        have huv : u ≠ v := fun h => huNotL (h ▸ List.mem_cons_self)
        have huNotRest : u ∉ rest := fun h => huNotL (List.mem_cons_of_mem _ h)
        by_cases hxv : x = v
        · subst x
          exact ⟨fun h => absurd rfl h.2.1, fun hadj => absurd hadj (hS_indep u huS v hvS)⟩
        · by_cases hux : u = x
          · subst hux; exact ⟨fun h => absurd h (Gc'.loopless.irrefl _), fun h => absurd h (G0.loopless.irrefl _)⟩
          · have h0 : countUnordPairs u x ps = 0 := by
              unfold countUnordPairs; rw [List.sum_eq_zero_iff]
              intro c hc; rw [List.mem_map] at hc; obtain ⟨p, hp, rfl⟩ := hc
              dsimp only [countUnordPair]; rw [if_neg]
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
              · exact (Finset.mem_sdiff.mp (hNv_sub_X (hSub_sub_Nv (hps_mem p hp).1))).2 huS
              · exact (Finset.mem_sdiff.mp (hNv_sub_X (hSub_sub_Nv (hps_mem p hp).2.1))).2 huS
            dsimp only [Gc']
            rw [hM1_off u x huv hxv hux, h0, add_zero]
            dsimp only [M0, MGraph.ofSimple]
            rw [← hGc_keep u huS huNotRest x]
            by_cases hadj : Gc.Adj u x <;> simp [huv, hxv, hadj]
      · intro w hwX
        have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hwX).2 (h ▸ hvS)
        have hdeg_M1 : M1.deg w = gdeg Gc w := by
          rw [hM1_deg_off w hwv, hno_loops w, mul_zero, Nat.sub_zero]
          exact MGraph.deg_ofSimple Gc w
        have hrem_wv : M1.mul w v = (if w ∈ Nv then 1 else 0) - (if w ∈ Sub then 1 else 0) := by
          rw [M1.symm, hM1_v w hwv, hps_cnt w]
          dsimp only [M0, MGraph.ofSimple]
          have : Gc.Adj v w ↔ w ∈ Nv := by simp [Nv]
          by_cases hwNv : w ∈ Nv
          · rw [if_pos (this.mpr hwNv), if_pos hwNv]
          · rw [if_neg (fun h => hwNv (this.mp h)), if_neg hwNv]
        have hdeg_Gc' : gdeg Gc' w = gdeg Gc w - ((if w ∈ Nv then 1 else 0) - (if w ∈ Sub then 1 else 0)) := by
          rw [hGc'_deg_off w hwv, hdeg_M1, hrem_wv]
        obtain ⟨hGc_le, hGc_ge⟩ := hGc_degX w hwX
        refine ⟨by omega, ?_⟩
        by_cases hdrop : w ∈ Nv ∧ w ∉ Sub
        · -- Then `Sub = Nv.erase gv` and `w = gv = g ⟨v, hvS⟩`!
          have hwgv : w = gv := by
            rcases hSub_eq with rfl | rfl
            · exact absurd hdrop.1 hdrop.2
            · by_contra hne
              exact hdrop.2 (Finset.mem_erase.mpr ⟨hne, hdrop.1⟩)
          have hnot_rest_hit : ¬ (∃ u : S, u.1 ∈ rest ∧ g u = w) := by
            rintro ⟨u, huRest, hgu⟩
            have heq_u : u = ⟨v, hvS⟩ := hg_inj (hgu.trans hwgv)
            have hu_val : u.1 = v := congrArg Subtype.val heq_u
            exact hv_not_rest (hu_val ▸ huRest)
          have hcons_hit : ∃ u : S, u.1 ∈ v :: rest ∧ g u = w := ⟨⟨v, hvS⟩, List.mem_cons_self, hwgv.symm⟩
          rw [if_neg hnot_rest_hit] at hGc_ge
          rw [if_pos hcons_hit]
          rw [if_pos hdrop.1, if_neg hdrop.2] at hdeg_Gc'
          omega
        · have h0 : (if w ∈ Nv then 1 else 0) - (if w ∈ Sub then 1 else 0) = 0 := by
            by_cases h1 : w ∈ Nv <;> by_cases h2 : w ∈ Sub
            · simp [h1, h2]
            · exact absurd ⟨h1, h2⟩ hdrop
            · exact absurd (hSub_sub_Nv h2) h1
            · simp [h1, h2]
          rw [h0, Nat.sub_zero] at hdeg_Gc'
          have himp : (∃ u : S, u.1 ∈ rest ∧ g u = w) → (∃ u : S, u.1 ∈ v :: rest ∧ g u = w) :=
            fun ⟨u, hu1, hu2⟩ => ⟨u, List.mem_cons_of_mem _ hu1, hu2⟩
          by_cases h1 : ∃ u : S, u.1 ∈ rest ∧ g u = w
          · rw [if_pos h1] at hGc_ge; rw [if_pos (himp h1)]; omega
          · rw [if_neg h1] at hGc_ge; split_ifs <;> omega
  obtain ⟨G1, hG1_imm, hG1_iso, _, hG1_degX⟩ :=
    helim S.toList (Finset.nodup_toList S) (fun v hv => Finset.mem_toList.mp hv)
  refine ⟨X, G1, hX_ne, hG1_imm, ?_, ?_⟩
  · intro u v huv
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huS =>
        hG1_iso u huS (Finset.mem_toList.mpr huS) v huv⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvS =>
        hG1_iso v hvS (Finset.mem_toList.mpr hvS) u huv.symm⟩⟩
  · intro w hwX
    obtain ⟨hle, hge⟩ := hG1_degX w hwX
    have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hwX).2
    have hG0_le : gdeg G0 w ≤ d + t := by
      have : ¬ (d + t + 1 ≤ gdeg G0 w) := fun h => hw_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hG0_ge : d ≤ gdeg G0 w := hG0_deg w
    split_ifs at hge <;> omega

/-- Handshaking parity: `dirEdges G` is always even. -/
lemma dirEdges_even {V : Type} [Fintype V] (G : SimpleGraph V) : dirEdges G % 2 = 0 := by
  -- Use `Finset.card_filter` on `Fin (Fintype.card V)` or pair `(u, v)` with `(v, u)` using `Fintype.equivFin`!
  let e := Fintype.equivFin V
  let E := (univ ×ˢ univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2
  let E1 := E.filter fun p => e p.1 < e p.2
  let E2 := E.filter fun p => e p.2 < e p.1
  have hdisj : Disjoint E1 E2 := Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
  have hunion : E = E1 ∪ E2 := by
    ext ⟨a, b⟩
    simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have hne : e a ≠ e b := fun heq => G.loopless.irrefl a (e.injective heq ▸ (Finset.mem_filter.mp h).2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcard_eq : E1.card = E2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      obtain ⟨hE, hlt⟩ := Finset.mem_filter.mp h
      obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hE
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, hlt⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ h
      obtain ⟨hE, hlt⟩ := Finset.mem_filter.mp h
      obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hE
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj.symm⟩, hlt⟩, rfl⟩
  change E.card % 2 = 0
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]; omega

/-- Dvořák–Yepremyan Lemma 13 (specialized to `d = 10 * t`, `t ≥ 8`):
If `G` on `Fin n` (`n ≥ 1`) has minimum degree `≥ 11 * t + 7` and does not immerse `K_t`, then
there exists a `10 * t`-deficient Eulerian simple graph `G'` on `Fin m` (`m ≥ 1`) not immersing `K_t`. -/
lemma lemma_eul {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (t : ℕ) (ht : 8 ≤ t)
    (hdeg : ∀ v : Fin n, 11 * t + 7 ≤ gdeg G v) (hno : ¬ ImmersesComplete G t) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)), 1 ≤ m ∧ ¬ ImmersesComplete G' t ∧
      (∀ v : Fin m, gdeg G' v % 2 = 0) ∧
      (∑ v : Fin m, (10 * t - gdeg G' v)) < 10 * t := by
  obtain ⟨X1, G1, hX1_ne, hG1_imm, hG1_supp, hG1_deg⟩ :=
    lemma_nearreg hn G t (11 * t + 7) (by omega) (by omega) hdeg hno
  have : Nonempty X1 := hX1_ne.to_subtype
  let G1X : SimpleGraph X1 := G1.induce {v : Fin n | v ∈ X1}
  have hG1X_deg : ∀ v : X1, 11 * t + 6 ≤ gdeg G1X v ∧ gdeg G1X v ≤ 12 * t + 7 := by
    intro v
    have heq : gdeg G1X v = gdeg G1 v.1 := by
      unfold gdeg
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u1 _ u2 _ h; exact Subtype.ext h
      · intro u hu
        have hadj : G1.Adj v.1 u := (Finset.mem_filter.mp hu).2
        exact ⟨⟨u, (hG1_supp v.1 u hadj).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [heq]; have := hG1_deg v.1 v.2; omega
  obtain ⟨X, hX_ne, hX_cut, hX_conn⟩ := lemma_connsg G1X (10 * t) (by omega) (by omega)
  have : Nonempty X := hX_ne.to_subtype
  let G2 : SimpleGraph X := G1X.induce {v : X1 | v ∈ X}
  -- `G2` is connected because every proper nonempty cut of `X` has `≥ 5 * t > 0` edges!
  have hG2_conn : G2.Connected :=
    { preconnected := fun a b => by
        by_contra hnot
        let C : Finset X1 := X.filter fun u => ∃ hu : u ∈ X, G2.Reachable a ⟨u, hu⟩
        have hC_ne : C.Nonempty := ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, Reachable.refl _⟩⟩
        have hC_ssub : C ⊂ X := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
          have hbC : b.1 ∈ C := by rw [hEq]; exact b.2
          obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hbC
          exact hnot hr
        have hge := hX_conn C hC_ne hC_ssub
        have hzero : crossEdges G1X C (X \ C) = 0 := by
          unfold crossEdges; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨u, w⟩ hp hadj
          obtain ⟨huC, hwXC⟩ := Finset.mem_product.mp hp
          obtain ⟨huX, _, hru⟩ := Finset.mem_filter.mp huC
          obtain ⟨hwX, hwNotC⟩ := Finset.mem_sdiff.mp hwXC
          exact hwNotC (Finset.mem_filter.mpr ⟨hwX, hwX, hru.trans (Adj.reachable (show G2.Adj ⟨u, huX⟩ ⟨w, hwX⟩ from hadj))⟩)
        have hge' : 10 * t / 2 ≤ crossEdges G1X C (X \ C) := by convert hge
        have hdiv : 10 * t / 2 = 5 * t := by omega
        rw [hzero, hdiv] at hge'; omega
      nonempty := hX_ne.to_subtype }
  -- Verify Win's condition for `k = 5` on `G2`!
  have hG2_win : ∀ S : Finset X, S.Nonempty → compCountP3 G2 S ≤ (5 - 2) * S.card + 2 := by
    intro S hS_ne
    let G2S := G2.induce {v : X | v ∉ S}
    let Vc : G2S.ConnectedComponent → Finset X1 := fun c =>
      X.filter fun u => ∃ (hu : u ∈ X) (huS : (⟨u, hu⟩ : X) ∉ S), G2S.connectedComponentMk ⟨⟨u, hu⟩, huS⟩ = c
    have hVc_sub : ∀ c, Vc c ⊆ X := fun _ => Finset.filter_subset _ _
    have hVc_ne : ∀ c, (Vc c).Nonempty := fun c => by
      obtain ⟨⟨⟨u, hu⟩, huS⟩, heq⟩ := c.exists_rep
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu, huS, heq⟩⟩
    have hVc_ssub : ∀ c, Vc c ⊂ X := fun c => by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hVc_sub c, fun hEq => ?_⟩
      obtain ⟨s0, hs0⟩ := hS_ne
      have hs0C : s0.1 ∈ Vc c := by rw [hEq]; exact s0.2
      obtain ⟨_, _, hs0_notS, _⟩ := Finset.mem_filter.mp hs0C
      exact hs0_notS hs0
    have hVc_disj : ∀ c1 c2, c1 ≠ c2 → Disjoint (Vc c1) (Vc c2) := by
      intro c1 c2 hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨_, _, _, h1⟩ := Finset.mem_filter.mp hu1
      obtain ⟨_, _, _, h2⟩ := Finset.mem_filter.mp hu2
      exact hne (h1.symm.trans h2)
    let SX : Finset X1 := S.image Subtype.val
    have hVc_edge_to_S : ∀ c, 5 * t ≤ crossEdges G1X (Vc c) SX := by
      intro c
      have hge := hX_conn (Vc c) (hVc_ne c) (hVc_ssub c)
      have hsub_e : ((Vc c ×ˢ (X \ Vc c)).filter fun p => G1X.Adj p.1 p.2) ⊆
          ((Vc c ×ˢ SX).filter fun p => G1X.Adj p.1 p.2) := by
        rintro ⟨u, w⟩ hp
        obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨huC, hwXC⟩ := Finset.mem_product.mp hpr
        obtain ⟨huX, _, huS, hcu⟩ := Finset.mem_filter.mp huC
        obtain ⟨hwX, hwNotC⟩ := Finset.mem_sdiff.mp hwXC
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huC, ?_⟩, hadj⟩
        by_contra hwNotS
        have hwS' : (⟨w, hwX⟩ : X) ∉ S := fun h => hwNotS (Finset.mem_image.mpr ⟨⟨w, hwX⟩, h, rfl⟩)
        have hreach : G2S.Reachable ⟨⟨u, huX⟩, huS⟩ ⟨⟨w, hwX⟩, hwS'⟩ :=
          Adj.reachable (show G2S.Adj ⟨⟨u, huX⟩, huS⟩ ⟨⟨w, hwX⟩, hwS'⟩ from hadj)
        exact hwNotC (Finset.mem_filter.mpr ⟨hwX, hwX, hwS', (ConnectedComponent.eq.mpr hreach.symm).trans hcu⟩)
      have hcard := Finset.card_le_card hsub_e
      have hge' : 10 * t / 2 ≤ crossEdges G1X (Vc c) (X \ Vc c) := by convert hge
      have hdiv : 10 * t / 2 = 5 * t := by omega
      rw [hdiv] at hge'
      exact hge'.trans hcard
    -- Sum `crossEdges G1X (Vc c) SX` over all components `c` of `G2S`:
    have hsum_lo : compCountP3 G2 S * (5 * t) ≤ ∑ c : G2S.ConnectedComponent, crossEdges G1X (Vc c) SX := by
      have hcc : compCountP3 G2 S = (univ : Finset G2S.ConnectedComponent).card := by
        unfold compCountP3; rw [Finset.card_univ, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      rw [hcc]
      calc (univ : Finset G2S.ConnectedComponent).card * (5 * t)
          = ∑ _c : G2S.ConnectedComponent, (5 * t) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c : G2S.ConnectedComponent, crossEdges G1X (Vc c) SX := Finset.sum_le_sum fun c _ => hVc_edge_to_S c
    have hsum_hi : ∑ c : G2S.ConnectedComponent, crossEdges G1X (Vc c) SX ≤ S.card * (12 * t + 7) := by
      have h1 : ∑ c : G2S.ConnectedComponent, crossEdges G1X (Vc c) SX ≤ crossEdges G1X X SX := by
        unfold crossEdges
        have hpw : ((univ : Finset G2S.ConnectedComponent) : Set G2S.ConnectedComponent).PairwiseDisjoint
            (fun c => (Vc c ×ˢ SX).filter fun p => G1X.Adj p.1 p.2) := by
          intro c1 _ c2 _ hne
          exact Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl (hVc_disj c1 c2 hne)))
        calc ∑ c : G2S.ConnectedComponent, ((Vc c ×ˢ SX).filter fun p => G1X.Adj p.1 p.2).card
            = ((univ : Finset G2S.ConnectedComponent).biUnion fun c => (Vc c ×ˢ SX).filter fun p => G1X.Adj p.1 p.2).card :=
                (Finset.card_biUnion hpw).symm
          _ ≤ ((X ×ˢ SX).filter fun p => G1X.Adj p.1 p.2).card :=
                Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ p hp =>
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hVc_sub c (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
                    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩, (Finset.mem_filter.mp hp).2⟩)
      have h2 : crossEdges G1X X SX ≤ ∑ s ∈ SX, gdeg G1X s := by
        unfold crossEdges gdeg
        have hswap : ((X ×ˢ SX).filter fun p => G1X.Adj p.1 p.2).card =
            ((SX ×ˢ X).filter fun p => G1X.Adj p.1 p.2).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨a, b⟩ h; obtain ⟨hp, ha⟩ := Finset.mem_filter.mp h; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ha.symm⟩
          · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨a, b⟩ h; obtain ⟨hp, ha⟩ := Finset.mem_filter.mp h; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ha.symm⟩, rfl⟩
        calc ((X ×ˢ SX).filter fun p => G1X.Adj p.1 p.2).card
            = ((SX ×ˢ X).filter fun p => G1X.Adj p.1 p.2).card := hswap
          _ = ∑ s ∈ SX, (X.filter fun x => G1X.Adj s x).card := by
                rw [Finset.card_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun s _ => (Finset.card_filter _ _).symm
          _ ≤ ∑ s ∈ SX, (univ.filter (G1X.Adj s)).card := Finset.sum_le_sum fun s _ =>
                Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have h3 : ∑ s ∈ SX, gdeg G1X s ≤ S.card * (12 * t + 7) := by
        calc ∑ s ∈ SX, gdeg G1X s ≤ ∑ _s ∈ SX, (12 * t + 7) := Finset.sum_le_sum fun s _ => (hG1X_deg s).2
          _ = SX.card * (12 * t + 7) := by rw [Finset.sum_const, smul_eq_mul]
          _ = S.card * (12 * t + 7) := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    have hmul : compCountP3 G2 S * (5 * t) ≤ S.card * (12 * t + 7) := hsum_lo.trans hsum_hi
    have h15 : S.card * (12 * t + 7) ≤ (3 * S.card) * (5 * t) := by
      have : 12 * t + 7 ≤ 15 * t := by omega
      calc S.card * (12 * t + 7) ≤ S.card * (15 * t) := Nat.mul_le_mul_left _ this
        _ = (3 * S.card) * (5 * t) := by ring
    have hle3 : compCountP3 G2 S ≤ 3 * S.card := Nat.le_of_mul_le_mul_right (hmul.trans h15) (by omega)
    omega
  -- Apply Win's theorem (`k = 5`) and the Tree Parity Lemma to `G2`!
  obtain ⟨T, hTG2, hT_tree, hT_deg⟩ := win_spanning_tree G2 hG2_conn 5 (by omega) hG2_win
  let f : X → Bool := fun v => decide (gdeg G2 v % 2 = 1)
  have hf_even : (univ.filter fun v : X => f v = true).card % 2 = 0 := by
    have hsum_even : (∑ v : X, gdeg G2 v) % 2 = 0 := by rw [← dirEdges_eq_sum_gdeg]; exact dirEdges_even G2
    have hmod : (∑ v : X, gdeg G2 v) % 2 = (∑ v : X, gdeg G2 v % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    have hcnt : ∑ v : X, gdeg G2 v % 2 = (univ.filter fun v : X => f v = true).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [f]
      by_cases h : gdeg G2 v % 2 = 1
      · simp [h]
      · simp [h]; omega
    omega
  obtain ⟨T', hT'T, hT'_par⟩ := lemma_parity T hT_tree f hf_even
  let G2eul : SimpleGraph X := G2 \ T'
  -- Transport `G2eul` to `Fin m` (`m = Fintype.card X ≥ 1`).
  let m := Fintype.card X
  let eX : Fin m ≃ X := (Fintype.equivFin X).symm
  let G' : SimpleGraph (Fin m) :=
    { Adj := fun i j => G2eul.Adj (eX i) (eX j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G2eul.loopless.irrefl (eX i) h⟩ }
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr hX_ne.to_subtype
  have hG'_no : ¬ ImmersesComplete G' t := by
    intro hKt
    let fEmb : G' →g (MGraph.ofSimple G1).toSimple :=
      { toFun := fun i => (eX i).1.1
        map_rel' := fun {i j} hij => by
          have h1 : G1.Adj (eX i).1.1 (eX j).1.1 := hij.1
          change 0 < (MGraph.ofSimple G1).mul (eX i).1.1 (eX j).1.1
          dsimp only [MGraph.ofSimple]; rw [if_pos h1]; omega }
    have hf_inj : Function.Injective fEmb := fun i j h => eX.injective (Subtype.ext (Subtype.ext h))
    exact hno (MGraph.immersesComplete_of_immerses hG1_imm (imm_of_hom fEmb hf_inj hKt))
  have hdeg_eul : ∀ v : X, gdeg G2eul v = gdeg G2 v - gdeg T' v ∧ gdeg T' v ≤ gdeg G2 v :=
    fun v => gdeg_sub_graph G2 T' (hT'T.trans hTG2) v
  have hdeg_G' : ∀ i : Fin m, gdeg G' i = gdeg G2eul (eX i) :=
    fun i => gdeg_eq_of_equiv G' G2eul eX (fun _ _ => Iff.rfl) i
  have hT'_le5 : ∀ v : X, gdeg T' v ≤ 5 := fun v =>
    (Finset.card_le_card fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'T (Finset.mem_filter.mp hu).2⟩).trans (hT_deg v)
  refine ⟨m, G', hm_pos, hG'_no, ?_, ?_⟩
  · intro i
    rw [hdeg_G' i]
    obtain ⟨heq, hle⟩ := hdeg_eul (eX i)
    have hpar := hT'_par (eX i)
    dsimp only [f] at hpar
    rw [heq]
    by_cases hodd : gdeg G2 (eX i) % 2 = 1 <;> simp [hodd] at hpar <;> omega
  · -- `∑ i, (10 * t - gdeg G' i) ≤ cutSize G1X X < 10 * t`!
    have hsum_X : ∑ i : Fin m, (10 * t - gdeg G' i) = ∑ v : X, (10 * t - gdeg G2eul v) := by
      refine Fintype.sum_equiv eX _ _ (fun i => by rw [hdeg_G' i])
    rw [hsum_X]
    have hcut_eq : cutSize G1X X = ∑ v : X, ((univ \ X).filter (G1X.Adj v.1)).card := by
      unfold cutSize
      rw [Finset.card_filter, Finset.sum_product]
      trans (∑ x ∈ X, ((univ \ X).filter (G1X.Adj x)).card)
      · refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        rw [Finset.card_filter]
        refine Finset.sum_congr (by ext y; simp) (fun _ _ => rfl)
      · exact (Finset.sum_attach X (fun x => ((univ \ X).filter (G1X.Adj x)).card)).symm
    have hdeg_split : ∀ v : X, gdeg G1X v.1 = gdeg G2 v + ((univ \ X).filter (G1X.Adj v.1)).card := by
      intro v
      have h1 : gdeg G2 v = (X.filter (G1X.Adj v.1)).card := by
        unfold gdeg
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
        · intro u1 _ u2 _ h; exact Subtype.ext h
        · intro u hu; exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
      rw [h1]
      unfold gdeg
      have hdisj : Disjoint (X.filter (G1X.Adj v.1)) ((univ \ X).filter (G1X.Adj v.1)) :=
        Finset.disjoint_filter_filter Finset.sdiff_disjoint.symm
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hle_cut : ∑ v : X, (10 * t - gdeg G2eul v) ≤ cutSize G1X X := by
      rw [hcut_eq]
      refine Finset.sum_le_sum fun v _ => ?_
      have h1 := (hG1X_deg v).1
      have h2 := hdeg_split v
      have h3 := (hdeg_eul v).1
      have h4 := hT'_le5 v
      omega
    omega

/-- Dvořák–Yepremyan Lemma 15: every `d`-deficient simple graph on `Fin m` (`m ≥ 1`) has a vertex
of degree at least `d`. -/
lemma lemma_exstart {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin m)) (d : ℕ)
    (hdef : (∑ v : Fin m, (d - gdeg G v)) < d) :
    ∃ z : Fin m, d ≤ gdeg G z := by
  by_contra hnot
  push Not at hnot
  by_cases hmd : d ≤ m
  · have hge : m ≤ ∑ v : Fin m, (d - gdeg G v) := by
      calc m = ∑ _v : Fin m, 1 := by simp
        _ ≤ ∑ v : Fin m, (d - gdeg G v) := Finset.sum_le_sum fun v _ => by have := hnot v; omega
    omega
  · have hge : m * (d + 1 - m) ≤ ∑ v : Fin m, (d - gdeg G v) := by
      calc m * (d + 1 - m) = ∑ _v : Fin m, (d + 1 - m) := by simp
        _ ≤ ∑ v : Fin m, (d - gdeg G v) := Finset.sum_le_sum fun v _ => by
            have hlt : gdeg G v ≤ m - 1 := by
              have hsub : (univ.filter (G.Adj v)) ⊆ (univ : Finset (Fin m)).erase v := fun u hu =>
                Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.ne.symm, Finset.mem_univ _⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
              exact hc
            omega
    have hprod : d ≤ m * (d + 1 - m) := by
      have h1 : (m - 1) * (d - m) ≥ 0 := Nat.zero_le _
      have h2 : m * (d + 1 - m) = d + (m - 1) * (d - m) := by
        zify [show m ≤ d + 1 by omega, show 1 ≤ m by omega, show m ≤ d by omega]; ring
      omega
    omega

/-! ### Part 4B: Clone-Graph Lemma (`lem_hypo_inside`), Main Minimum-Degree Theorem (`lemma_mainmindeg`), and `H2` -/

/-- Auxiliary simple clone graph `H` on `X ⊕ R` from Gauthier–Le–Wollan Lemma 3.1. -/
def cloneGraph {n : ℕ} (M : MGraph n) (X R : Finset (Fin n)) (_hRX : R ⊆ X) :
    SimpleGraph (X ⊕ R) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => 0 < M.mul u.1 v.1
    | Sum.inr u, Sum.inr v => u ≠ v
    | Sum.inl v, Sum.inr u => v.1 ∈ R ∨ 0 < M.mul v.1 u.1
    | Sum.inr u, Sum.inl v => v.1 ∈ R ∨ 0 < M.mul u.1 v.1
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> dsimp only at h ⊢
    · rwa [M.symm]
    · rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (by rwa [M.symm])
    · rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (by rwa [M.symm])
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a <;> dsimp only at h
    · rw [M.loopless] at h; omega
    · exact h rfl⟩

/-- Project a vertex of `X ⊕ R` back to `Fin n`. -/
def projClone {n : ℕ} {X R : Finset (Fin n)} : X ⊕ R → Fin n
  | Sum.inl u => u.1
  | Sum.inr u => u.1

/-- Partition a finset by a `Bool`-valued predicate. -/
lemma card_filter_bool_add {α : Type} (s : Finset α) (f : α → Bool) :
    (s.filter fun x => f x = true).card + (s.filter fun x => (!f x) = true).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  cases f x <;> simp

/-- Gauthier–Le–Wollan Lemma 3.1 (strengthened with `1 ≤ W.card` under `3 * t + 3 * R.card ≤ X.card`):
If `M[X]` is simple and does not immerse `K_t`, `R ⊆ X` with `3 * t + 3 * R.card ≤ X.card`, and
the complement of `cloneGraph M X R hRX` neither has a perfect matching nor is hypomatchable, then
there exists `W ⊆ X` with `1 ≤ W.card ≤ t - 1` and every `v ∈ W` having at most `W.card + R.card`
non-neighbors in `X`. -/
lemma lem_hypo_inside {n t : ℕ} (ht : 1 ≤ t) (M : MGraph n)
    (X R : Finset (Fin n)) (hRX : R ⊆ X)
    (hcard : 3 * t + 3 * R.card ≤ X.card)
    (hno_Kt : ¬ ImmersesComplete (M.toSimple.induce {v : Fin n | v ∈ X}) t)
    (hno_pm : ¬ HasPerfectMatching (cloneGraph M X R hRX)ᶜ)
    (hno_hypo : ¬ IsHypomatchable (cloneGraph M X R hRX)ᶜ) :
    ∃ W : Finset (Fin n), W ⊆ X ∧ 1 ≤ W.card ∧ W.card ≤ t - 1 ∧
      ∀ v ∈ W, (X.filter fun u => u ≠ v ∧ M.mul v u = 0).card ≤ W.card + R.card := by
  let H := cloneGraph M X R hRX
  let GX := M.toSimple.induce {v : Fin n | v ∈ X}
  -- `H` has no nonempty complete multipartite subgraph of min degree `≥ t + R.card`.
  have hno_multi : ∀ (A : Finset (X ⊕ R)), A.Nonempty → ∀ (G' : SimpleGraph A),
      (∀ a b : A, G'.Adj a b → H.Adj a.1 b.1) →
      (∀ a b c : A, ¬ G'.Adj a b → ¬ G'.Adj b c → ¬ G'.Adj a c) →
      (∀ a : A, t + R.card ≤ ((univ : Finset A).filter (G'.Adj a)).card) → False := by
    intro A hAne G' hsub hmulti hdeg
    let AX : Finset A := univ.filter fun a => a.1.isLeft
    have hAX_ne : AX.Nonempty := by
      obtain ⟨a0, ha0⟩ := hAne
      have hd0 := hdeg ⟨a0, ha0⟩
      let N0 : Finset A := univ.filter (G'.Adj ⟨a0, ha0⟩)
      have hN0_gt : R.card < N0.card := by
        change R.card < (univ.filter (G'.Adj ⟨a0, ha0⟩)).card; omega
      have hR_le : (N0.filter fun b => !b.1.isLeft).card ≤ R.card := by
        have hinj : Set.InjOn (fun b : A => b.1) (N0.filter fun b => !b.1.isLeft) :=
          fun _ _ _ _ h => Subtype.ext h
        calc (N0.filter fun b => !b.1.isLeft).card
            = ((N0.filter fun b => !b.1.isLeft).image fun b => b.1).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (R.attach.image Sum.inr : Finset (X ⊕ R)).card := Finset.card_le_card fun x hx => by
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
                have hnl := (Finset.mem_filter.mp hb).2
                cases hb1 : b.1 with
                | inl u => simp [hb1] at hnl
                | inr r => exact Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
          _ = R.card := by
                rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_attach]
      have hleft_pos : 0 < (N0.filter fun b => b.1.isLeft = true).card := by
        have hpart := card_filter_bool_add N0 (fun b : A => b.1.isLeft)
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hleft_pos
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩⟩
    have : Nonempty AX := hAX_ne.to_subtype
    let G'X : SimpleGraph AX := G'.induce {a : A | a ∈ AX}
    have hmultiX : ∀ u v w : AX, ¬ G'X.Adj u v → ¬ G'X.Adj v w → ¬ G'X.Adj u w :=
      fun u v w h1 h2 => hmulti u.1 v.1 w.1 h1 h2
    have hdegX : ∀ u : AX, t ≤ ((univ : Finset AX).filter (G'X.Adj u)).card := by
      intro u
      have hdu := hdeg u.1
      let Nu : Finset A := univ.filter (G'.Adj u.1)
      have hR_le : (Nu.filter fun b => !b.1.isLeft).card ≤ R.card := by
        have hinj : Set.InjOn (fun b : A => b.1) (Nu.filter fun b => !b.1.isLeft) :=
          fun _ _ _ _ h => Subtype.ext h
        calc (Nu.filter fun b => !b.1.isLeft).card
            = ((Nu.filter fun b => !b.1.isLeft).image fun b => b.1).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (R.attach.image Sum.inr : Finset (X ⊕ R)).card := Finset.card_le_card fun x hx => by
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
                have hnl := (Finset.mem_filter.mp hb).2
                cases hb1 : b.1 with
                | inl _ => simp [hb1] at hnl
                | inr r => exact Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
          _ = R.card := by
                rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_attach]
      have hpart := card_filter_bool_add Nu (fun b : A => b.1.isLeft)
      have hbij : (Nu.filter fun b => b.1.isLeft = true).card = ((univ : Finset AX).filter (G'X.Adj u)).card := by
        refine Finset.card_bij (fun b hb => ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩⟩) ?_ ?_ ?_
        · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2⟩
        · intro b1 _ b2 _ h; exact congrArg Subtype.val h
        · intro b hb
          exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
            (Finset.mem_filter.mp b.2).2⟩, Subtype.ext rfl⟩
      change t + R.card ≤ Nu.card at hdu
      omega
    have hKt := imm_complete_multipartite G'X t ht hmultiX hdegX
    -- Embed `G'X` into `GX`!
    let getLeft : ∀ (a : X ⊕ R), a.isLeft = true → X := fun a ha =>
      match a, ha with
      | Sum.inl x, _ => x
      | Sum.inr _, ha => absurd ha (by simp)
    have hget_adj : ∀ (a1 a2 : X ⊕ R) (h1 : a1.isLeft = true) (h2 : a2.isLeft = true),
        H.Adj a1 a2 → GX.Adj (getLeft a1 h1) (getLeft a2 h2) := by
      intro a1 a2 h1 h2 h
      cases a1 <;> cases a2 <;> simp at h1 h2; exact h
    have hget_inj : ∀ (a1 a2 : X ⊕ R) (h1 : a1.isLeft = true) (h2 : a2.isLeft = true),
        getLeft a1 h1 = getLeft a2 h2 → a1 = a2 := by
      intro a1 a2 h1 h2 h
      cases a1 <;> cases a2 <;> simp at h1 h2; exact congrArg Sum.inl h
    let fEmb : G'X →g GX :=
      { toFun := fun u => getLeft u.1.1 (Finset.mem_filter.mp u.2).2
        map_rel' := fun {u v} huv => hget_adj u.1.1 v.1.1 _ _ (hsub u.1 v.1 huv) }
    have hf_inj : Function.Injective fEmb := fun u v heq =>
      Subtype.ext (Subtype.ext (hget_inj u.1.1 v.1.1 _ _ heq))
    exact hno_Kt (imm_of_hom fEmb hf_inj hKt)
  obtain ⟨W', L', hdisj_WL', hW'_pos, hW'_le, hcard_V, hW'_nondeg, hWL'_adj⟩ :=
    lemma_match H (t + R.card) hno_multi hno_pm hno_hypo
  -- Decompose `W'` and `L'` into original (`X`) and clone (`R`) parts.
  let W_orig : Finset (Fin n) := X.filter fun v => ∃ hv : v ∈ X, Sum.inl ⟨v, hv⟩ ∈ W'
  let W_clone : Finset (Fin n) := R.filter fun v => ∃ hv : v ∈ R, Sum.inr ⟨v, hv⟩ ∈ W'
  let L_orig : Finset (Fin n) := X.filter fun v => ∃ hv : v ∈ X, Sum.inl ⟨v, hv⟩ ∈ L'
  have hW'_card_split : W'.card = W_orig.card + W_clone.card := by
    let WL := W'.filter fun a => a.isLeft = true
    let WR := W'.filter fun a => (!a.isLeft) = true
    have hpart := card_filter_bool_add W' (fun a : X ⊕ R => a.isLeft)
    have hL : WL.card = W_orig.card := by
      refine Finset.card_bij (fun a _ => projClone a) ?_ ?_ ?_
      · intro a ha
        have h1 := (Finset.mem_filter.mp ha).1
        have h2 := (Finset.mem_filter.mp ha).2
        cases a with
        | inl x => exact Finset.mem_filter.mpr ⟨x.2, x.2, h1⟩
        | inr _ => simp at h2
      · intro a1 ha1 a2 ha2 h
        have h1 := (Finset.mem_filter.mp ha1).2
        have h2 := (Finset.mem_filter.mp ha2).2
        cases a1 with
        | inr _ => simp at h1
        | inl x1 =>
          cases a2 with
          | inr _ => simp at h2
          | inl x2 => exact congrArg Sum.inl (Subtype.ext h)
      · intro v hv
        obtain ⟨hvX, _, hvW⟩ := Finset.mem_filter.mp hv
        exact ⟨Sum.inl ⟨v, hvX⟩, Finset.mem_filter.mpr ⟨hvW, rfl⟩, rfl⟩
    have hR : WR.card = W_clone.card := by
      refine Finset.card_bij (fun a _ => projClone a) ?_ ?_ ?_
      · intro a ha
        have h1 := (Finset.mem_filter.mp ha).1
        have h2 := (Finset.mem_filter.mp ha).2
        cases a with
        | inl _ => simp at h2
        | inr r => exact Finset.mem_filter.mpr ⟨r.2, r.2, h1⟩
      · intro a1 ha1 a2 ha2 h
        have h1 := (Finset.mem_filter.mp ha1).2
        have h2 := (Finset.mem_filter.mp ha2).2
        cases a1 with
        | inl _ => simp at h1
        | inr r1 =>
          cases a2 with
          | inl _ => simp at h2
          | inr r2 => exact congrArg Sum.inr (Subtype.ext h)
      · intro v hv
        obtain ⟨hvR, _, hvW⟩ := Finset.mem_filter.mp hv
        exact ⟨Sum.inr ⟨v, hvR⟩, Finset.mem_filter.mpr ⟨hvW, rfl⟩, rfl⟩
    change WL.card + WR.card = W'.card at hpart
    omega
  have hL'_le : L'.card ≤ L_orig.card + R.card := by
    let LL := L'.filter fun a => a.isLeft = true
    let LR := L'.filter fun a => (!a.isLeft) = true
    have hpart := card_filter_bool_add L' (fun a : X ⊕ R => a.isLeft)
    have hL : LL.card = L_orig.card := by
      refine Finset.card_bij (fun a _ => projClone a) ?_ ?_ ?_
      · intro a ha
        have h1 := (Finset.mem_filter.mp ha).1; have h2 := (Finset.mem_filter.mp ha).2
        cases a with | inl x => exact Finset.mem_filter.mpr ⟨x.2, x.2, h1⟩ | inr _ => simp at h2
      · intro a1 ha1 a2 ha2 h
        have h1 := (Finset.mem_filter.mp ha1).2; have h2 := (Finset.mem_filter.mp ha2).2
        cases a1 with | inr _ => simp at h1 | inl _ => cases a2 with | inr _ => simp at h2 | inl _ => exact congrArg Sum.inl (Subtype.ext h)
      · intro v hv; obtain ⟨hvX, _, hvL⟩ := Finset.mem_filter.mp hv
        exact ⟨Sum.inl ⟨v, hvX⟩, Finset.mem_filter.mpr ⟨hvL, rfl⟩, rfl⟩
    have hR : LR.card ≤ R.card := by
      calc LR.card ≤ (R.attach.image Sum.inr : Finset (X ⊕ R)).card := Finset.card_le_card fun a ha => by
            have h2 := (Finset.mem_filter.mp ha).2
            cases a with | inl _ => simp at h2 | inr r => exact Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩
        _ = R.card := by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_attach]
    change LL.card + LR.card = L'.card at hpart
    omega
  have hV_eq : Fintype.card (X ⊕ R) = X.card + R.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hLorig_ge : t + R.card ≤ L_orig.card := by omega
  have hWclone_le_R : W_clone.card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
  -- Helper: if disjoint `A, B ⊆ X` with `t ≤ B.card` and all edges between `A` and `B` in `M`, then `A.card ≤ t - 1`.
  have hbip_bound : ∀ A B : Finset (Fin n), A ⊆ X → B ⊆ X → Disjoint A B → t ≤ B.card →
      (∀ u ∈ A, ∀ v ∈ B, 0 < M.mul u v) → A.card ≤ t - 1 := by
    intro A B hAX hBX hdisj hBt hadj
    by_contra hnot
    have hAt : t ≤ A.card := by omega
    obtain ⟨A0, hA0_sub, hA0_card⟩ := Finset.exists_subset_card_eq hAt
    obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq hBt
    let eA : Fin t ≃ A0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA0_card])).symm
    let eB : Fin t ≃ B0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB0_card])).symm
    let a : Fin t → {v : Fin n // v ∈ X} := fun i => ⟨(eA i).1, hAX (hA0_sub (eA i).2)⟩
    let b : Fin t → {v : Fin n // v ∈ X} := fun i => ⟨(eB i).1, hBX (hB0_sub (eB i).2)⟩
    have ha : Function.Injective a := fun i j h => eA.injective (Subtype.ext (congrArg (fun x : X => x.1) h))
    have hb : Function.Injective b := fun i j h => eB.injective (Subtype.ext (congrArg (fun x : X => x.1) h))
    have hdisj_ab : ∀ i j, a i ≠ b j := fun i j h =>
      Finset.disjoint_left.mp hdisj (hA0_sub (eA i).2) (congrArg (fun x : X => x.1) h ▸ hB0_sub (eB j).2)
    have hadj_ab : ∀ i j, GX.Adj (a i) (b j) := fun i j => hadj _ (hA0_sub (eA i).2) _ (hB0_sub (eB j).2)
    obtain ⟨P, hPpath, _, hPdisj⟩ := bip_clique_paths GX t a b ha hb hdisj_ab hadj_ab
    exact hno_Kt ⟨a, ha, P, hPpath, hPdisj⟩
  -- Split on whether `W_orig` is nonempty!
  by_cases hWo : W_orig.Nonempty
  · -- Case 1: use `W = W_orig`!
    have hdisj_WL : Disjoint W_orig L_orig := by
      rw [Finset.disjoint_left]
      intro v hvW hvL
      obtain ⟨hvX, _, hvW'⟩ := Finset.mem_filter.mp hvW
      obtain ⟨_, _, hvL'⟩ := Finset.mem_filter.mp hvL
      exact Finset.disjoint_left.mp hdisj_WL' hvW' hvL'
    have hWo_le : W_orig.card ≤ t - 1 :=
      hbip_bound W_orig L_orig (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_WL (by omega)
        (fun u hu v hv => by
          obtain ⟨huX, _, huW'⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvX, _, hvL'⟩ := Finset.mem_filter.mp hv
          exact hWL'_adj _ huW' _ hvL')
    refine ⟨W_orig, Finset.filter_subset _ _, Finset.card_pos.mpr hWo, hWo_le, fun v hv => ?_⟩
    obtain ⟨hvX, _, hvW'⟩ := Finset.mem_filter.mp hv
    have hnd := hW'_nondeg _ hvW'
    have hle_H : (X.filter fun u => u ≠ v ∧ M.mul v u = 0).card ≤
        ((univ : Finset (X ⊕ R)).filter fun a => a ≠ Sum.inl ⟨v, hvX⟩ ∧ ¬ H.Adj (Sum.inl ⟨v, hvX⟩) a).card := by
      have hinj : Set.InjOn (fun u : Fin n => if hu : u ∈ X then (Sum.inl ⟨u, hu⟩ : X ⊕ R) else Sum.inl ⟨v, hvX⟩)
          (X.filter fun u => u ≠ v ∧ M.mul v u = 0) := by
        intro u1 hu1 u2 hu2 h
        dsimp only at h
        have h1 : u1 ∈ X := (Finset.mem_filter.mp hu1).1
        have h2 : u2 ∈ X := (Finset.mem_filter.mp hu2).1
        rw [dif_pos h1, dif_pos h2] at h
        exact congrArg (fun x : X => x.1) (Sum.inl.inj h)
      refine Finset.card_le_card_of_injOn (fun u : Fin n => if hu : u ∈ X then (Sum.inl ⟨u, hu⟩ : X ⊕ R) else Sum.inl ⟨v, hvX⟩) ?_ hinj
      intro u hu
      dsimp only
      obtain ⟨huX, huv, hmul0⟩ := Finset.mem_filter.mp hu
      rw [dif_pos huX]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => huv (congrArg (fun x : X => x.1) (Sum.inl.inj h)), ?_⟩
      dsimp only [H, cloneGraph]; omega
    have hnd' : ((univ : Finset (X ⊕ R)).filter fun a => a ≠ Sum.inl ⟨v, hvX⟩ ∧ ¬ H.Adj (Sum.inl ⟨v, hvX⟩) a).card ≤ W'.card := by
      convert hnd
    omega
  · -- Case 2: `W_orig = ∅`, so `W_clone.card = W'.card ≥ 1`; use `W = W_clone` and `L_clean = L_orig \ R`!
    rw [Finset.not_nonempty_iff_eq_empty] at hWo
    have hWc_eq : W_clone.card = W'.card := by rw [hWo, Finset.card_empty, zero_add] at hW'_card_split; exact hW'_card_split.symm
    let L_clean : Finset (Fin n) := L_orig \ R
    have hLclean_ge : t ≤ L_clean.card := by
      have hle : L_orig.card - R.card ≤ L_clean.card := by
        have h1 : L_orig ⊆ L_clean ∪ R := fun x hx => by
          by_cases hxR : x ∈ R; exact Finset.mem_union_right _ hxR; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
        have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        omega
      omega
    have hdisj_WcL : Disjoint W_clone L_clean :=
      Finset.disjoint_left.mpr fun u huW huL => (Finset.mem_sdiff.mp huL).2 (Finset.mem_filter.mp huW).1
    have hWc_le : W_clone.card ≤ t - 1 :=
      hbip_bound W_clone L_clean ((Finset.filter_subset _ _).trans hRX)
        (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) hdisj_WcL hLclean_ge
        (fun u hu v hv => by
          obtain ⟨huR, _, huW'⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvL, hvNotR⟩ := Finset.mem_sdiff.mp hv
          obtain ⟨hvX, _, hvL'⟩ := Finset.mem_filter.mp hvL
          have hadjH := hWL'_adj _ huW' _ hvL'
          dsimp only [H, cloneGraph] at hadjH
          rcases hadjH with h1 | h2
          · exact absurd h1 hvNotR
          · exact h2)
    refine ⟨W_clone, (Finset.filter_subset _ _).trans hRX, by omega, hWc_le, fun u hu => ?_⟩
    obtain ⟨huR, _, huW'⟩ := Finset.mem_filter.mp hu
    have hnd := hW'_nondeg _ huW'
    let nonN := X.filter fun v => v ≠ u ∧ M.mul u v = 0
    have hsub_nonN : nonN ⊆ (R.erase u) ∪ (X.filter fun v => v ∉ R ∧ M.mul u v = 0) := by
      intro v hv
      obtain ⟨hvX, hvu, hmul0⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_union]
      by_cases hvR : v ∈ R
      · exact Or.inl (Finset.mem_erase.mpr ⟨hvu, hvR⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hvX, hvR, hmul0⟩)
    have hpart2_le : (X.filter fun v => v ∉ R ∧ M.mul u v = 0).card ≤
        ((univ : Finset (X ⊕ R)).filter fun a => a ≠ Sum.inr ⟨u, huR⟩ ∧ ¬ H.Adj (Sum.inr ⟨u, huR⟩) a).card := by
      have hinj : Set.InjOn (fun v : Fin n => if hv : v ∈ X then (Sum.inl ⟨v, hv⟩ : X ⊕ R) else Sum.inr ⟨u, huR⟩)
          (X.filter fun v => v ∉ R ∧ M.mul u v = 0) := by
        intro v1 hv1 v2 hv2 h
        dsimp only at h
        have h1 : v1 ∈ X := (Finset.mem_filter.mp hv1).1
        have h2 : v2 ∈ X := (Finset.mem_filter.mp hv2).1
        rw [dif_pos h1, dif_pos h2] at h
        exact congrArg (fun x : X => x.1) (Sum.inl.inj h)
      refine Finset.card_le_card_of_injOn (fun v : Fin n => if hv : v ∈ X then (Sum.inl ⟨v, hv⟩ : X ⊕ R) else Sum.inr ⟨u, huR⟩) ?_ hinj
      intro v hv
      dsimp only
      obtain ⟨hvX, hvNotR, hmul0⟩ := Finset.mem_filter.mp hv
      rw [dif_pos hvX]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
      dsimp only [H, cloneGraph]; push Not; exact ⟨hvNotR, by omega⟩
    have hnd' : ((univ : Finset (X ⊕ R)).filter fun a => a ≠ Sum.inr ⟨u, huR⟩ ∧ ¬ H.Adj (Sum.inr ⟨u, huR⟩) a).card ≤ W'.card := by
      convert hnd
    have h1 := (Finset.card_le_card hsub_nonN).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem huR] at h1
    change nonN.card ≤ W_clone.card + R.card
    omega

/-- Convert a perfect matching of `(cloneGraph M X R hRX)ᶜ` (or after deleting `Sum.inl ⟨v, hv⟩` for `v ∈ X \ R`)
into a list of split-off pairs `ps` on `X` creating no loops, no parallel edges, and no edges already in `M[X]`. -/
lemma pairs_of_clone_pm {n : ℕ} (M : MGraph n) (z : Fin n)
    (X R : Finset (Fin n)) (hRX : R ⊆ X) (_hzX : z ∉ X)
    (_hmul_z : ∀ v ∈ X, M.mul z v = if v ∈ R then 2 else 1)
    (S : Finset (X ⊕ R))
    (hpm : HasPerfectMatching ((cloneGraph M X R hRX)ᶜ.induce {a : X ⊕ R | a ∈ S})) :
    ∃ ps : List (Fin n × Fin n),
      (∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ M.mul p.1 p.2 = 0) ∧
      (∀ x : Fin n, countInPairs x ps =
        (if ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∈ S then 1 else 0) +
        (if ∃ hx : x ∈ R, Sum.inr ⟨x, hx⟩ ∈ S then 1 else 0)) ∧
      (∀ x y : Fin n, countUnordPairs x y ps ≤ 1) := by
  let H := cloneGraph M X R hRX
  let HS := Hᶜ.induce {a : X ⊕ R | a ∈ S}
  obtain ⟨m, hminv, hmadj⟩ := hpm
  let e := Fintype.equivFin (X ⊕ R)
  let Small : Finset (X ⊕ R) := S.filter fun a => ∃ ha : a ∈ S, e a < e (m ⟨a, ha⟩).1
  let pairOf : X ⊕ R → Fin n × Fin n := fun a =>
    if ha : a ∈ S then (projClone a, projClone (m ⟨a, ha⟩).1) else (z, z)
  let ps : List (Fin n × Fin n) := Small.toList.map pairOf
  have hsum_eq : ∀ f : Fin n × Fin n → ℕ, (ps.map f).sum = ∑ a ∈ Small, f (pairOf a) := fun f => by
    simp only [ps, List.map_map]; exact list_map_toList_sum Small (fun a => f (pairOf a))
  -- Key property of `Hᶜ`: if `Hᶜ.Adj a b`, then `projClone a ≠ projClone b`, `M.mul (projClone a) (projClone b) = 0`,
  -- and if `a = Sum.inr _` then `b = Sum.inl x` with `x.1 ∉ R` (and symmetrically)!
  have hHc_edge : ∀ a b : X ⊕ R, Hᶜ.Adj a b →
      projClone a ≠ projClone b ∧ M.mul (projClone a) (projClone b) = 0 ∧
      (∀ r : R, a = Sum.inr r → ∃ x : X, b = Sum.inl x ∧ x.1 ∉ R) ∧
      (∀ r : R, b = Sum.inr r → ∃ x : X, a = Sum.inl x ∧ x.1 ∉ R) := by
    intro a b ⟨hne, hna⟩
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        dsimp only [H, cloneGraph] at hna
        dsimp only [projClone]
        exact ⟨fun h => hne (congrArg Sum.inl (Subtype.ext h)), by omega,
          fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
      | inr r =>
        dsimp only [H, cloneGraph] at hna; push Not at hna
        dsimp only [projClone]
        refine ⟨fun h => hna.1 (h ▸ r.2), by omega, fun _ h => absurd h (by simp),
          fun _ _ => ⟨x, rfl, hna.1⟩⟩
    | inr r =>
      cases b with
      | inl y =>
        dsimp only [H, cloneGraph] at hna; push Not at hna
        dsimp only [projClone]
        refine ⟨fun h => hna.1 (h.symm ▸ r.2), by omega,
          fun _ _ => ⟨y, rfl, hna.1⟩, fun _ h => absurd h (by simp)⟩
      | inr r2 =>
        dsimp only [H, cloneGraph] at hna
        exact absurd (fun h => hne (congrArg Sum.inr h)) (by push Not at hna; exact fun hf => hf hna)
  have hproj_X : ∀ a : X ⊕ R, projClone a ∈ X := fun a => by cases a with | inl x => exact x.2 | inr r => exact hRX r.2
  -- Count how many times each `a ∈ S` is covered by `Small`: every `a ∈ S` appears in `Small` (as `a` or as `m a`) EXACTLY ONCE!
  have hcov : ∀ a : X ⊕ R,
      (∑ c ∈ Small, if c = a ∨ (∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = a) then 1 else 0) =
      if a ∈ S then 1 else 0 := by
    intro a
    by_cases haS : a ∈ S
    · rw [if_pos haS]
      set b := (m ⟨a, haS⟩).1
      have hbS : b ∈ S := (m ⟨a, haS⟩).2
      have hab : a ≠ b := fun h => HS.loopless.irrefl ⟨a, haS⟩ (by
        have ha := hmadj ⟨a, haS⟩; have heq : m ⟨a, haS⟩ = ⟨a, haS⟩ := Subtype.ext h.symm; rwa [heq] at ha)
      have hmb : (m ⟨b, hbS⟩).1 = a := congrArg Subtype.val (hminv ⟨a, haS⟩)
      have hene : e a ≠ e b := fun h => hab (e.injective h)
      rcases lt_or_gt_of_ne hene with hlt | hgt
      · have haSm : a ∈ Small := Finset.mem_filter.mpr ⟨haS, haS, hlt⟩
        rw [← Finset.add_sum_erase _ _ haSm, if_pos (Or.inl rfl)]
        have h0 : ∑ c ∈ Small.erase a, (if c = a ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = a then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun c hc => if_neg ?_
          rintro (rfl | ⟨hcS, hmc⟩)
          · exact Finset.ne_of_mem_erase hc rfl
          · have hcm : (⟨c, hcS⟩ : {a : X ⊕ R | a ∈ S}) = ⟨b, hbS⟩ := by
              rw [← hminv ⟨c, hcS⟩]; exact congrArg m (Subtype.ext hmc)
            have hcb : c = b := congrArg Subtype.val hcm
            obtain ⟨_, hlt2⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2
            have hb_lt : e b < e a := by rw [← hmc]; exact hcb ▸ hlt2
            exact lt_asymm hlt hb_lt
        rw [h0]
      · have hbSm : b ∈ Small := Finset.mem_filter.mpr ⟨hbS, hbS, by rw [hmb]; exact hgt⟩
        rw [← Finset.add_sum_erase _ _ hbSm, if_pos (Or.inr ⟨hbS, hmb⟩)]
        have h0 : ∑ c ∈ Small.erase b, (if c = a ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = a then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun c hc => if_neg ?_
          rintro (rfl | ⟨hcS, hmc⟩)
          · obtain ⟨_, hlt2⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2
            exact lt_asymm hgt hlt2
          · have hcm : ⟨c, hcS⟩ = m ⟨a, haS⟩ := by rw [← hminv ⟨c, hcS⟩]; exact congrArg m (Subtype.ext hmc)
            exact Finset.ne_of_mem_erase hc (congrArg Subtype.val hcm)
        rw [h0]
    · rw [if_neg haS]
      refine Finset.sum_eq_zero fun c hc => if_neg ?_
      have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
      rintro (rfl | ⟨_, rfl⟩)
      · exact haS hcS
      · exact haS (m ⟨c, hcS⟩).2
  refine ⟨ps, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have haS : a ∈ S := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
    dsimp only [pairOf]; rw [dif_pos haS]
    have h1 := hHc_edge a (m ⟨a, haS⟩).1 (hmadj ⟨a, haS⟩)
    exact ⟨hproj_X a, hproj_X _, h1.1, h1.2.1⟩
  · intro x
    unfold countInPairs; rw [hsum_eq (countInPair x)]
    -- Decompose `countInPair x (pairOf c)` by whether the `x`-endpoint is `inl x` or `inr x`!
    have hpt : ∀ c ∈ Small, countInPair x (pairOf c) =
        (if ∃ hx : x ∈ X, c = Sum.inl ⟨x, hx⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inl ⟨x, hx⟩ then 1 else 0) +
        (if ∃ hx : x ∈ R, c = Sum.inr ⟨x, hx⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inr ⟨x, hx⟩ then 1 else 0) := by
      intro c hc
      have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
      have hne := (hHc_edge c (m ⟨c, hcS⟩).1 (hmadj ⟨c, hcS⟩)).1
      dsimp only [pairOf, countInPair]; rw [dif_pos hcS]
      by_cases h1 : projClone c = x
      · have h2 : projClone (m ⟨c, hcS⟩).1 ≠ x := fun h => hne (h1.trans h.symm)
        rw [if_pos h1, if_neg h2]
        cases hc_eq : c with
        | inl u =>
          have hux : u.1 = x := by rw [hc_eq] at h1; exact h1
          have hxX : x ∈ X := hux ▸ u.2
          have hu_eq : u = ⟨x, hxX⟩ := Subtype.ext hux
          rw [if_pos ⟨hxX, Or.inl (congrArg Sum.inl hu_eq)⟩, if_neg]
          rintro ⟨hxR, h_eq | ⟨hc', hm_eq⟩⟩
          · cases h_eq
          · exact h2 (by
              have hmeq : (m ⟨c, hcS⟩).1 = Sum.inr ⟨x, hxR⟩ := by
                have hsub : (⟨c, hcS⟩ : {a : X ⊕ R | a ∈ S}) = ⟨Sum.inl u, hc'⟩ := Subtype.ext hc_eq
                rw [hsub]; exact hm_eq
              rw [hmeq]; rfl)
        | inr r =>
          have hrx : r.1 = x := by rw [hc_eq] at h1; exact h1
          have hxR : x ∈ R := hrx ▸ r.2
          have hr_eq : r = ⟨x, hxR⟩ := Subtype.ext hrx
          rw [if_neg, if_pos ⟨hxR, Or.inl (congrArg Sum.inr hr_eq)⟩]
          rintro ⟨hxX, h_eq | ⟨hc', hm_eq⟩⟩
          · cases h_eq
          · exact h2 (by
              have hmeq : (m ⟨c, hcS⟩).1 = Sum.inl ⟨x, hxX⟩ := by
                have hsub : (⟨c, hcS⟩ : {a : X ⊕ R | a ∈ S}) = ⟨Sum.inr r, hc'⟩ := Subtype.ext hc_eq
                rw [hsub]; exact hm_eq
              rw [hmeq]; rfl)
      · rw [if_neg h1]
        by_cases h2 : projClone (m ⟨c, hcS⟩).1 = x
        · rw [if_pos h2]
          cases hm_eq : (m ⟨c, hcS⟩).1 with
          | inl u =>
            have hux : u.1 = x := by rw [hm_eq] at h2; exact h2
            have hxX : x ∈ X := hux ▸ u.2
            have hu_eq : u = ⟨x, hxX⟩ := Subtype.ext hux
            rw [if_pos ⟨hxX, Or.inr ⟨hcS, hm_eq.trans (congrArg Sum.inl hu_eq)⟩⟩, if_neg]
            rintro ⟨hxR, h_eq | ⟨_, hm_eq2⟩⟩
            · exact h1 (by rw [h_eq]; rfl)
            · rw [hm_eq] at hm_eq2; cases hm_eq2
          | inr r =>
            have hrx : r.1 = x := by rw [hm_eq] at h2; exact h2
            have hxR : x ∈ R := hrx ▸ r.2
            have hr_eq : r = ⟨x, hxR⟩ := Subtype.ext hrx
            rw [if_neg, if_pos ⟨hxR, Or.inr ⟨hcS, hm_eq.trans (congrArg Sum.inr hr_eq)⟩⟩]
            rintro ⟨hxX, h_eq | ⟨_, hm_eq2⟩⟩
            · exact h1 (by rw [h_eq]; rfl)
            · rw [hm_eq] at hm_eq2; cases hm_eq2
        · rw [if_neg h2, if_neg, if_neg]
          · rintro ⟨hxR, h_eq | ⟨_, hm_eq⟩⟩
            · exact h1 (by rw [h_eq]; rfl)
            · exact h2 (by rw [hm_eq]; rfl)
          · rintro ⟨hxX, h_eq | ⟨_, hm_eq⟩⟩
            · exact h1 (by rw [h_eq]; rfl)
            · exact h2 (by rw [hm_eq]; rfl)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hL : (∑ c ∈ Small, if ∃ hx : x ∈ X, c = Sum.inl ⟨x, hx⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inl ⟨x, hx⟩ then 1 else 0) =
        if ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∈ S then 1 else 0 := by
      by_cases hxX : x ∈ X
      · have h1 := hcov (Sum.inl ⟨x, hxX⟩)
        have h2 : (∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∈ S) ↔ Sum.inl ⟨x, hxX⟩ ∈ S := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxX, h⟩⟩
        rw [if_congr h2 rfl rfl, ← h1]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h3 : (∃ hx : x ∈ X, c = Sum.inl ⟨x, hx⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inl ⟨x, hx⟩) ↔
            (c = Sum.inl ⟨x, hxX⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inl ⟨x, hxX⟩) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxX, h⟩⟩
        exact if_congr h3 rfl rfl
      · rw [if_neg (fun ⟨h, _⟩ => hxX h)]
        exact Finset.sum_eq_zero fun c _ => if_neg (fun ⟨h, _⟩ => hxX h)
    have hR : (∑ c ∈ Small, if ∃ hx : x ∈ R, c = Sum.inr ⟨x, hx⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inr ⟨x, hx⟩ then 1 else 0) =
        if ∃ hx : x ∈ R, Sum.inr ⟨x, hx⟩ ∈ S then 1 else 0 := by
      by_cases hxR : x ∈ R
      · have h1 := hcov (Sum.inr ⟨x, hxR⟩)
        have h2 : (∃ hx : x ∈ R, Sum.inr ⟨x, hx⟩ ∈ S) ↔ Sum.inr ⟨x, hxR⟩ ∈ S := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxR, h⟩⟩
        rw [if_congr h2 rfl rfl, ← h1]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h3 : (∃ hx : x ∈ R, c = Sum.inr ⟨x, hx⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inr ⟨x, hx⟩) ↔
            (c = Sum.inr ⟨x, hxR⟩ ∨ ∃ hc : c ∈ S, (m ⟨c, hc⟩).1 = Sum.inr ⟨x, hxR⟩) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxR, h⟩⟩
        exact if_congr h3 rfl rfl
      · rw [if_neg (fun ⟨h, _⟩ => hxR h)]
        exact Finset.sum_eq_zero fun c _ => if_neg (fun ⟨h, _⟩ => hxR h)
    rw [hL, hR]
  · -- `countUnordPairs x y ps ≤ 1`!
    intro x y
    unfold countUnordPairs; rw [hsum_eq (countUnordPair x y)]
    -- At most one `c ∈ Small` can satisfy `countUnordPair x y (pairOf c) = 1`:
    -- If `c1, c2 ∈ Small` both project to `{x, y}`, then `projClone c1 ∈ {x, y}` and `projClone (m c1) ∈ {x, y}`,
    -- and since NO `inr` vertex is matched to any vertex in `R`, AT LEAST ONE of `x, y` is NOT in `R` (so it has ONLY `inl`, unique in `S`, hence `c1 = c2`)!
    have huniq : ∀ c1 ∈ Small, ∀ c2 ∈ Small,
        countUnordPair x y (pairOf c1) ≠ 0 → countUnordPair x y (pairOf c2) ≠ 0 → c1 = c2 := by
      intro c1 hc1 c2 hc2 h1 h2
      have hc1S : c1 ∈ S := (Finset.mem_filter.mp hc1).1
      have hc2S : c2 ∈ S := (Finset.mem_filter.mp hc2).1
      dsimp only [pairOf, countUnordPair] at h1 h2
      rw [dif_pos hc1S] at h1; rw [dif_pos hc2S] at h2
      have hp1 : (projClone c1 = x ∧ projClone (m ⟨c1, hc1S⟩).1 = y) ∨
                 (projClone c1 = y ∧ projClone (m ⟨c1, hc1S⟩).1 = x) := by
        by_contra hnot; rw [if_neg hnot] at h1; exact h1 rfl
      have hp2 : (projClone c2 = x ∧ projClone (m ⟨c2, hc2S⟩).1 = y) ∨
                 (projClone c2 = y ∧ projClone (m ⟨c2, hc2S⟩).1 = x) := by
        by_contra hnot; rw [if_neg hnot] at h2; exact h2 rfl
      -- Claim: if `c1 ≠ c2` then `{c1, m c1}` and `{c2, m c2}` are disjoint!
      by_contra hne
      have hdisj_pair : c1 ≠ (m ⟨c2, hc2S⟩).1 := by
        intro heq
        have hmc1 : (m ⟨c1, hc1S⟩).1 = c2 := by
          have : m ⟨c1, hc1S⟩ = m (m ⟨c2, hc2S⟩) := congrArg m (Subtype.ext heq)
          rw [hminv] at this; exact congrArg Subtype.val this
        have hlt1 := (Finset.mem_filter.mp hc1).2.choose_spec
        have hlt2 := (Finset.mem_filter.mp hc2).2.choose_spec
        rw [hmc1] at hlt1; rw [← heq] at hlt2
        exact lt_asymm hlt1 hlt2
      -- Look at the two vertices in `{c1, m c1}` and `{c2, m c2}` projecting to `x`:
      -- They must be DISTINCT (since `c1 ≠ c2` and `c1 ≠ m c2` and `m c1 ≠ m c2` and `m c1 ≠ c2`),
      -- so ONE is `inl x` and the OTHER is `inr x`, hence `x ∈ R`!
      -- By the exact same argument on `y`, ONE is `inl y` and the OTHER is `inr y`, hence `y ∈ R`!
      -- Then the `inr x` vertex is matched to an endpoint projecting to `y ∈ R`, IMPOSSIBLE by `hHc_edge`!
      have hm_ne : (m ⟨c1, hc1S⟩).1 ≠ (m ⟨c2, hc2S⟩).1 := fun h => hne (by
        have := congrArg m (Subtype.ext h); rw [hminv, hminv] at this; exact congrArg Subtype.val this)
      have hm1_ne_c2 : (m ⟨c1, hc1S⟩).1 ≠ c2 := fun h => hdisj_pair (by
        have hsub : (⟨c2, hc2S⟩ : {a : X ⊕ R | a ∈ S}) = m ⟨c1, hc1S⟩ := Subtype.ext h.symm
        have := congrArg m hsub; rw [hminv] at this; exact (congrArg Subtype.val this).symm)
      have hboth_R : ∀ w : Fin n, (∃ a ∈ ({c1, (m ⟨c1, hc1S⟩).1} : Finset (X ⊕ R)), projClone a = w) →
          (∃ b ∈ ({c2, (m ⟨c2, hc2S⟩).1} : Finset (X ⊕ R)), projClone b = w) → w ∈ R := by
        rintro w ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        have hab_ne : a ≠ b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hne
          · exact hdisj_pair
          · exact hm1_ne_c2
          · exact hm_ne
        cases a with
        | inl ux =>
          cases b with
          | inl uy => exact absurd (congrArg Sum.inl (Subtype.ext hba.symm)) hab_ne
          | inr ry => exact hba ▸ ry.2
        | inr rx => exact rx.2
      have hxR : x ∈ R := hboth_R x
        (by rcases hp1 with ⟨h, _⟩ | ⟨_, h⟩; exact ⟨c1, by simp, h⟩; exact ⟨_, by simp, h⟩)
        (by rcases hp2 with ⟨h, _⟩ | ⟨_, h⟩; exact ⟨c2, by simp, h⟩; exact ⟨_, by simp, h⟩)
      have hyR : y ∈ R := hboth_R y
        (by rcases hp1 with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨_, by simp, h⟩; exact ⟨c1, by simp, h⟩)
        (by rcases hp2 with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨_, by simp, h⟩; exact ⟨c2, by simp, h⟩)
      -- At least one of `c1, m c1, c2, m c2` is `Sum.inr _`!
      have hno_inr : ∀ a : X ⊕ R, ∀ ha : a ∈ S, projClone a ∈ R → projClone (m ⟨a, ha⟩).1 ∈ R →
          a.isLeft = true ∧ (m ⟨a, ha⟩).1.isLeft = true := by
        intro a ha haR hmaR
        have he := hHc_edge a (m ⟨a, ha⟩).1 (hmadj ⟨a, ha⟩)
        constructor
        · cases a with
          | inl _ => rfl
          | inr r => obtain ⟨u, hu, huNotR⟩ := he.2.2.1 r rfl; rw [hu] at hmaR; exact absurd hmaR huNotR
        · cases hm : (m ⟨a, ha⟩).1 with
          | inl _ => rfl
          | inr r => obtain ⟨u, hu, huNotR⟩ := he.2.2.2 r hm; rw [hu] at haR; exact absurd haR huNotR
      have h1L := hno_inr c1 hc1S (by rcases hp1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption)
        (by rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption)
      have h2L := hno_inr c2 hc2S (by rcases hp2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption)
        (by rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption)
      -- Now all 4 are `Sum.inl`, so projecting to the same `x` forces equality, contradicting `hab_ne`!
      rcases hp1 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩ <;> rcases hp2 with ⟨h2x, h2y⟩ | ⟨h2y, h2x⟩
      · cases c1 with | inr _ => simp at h1L | inl u1 =>
        cases c2 with | inr _ => simp at h2L | inl u2 =>
        exact hne (congrArg Sum.inl (Subtype.ext (h1x.trans h2x.symm)))
      · cases c1 with | inr _ => simp at h1L | inl u1 =>
        cases hm2 : (m ⟨c2, hc2S⟩).1 with | inr _ => simp [hm2] at h2L | inl u2 =>
        rw [hm2] at h2x; exact hdisj_pair (hm2 ▸ congrArg Sum.inl (Subtype.ext (h1x.trans h2x.symm)))
      · cases hm1 : (m ⟨c1, hc1S⟩).1 with | inr _ => simp [hm1] at h1L | inl u1 =>
        cases c2 with | inr _ => simp at h2L | inl u2 =>
        rw [hm1] at h1x; exact hm1_ne_c2 (hm1 ▸ congrArg Sum.inl (Subtype.ext (h1x.trans h2x.symm)))
      · cases hm1 : (m ⟨c1, hc1S⟩).1 with | inr _ => simp [hm1] at h1L | inl u1 =>
        cases hm2 : (m ⟨c2, hc2S⟩).1 with | inr _ => simp [hm2] at h2L | inl u2 =>
        rw [hm1] at h1x; rw [hm2] at h2x; exact hm_ne (hm1 ▸ hm2 ▸ congrArg Sum.inl (Subtype.ext (h1x.trans h2x.symm)))
    -- Sum of 0/1 values over `Small` with at most one nonzero term is `≤ 1`!
    by_cases hex : ∃ c ∈ Small, countUnordPair x y (pairOf c) ≠ 0
    · obtain ⟨c0, hc0, _⟩ := hex
      rw [← Finset.add_sum_erase _ _ hc0]
      have h0 : ∑ c ∈ Small.erase c0, countUnordPair x y (pairOf c) = 0 :=
        Finset.sum_eq_zero fun c hc => by
          by_contra hne; exact Finset.ne_of_mem_erase hc (huniq c (Finset.mem_of_mem_erase hc) c0 hc0 hne (by assumption))
      rw [h0, add_zero]; dsimp only [countUnordPair]; split_ifs <;> omega
    · push Not at hex
      rw [Finset.sum_eq_zero hex]; omega

/-- Arbitrarily suppress a vertex `z` of even degree whose ALL remaining neighbors lie in `A_rem`
(disjoint from `Ā`), without touching any edges incident to `Ā`, keeping all degrees in `A_rem` even! -/
lemma arbitrary_suppress {n : ℕ} (M : MGraph n) (G : SimpleGraph (Fin n)) (z : Fin n)
    (A_rem : Finset (Fin n)) (hz_not : z ∉ A_rem)
    (hMG : M.Immerses G) (heven : M.deg z % 2 = 0)
    (hsupp : ∀ x : Fin n, 0 < M.mul z x → x ∈ A_rem) :
    ∃ M' : MGraph n, M'.Immerses G ∧ M'.deg z = 0 ∧
      (∀ x, x ∉ A_rem → x ≠ z → M'.deg x = M.deg x) ∧
      (∀ x, x ≠ z → M'.deg x % 2 = M.deg x % 2) ∧
      (∀ x y, (x ∉ A_rem ∨ y ∉ A_rem) → x ≠ z → y ≠ z → M'.mul x y = M.mul x y) ∧
      (∀ x y, x ≠ z → y ≠ z → M.mul x y ≤ M'.mul x y) := by
  suffices ∀ d : ℕ, ∀ M : MGraph n, M.deg z = d → M.Immerses G → M.deg z % 2 = 0 →
      (∀ x, 0 < M.mul z x → x ∈ A_rem) →
      ∃ M' : MGraph n, M'.Immerses G ∧ M'.deg z = 0 ∧
        (∀ x, x ∉ A_rem → x ≠ z → M'.deg x = M.deg x) ∧
        (∀ x, x ≠ z → M'.deg x % 2 = M.deg x % 2) ∧
        (∀ x y, (x ∉ A_rem ∨ y ∉ A_rem) → x ≠ z → y ≠ z → M'.mul x y = M.mul x y) ∧
        (∀ x y, x ≠ z → y ≠ z → M.mul x y ≤ M'.mul x y) from
    this (M.deg z) M rfl hMG heven hsupp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M hd hMG heven hsupp
    by_cases hd0 : d = 0
    · exact ⟨M, hMG, hd.trans hd0, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩
    · have hge2 : 2 ≤ M.deg z := by omega
      have hex_u : ∃ u : Fin n, 0 < M.mul z u := by
        by_contra hnot; push Not at hnot
        have h0 : M.deg z = 0 := Finset.sum_eq_zero fun u _ => by have := hnot u; omega
        omega
      obtain ⟨u, hu_pos⟩ := hex_u
      have huA : u ∈ A_rem := hsupp u hu_pos
      have huz : u ≠ z := fun h => hz_not (h ▸ huA)
      -- Pick `w` (`w = u` if `2 ≤ M.mul z u`, else `w ≠ u` with `1 ≤ M.mul z w`).
      have hex_w : ∃ w : Fin n, w ∈ A_rem ∧ 1 ≤ M.mul z w ∧ (u = w → 2 ≤ M.mul u z) := by
        by_cases h2 : 2 ≤ M.mul z u
        · exact ⟨u, huA, by omega, fun _ => by rw [M.symm]; exact h2⟩
        · have hu1 : M.mul z u = 1 := by omega
          have hex_other : ∃ w : Fin n, w ≠ u ∧ 0 < M.mul z w := by
            by_contra hnot; push Not at hnot
            have hsum : M.deg z = M.mul z u := by
              unfold MGraph.deg
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              have h0 : ∑ x ∈ Finset.univ.erase u, M.mul z x = 0 :=
                Finset.sum_eq_zero fun x hx => by have := hnot x (Finset.ne_of_mem_erase hx); omega
              omega
            omega
          obtain ⟨w, hwu, hw_pos⟩ := hex_other
          exact ⟨w, hsupp w hw_pos, hw_pos, fun h => absurd h.symm hwu⟩
      obtain ⟨w, hwA, hw_pos, h12⟩ := hex_w
      have hwz : z ≠ w := fun h => hz_not (h ▸ hwA)
      have h1 : 1 ≤ M.mul u z := by rw [M.symm]; exact hu_pos
      let M1 := M.splitOff u z w
      have hM1G : M1.Immerses G := MGraph.immerses_splitOff hMG u z w huz hwz h1 hw_pos h12
      have hM1_degz : M1.deg z = d - 2 := by
        rw [MGraph.deg_splitOff M u z w huz hwz h1 hw_pos h12 z, if_pos rfl, hd]
      have hM1_supp : ∀ x, 0 < M1.mul z x → x ∈ A_rem := by
        intro x hx
        by_cases hxz : x = z
        · subst hxz; rw [M1.loopless] at hx; omega
        · rw [mul_splitOff_at_v M u z w x huz hwz hxz] at hx
          exact hsupp x (by omega)
      obtain ⟨M', hM'G, hM'z, hM'deg_out, hM'deg_par, hM'mul_out, hM'mul_mono⟩ :=
        ih (d - 2) (by omega) M1 hM1_degz hM1G (by omega) hM1_supp
      refine ⟨M', hM'G, hM'z, ?_, ?_, ?_, ?_⟩
      · intro x hxA hxz
        rw [hM'deg_out x hxA hxz, MGraph.deg_splitOff M u z w huz hwz h1 hw_pos h12 x, if_neg hxz,
          if_neg (fun (h : x = u ∧ u = w) => hxA (h.1 ▸ huA))]
      · intro x hxz
        rw [hM'deg_par x hxz, MGraph.deg_splitOff M u z w huz hwz h1 hw_pos h12 x, if_neg hxz]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have hge2x : 2 ≤ M.deg x := by
            unfold MGraph.deg; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
            have := h12 rfl; omega
          omega
        · rfl
      · intro x y hxy_out hxz hyz
        rw [hM'mul_out x y hxy_out hxz hyz]
        by_cases hxy : x = y
        · subst hxy; rw [M1.loopless, M.loopless]
        · rw [mul_splitOff_off_v M u z w x y hxz hyz hxy]
          dsimp only [countUnordPair]
          rw [if_neg]
          · omega
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hxy_out with h | h <;> exact h (by assumption)
      · intro x y hxz hyz
        refine le_trans ?_ (hM'mul_mono x y hxz hyz)
        by_cases hxy : x = y
        · subst hxy; rw [M1.loopless, M.loopless]
        · rw [mul_splitOff_off_v M u z w x y hxz hyz hxy]; omega

/-! ### Part 4C: Suppression Step Helpers (`ValidState`, `suppress_pm_step`, `suppress_hypo_step`), `lemma_mainmindeg`, and `main_H2` -/

/-- Suppression invariant for `lemma_mainmindeg` at step `q` (`0 ≤ q ≤ p`). -/
def ValidState {n p : ℕ} (G : SimpleGraph (Fin n)) (z1 : Fin n) (z : Fin p → Fin n)
    (hp_ge1 : 1 ≤ p) (q : ℕ) (Gs : ℕ → MGraph n) : Prop :=
  let A : Finset (Fin n) := univ.image z
  let Abar : Finset (Fin n) := univ \ A
  let rVal : ℕ → ℕ := fun k => (univ.filter fun j : Fin p => j.val ≤ k ∧ ¬ G.Adj z1 (z j)).card
  let rp : ℕ := (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card
  let z0Idx : Fin p := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp_ge1⟩
  q ≤ p ∧
  Gs p = MGraph.ofSimple G ∧
  (∀ i, q ≤ i → i ≤ p → (Gs i).Immerses G) ∧
  (∀ i, q ≤ i → i ≤ p → ∀ v ∈ Abar, (Gs i).deg v = gdeg G v) ∧
  (∀ i, q ≤ i → i ≤ p → ∀ j : Fin p, j.val < i → (Gs i).deg (z j) % 2 = 0) ∧
  (∀ i, q ≤ i → i ≤ p → ∀ j : Fin p, i ≤ j.val → (Gs i).deg (z j) = 0) ∧
  (∀ u ∈ Abar, ∀ v ∈ Abar, (MGraph.ofSimple G).mul u v ≤ (Gs q).mul u v) ∧
  (∀ j : Fin p, j.val < q → ∀ v ∈ Abar, (MGraph.ofSimple G).mul (z j) v ≤ (Gs q).mul (z j) v) ∧
  (∀ j k : Fin p, j.val < q → k.val < q → (MGraph.ofSimple G).mul (z j) (z k) ≤ (Gs q).mul (z j) (z k)) ∧
  (∀ i, q ≤ i → i ≤ p → ∀ u ∈ Abar, ∀ v ∈ Abar, (Gs i).mul u v ≤ 1) ∧
  (∀ i, q ≤ i → i ≤ p → ∀ j : Fin p, ∀ v ∈ Abar, (Gs i).mul (z j) v ≤ 2) ∧
  (∀ j : Fin p, 1 ≤ j.val → j.val < q →
    (Abar.filter fun v => (Gs q).mul (z j) v = 2).card ≤ rp - rVal (q - 1)) ∧
  (∀ _hq : 0 < q,
    (Abar.filter fun v => (Gs q).mul (z z0Idx) v = 2).card ≤ p - q) ∧
  (Abar.filter fun v => ∃ i, q ≤ i ∧ i ≤ p ∧ ∃ j : Fin p, (Gs i).mul (z j) v = 2).card ≤ p - q

/-- If `(cloneGraph (Gs q) X R hRX)ᶜ` has a perfect matching, we can suppress `z_{q-1}` and
preserve `ValidState` at `q - 1`. -/
lemma suppress_pm_step {n p : ℕ} (G : SimpleGraph (Fin n)) (z1 : Fin n) (z : Fin p → Fin n)
    (hp_ge1 : 1 ≤ p) (hz_inj : Function.Injective z)
    (q : ℕ) (Gs : ℕ → MGraph n) (hValid : ValidState G z1 z hp_ge1 q Gs) (hq_pos : 0 < q)
    (hpm : HasPerfectMatching (cloneGraph (Gs q)
      ((univ \ univ.image z).filter fun v => 0 < (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v)
      (((univ \ univ.image z).filter fun v => 0 < (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v).filter
        fun v => (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v = 2)
      (Finset.filter_subset _ _))ᶜ) :
    ∃ Gs' : ℕ → MGraph n, ValidState G z1 z hp_ge1 (q - 1) Gs' := by
  obtain ⟨hq_le, hGsp, hGs_imm, hGs_degAbar, hGs_degEven, hGs_degZero,
    hGs_monoAbar, hGs_monoCross, hGs_monoA, hGs_simp, hGs_mul2, hGs_iv, hGs_iv0, hGs_v⟩ := hValid
  let A : Finset (Fin n) := univ.image z
  let Abar : Finset (Fin n) := univ \ A
  let rVal : ℕ → ℕ := fun k => (univ.filter fun j : Fin p => j.val ≤ k ∧ ¬ G.Adj z1 (z j)).card
  let rp : ℕ := (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card
  let z0Idx : Fin p := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp_ge1⟩
  let qIdx : Fin p := ⟨q - 1, by omega⟩
  let X : Finset (Fin n) := Abar.filter fun v => 0 < (Gs q).mul (z qIdx) v
  let R : Finset (Fin n) := X.filter fun v => (Gs q).mul (z qIdx) v = 2
  have hRX : R ⊆ X := Finset.filter_subset _ _
  have hX_sub_Abar : X ⊆ Abar := Finset.filter_subset _ _
  have hzq_notX : z qIdx ∉ X := fun h =>
    (Finset.mem_sdiff.mp (hX_sub_Abar h)).2 (Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
  have hmul_zq : ∀ v ∈ X, (Gs q).mul (z qIdx) v = if v ∈ R then 2 else 1 := by
    intro v hv
    have hpos := (Finset.mem_filter.mp hv).2
    have hle2 := hGs_mul2 q le_rfl hq_le qIdx v (hX_sub_Abar hv)
    by_cases hvR : v ∈ R
    · rw [if_pos hvR]; exact (Finset.mem_filter.mp hvR).2
    · rw [if_neg hvR]; have : (Gs q).mul (z qIdx) v ≠ 2 := fun h => hvR (Finset.mem_filter.mpr ⟨hv, h⟩); omega
  let A_prev : Finset (Fin n) := (univ.filter fun j : Fin p => j.val < q - 1).image z
  have hzq_not_Aprev : z qIdx ∉ A_prev := by
    intro h; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val (hz_inj hjeq); simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    dsimp only [qIdx] at this; omega
  have hAprev_disj_Abar : Disjoint A_prev Abar := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv1
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hpm_u : HasPerfectMatching ((cloneGraph (Gs q) X R hRX)ᶜ.induce {a : X ⊕ R | a ∈ (univ : Finset (X ⊕ R))}) := by
    obtain ⟨m, hminv, hmadj⟩ := hpm
    exact ⟨fun a => ⟨m a.1, Finset.mem_univ _⟩, fun a => Subtype.ext (hminv a.1), fun a => hmadj a.1⟩
  obtain ⟨ps, hps_mem, hps_cnt, hps_unord⟩ := pairs_of_clone_pm (Gs q) (z qIdx) X R hRX hzq_notX hmul_zq univ hpm_u
  have hnev : ∀ p' ∈ ps, p'.1 ≠ z qIdx ∧ p'.2 ≠ z qIdx := fun p' hp' =>
    ⟨fun h => hzq_notX (h ▸ (hps_mem p' hp').1), fun h => hzq_notX (h ▸ (hps_mem p' hp').2.1)⟩
  have hcap : ∀ x : Fin n, x ≠ z qIdx → countInPairs x ps ≤ (Gs q).mul (z qIdx) x := by
    intro x _
    rw [hps_cnt x]
    by_cases hxX : x ∈ X
    · rw [hmul_zq x hxX]
      by_cases hxR : x ∈ R <;> simp [hxX, hxR]
    · have hxR : x ∉ R := fun h => hxX (hRX h)
      simp [hxX, hxR]
  obtain ⟨hM1_imm, hM1_v, hM1_off, hM1_deg_off, hM1_deg_v⟩ :=
    splitOffList_props (Gs q) G (z qIdx) ps (hGs_imm q le_rfl hq_le) hnev hcap
  set M1 := splitOffList (Gs q) (z qIdx) ps
  have hno_loops : ∀ x, (ps.filter fun p' => p'.1 = x ∧ p'.2 = x).length = 0 := by
    intro x; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p' hp' h; simp only [decide_eq_true_eq] at h
    exact (hps_mem p' hp').2.2.1 (h.1.trans h.2.symm)
  have hM1_even : M1.deg (z qIdx) % 2 = 0 := by
    rw [hM1_deg_v]; have := hGs_degEven q le_rfl hq_le qIdx (by dsimp only [qIdx]; omega); omega
  have hM1_supp : ∀ x, 0 < M1.mul (z qIdx) x → x ∈ A_prev := by
    intro x hx
    have hxz : x ≠ z qIdx := fun h => by subst h; rw [M1.loopless] at hx; omega
    rw [hM1_v x hxz, hps_cnt x] at hx
    by_cases hxAbar : x ∈ Abar
    · by_cases hxX : x ∈ X
      · rw [hmul_zq x hxX] at hx
        by_cases hxR : x ∈ R <;> simp [hxX, hxR] at hx
      · have h0 : (Gs q).mul (z qIdx) x = 0 := by
          by_contra hne; exact hxX (Finset.mem_filter.mpr ⟨hxAbar, by omega⟩)
        omega
    · have hxA : x ∈ A := by by_contra h; exact hxAbar (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
      have hj_lt : j.val < q := by
        by_contra hge
        have hz0 := hGs_degZero q le_rfl hq_le j (by omega)
        have hle : (Gs q).mul (z j) (z qIdx) ≤ (Gs q).deg (z j) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [(Gs q).symm] at hle; omega
      have hj_ne : j.val ≠ q - 1 := fun h => hxz (congrArg z (Fin.ext h))
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  obtain ⟨Mprev, hMp_imm, hMp_zq0, hMp_deg_out, hMp_deg_par, hMp_mul_out, hMp_mul_mono⟩ :=
    arbitrary_suppress M1 G (z qIdx) A_prev hzq_not_Aprev hM1_imm hM1_even hM1_supp
  let Gs' : ℕ → MGraph n := fun i => if i = q - 1 then Mprev else Gs i
  have hM1_no_new_A : ∀ j : Fin p, ∀ v ∈ Abar, z j ≠ z qIdx → M1.mul (z j) v = (Gs q).mul (z j) v := by
    intro j v hv hjz
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hjv : z j ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [hM1_off (z j) v hjz hvz hjv]
    have h0 : countUnordPairs (z j) v ps = 0 := by
      unfold countUnordPairs; rw [List.sum_eq_zero_iff]
      intro c hc; rw [List.mem_map] at hc; obtain ⟨p', hp', rfl⟩ := hc
      dsimp only [countUnordPair]; rw [if_neg]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (Finset.mem_sdiff.mp (hX_sub_Abar (hps_mem p' hp').1)).2 (h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · exact (Finset.mem_sdiff.mp (hX_sub_Abar (hps_mem p' hp').2.1)).2 (h2 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    omega
  have hMp_cross_eq : ∀ j : Fin p, j.val < q - 1 → ∀ v ∈ Abar, Mprev.mul (z j) v = (Gs q).mul (z j) v := by
    intro j hj v hv
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hjz : z j ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
    have hvNotAprev : v ∉ A_prev := Finset.disjoint_right.mp hAprev_disj_Abar hv
    rw [hMp_mul_out (z j) v (Or.inr hvNotAprev) hjz hvz, hM1_no_new_A j v hv hjz]
  have hMp_Abar_le1 : ∀ u ∈ Abar, ∀ v ∈ Abar, Mprev.mul u v ≤ 1 := by
    intro u hu v hv
    have huz : u ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    rw [hMp_mul_out u v (Or.inl (Finset.disjoint_right.mp hAprev_disj_Abar hu)) huz hvz]
    by_cases huv : u = v
    · subst huv; rw [M1.loopless]; omega
    · rw [hM1_off u v huz hvz huv]
      by_cases h0 : (Gs q).mul u v = 0
      · have := hps_unord u v; omega
      · have hle1 := hGs_simp q le_rfl hq_le u hu v hv
        have hc0 : countUnordPairs u v ps = 0 := by
          unfold countUnordPairs; rw [List.sum_eq_zero_iff]
          intro c hc; rw [List.mem_map] at hc; obtain ⟨p', hp', rfl⟩ := hc
          dsimp only [countUnordPair]; rw [if_neg]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h0 (hps_mem p' hp').2.2.2
          · rw [(Gs q).symm] at h0; exact h0 (hps_mem p' hp').2.2.2
        omega
  have hMp_z_ge_zero : ∀ j : Fin p, q - 1 ≤ j.val → Mprev.deg (z j) = 0 := by
    intro j hj
    by_cases hjeq : j.val = q - 1
    · have : z j = z qIdx := congrArg z (Fin.ext hjeq); rw [this]; exact hMp_zq0
    · have hj_ge : q ≤ j.val := by omega
      have hjz : z j ≠ z qIdx := fun h => hjeq (congrArg Fin.val (hz_inj h))
      have hj_not_Aprev : z j ∉ A_prev := by
        intro h; obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp h
        have := congrArg Fin.val (hz_inj hkeq); simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
      rw [hMp_deg_out (z j) hj_not_Aprev hjz, hM1_deg_off (z j) hjz, hno_loops (z j), mul_zero, Nat.sub_zero]
      exact hGs_degZero q le_rfl hq_le j hj_ge
  refine ⟨Gs', by omega, by dsimp only [Gs']; rw [if_neg (by omega)]; exact hGsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2; dsimp only [Gs']; split_ifs with h; exact hMp_imm; exact hGs_imm i (by omega) hi2
  · intro i hi1 hi2 v hv; dsimp only [Gs']; split_ifs with h
    · have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
      rw [hMp_deg_out v (Finset.disjoint_right.mp hAprev_disj_Abar hv) hvz,
        hM1_deg_off v hvz, hno_loops v, mul_zero, Nat.sub_zero]
      exact hGs_degAbar q le_rfl hq_le v hv
    · exact hGs_degAbar i (by omega) hi2 v hv
  · intro i hi1 hi2 j hj; dsimp only [Gs']; split_ifs with h
    · subst h
      have hjz : z j ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
      rw [hMp_deg_par (z j) hjz, hM1_deg_off (z j) hjz, hno_loops (z j), mul_zero, Nat.sub_zero]
      exact hGs_degEven q le_rfl hq_le j (by omega)
    · exact hGs_degEven i (by omega) hi2 j hj
  · intro i hi1 hi2 j hj; dsimp only [Gs']; split_ifs with h
    · subst h; exact hMp_z_ge_zero j hj
    · exact hGs_degZero i (by omega) hi2 j hj
  · intro u hu v hv; dsimp only [Gs']; rw [if_pos rfl]
    have huz : u ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    refine (hGs_monoAbar u hu v hv).trans (le_trans ?_ (hMp_mul_mono u v huz hvz))
    by_cases huv : u = v
    · subst huv; rw [(Gs q).loopless, M1.loopless]
    · rw [hM1_off u v huz hvz huv]; omega
  · intro j hj v hv; dsimp only [Gs']; rw [if_pos rfl, hMp_cross_eq j hj v hv]
    exact hGs_monoCross j (by omega) v hv
  · intro j k hj hk; dsimp only [Gs']; rw [if_pos rfl]
    have hjz : z j ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
    have hkz : z k ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
    refine (hGs_monoA j k (by omega) (by omega)).trans (le_trans ?_ (hMp_mul_mono (z j) (z k) hjz hkz))
    by_cases hjk : z j = z k
    · rw [hjk, (Gs q).loopless, M1.loopless]
    · rw [hM1_off (z j) (z k) hjz hkz hjk]; omega
  · intro i hi1 hi2 u hu v hv; dsimp only [Gs']; split_ifs with h
    · exact hMp_Abar_le1 u hu v hv
    · exact hGs_simp i (by omega) hi2 u hu v hv
  · intro i hi1 hi2 j v hv; dsimp only [Gs']; split_ifs with h
    · by_cases hj : j.val < q - 1
      · rw [hMp_cross_eq j hj v hv]; exact hGs_mul2 q le_rfl hq_le j v hv
      · have h0 := hMp_z_ge_zero j (by omega)
        have hle : Mprev.mul (z j) v ≤ Mprev.deg (z j) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
    · exact hGs_mul2 i (by omega) hi2 j v hv
  · intro j hj1 hj2; simp only [Gs', ↓reduceIte]
    have hfil : (Abar.filter fun v => Mprev.mul (z j) v = 2) = (Abar.filter fun v => (Gs q).mul (z j) v = 2) := by
      ext v; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← hMp_cross_eq j hj2 v h1]⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by rwa [hMp_cross_eq j hj2 v h1]⟩⟩
    rw [hfil]
    have h1 := hGs_iv j hj1 (by omega)
    have hr_mono : rVal (q - 1 - 1) ≤ rVal (q - 1) :=
      Finset.card_le_card fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hk).2.1; omega, (Finset.mem_filter.mp hk).2.2⟩
    dsimp only [Abar, A, rVal, rp] at h1 hr_mono ⊢
    omega
  · intro hq1; simp only [Gs', ↓reduceIte]
    have hfil : (Abar.filter fun v => Mprev.mul (z z0Idx) v = 2) =
        (Abar.filter fun v => (Gs q).mul (z z0Idx) v = 2) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← hMp_cross_eq z0Idx hq1 v h1]⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by rwa [hMp_cross_eq z0Idx hq1 v h1]⟩⟩
    rw [hfil]; have h0 := hGs_iv0 hq_pos
    dsimp only [Abar, A, z0Idx] at h0 ⊢; omega
  · have hsub_v : (Abar.filter fun v => ∃ i, q - 1 ≤ i ∧ i ≤ p ∧ ∃ j : Fin p, (Gs' i).mul (z j) v = 2) ⊆
        (Abar.filter fun v => ∃ i, q ≤ i ∧ i ≤ p ∧ ∃ j : Fin p, (Gs i).mul (z j) v = 2) := by
      intro v hv
      obtain ⟨hvAbar, i, hi1, hi2, j, hjmul⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨hvAbar, ?_⟩
      dsimp only [Gs'] at hjmul
      split_ifs at hjmul with heq
      · by_cases hj : j.val < q - 1
        · rw [hMp_cross_eq j hj v hvAbar] at hjmul
          exact ⟨q, le_rfl, hq_le, j, hjmul⟩
        · have h0 := hMp_z_ge_zero j (by omega)
          have hle : Mprev.mul (z j) v ≤ Mprev.deg (z j) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
      · exact ⟨i, by omega, hi2, j, hjmul⟩
    exact (Finset.card_le_card hsub_v).trans (hGs_v.trans (by omega))

/-- If `(cloneGraph (Gs q) X R hRX)ᶜ` is hypomatchable and `p - q < X.card`, we can suppress
`z_{q-1}` using one clean vertex `v0 ∈ X` and preserve `ValidState` at `q - 1`. -/
lemma suppress_hypo_step {n p : ℕ} (G : SimpleGraph (Fin n)) (z1 : Fin n) (z : Fin p → Fin n)
    (hp_ge1 : 1 ≤ p) (hz_inj : Function.Injective z) (hz_0 : ∀ h0 : 0 < p, z ⟨0, h0⟩ = z1)
    (q : ℕ) (Gs : ℕ → MGraph n) (hValid : ValidState G z1 z hp_ge1 q Gs) (hq_pos : 0 < q)
    (hX_gt : p - q < ((univ \ univ.image z).filter fun v => 0 < (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v).card)
    (hhypo : IsHypomatchable (cloneGraph (Gs q)
      ((univ \ univ.image z).filter fun v => 0 < (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v)
      (((univ \ univ.image z).filter fun v => 0 < (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v).filter
        fun v => (Gs q).mul (z ⟨q - 1, by have := hValid.1; omega⟩) v = 2)
      (Finset.filter_subset _ _))ᶜ) :
    ∃ Gs' : ℕ → MGraph n, ValidState G z1 z hp_ge1 (q - 1) Gs' := by
  obtain ⟨hq_le, hGsp, hGs_imm, hGs_degAbar, hGs_degEven, hGs_degZero,
    hGs_monoAbar, hGs_monoCross, hGs_monoA, hGs_simp, hGs_mul2, hGs_iv, hGs_iv0, hGs_v⟩ := hValid
  let A : Finset (Fin n) := univ.image z
  let Abar : Finset (Fin n) := univ \ A
  let rVal : ℕ → ℕ := fun k => (univ.filter fun j : Fin p => j.val ≤ k ∧ ¬ G.Adj z1 (z j)).card
  let rp : ℕ := (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card
  let z0Idx : Fin p := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp_ge1⟩
  let qIdx : Fin p := ⟨q - 1, by omega⟩
  let X : Finset (Fin n) := Abar.filter fun v => 0 < (Gs q).mul (z qIdx) v
  let R : Finset (Fin n) := X.filter fun v => (Gs q).mul (z qIdx) v = 2
  have hRX : R ⊆ X := Finset.filter_subset _ _
  have hX_sub_Abar : X ⊆ Abar := Finset.filter_subset _ _
  have hzq_notX : z qIdx ∉ X := fun h =>
    (Finset.mem_sdiff.mp (hX_sub_Abar h)).2 (Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
  have hmul_zq : ∀ v ∈ X, (Gs q).mul (z qIdx) v = if v ∈ R then 2 else 1 := by
    intro v hv
    have hpos := (Finset.mem_filter.mp hv).2
    have hle2 := hGs_mul2 q le_rfl hq_le qIdx v (hX_sub_Abar hv)
    by_cases hvR : v ∈ R
    · rw [if_pos hvR]; exact (Finset.mem_filter.mp hvR).2
    · rw [if_neg hvR]; have : (Gs q).mul (z qIdx) v ≠ 2 := fun h => hvR (Finset.mem_filter.mpr ⟨hv, h⟩); omega
  let A_prev : Finset (Fin n) := (univ.filter fun j : Fin p => j.val < q - 1).image z
  have hzq_not_Aprev : z qIdx ∉ A_prev := by
    intro h; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val (hz_inj hjeq); simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    dsimp only [qIdx] at this; omega
  have hAprev_disj_Abar : Disjoint A_prev Abar := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv1
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let Hcl := cloneGraph (Gs q) X R hRX
  let Bad : Finset (Fin n) := Abar.filter fun v => ∃ i, q ≤ i ∧ i ≤ p ∧ ∃ j : Fin p, (Gs i).mul (z j) v = 2
  have hBad_le : Bad.card ≤ p - q := hGs_v
  have hclean_ne : (X \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : X.card ≤ Bad.card := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    change p - q < X.card at hX_gt
    omega
  obtain ⟨v0, hv0⟩ := hclean_ne
  obtain ⟨hv0X, hv0_notBad⟩ := Finset.mem_sdiff.mp hv0
  have hv0Abar : v0 ∈ Abar := hX_sub_Abar hv0X
  have hv0_notR : v0 ∉ R := fun h => hv0_notBad (Finset.mem_filter.mpr ⟨hv0Abar, q, le_rfl, hq_le, qIdx, (Finset.mem_filter.mp h).2⟩)
  have hv0_no_mul2 : ∀ i, q ≤ i → i ≤ p → ∀ j : Fin p, (Gs i).mul (z j) v0 ≤ 1 := by
    intro i hi1 hi2 j
    have hle2 := hGs_mul2 i hi1 hi2 j v0 hv0Abar
    have hne2 : (Gs i).mul (z j) v0 ≠ 2 := fun h => hv0_notBad (Finset.mem_filter.mpr ⟨hv0Abar, i, hi1, hi2, j, h⟩)
    omega
  have hpm_sub := hhypo (Sum.inl ⟨v0, hv0X⟩)
  let Ssub : Finset (X ⊕ R) := univ.erase (Sum.inl ⟨v0, hv0X⟩)
  have hpm_S : HasPerfectMatching (Hclᶜ.induce {a : X ⊕ R | a ∈ Ssub}) := by
    let eS : {a : X ⊕ R | a ≠ Sum.inl ⟨v0, hv0X⟩} ≃ {a : X ⊕ R | a ∈ Ssub} :=
      { toFun := fun ⟨a, ha⟩ => ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩
        invFun := fun ⟨a, ha⟩ => ⟨a, Finset.ne_of_mem_erase (show a ∈ univ.erase (Sum.inl ⟨v0, hv0X⟩) from ha)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    obtain ⟨m, hminv, hmadj⟩ := hpm_sub
    exact ⟨fun a => eS (m (eS.symm a)), fun a => by simp [hminv], fun a => hmadj (eS.symm a)⟩
  obtain ⟨ps, hps_mem, hps_cnt, hps_unord⟩ := pairs_of_clone_pm (Gs q) (z qIdx) X R hRX hzq_notX hmul_zq Ssub hpm_S
  have hnev : ∀ p' ∈ ps, p'.1 ≠ z qIdx ∧ p'.2 ≠ z qIdx := fun p' hp' =>
    ⟨fun h => hzq_notX (h ▸ (hps_mem p' hp').1), fun h => hzq_notX (h ▸ (hps_mem p' hp').2.1)⟩
  have hcap : ∀ x : Fin n, x ≠ z qIdx → countInPairs x ps ≤ (Gs q).mul (z qIdx) x := by
    intro x _
    rw [hps_cnt x]
    by_cases hxX : x ∈ X
    · rw [hmul_zq x hxX]
      by_cases hxR : x ∈ R
      · have h1 : (if ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∈ Ssub then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have h2 : (if ∃ hx : x ∈ R, Sum.inr ⟨x, hx⟩ ∈ Ssub then 1 else 0) ≤ 1 := by split_ifs <;> omega
        rw [if_pos hxR]; omega
      · rw [if_neg hxR, if_neg (fun (h : ∃ hx : x ∈ R, Sum.inr ⟨x, hx⟩ ∈ Ssub) => hxR h.1)]; split_ifs <;> omega
    · have hxR : x ∉ R := fun h => hxX (hRX h)
      rw [if_neg (fun (h : ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∈ Ssub) => hxX h.1),
        if_neg (fun (h : ∃ hx : x ∈ R, Sum.inr ⟨x, hx⟩ ∈ Ssub) => hxR h.1)]; omega
  obtain ⟨hM1_imm, hM1_v, hM1_off, hM1_deg_off, hM1_deg_v⟩ :=
    splitOffList_props (Gs q) G (z qIdx) ps (hGs_imm q le_rfl hq_le) hnev hcap
  set M1 := splitOffList (Gs q) (z qIdx) ps
  have hno_loops : ∀ x, (ps.filter fun p' => p'.1 = x ∧ p'.2 = x).length = 0 := by
    intro x; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p' hp' h; simp only [decide_eq_true_eq] at h
    exact (hps_mem p' hp').2.2.1 (h.1.trans h.2.symm)
  have hv0z : v0 ≠ z qIdx := fun h => hzq_notX (h ▸ hv0X)
  have hM1_v0 : M1.mul (z qIdx) v0 = 1 := by
    rw [hM1_v v0 hv0z, hps_cnt v0, hmul_zq v0 hv0X, if_neg hv0_notR]
    rw [if_neg (fun ⟨_, h⟩ => Finset.ne_of_mem_erase h rfl), if_neg (fun ⟨h, _⟩ => hv0_notR h)]
  have hM1_otherAbar : ∀ x ∈ Abar, x ≠ v0 → M1.mul (z qIdx) x = 0 := by
    intro x hxAbar hxv0
    have hxz : x ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hxAbar).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    rw [hM1_v x hxz, hps_cnt x]
    by_cases hxX : x ∈ X
    · rw [hmul_zq x hxX]
      have hmemL : Sum.inl ⟨x, hxX⟩ ∈ Ssub := Finset.mem_erase.mpr ⟨fun h => hxv0 (congrArg Subtype.val (Sum.inl.inj h)), Finset.mem_univ _⟩
      by_cases hxR : x ∈ R
      · have hmemR : Sum.inr ⟨x, hxR⟩ ∈ Ssub := Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
        rw [if_pos hxR, if_pos ⟨hxX, hmemL⟩, if_pos ⟨hxR, hmemR⟩]
      · rw [if_neg hxR, if_pos ⟨hxX, hmemL⟩, if_neg (fun ⟨h, _⟩ => hxR h)]
    · have h0 : (Gs q).mul (z qIdx) x = 0 := by by_contra hne; exact hxX (Finset.mem_filter.mpr ⟨hxAbar, by omega⟩)
      omega
  have hM1_even : M1.deg (z qIdx) % 2 = 0 := by
    rw [hM1_deg_v]; have := hGs_degEven q le_rfl hq_le qIdx (by dsimp only [qIdx]; omega); omega
  have hex_s : ∃ s : ℕ, ∃ hs : s < q - 1, 0 < M1.mul (z qIdx) (z ⟨s, by omega⟩) := by
    by_contra hnot; push Not at hnot
    have hsum : M1.deg (z qIdx) = 1 := by
      unfold MGraph.deg; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), hM1_v0]
      have h0 : ∑ x ∈ Finset.univ.erase v0, M1.mul (z qIdx) x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxv0 : x ≠ v0 := Finset.ne_of_mem_erase hx
        by_cases hxAbar : x ∈ Abar
        · exact hM1_otherAbar x hxAbar hxv0
        · have hxA : x ∈ A := by by_contra h; exact hxAbar (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
          by_cases hjeq : j.val = q - 1
          · have : z j = z qIdx := congrArg z (Fin.ext hjeq); rw [this, M1.loopless]
          · by_cases hjlt : j.val < q - 1
            · have hjeq2 : (⟨j.val, by omega⟩ : Fin p) = j := Fin.ext rfl
              have := hnot j.val hjlt; rw [hjeq2] at this; omega
            · have hjz : z j ≠ z qIdx := fun h => hjeq (congrArg Fin.val (hz_inj h))
              rw [hM1_v (z j) hjz]
              have hz0 := hGs_degZero q le_rfl hq_le j (by omega)
              have hle : (Gs q).mul (z j) (z qIdx) ≤ (Gs q).deg (z j) :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
              rw [(Gs q).symm] at hle; omega
      omega
    omega
  set s := Nat.find hex_s with hs_def
  obtain ⟨hs_lt, hs_pos_raw⟩ := Nat.find_spec hex_s
  rw [← hs_def] at hs_lt
  have hs_pos : 0 < M1.mul (z qIdx) (z ⟨s, by omega⟩) := by convert hs_pos_raw
  have hs_min : ∀ s' < s, ∀ hs' : s' < q - 1, M1.mul (z qIdx) (z ⟨s', by omega⟩) = 0 := by
    intro s' hlt hs'
    have h := Nat.find_min hex_s hlt
    push Not at h; have := h hs'; omega
  let sIdx : Fin p := ⟨s, by omega⟩
  have hsz : z sIdx ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [sIdx, qIdx] at this; omega
  have hsv0 : z sIdx ≠ v0 := fun h => (Finset.mem_sdiff.mp hv0Abar).2 (h ▸ Finset.mem_image.mpr ⟨sIdx, Finset.mem_univ _, rfl⟩)
  set M2 := M1.splitOff (z sIdx) (z qIdx) v0
  have hM2_imm : M2.Immerses G :=
    MGraph.immerses_splitOff hM1_imm (z sIdx) (z qIdx) v0 hsz hv0z.symm (by rw [M1.symm]; exact hs_pos) (by omega) (fun h => absurd h hsv0)
  have hM2_even : M2.deg (z qIdx) % 2 = 0 := by
    rw [MGraph.deg_splitOff M1 (z sIdx) (z qIdx) v0 hsz hv0z.symm (by rw [M1.symm]; exact hs_pos) (by omega) (fun h => absurd h hsv0) (z qIdx), if_pos rfl]
    omega
  have hM2_supp : ∀ x, 0 < M2.mul (z qIdx) x → x ∈ A_prev := by
    intro x hx
    have hxz : x ≠ z qIdx := fun h => by subst h; rw [M2.loopless] at hx; omega
    rw [mul_splitOff_at_v M1 (z sIdx) (z qIdx) v0 x hsz hv0z.symm hxz] at hx
    by_cases hxAbar : x ∈ Abar
    · by_cases hxv0 : x = v0
      · subst hxv0; dsimp only [countInPair] at hx; rw [if_pos rfl, hM1_v0] at hx; omega
      · rw [hM1_otherAbar x hxAbar hxv0] at hx; omega
    · have hxA : x ∈ A := by by_contra h; exact hxAbar (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
      have hjlt : j.val < q := by
        by_contra hge
        have h1 : M1.mul (z qIdx) (z j) ≤ (Gs q).mul (z qIdx) (z j) := by rw [hM1_v (z j) hxz]; omega
        have hz0 := hGs_degZero q le_rfl hq_le j (by omega)
        have hle : (Gs q).mul (z j) (z qIdx) ≤ (Gs q).deg (z j) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [(Gs q).symm] at hle; omega
      have hjne : j.val ≠ q - 1 := fun h => hxz (congrArg z (Fin.ext h))
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  obtain ⟨Mprev, hMp_imm, hMp_zq0, hMp_deg_out, hMp_deg_par, hMp_mul_out, hMp_mul_mono⟩ :=
    arbitrary_suppress M2 G (z qIdx) A_prev hzq_not_Aprev hM2_imm hM2_even hM2_supp
  let Gs' : ℕ → MGraph n := fun i => if i = q - 1 then Mprev else Gs i
  have hM1_no_new_A : ∀ j : Fin p, ∀ v ∈ Abar, z j ≠ z qIdx → M1.mul (z j) v = (Gs q).mul (z j) v := by
    intro j v hv hjz
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hjv : z j ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [hM1_off (z j) v hjz hvz hjv]
    have h0 : countUnordPairs (z j) v ps = 0 := by
      unfold countUnordPairs; rw [List.sum_eq_zero_iff]
      intro c hc; rw [List.mem_map] at hc; obtain ⟨p', hp', rfl⟩ := hc
      dsimp only [countUnordPair]; rw [if_neg]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (Finset.mem_sdiff.mp (hX_sub_Abar (hps_mem p' hp').1)).2 (h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · exact (Finset.mem_sdiff.mp (hX_sub_Abar (hps_mem p' hp').2.1)).2 (h2 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    omega
  have hMp_cross : ∀ j : Fin p, j.val < q - 1 → ∀ v ∈ Abar,
      Mprev.mul (z j) v = (Gs q).mul (z j) v + (if j = sIdx ∧ v = v0 then 1 else 0) := by
    intro j hj v hv
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hjz : z j ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
    have hjv : z j ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [hMp_mul_out (z j) v (Or.inr (Finset.disjoint_right.mp hAprev_disj_Abar hv)) hjz hvz,
      mul_splitOff_off_v M1 (z sIdx) (z qIdx) v0 (z j) v hjz hvz hjv, hM1_no_new_A j v hv hjz]
    dsimp only [countUnordPair]
    have hnot2 : ¬ (z sIdx = v ∧ v0 = z j) := fun ⟨h, _⟩ =>
      (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨sIdx, Finset.mem_univ _, rfl⟩)
    have heq1 : (z sIdx = z j ∧ v0 = v) ↔ (j = sIdx ∧ v = v0) :=
      ⟨fun ⟨h1, h2⟩ => ⟨(hz_inj h1).symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨congrArg z h1.symm, h2.symm⟩⟩
    by_cases h : j = sIdx ∧ v = v0
    · rw [if_pos (Or.inl (heq1.mpr h)), if_pos h]
    · rw [if_neg (by rintro (h1 | h2); exact h (heq1.mp h1); exact hnot2 h2), if_neg h]
  have hMp_Abar_le1 : ∀ u ∈ Abar, ∀ v ∈ Abar, Mprev.mul u v ≤ 1 := by
    intro u hu v hv
    have huz : u ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    rw [hMp_mul_out u v (Or.inl (Finset.disjoint_right.mp hAprev_disj_Abar hu)) huz hvz]
    by_cases huv : u = v
    · subst huv; rw [M2.loopless]; omega
    · rw [mul_splitOff_off_v M1 (z sIdx) (z qIdx) v0 u v huz hvz huv]
      have h0c : countUnordPair u v (z sIdx, v0) = 0 := by
        dsimp only [countUnordPair]; rw [if_neg]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_image.mpr ⟨sIdx, Finset.mem_univ _, rfl⟩)
        · exact (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨sIdx, Finset.mem_univ _, rfl⟩)
      rw [h0c, add_zero, hM1_off u v huz hvz huv]
      by_cases h0 : (Gs q).mul u v = 0
      · have := hps_unord u v; omega
      · have hle1 := hGs_simp q le_rfl hq_le u hu v hv
        have hc0 : countUnordPairs u v ps = 0 := by
          unfold countUnordPairs; rw [List.sum_eq_zero_iff]
          intro c hc; rw [List.mem_map] at hc; obtain ⟨p', hp', rfl⟩ := hc
          dsimp only [countUnordPair]; rw [if_neg]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h0 (hps_mem p' hp').2.2.2
          · rw [(Gs q).symm] at h0; exact h0 (hps_mem p' hp').2.2.2
        omega
  have hMp_z_ge_zero : ∀ j : Fin p, q - 1 ≤ j.val → Mprev.deg (z j) = 0 := by
    intro j hj
    by_cases hjeq : j.val = q - 1
    · have : z j = z qIdx := congrArg z (Fin.ext hjeq); rw [this]; exact hMp_zq0
    · have hjz : z j ≠ z qIdx := fun h => hjeq (congrArg Fin.val (hz_inj h))
      have hj_not_Aprev : z j ∉ A_prev := by
        intro h; obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp h
        have := congrArg Fin.val (hz_inj hkeq); simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
      rw [hMp_deg_out (z j) hj_not_Aprev hjz,
        MGraph.deg_splitOff M1 (z sIdx) (z qIdx) v0 hsz hv0z.symm (by rw [M1.symm]; exact hs_pos) (by omega) (fun h => absurd h hsv0) (z j),
        if_neg hjz, if_neg (fun h => hsv0 h.2), hM1_deg_off (z j) hjz, hno_loops (z j), mul_zero, Nat.sub_zero]
      exact hGs_degZero q le_rfl hq_le j (by omega)
  have hs_gt0_r : 0 < s → rVal (q - 1 - 1) + 1 = rVal (q - 1) := by
    intro hs0
    have hz0_mul : M1.mul (z qIdx) (z z0Idx) = 0 := hs_min 0 hs0 (by omega)
    have hq0_mul : (Gs q).mul (z qIdx) (z z0Idx) = 0 := by
      have hz1_notX : z z0Idx ∉ X := fun h =>
        (Finset.mem_sdiff.mp (hX_sub_Abar h)).2 (Finset.mem_image.mpr ⟨z0Idx, Finset.mem_univ _, rfl⟩)
      have hcnt0 : countInPairs (z z0Idx) ps = 0 := by
        rw [hps_cnt, if_neg (fun ⟨h, _⟩ => hz1_notX h), if_neg (fun ⟨h, _⟩ => hz1_notX (hRX h))]
      have hne0 : z z0Idx ≠ z qIdx := fun h => by
        have := congrArg Fin.val (hz_inj h); dsimp only [qIdx, z0Idx] at this; omega
      rw [hM1_v _ hne0, hcnt0, Nat.sub_zero] at hz0_mul; exact hz0_mul
    have hnadj : ¬ G.Adj z1 (z qIdx) := by
      intro hadj
      have hmono := hGs_monoA z0Idx qIdx (by dsimp only [z0Idx]; omega) (by dsimp only [qIdx]; omega)
      dsimp only [z0Idx] at hmono hq0_mul
      rw [hz_0 (by omega)] at hmono hq0_mul
      simp only [MGraph.ofSimple, hadj, ↓reduceIte] at hmono
      rw [(Gs q).symm] at hq0_mul; omega
    have hset : (univ.filter fun j : Fin p => j.val ≤ q - 1 ∧ ¬ G.Adj z1 (z j)) =
        insert qIdx (univ.filter fun j : Fin p => j.val ≤ q - 1 - 1 ∧ ¬ G.Adj z1 (z j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [qIdx]
      constructor
      · rintro ⟨hle, hna⟩
        by_cases heq : j.val = q - 1
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hna⟩
      · rintro (heq | ⟨hle, hna⟩)
        · have hjeq : j = qIdx := Fin.ext heq; rw [hjeq]; exact ⟨le_rfl, hnadj⟩
        · exact ⟨by omega, hna⟩
    dsimp only [rVal]
    rw [hset, Finset.card_insert_of_notMem (by simp [qIdx]; omega)]
  refine ⟨Gs', by omega, by dsimp only [Gs']; rw [if_neg (by omega)]; exact hGsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2; dsimp only [Gs']; split_ifs with h; exact hMp_imm; exact hGs_imm i (by omega) hi2
  · intro i hi1 hi2 v hv; dsimp only [Gs']; split_ifs with h
    · have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
      rw [hMp_deg_out v (Finset.disjoint_right.mp hAprev_disj_Abar hv) hvz,
        MGraph.deg_splitOff M1 (z sIdx) (z qIdx) v0 hsz hv0z.symm (by rw [M1.symm]; exact hs_pos) (by omega) (fun h => absurd h hsv0) v,
        if_neg hvz, if_neg (fun h => hsv0 h.2), hM1_deg_off v hvz, hno_loops v, mul_zero, Nat.sub_zero]
      exact hGs_degAbar q le_rfl hq_le v hv
    · exact hGs_degAbar i (by omega) hi2 v hv
  · intro i hi1 hi2 j hj; dsimp only [Gs']; split_ifs with h
    · subst h
      have hjz : z j ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
      rw [hMp_deg_par (z j) hjz,
        MGraph.deg_splitOff M1 (z sIdx) (z qIdx) v0 hsz hv0z.symm (by rw [M1.symm]; exact hs_pos) (by omega) (fun h => absurd h hsv0) (z j),
        if_neg hjz, if_neg (fun h => hsv0 h.2), hM1_deg_off (z j) hjz, hno_loops (z j), mul_zero, Nat.sub_zero]
      exact hGs_degEven q le_rfl hq_le j (by omega)
    · exact hGs_degEven i (by omega) hi2 j hj
  · intro i hi1 hi2 j hj; dsimp only [Gs']; split_ifs with h
    · subst h; exact hMp_z_ge_zero j hj
    · exact hGs_degZero i (by omega) hi2 j hj
  · intro u hu v hv; dsimp only [Gs']; rw [if_pos rfl]
    have huz : u ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    have hvz : v ≠ z qIdx := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨qIdx, Finset.mem_univ _, rfl⟩)
    refine (hGs_monoAbar u hu v hv).trans (le_trans ?_ (hMp_mul_mono u v huz hvz))
    by_cases huv : u = v
    · subst huv; rw [(Gs q).loopless, M2.loopless]
    · rw [mul_splitOff_off_v M1 (z sIdx) (z qIdx) v0 u v huz hvz huv, hM1_off u v huz hvz huv]; omega
  · intro j hj v hv; dsimp only [Gs']; rw [if_pos rfl, hMp_cross j hj v hv]
    have := hGs_monoCross j (by omega) v hv; omega
  · intro j k hj hk; dsimp only [Gs']; rw [if_pos rfl]
    have hjz : z j ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
    have hkz : z k ≠ z qIdx := fun h => by have := congrArg Fin.val (hz_inj h); dsimp only [qIdx] at this; omega
    refine (hGs_monoA j k (by omega) (by omega)).trans (le_trans ?_ (hMp_mul_mono (z j) (z k) hjz hkz))
    by_cases hjk : z j = z k
    · rw [hjk, (Gs q).loopless, M2.loopless]
    · rw [mul_splitOff_off_v M1 (z sIdx) (z qIdx) v0 (z j) (z k) hjz hkz hjk, hM1_off (z j) (z k) hjz hkz hjk]; omega
  · intro i hi1 hi2 u hu v hv; dsimp only [Gs']; split_ifs with h
    · exact hMp_Abar_le1 u hu v hv
    · exact hGs_simp i (by omega) hi2 u hu v hv
  · intro i hi1 hi2 j v hv; dsimp only [Gs']; split_ifs with h
    · by_cases hj : j.val < q - 1
      · rw [hMp_cross j hj v hv]
        by_cases hcond : j = sIdx ∧ v = v0
        · rw [if_pos hcond, hcond.2]; have := hv0_no_mul2 q le_rfl hq_le j; omega
        · rw [if_neg hcond, add_zero]; exact hGs_mul2 q le_rfl hq_le j v hv
      · have h0 := hMp_z_ge_zero j (by omega)
        have hle : Mprev.mul (z j) v ≤ Mprev.deg (z j) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
    · exact hGs_mul2 i (by omega) hi2 j v hv
  · intro j hj1 hj2; simp only [Gs', ↓reduceIte]
    have h1 := hGs_iv j hj1 (by omega)
    have hr_mono : rVal (q - 1 - 1) ≤ rVal (q - 1) :=
      Finset.card_le_card fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hk).2.1; omega, (Finset.mem_filter.mp hk).2.2⟩
    by_cases hjs : j = sIdx
    · have hs_gt0 : 0 < s := by have := congrArg Fin.val hjs; dsimp only [sIdx] at this; omega
      have hr_drop := hs_gt0_r hs_gt0
      have hsub_ins : (Abar.filter fun v => Mprev.mul (z j) v = 2) ⊆
          insert v0 (Abar.filter fun v => (Gs q).mul (z j) v = 2) := by
        intro v hv; obtain ⟨hvAbar, h2⟩ := Finset.mem_filter.mp hv
        rw [hMp_cross j hj2 v hvAbar] at h2
        rw [Finset.mem_insert]
        by_cases hvv0 : v = v0
        · exact Or.inl hvv0
        · rw [if_neg (fun h => hvv0 h.2), add_zero] at h2
          exact Or.inr (Finset.mem_filter.mpr ⟨hvAbar, h2⟩)
      have hle := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
      have hr_le : rVal (q - 1) ≤ rp := Finset.card_le_card fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
      dsimp only [Abar, A, rVal, rp] at h1 hr_mono hr_drop hr_le hle ⊢
      omega
    · have hfil : (Abar.filter fun v => Mprev.mul (z j) v = 2) = (Abar.filter fun v => (Gs q).mul (z j) v = 2) := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [hMp_cross j hj2 v h1, if_neg (fun h => hjs h.1), add_zero] at h2; exact h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, by rw [hMp_cross j hj2 v h1, if_neg (fun h => hjs h.1), add_zero]; exact h2⟩⟩
      rw [hfil]
      dsimp only [Abar, A, rVal, rp] at h1 hr_mono ⊢
      omega
  · intro hq1; simp only [Gs', ↓reduceIte]
    have hsub_ins : (Abar.filter fun v => Mprev.mul (z z0Idx) v = 2) ⊆
        insert v0 (Abar.filter fun v => (Gs q).mul (z z0Idx) v = 2) := by
      intro v hv; obtain ⟨hvAbar, h2⟩ := Finset.mem_filter.mp hv
      rw [hMp_cross z0Idx hq1 v hvAbar] at h2
      rw [Finset.mem_insert]
      by_cases hvv0 : v = v0
      · exact Or.inl hvv0
      · rw [if_neg (fun h => hvv0 h.2), add_zero] at h2
        exact Or.inr (Finset.mem_filter.mpr ⟨hvAbar, h2⟩)
    have hle := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
    have h0 := hGs_iv0 hq_pos
    dsimp only [Abar, A, z0Idx] at hle h0 ⊢; omega
  · have hsub_v : (Abar.filter fun v => ∃ i, q - 1 ≤ i ∧ i ≤ p ∧ ∃ j : Fin p, (Gs' i).mul (z j) v = 2) ⊆
        insert v0 Bad := by
      intro v hv
      obtain ⟨hvAbar, i, hi1, hi2, j, hjmul⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_insert]
      by_cases hvv0 : v = v0
      · exact Or.inl hvv0
      · right; refine Finset.mem_filter.mpr ⟨hvAbar, ?_⟩
        dsimp only [Gs'] at hjmul
        split_ifs at hjmul with heq
        · by_cases hj : j.val < q - 1
          · rw [hMp_cross j hj v hvAbar, if_neg (fun h => hvv0 h.2), add_zero] at hjmul
            exact ⟨q, le_rfl, hq_le, j, hjmul⟩
          · have h0 := hMp_z_ge_zero j (by omega)
            have hle : Mprev.mul (z j) v ≤ Mprev.deg (z j) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            omega
        · exact ⟨i, by omega, hi2, j, hjmul⟩
    have hle := (Finset.card_le_card hsub_v).trans (Finset.card_insert_le _ _)
    dsimp only [Bad, Abar, A] at hle hBad_le ⊢
    omega

/-- Final common-neighbors step of `lemma_mainmindeg`: given `z : Fin p → Fin n` (`1 ≤ p < t`)
and `W ⊆ Abar` of size `≥ t - p` satisfying the non-neighbor bounds into `B`, `G` immerses `K_t`. -/
lemma finish_mainmindeg {n t p : ℕ} (ht : 8 ≤ t) (G : SimpleGraph (Fin n)) (z1 : Fin n)
    (hp_ge1 : 1 ≤ p) (hp_lt : p < t) (z : Fin p → Fin n) (hz_inj : Function.Injective z)
    (hz_0 : ∀ h0 : 0 < p, z ⟨0, h0⟩ = z1)
    (hz_bound : ∀ i : Fin p, 1 ≤ i.val →
      (((univ.filter (G.Adj z1)) \ univ.image z).filter fun w => ¬ G.Adj (z i) w).card ≤
        p + (i.val + 1) + (univ.filter fun j : Fin p => j.val ≤ i.val ∧ ¬ G.Adj z1 (z j)).card)
    (hB_card : 10 * t - p + (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card ≤
      ((univ.filter (G.Adj z1)) \ univ.image z).card)
    (W : Finset (Fin n)) (hdisj_AW : Disjoint (univ.image z) W)
    (hW_ge_tp : t - p ≤ W.card) (hW_le : W.card ≤ t - 1)
    (hW_main : ∀ v ∈ W,
      (((univ.filter (G.Adj z1)) \ univ.image z).filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤
        W.card + 2 * p + (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card) :
    ImmersesComplete G t := by
  let A : Finset (Fin n) := univ.image z
  let B : Finset (Fin n) := (univ.filter (G.Adj z1)) \ A
  let rp : ℕ := (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card
  let z0Idx : Fin p := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp_ge1⟩
  have hA_card : A.card = p := by rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨What, hWhat_sub, hWhat_card⟩ := Finset.exists_subset_card_eq hW_ge_tp
  let Mset : Finset (Fin n) := A ∪ What
  let MM : Finset (Fin n) := B \ What
  have hdisj_AWhat : Disjoint A What := Finset.disjoint_of_subset_right hWhat_sub hdisj_AW
  have hMset_card : Mset.card = t := by
    rw [Finset.card_union_of_disjoint hdisj_AWhat, hA_card, hWhat_card]; omega
  have hdisj_MMM : Disjoint Mset MM := by
    rw [Finset.disjoint_left]; intro u huM huMM
    obtain ⟨huB, huNotWhat⟩ := Finset.mem_sdiff.mp huMM
    rcases Finset.mem_union.mp huM with huA | huWhat
    · exact (Finset.mem_sdiff.mp huB).2 huA
    · exact huNotWhat huWhat
  have hMM_card : 9 * t + rp ≤ MM.card := by
    have hsub : B ⊆ MM ∪ What := fun u hu => by
      by_cases h : u ∈ What; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change 10 * t - p + rp ≤ B.card at hB_card
    omega
  have hnondeg_MM : ∀ u ∈ Mset, (MM.filter fun w => ¬ G.Adj u w).card ≤ 3 * t - 3 + rp := by
    intro u hu
    rcases Finset.mem_union.mp hu with huA | huWhat
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
      by_cases hi0 : i.val = 0
      · have hzi : z i = z1 := by rw [show i = z0Idx from Fin.ext hi0]; exact hz_0 (by omega)
        rw [hzi]
        have h0 : (MM.filter fun w => ¬ G.Adj z1 w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro w hw hna
          exact hna (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1).2
        rw [h0, Finset.card_empty]; omega
      · have hsub : (MM.filter fun w => ¬ G.Adj (z i) w) ⊆ B.filter fun w => ¬ G.Adj (z i) w :=
          fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩
        have h1 := Finset.card_le_card hsub
        have h2 := hz_bound i (by omega)
        have hr_le : (univ.filter fun j : Fin p => j.val ≤ i.val ∧ ¬ G.Adj z1 (z j)).card ≤ rp :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
        have hi_lt := i.isLt
        dsimp only [A, B, rp] at h1 h2 hr_le ⊢; omega
    · have hsub : (MM.filter fun w => ¬ G.Adj u w) ⊆ B.filter fun w => w ≠ u ∧ ¬ G.Adj u w := by
        intro w hw
        obtain ⟨hwMM, hna⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwB, hwNotWhat⟩ := Finset.mem_sdiff.mp hwMM
        exact Finset.mem_filter.mpr ⟨hwB, fun h => hwNotWhat (h ▸ huWhat), hna⟩
      have h1 := Finset.card_le_card hsub
      have h2 := hW_main u (hWhat_sub huWhat)
      dsimp only [A, B, rp] at h1 h2 ⊢; omega
  have hcn : ∀ u ∈ Mset, ∀ v ∈ Mset, u ≠ v →
      2 * t - 1 ≤ (MM.filter fun w => G.Adj u w ∧ G.Adj v w).card := by
    intro u hu v hv _
    have hsub : MM ⊆ (MM.filter fun w => G.Adj u w ∧ G.Adj v w) ∪
        ((MM.filter fun w => ¬ G.Adj u w) ∪ (MM.filter fun w => ¬ G.Adj v w)) := by
      intro w hw; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> tauto
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h2 := hnondeg_MM u hu
    have h3 := hnondeg_MM v hv
    have hrp_le_p : rp ≤ p := by
      calc rp ≤ (univ : Finset (Fin p)).card := Finset.card_le_univ _
        _ = p := Fintype.card_fin p
    omega
  have : Nonempty (Fin n) := ⟨z1⟩
  exact imm_of_common_neighbors G t Mset MM hdisj_MMM (le_of_eq hMset_card.symm) hcn

/-- **Gauthier–Le–Wollan Lemma 3.3 specialized to `d = 10 * t` (`t ≥ 8`)**:
Every `10 * t`-deficient Eulerian simple graph on `Fin n` (`n ≥ 1`) immerses `K_t`! -/
lemma lemma_mainmindeg (t : ℕ) (ht : 8 ≤ t) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
      (∀ v : Fin n, gdeg G v % 2 = 0) →
      (∑ v : Fin n, (10 * t - gdeg G v)) < 10 * t →
      ImmersesComplete G t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn heul hdef
    by_contra hno
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨z1, hz1_deg⟩ := lemma_exstart hn G (10 * t) hdef
    let ValidSeq (p : ℕ) (z : Fin p → Fin n) : Prop :=
      Function.Injective z ∧ (∀ h0 : 0 < p, z ⟨0, h0⟩ = z1) ∧
      let A : Finset (Fin n) := univ.image z
      let B : Finset (Fin n) := (univ.filter (G.Adj z1)) \ A
      ∀ i : Fin p, 1 ≤ i.val →
        (B.filter fun w => ¬ G.Adj (z i) w).card ≤
          p + (i.val + 1) + (univ.filter fun j : Fin p => j.val ≤ i.val ∧ ¬ G.Adj z1 (z j)).card
    have hex_p1 : ∃ z : Fin 1 → Fin n, ValidSeq 1 z := by
      refine ⟨fun _ => z1, fun a b _ => Subsingleton.elim a b, fun _ => rfl, fun i hi => by omega⟩
    let Pset : Finset ℕ := (Finset.range t).filter fun p => 1 ≤ p ∧ ∃ z : Fin p → Fin n, ValidSeq p z
    have hPset_ne : Pset.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hex_p1⟩⟩
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image Pset id hPset_ne
    have hp_lt : p < t := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    obtain ⟨hp_ge1, z, hz_inj, hz_0, hz_bound⟩ := (Finset.mem_filter.mp hp_mem).2
    let A : Finset (Fin n) := univ.image z
    let B : Finset (Fin n) := (univ.filter (G.Adj z1)) \ A
    let Abar : Finset (Fin n) := univ \ A
    let rVal : ℕ → ℕ := fun k => (univ.filter fun j : Fin p => j.val ≤ k ∧ ¬ G.Adj z1 (z j)).card
    let rp : ℕ := (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card
    let z0Idx : Fin p := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp_ge1⟩
    have hrp_eq : rp = rVal (p - 1) := by
      dsimp only [rp, rVal]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨by have := j.isLt; omega, h⟩, fun h => h.2⟩
    have hrp_pos : 1 ≤ rp := by
      refine Finset.card_pos.mpr ⟨z0Idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [z0Idx]; rw [hz_0 (by omega)]; exact G.loopless.irrefl z1
    have hrp_le_p : rp ≤ p := by
      calc rp ≤ (univ : Finset (Fin p)).card := Finset.card_le_univ _
        _ = p := Fintype.card_fin p
    have hA_card : A.card = p := by rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
    have hB_card : 10 * t - p + rp ≤ B.card := by
      have hNA : ((univ.filter (G.Adj z1)) ∩ A).card = p - rp := by
        have hpart := card_filter_add_not (univ : Finset (Fin p)) (fun j : Fin p => G.Adj z1 (z j))
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hbij : ((univ.filter (G.Adj z1)) ∩ A).card = (univ.filter fun j : Fin p => G.Adj z1 (z j)).card := by
          refine Finset.card_bij (fun x hx => (Finset.mem_image.mp (Finset.mem_inter.mp hx).2).choose) ?_ ?_ ?_
          · intro x hx
            have hspec := (Finset.mem_image.mp (Finset.mem_inter.mp hx).2).choose_spec
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2⟩
          · intro x1 hx1 x2 hx2 heq
            have h1 := (Finset.mem_image.mp (Finset.mem_inter.mp hx1).2).choose_spec.2
            have h2 := (Finset.mem_image.mp (Finset.mem_inter.mp hx2).2).choose_spec.2
            rw [← h1, ← h2, heq]
          · intro j hj
            have hzj : z j ∈ (univ.filter (G.Adj z1)) ∩ A :=
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
                Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
            refine ⟨z j, hzj, hz_inj (Finset.mem_image.mp (Finset.mem_inter.mp hzj).2).choose_spec.2⟩
        change ((univ.filter (G.Adj z1)) ∩ A).card = p - (univ.filter fun j : Fin p => ¬ G.Adj z1 (z j)).card
        omega
      have hB_eq : B.card = gdeg G z1 - ((univ.filter (G.Adj z1)) ∩ A).card := by
        unfold gdeg; dsimp only [B]; rw [← Finset.sdiff_inter_self_left, Finset.card_sdiff_of_subset Finset.inter_subset_left]
      omega
    have hB_sub_Abar : B ⊆ Abar := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
    have hex_q : ∃ q : ℕ, ∃ Gs : ℕ → MGraph n, ValidState G z1 z hp_ge1 q Gs := by
      refine ⟨p, fun _ => MGraph.ofSimple G, le_rfl, rfl,
        fun _ _ _ => MGraph.immerses_self G,
        fun _ _ _ v _ => MGraph.deg_ofSimple G v,
        fun _ _ _ j _ => by rw [MGraph.deg_ofSimple]; exact heul (z j),
        fun i hi1 hi2 j hj => by have := j.isLt; omega,
        fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
        fun _ _ _ u _ v _ => by simp only [MGraph.ofSimple]; split_ifs <;> omega,
        fun _ _ _ j v _ => by simp only [MGraph.ofSimple]; split_ifs <;> omega,
        fun j _ _ => by
          have h0 : (Abar.filter fun v => (MGraph.ofSimple G).mul (z j) v = 2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro v _
            by_cases h : G.Adj (z j) v <;> simp [MGraph.ofSimple, h]
          rw [h0]; simp,
        fun _ => by
          have h0 : (Abar.filter fun v => (MGraph.ofSimple G).mul (z z0Idx) v = 2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro v _
            by_cases h : G.Adj (z z0Idx) v <;> simp [MGraph.ofSimple, h]
          rw [h0]; simp,
        by
          have h0 : (Abar.filter fun v => ∃ i, p ≤ i ∧ i ≤ p ∧ ∃ j : Fin p, (MGraph.ofSimple G).mul (z j) v = 2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; rintro v _ ⟨_, _, _, j, hj⟩
            by_cases h : G.Adj (z j) v <;> simp [MGraph.ofSimple, h] at hj
          rw [h0]; simp⟩
    set q := Nat.find hex_q with hq_def
    have hSpec := Nat.find_spec hex_q
    rw [← hq_def] at hSpec
    obtain ⟨Gs, hValid_q⟩ := hSpec
    have hValid_q_keep : ValidState G z1 z hp_ge1 q Gs := hValid_q
    obtain ⟨hq_le, hGsp, hGs_imm, hGs_degAbar, hGs_degEven, hGs_degZero,
      hGs_monoAbar, hGs_monoCross, hGs_monoA, hGs_simp, hGs_mul2, hGs_iv, hGs_iv0, hGs_v⟩ := hValid_q
    have hq_min : ∀ q' < q, ¬ ∃ Gs', ValidState G z1 z hp_ge1 q' Gs' := fun q' hlt => Nat.find_min hex_q hlt
    -- First: `q > 0`, otherwise `Gs 0` on `Abar` is a smaller `10 * t`-deficient Eulerian counterexample!
    have hq_pos : 0 < q := by
      by_contra hq0
      have hqeq : q = 0 := by omega
      have hM0_imm : (Gs 0).Immerses G := hGs_imm 0 (by omega) (by omega)
      have hAbar_ne : Abar.Nonempty := by
        have hB_pos : 0 < B.card := by omega
        obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hB_pos
        exact ⟨b0, hB_sub_Abar hb0⟩
      let m := Abar.card
      have hm_pos : 1 ≤ m := Finset.card_pos.mpr hAbar_ne
      have hm_lt : m < n := by
        dsimp only [m, Abar]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA_card]
        omega
      let eAbar : Fin m ≃ Abar := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let G0 : SimpleGraph (Fin m) :=
        { Adj := fun a b => 0 < (Gs 0).mul (eAbar a).1 (eAbar b).1
          symm := ⟨fun _ _ h => by rw [(Gs 0).symm]; exact h⟩
          loopless := ⟨fun a h => by rw [(Gs 0).loopless] at h; omega⟩ }
      have hG0_deg : ∀ a : Fin m, gdeg G0 a = gdeg G (eAbar a).1 := by
        intro a
        have h1 := hGs_degAbar 0 (by omega) (by omega) (eAbar a).1 (eAbar a).2
        rw [← h1]; unfold gdeg MGraph.deg
        have hA_zero : ∀ v ∈ A, (Gs 0).mul (eAbar a).1 v = 0 := by
          intro v hv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          have hz0 := hGs_degZero 0 (by omega) (by omega) j (by omega)
          rw [(Gs 0).symm]
          by_contra hpos
          have hle : (Gs 0).mul (z j) (eAbar a).1 ≤ (Gs 0).deg (z j) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
        have hsum_Abar : ∑ u : Fin n, (Gs 0).mul (eAbar a).1 u = ∑ u ∈ Abar, (Gs 0).mul (eAbar a).1 u := by
          have hu : (univ : Finset (Fin n)) = Abar ∪ A := by
            dsimp only [Abar]; rw [Finset.sdiff_union_of_subset (Finset.subset_univ A)]
          rw [hu, Finset.sum_union Finset.sdiff_disjoint, Finset.sum_eq_zero hA_zero, add_zero]
        rw [hsum_Abar, Finset.card_filter]
        have heq_sum : ∑ u ∈ Abar, (Gs 0).mul (eAbar a).1 u = ∑ b : Fin m, (Gs 0).mul (eAbar a).1 (eAbar b).1 := by
          rw [← Finset.sum_attach Abar (fun u => (Gs 0).mul (eAbar a).1 u)]
          exact (Fintype.sum_equiv eAbar _ _ (fun _ => rfl)).symm
        rw [heq_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hle1 := hGs_simp 0 (by omega) (by omega) (eAbar a).1 (eAbar a).2 (eAbar b).1 (eAbar b).2
        dsimp only [G0]; split_ifs <;> omega
      have hG0_eul : ∀ a : Fin m, gdeg G0 a % 2 = 0 := fun a => by rw [hG0_deg]; exact heul _
      have hG0_def : (∑ a : Fin m, (10 * t - gdeg G0 a)) < 10 * t := by
        have h1 : ∑ a : Fin m, (10 * t - gdeg G0 a) = ∑ v ∈ Abar, (10 * t - gdeg G v) := by
          rw [← Finset.sum_attach Abar (fun v => 10 * t - gdeg G v)]
          exact Fintype.sum_equiv eAbar _ _ (fun a => by rw [hG0_deg])
        rw [h1]
        have hle := Finset.sum_le_sum_of_subset (f := fun v => 10 * t - gdeg G v) (Finset.subset_univ Abar)
        omega
      have hKt := ih m hm_lt G0 hm_pos hG0_eul hG0_def
      let fEmb : G0 →g (Gs 0).toSimple := ⟨fun a => (eAbar a).1, fun h => h⟩
      have hf_inj : Function.Injective fEmb := fun a b h => eAbar.injective (Subtype.ext h)
      exact hno (MGraph.immersesComplete_of_immerses hM0_imm (imm_of_hom fEmb hf_inj hKt))
    -- Now `1 ≤ q ≤ p`! Set `qIdx := ⟨q - 1, _⟩`, `X`, `R` for `Gs q`.
    let qIdx : Fin p := ⟨q - 1, by omega⟩
    let X : Finset (Fin n) := Abar.filter fun v => 0 < (Gs q).mul (z qIdx) v
    let R : Finset (Fin n) := X.filter fun v => (Gs q).mul (z qIdx) v = 2
    have hRX : R ⊆ X := Finset.filter_subset _ _
    have hX_sub_Abar : X ⊆ Abar := Finset.filter_subset _ _
    have hR_bound : (q = 1 → R.card ≤ p - 1) ∧ (1 < q → R.card ≤ rp - rVal (q - 1)) := by
      have hR_eq : R = Abar.filter fun v => (Gs q).mul (z qIdx) v = 2 := by
        ext v; simp only [R, X, Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      rw [hR_eq]
      constructor
      · intro hq1
        have hq0_eq : qIdx = z0Idx := Fin.ext (by dsimp only [qIdx, z0Idx]; omega)
        have h := hGs_iv0 hq_pos
        dsimp only [z0Idx] at hq0_eq
        rw [← hq0_eq] at h
        dsimp only [Abar, A] at h ⊢; omega
      · intro hqgt
        exact hGs_iv qIdx (by dsimp only [qIdx]; omega) (by dsimp only [qIdx]; omega)
    have hBX_bound : (q = 1 → (B \ X).card = 0) ∧ (1 < q → (B \ X).card ≤ p + q + rVal (q - 1)) := by
      have hBX_sub : B \ X ⊆ B.filter fun w => ¬ G.Adj (z qIdx) w := by
        intro w hw
        obtain ⟨hwB, hwNotX⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_filter.mpr ⟨hwB, fun hadj => hwNotX ?_⟩
        refine Finset.mem_filter.mpr ⟨hB_sub_Abar hwB, ?_⟩
        have hmono := hGs_monoCross qIdx (by dsimp only [qIdx]; omega) w (hB_sub_Abar hwB)
        simp only [MGraph.ofSimple] at hmono; rw [if_pos hadj] at hmono; omega
      constructor
      · intro hq1
        have hzq1 : z qIdx = z1 := by
          have : qIdx = z0Idx := Fin.ext (by dsimp only [qIdx, z0Idx]; omega)
          rw [this]; exact hz_0 (by omega)
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h1 := hBX_sub hw
        have hwB := (Finset.mem_filter.mp h1).1
        have hna := (Finset.mem_filter.mp h1).2
        rw [hzq1] at hna
        exact hna (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwB).1).2
      · intro hqgt
        have h1 := Finset.card_le_card hBX_sub
        have h2 := hz_bound qIdx (by dsimp only [qIdx]; omega)
        dsimp only [qIdx, rVal, A, B] at h1 h2 ⊢; omega
    have hX_big : 3 * t + 3 * R.card ≤ X.card := by
      have hB_le : B.card ≤ X.card + (B \ X).card := by
        have hsub : B ⊆ X ∪ (B \ X) := fun w hw => by
          by_cases h : w ∈ X; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hrq_le : rVal (q - 1) ≤ rp := Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      by_cases hq1 : q = 1
      · have hR1 := hR_bound.1 hq1; have hBX1 := hBX_bound.1 hq1; omega
      · have hqgt : 1 < q := by omega
        have hR2 := hR_bound.2 hqgt; have hBX2 := hBX_bound.2 hqgt; omega
    have hX_noKt : ¬ ImmersesComplete ((Gs q).toSimple.induce {v : Fin n | v ∈ X}) t := by
      intro hKt
      let fEmb : (Gs q).toSimple.induce {v : Fin n | v ∈ X} →g (Gs q).toSimple := ⟨Subtype.val, fun h => h⟩
      exact hno (MGraph.immersesComplete_of_immerses (hGs_imm q le_rfl hq_le) (imm_of_hom fEmb Subtype.val_injective hKt))
    have hno_pm : ¬ HasPerfectMatching (cloneGraph (Gs q) X R hRX)ᶜ := fun hpm =>
      hq_min (q - 1) (by omega) (suppress_pm_step G z1 z hp_ge1 hz_inj q Gs hValid_q_keep hq_pos hpm)
    have hno_hypo : ¬ IsHypomatchable (cloneGraph (Gs q) X R hRX)ᶜ := fun hhypo =>
      hq_min (q - 1) (by omega) (suppress_hypo_step G z1 z hp_ge1 hz_inj hz_0 q Gs hValid_q_keep hq_pos (by change p - q < X.card; omega) hhypo)
    -- Apply `lem_hypo_inside` to `Gs q, X, R`!
    obtain ⟨W, hWX, hW_pos, hW_le, hW_nondeg⟩ :=
      lem_hypo_inside (by omega) (Gs q) X R hRX hX_big hX_noKt hno_pm hno_hypo
    -- **Claim `cl:W-main`** via degree conservation `(Gs q).deg v = gdeg G v`:
    have hW_main : ∀ v ∈ W, (B.filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤ W.card + 2 * p + rp := by
      intro v hvW
      have hvX : v ∈ X := hWX hvW
      have hvAbar : v ∈ Abar := hX_sub_Abar hvX
      have hMq_B : (B.filter fun u => u ≠ v ∧ (Gs q).mul v u = 0).card ≤ W.card + p + q + rp := by
        have hsub : (B.filter fun u => u ≠ v ∧ (Gs q).mul v u = 0) ⊆
            (X.filter fun u => u ≠ v ∧ (Gs q).mul v u = 0) ∪ (B \ X) := by
          intro u hu
          obtain ⟨huB, huv, h0⟩ := Finset.mem_filter.mp hu
          rw [Finset.mem_union]
          by_cases huX : u ∈ X
          · exact Or.inl (Finset.mem_filter.mpr ⟨huX, huv, h0⟩)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨huB, huX⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := hW_nondeg v hvW
        by_cases hq1 : q = 1
        · have hR1 := hR_bound.1 hq1; have hBX1 := hBX_bound.1 hq1; omega
        · have hqgt : 1 < q := by omega
          have hR2 := hR_bound.2 hqgt; have hBX2 := hBX_bound.2 hqgt
          have hrq_le : rVal (q - 1) ≤ rp := Finset.card_le_card fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
          omega
      have hnew_edges_le : (B.filter fun u => ¬ G.Adj v u ∧ 0 < (Gs q).mul v u).card ≤ p - q := by
        have hsub_Abar : (B.filter fun u => ¬ G.Adj v u ∧ 0 < (Gs q).mul v u) ⊆
            (Abar.filter fun u => ¬ G.Adj v u ∧ 0 < (Gs q).mul v u) := fun u hu => by
          obtain ⟨huB, h1, h2⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hB_sub_Abar huB, h1, h2⟩
        have hdeg_eq : (Gs q).deg v = (MGraph.ofSimple G).deg v := by
          rw [MGraph.deg_ofSimple]; exact hGs_degAbar q le_rfl hq_le v hvAbar
        have hsplit_deg : ∀ M : MGraph n, M.deg v = (∑ u ∈ Abar, M.mul v u) + (∑ j : Fin p, M.mul (z j) v) := by
          intro M; unfold MGraph.deg
          have hu : (univ : Finset (Fin n)) = Abar ∪ A := by
            dsimp only [Abar]; rw [Finset.sdiff_union_of_subset (Finset.subset_univ A)]
          rw [hu, Finset.sum_union Finset.sdiff_disjoint]
          congr 1
          rw [Finset.sum_image (fun a _ b _ h => hz_inj h)]
          refine Finset.sum_congr rfl fun j _ => M.symm v (z j)
        have h1 := hsplit_deg (Gs q)
        have h2 := hsplit_deg (MGraph.ofSimple G)
        have hAbar_diff : (Abar.filter fun u => ¬ G.Adj v u ∧ 0 < (Gs q).mul v u).card +
            ∑ u ∈ Abar, (MGraph.ofSimple G).mul v u ≤ ∑ u ∈ Abar, (Gs q).mul v u := by
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u hu => ?_
          have hmono := hGs_monoAbar v hvAbar u hu
          have hle1 := hGs_simp q le_rfl hq_le v hvAbar u hu
          by_cases hadj : G.Adj v u
          · simp [MGraph.ofSimple, hadj] at hmono ⊢; omega
          · by_cases hpos : 0 < (Gs q).mul v u
            · simp [MGraph.ofSimple, hadj, hpos] at hmono ⊢; omega
            · simp [MGraph.ofSimple, hadj, hpos] at hmono ⊢
        have hA_diff : ∑ j : Fin p, (MGraph.ofSimple G).mul (z j) v ≤
            (∑ j : Fin p, (Gs q).mul (z j) v) + (p - q) := by
          have hsplit_p : ∀ f : Fin p → ℕ, ∑ j : Fin p, f j =
              (∑ j ∈ univ.filter (fun j : Fin p => j.val < q), f j) +
              (∑ j ∈ univ.filter (fun j : Fin p => ¬ j.val < q), f j) := fun f =>
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit_p (fun j => (MGraph.ofSimple G).mul (z j) v), hsplit_p (fun j => (Gs q).mul (z j) v)]
          have hlo : ∑ j ∈ univ.filter (fun j : Fin p => j.val < q), (MGraph.ofSimple G).mul (z j) v ≤
              ∑ j ∈ univ.filter (fun j : Fin p => j.val < q), (Gs q).mul (z j) v :=
            Finset.sum_le_sum fun j hj => hGs_monoCross j (Finset.mem_filter.mp hj).2 v hvAbar
          have hhi : ∑ j ∈ univ.filter (fun j : Fin p => ¬ j.val < q), (MGraph.ofSimple G).mul (z j) v ≤ p - q := by
            calc ∑ j ∈ univ.filter (fun j : Fin p => ¬ j.val < q), (MGraph.ofSimple G).mul (z j) v
                ≤ ∑ _j ∈ univ.filter (fun j : Fin p => ¬ j.val < q), 1 :=
                  Finset.sum_le_sum fun j _ => by simp only [MGraph.ofSimple]; split_ifs <;> omega
              _ = (univ.filter fun j : Fin p => ¬ j.val < q).card := by simp
              _ = p - q := by
                  have hlt_card : ((univ : Finset (Fin p)).filter fun j : Fin p => j.val < q).card = q := by
                    trans (univ : Finset (Fin q)).card
                    · refine Finset.card_bij (fun (j : Fin p) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin q)) ?_ ?_ ?_
                      · intro _ _; exact Finset.mem_univ _
                      · intro j1 _ j2 _ h; exact Fin.ext (congrArg (Fin.val (n := q)) h)
                      · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
                    · rw [Finset.card_univ, Fintype.card_fin]
                  have hdisj : Disjoint ((univ : Finset (Fin p)).filter fun j : Fin p => j.val < q)
                      ((univ : Finset (Fin p)).filter fun j : Fin p => ¬ j.val < q) :=
                    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
                  have hunion : ((univ : Finset (Fin p)).filter fun j : Fin p => j.val < q) ∪
                      ((univ : Finset (Fin p)).filter fun j : Fin p => ¬ j.val < q) = univ := by
                    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
                  have hsum := Finset.card_union_of_disjoint hdisj
                  rw [hunion, Finset.card_univ, Fintype.card_fin, hlt_card] at hsum; omega
          omega
        have hsub_c := Finset.card_le_card hsub_Abar
        omega
      have hsub : (B.filter fun u => u ≠ v ∧ ¬ G.Adj v u) ⊆
          (B.filter fun u => u ≠ v ∧ (Gs q).mul v u = 0) ∪ (B.filter fun u => ¬ G.Adj v u ∧ 0 < (Gs q).mul v u) := by
        intro u hu; obtain ⟨huB, huv, hna⟩ := Finset.mem_filter.mp hu
        rw [Finset.mem_union]
        by_cases h0 : (Gs q).mul v u = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨huB, huv, h0⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨huB, hna, by omega⟩)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    -- **Claim 3**: `t - p ≤ W.card` (by maximality of `p`!)
    have hdisj_AW : Disjoint A W := Finset.disjoint_left.mpr fun v hvA hvW =>
      (Finset.mem_sdiff.mp (hX_sub_Abar (hWX hvW))).2 hvA
    have hW_ge_tp : t - p ≤ W.card := by
      by_contra hlt
      let pStar : ℕ := p + W.card
      have hpStar_lt : pStar < t := by omega
      let eW : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let zStar : Fin pStar → Fin n := fun i =>
        if hi : i.val < p then z ⟨i.val, hi⟩ else (eW ⟨i.val - p, by omega⟩).1
      have hzStar_inj : Function.Injective zStar := by
        intro i j hij
        dsimp only [zStar] at hij
        by_cases hi : i.val < p <;> by_cases hj : j.val < p
        · rw [dif_pos hi, dif_pos hj] at hij
          exact Fin.ext (by have := congrArg Fin.val (hz_inj hij); dsimp only at this; exact this)
        · rw [dif_pos hi, dif_neg hj] at hij
          have hmemA : (eW ⟨j.val - p, by omega⟩).1 ∈ A := by
            rw [← hij]; exact Finset.mem_image.mpr ⟨(⟨i.val, hi⟩ : Fin p), Finset.mem_univ _, rfl⟩
          exact absurd hmemA (Finset.disjoint_right.mp hdisj_AW (eW ⟨j.val - p, by omega⟩).2)
        · rw [dif_neg hi, dif_pos hj] at hij
          have hmemA : (eW ⟨i.val - p, by omega⟩).1 ∈ A := by
            rw [hij]; exact Finset.mem_image.mpr ⟨(⟨j.val, hj⟩ : Fin p), Finset.mem_univ _, rfl⟩
          exact absurd hmemA (Finset.disjoint_right.mp hdisj_AW (eW ⟨i.val - p, by omega⟩).2)
        · rw [dif_neg hi, dif_neg hj] at hij
          have := congrArg Fin.val (eW.injective (Subtype.ext hij)); dsimp only at this
          exact Fin.ext (by omega)
      have hzStar_0 : ∀ h0 : 0 < pStar, zStar ⟨0, h0⟩ = z1 := fun _ => by
        dsimp only [zStar]; rw [dif_pos (by omega)]; exact hz_0 (by omega)
      have hAStar_eq : (univ : Finset (Fin pStar)).image zStar = A ∪ W := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, A]
        constructor
        · rintro ⟨i, rfl⟩
          dsimp only [zStar]
          by_cases hi : i.val < p
          · rw [dif_pos hi]; exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
          · rw [dif_neg hi]; exact Or.inr (eW ⟨i.val - p, by omega⟩).2
        · rintro (⟨j, rfl⟩ | hxW)
          · exact ⟨⟨j.val, by omega⟩, by dsimp only [zStar]; rw [dif_pos j.isLt]⟩
          · let k := eW.symm ⟨x, hxW⟩
            refine ⟨⟨p + k.val, by omega⟩, ?_⟩
            dsimp only [zStar]; rw [dif_neg (by omega)]
            have heq : (⟨p + k.val - p, by omega⟩ : Fin W.card) = k := Fin.ext (by dsimp only; omega)
            rw [heq]; exact congrArg Subtype.val (eW.apply_symm_apply ⟨x, hxW⟩)
      have hBStar_sub : (univ.filter (G.Adj z1)) \ (univ.image zStar) ⊆ B := by
        rw [hAStar_eq]; intro u hu
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨h1, fun hA => h2 (Finset.mem_union_left _ hA)⟩
      have hValidStar : ValidSeq pStar zStar := by
        refine ⟨hzStar_inj, hzStar_0, fun i hi => ?_⟩
        by_cases hip : i.val < p
        · have hzi : zStar i = z ⟨i.val, hip⟩ := by dsimp only [zStar]; rw [dif_pos hip]
          rw [hzi]
          have hsub1 : ((univ.filter (G.Adj z1)) \ univ.image zStar).filter (fun w => ¬ G.Adj (z ⟨i.val, hip⟩) w) ⊆
              B.filter fun w => ¬ G.Adj (z ⟨i.val, hip⟩) w := fun w hw =>
            Finset.mem_filter.mpr ⟨hBStar_sub (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
          have hr_eq : rVal i.val ≤
              (univ.filter fun j : Fin pStar => j.val ≤ i.val ∧ ¬ G.Adj z1 (zStar j)).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin p => (⟨j.val, by omega⟩ : Fin pStar)) ?_ ?_
            · intro j hj
              obtain ⟨hjle, hjna⟩ := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle, ?_⟩
              dsimp only [zStar]; rw [dif_pos j.isLt]; exact hjna
            · intro j1 _ j2 _ h; exact Fin.ext (congrArg (Fin.val (n := pStar)) h)
          have h1 := Finset.card_le_card hsub1
          have h2 := hz_bound ⟨i.val, hip⟩ hi
          dsimp only [rVal, A, B] at h1 h2 hr_eq ⊢; omega
        · have hvW : zStar i ∈ W := by dsimp only [zStar]; rw [dif_neg hip]; exact (eW ⟨i.val - p, by omega⟩).2
          have hsub1 : ((univ.filter (G.Adj z1)) \ univ.image zStar).filter (fun w => ¬ G.Adj (zStar i) w) ⊆
              B.filter fun w => w ≠ zStar i ∧ ¬ G.Adj (zStar i) w := by
            intro w hw
            obtain ⟨hwBStar, hna⟩ := Finset.mem_filter.mp hw
            refine Finset.mem_filter.mpr ⟨hBStar_sub hwBStar, fun hweq => ?_, hna⟩
            rw [hAStar_eq] at hwBStar
            exact (Finset.mem_sdiff.mp hwBStar).2 (Finset.mem_union_right _ (hweq ▸ hvW))
          have hrp_le : rp ≤ (univ.filter fun j : Fin pStar => j.val ≤ i.val ∧ ¬ G.Adj z1 (zStar j)).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin p => (⟨j.val, by omega⟩ : Fin pStar)) ?_ ?_
            · intro j hj
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.isLt; omega, ?_⟩
              dsimp only [zStar]; rw [dif_pos j.isLt]; exact (Finset.mem_filter.mp hj).2
            · intro j1 _ j2 _ h; exact Fin.ext (congrArg (Fin.val (n := pStar)) h)
          have h1 := Finset.card_le_card hsub1
          have h2 := hW_main (zStar i) hvW
          omega
      have hpStar_in : pStar ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpStar_lt, by omega, zStar, hValidStar⟩
      have hle_max := hp_max pStar hpStar_in
      dsimp only [id] at hle_max; omega
    -- **Final step**: delegate to `finish_mainmindeg`!
    exact hno (finish_mainmindeg ht G z1 hp_ge1 hp_lt z hz_inj hz_0 hz_bound hB_card W hdisj_AW hW_ge_tp hW_le hW_main)

/-- Final theorem matching `OMA.R_opg_coloring_and_immersion_R1_H2_R2.H2`:
For every `t ≥ 8` and every finite nonempty graph `G` with minimum degree at least `11 * t + 7`,
`G` immerses `K_t`. -/
theorem main_H2 :
    ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V →
      (∀ v : V, 11 * t + 7 ≤ ((univ : Finset V).filter (G.Adj v)).card) →
      ImmersesComplete G t := by
  intro t ht V _ G hne hdeg
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr hne
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let Gf : SimpleGraph (Fin n) :=
    { Adj := fun i j => G.Adj (e i) (e j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (e i) h⟩ }
  have hdeg_f : ∀ i : Fin n, 11 * t + 7 ≤ gdeg Gf i := fun i => by
    rw [gdeg_eq_of_equiv Gf G e (fun _ _ => Iff.rfl) i]
    exact hdeg (e i)
  have hKt_f : ImmersesComplete Gf t := by
    by_contra hno
    obtain ⟨m, G', hm, hG'_no, hG'_eul, hG'_def⟩ := lemma_eul hn Gf t ht hdeg_f hno
    exact hG'_no (lemma_mainmindeg t ht m G' hm hG'_eul hG'_def)
  let fEmb : Gf →g G := ⟨e, fun h => h⟩
  exact imm_of_hom fEmb e.injective hKt_f

end OMA.P_opg_coloring_and_immersion_R1_H2_R2_H2

theorem OMA.solution : OMA.R_opg_coloring_and_immersion_R1_H2_R2.H2 :=
  OMA.P_opg_coloring_and_immersion_R1_H2_R2_H2.main_H2
