import OMAReductions.R_opg_seymours_r_graph_conjecture_R1_H2_R1

/-!
# Vizing's theorem for simple loopless graphs (`opg-seymours-r-graph-conjecture.R1.H2.R1.H1`)

We prove Vizing's edge-coloring theorem: every finite simple loopless graph `(V, E, ends)` with
`deg(v) + 1 ≤ k` for all vertices `v` admits a proper edge `k`-coloring `c : E → Fin k`.

The proof proceeds by `Finset` induction over the set of edge pairs `A = Finset.univ.image ends`,
maintaining a proper partial coloring `c : Sym2 V → Option (Fin k)`. Given an uncolored edge
`s(x, y₀)`, we take a maximal Vizing fan `[y₀, y₁, ..., y_r]` around `x`, choose a color `α` free
at `x` and a color `β` free at `y_r`, and either shift the fan directly (when `β` is free at `x`)
or swap `(α, β)` along the `(α, β)`-Kempe component `K` of `x`. Because every vertex has degree at
most `2` in the `(α, β)`-subgraph and `x, y_{j-1}, y_r` are pairwise distinct vertices of degree at
most `1`, at least one of `y_{j-1}` or `y_r` lies outside `K`, yielding a valid fan whose endpoint
and center `x` share the free color `β`.
-/

namespace OMA_opg_seymours_r_graph_conjecture_R1_H2_R1_H1

section Vizing

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

private def IsProper (c : Sym2 V → Option (Fin k)) : Prop :=
  (∀ u : V, c s(u, u) = none) ∧
    (∀ u v w : V, ∀ a : Fin k, c s(u, v) = some a → c s(u, w) = some a → v = w)

private def IsFree (c : Sym2 V → Option (Fin k)) (v : V) (a : Fin k) : Prop :=
  ∀ w : V, c s(v, w) ≠ some a

omit [Fintype V] in
private lemma exists_free (A : Finset (Sym2 V))
    (hdeg : ∀ v : V, (A.filter fun e => v ∈ e).card < k)
    (c : Sym2 V → Option (Fin k))
    (hsupp : ∀ e : Sym2 V, (c e).isSome → e ∈ A)
    (v : V) : ∃ a : Fin k, IsFree c v a := by
  classical
  let used : Finset (Fin k) :=
    (A.filter fun e => v ∈ e).biUnion fun e => (c e).toFinset
  have hcard : used.card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : used.card ≤ ∑ e ∈ A.filter (fun e => v ∈ e), ((c e).toFinset).card :=
      Finset.card_biUnion_le
    have h2 : ∑ e ∈ A.filter (fun e => v ∈ e), ((c e).toFinset).card ≤
        ∑ _e ∈ A.filter (fun e => v ∈ e), 1 := by
      refine Finset.sum_le_sum fun e _ => ?_
      cases hce : c e <;> simp
    have h3 : (∑ _e ∈ A.filter (fun e => v ∈ e), 1) = (A.filter fun e => v ∈ e).card := by
      simp
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (h1.trans (h2.trans_eq h3)) (hdeg v)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, fun w hw => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨s(v, w), ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨hsupp s(v, w) (by simp [hw]), by simp⟩
  · simp [hw]

private def kempeGraph (c : Sym2 V → Option (Fin k)) (α β : Fin k) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c s(u, v) = some α ∨ c s(u, v) = some β)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma kempe_adj_of_eq (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) {u v : V} (h : c s(u, v) = some α ∨ c s(u, v) = some β) :
    (kempeGraph c α β).Adj u v := by
  refine ⟨?_, h⟩
  intro heq
  subst u
  rcases h with h | h <;> rw [hc.1 v] at h <;> cases h

omit [Fintype V] [DecidableEq V] in
private lemma kempe_deg_le_two (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) {z u₁ u₂ u₃ : V}
    (h1 : (kempeGraph c α β).Adj z u₁)
    (h2 : (kempeGraph c α β).Adj z u₂)
    (h3 : (kempeGraph c α β).Adj z u₃) :
    u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
  rcases h1.2 with h1a | h1b <;> rcases h2.2 with h2a | h2b <;> rcases h3.2 with h3a | h3b
  · exact Or.inl (hc.2 z u₁ u₂ α h1a h2a)
  · exact Or.inl (hc.2 z u₁ u₂ α h1a h2a)
  · exact Or.inr (Or.inl (hc.2 z u₁ u₃ α h1a h3a))
  · exact Or.inr (Or.inr (hc.2 z u₂ u₃ β h2b h3b))
  · exact Or.inr (Or.inr (hc.2 z u₂ u₃ α h2a h3a))
  · exact Or.inr (Or.inl (hc.2 z u₁ u₃ β h1b h3b))
  · exact Or.inl (hc.2 z u₁ u₂ β h1b h2b)
  · exact Or.inl (hc.2 z u₁ u₂ β h1b h2b)

omit [Fintype V] [DecidableEq V] in
private lemma kempe_deg_le_one (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) {z u₁ u₂ : V}
    (hfree : IsFree c z α ∨ IsFree c z β)
    (h1 : (kempeGraph c α β).Adj z u₁)
    (h2 : (kempeGraph c α β).Adj z u₂) : u₁ = u₂ := by
  rcases hfree with hfa | hfb
  · have h1b : c s(z, u₁) = some β := h1.2.resolve_left (hfa u₁)
    have h2b : c s(z, u₂) = some β := h2.2.resolve_left (hfa u₂)
    exact hc.2 z u₁ u₂ β h1b h2b
  · have h1a : c s(z, u₁) = some α := h1.2.resolve_right (hfb u₁)
    have h2a : c s(z, u₂) = some α := h2.2.resolve_right (hfb u₂)
    exact hc.2 z u₁ u₂ α h1a h2a

private lemma nodup_getElem_inj {α : Type} {L : List α} (h : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j := by
  have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
    (List.nodup_iff_injective_getElem.mp h) heq
  exact congrArg Fin.val hfin

private lemma kempe_component_at_most_two_endpoints (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) {x u v : V}
    (hfx : IsFree c x α ∨ IsFree c x β)
    (hfu : IsFree c u α ∨ IsFree c u β)
    (hfv : IsFree c v α ∨ IsFree c v β)
    (hux : u ≠ x) (hvx : v ≠ x)
    (hru : (kempeGraph c α β).Reachable x u)
    (hrv : (kempeGraph c α β).Reachable x v) : u = v := by
  let H := kempeGraph c α β
  obtain ⟨p, hp⟩ := hru.exists_isPath
  obtain ⟨q, hq⟩ := hrv.exists_isPath
  have hp_pos : 0 < p.length := by
    cases p with
    | nil => exact absurd rfl hux
    | cons _ _ => simp
  have hq_pos : 0 < q.length := by
    cases q with
    | nil => exact absurd rfl hvx
    | cons _ _ => simp
  have hagree : ∀ i : ℕ, i ≤ p.length → i ≤ q.length → p.getVert i = q.getVert i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hip hiq
      match i with
      | 0 =>
        simp
      | 1 =>
        have hadj_p : H.Adj x (p.getVert 1) := by
          simpa using p.adj_getVert_succ (by omega : 0 < p.length)
        have hadj_q : H.Adj x (q.getVert 1) := by
          simpa using q.adj_getVert_succ (by omega : 0 < q.length)
        exact kempe_deg_le_one c hc α β hfx hadj_p hadj_q
      | n + 2 =>
        have hprev : p.getVert n = q.getVert n := ih n (by omega) (by omega) (by omega)
        have hmid : p.getVert (n + 1) = q.getVert (n + 1) :=
          ih (n + 1) (by omega) (by omega) (by omega)
        have ha1 : H.Adj (p.getVert (n + 1)) (p.getVert n) :=
          (p.adj_getVert_succ (by omega : n < p.length)).symm
        have ha2 : H.Adj (p.getVert (n + 1)) (p.getVert (n + 2)) :=
          p.adj_getVert_succ (by omega : n + 1 < p.length)
        have ha3 : H.Adj (p.getVert (n + 1)) (q.getVert (n + 2)) := by
          rw [hmid]
          exact q.adj_getVert_succ (by omega : n + 1 < q.length)
        have hne12 : p.getVert n ≠ p.getVert (n + 2) := by
          intro heq
          have hnodup := hp.support_nodup
          have hlen_s : p.support.length = p.length + 1 := p.length_support
          have hget : ∀ m (hm : m ≤ p.length), p.support[m]'(by omega) = p.getVert m :=
            fun m hm => (p.getVert_eq_support_getElem hm).symm
          have heq' : p.support[n]'(by omega) = p.support[n + 2]'(by omega) := by
            rw [hget n (by omega), hget (n + 2) (by omega), heq]
          have := nodup_getElem_inj hnodup (by omega) (by omega) heq'
          omega
        have hne13 : p.getVert n ≠ q.getVert (n + 2) := by
          rw [hprev]
          intro heq
          have hnodup := hq.support_nodup
          have hlen_s : q.support.length = q.length + 1 := q.length_support
          have hget : ∀ m (hm : m ≤ q.length), q.support[m]'(by omega) = q.getVert m :=
            fun m hm => (q.getVert_eq_support_getElem hm).symm
          have heq' : q.support[n]'(by omega) = q.support[n + 2]'(by omega) := by
            rw [hget n (by omega), hget (n + 2) (by omega), heq]
          have := nodup_getElem_inj hnodup (by omega) (by omega) heq'
          omega
        rcases kempe_deg_le_two c hc α β ha1 ha2 ha3 with h12 | h13 | h23
        · exact absurd h12 hne12
        · exact absurd h13 hne13
        · exact h23
  rcases lt_trichotomy p.length q.length with hlt | heq | hgt
  · exfalso
    have hu_eq : q.getVert p.length = u := by
      rw [← hagree p.length le_rfl (by omega), SimpleGraph.Walk.getVert_length]
    have ha1 : H.Adj u (q.getVert (p.length - 1)) := by
      have h := (q.adj_getVert_succ (by omega : p.length - 1 < q.length)).symm
      rw [show p.length - 1 + 1 = p.length by omega, hu_eq] at h
      exact h
    have ha2 : H.Adj u (q.getVert (p.length + 1)) := by
      have h := q.adj_getVert_succ hlt
      rw [hu_eq] at h
      exact h
    have heq_nb := kempe_deg_le_one c hc α β hfu ha1 ha2
    have hnodup := hq.support_nodup
    have hlen_s : q.support.length = q.length + 1 := q.length_support
    have hget : ∀ m (hm : m ≤ q.length), q.support[m]'(by omega) = q.getVert m :=
      fun m hm => (q.getVert_eq_support_getElem hm).symm
    have heq' : q.support[p.length - 1]'(by omega) = q.support[p.length + 1]'(by omega) := by
      rw [hget (p.length - 1) (by omega), hget (p.length + 1) (by omega), heq_nb]
    have := nodup_getElem_inj hnodup (by omega) (by omega) heq'
    omega
  · have h := hagree p.length le_rfl (by omega)
    rw [SimpleGraph.Walk.getVert_length] at h
    rw [heq, SimpleGraph.Walk.getVert_length] at h
    exact h
  · exfalso
    have hv_eq : p.getVert q.length = v := by
      rw [hagree q.length (by omega) le_rfl, SimpleGraph.Walk.getVert_length]
    have ha1 : H.Adj v (p.getVert (q.length - 1)) := by
      have h := (p.adj_getVert_succ (by omega : q.length - 1 < p.length)).symm
      rw [show q.length - 1 + 1 = q.length by omega, hv_eq] at h
      exact h
    have ha2 : H.Adj v (p.getVert (q.length + 1)) := by
      have h := p.adj_getVert_succ hgt
      rw [hv_eq] at h
      exact h
    have heq_nb := kempe_deg_le_one c hc α β hfv ha1 ha2
    have hnodup := hp.support_nodup
    have hlen_s : p.support.length = p.length + 1 := p.length_support
    have hget : ∀ m (hm : m ≤ p.length), p.support[m]'(by omega) = p.getVert m :=
      fun m hm => (p.getVert_eq_support_getElem hm).symm
    have heq' : p.support[q.length - 1]'(by omega) = p.support[q.length + 1]'(by omega) := by
      rw [hget (q.length - 1) (by omega), hget (q.length + 1) (by omega), heq_nb]
    have := nodup_getElem_inj hnodup (by omega) (by omega) heq'
    omega

private noncomputable def kempeSwap (c : Sym2 V → Option (Fin k)) (α β : Fin k) (x : V) :
    Sym2 V → Option (Fin k) := by
  classical
  exact fun e =>
    if ∃ u : V, (kempeGraph c α β).Reachable x u ∧ u ∈ e then
      match c e with
      | some a => if a = α then some β else if a = β then some α else some a
      | none => none
    else c e

private lemma kempeSwap_isSome (c : Sym2 V → Option (Fin k)) (α β : Fin k) (x : V) (e : Sym2 V) :
    (kempeSwap c α β x e).isSome ↔ (c e).isSome := by
  classical
  dsimp only [kempeSwap]
  split_ifs with h
  · cases hce : c e with
    | none => simp
    | some a =>
      dsimp only
      split_ifs <;> simp
  · rfl

private lemma kempeSwap_eq_none (c : Sym2 V → Option (Fin k)) (α β : Fin k) (x : V) (e : Sym2 V) :
    kempeSwap c α β x e = none ↔ c e = none := by
  have h := kempeSwap_isSome c α β x e
  cases h1 : kempeSwap c α β x e <;> cases h2 : c e <;> simp_all

private lemma kempeSwap_eq_of_ne (c : Sym2 V → Option (Fin k)) (α β : Fin k) (x : V)
    (e : Sym2 V) (a : Fin k) (haα : a ≠ α) (haβ : a ≠ β) :
    kempeSwap c α β x e = some a ↔ c e = some a := by
  classical
  dsimp only [kempeSwap]
  split_ifs with h
  · cases hce : c e with
    | none => simp
    | some b =>
      dsimp only
      by_cases hbα : b = α
      · subst hbα
        simp [haβ.symm, haα.symm]
      · by_cases hbβ : b = β
        · subst hbβ
          simp [hbα, haα.symm, haβ.symm]
        · simp [hbα, hbβ]
  · rfl

private lemma kempeSwap_eq_alpha_beta (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) (hαβ : α ≠ β) (x u v : V) :
    (kempeSwap c α β x s(u, v) = some α ↔
      ((kempeGraph c α β).Reachable x u ∧ c s(u, v) = some β) ∨
      (¬ (kempeGraph c α β).Reachable x u ∧ c s(u, v) = some α)) ∧
    (kempeSwap c α β x s(u, v) = some β ↔
      ((kempeGraph c α β).Reachable x u ∧ c s(u, v) = some α) ∨
      (¬ (kempeGraph c α β).Reachable x u ∧ c s(u, v) = some β)) := by
  classical
  have hreach_iff : ∀ (h : c s(u, v) = some α ∨ c s(u, v) = some β),
      (∃ z : V, (kempeGraph c α β).Reachable x z ∧ z ∈ s(u, v)) ↔
        (kempeGraph c α β).Reachable x u := by
    intro h
    have hadj : (kempeGraph c α β).Adj u v := kempe_adj_of_eq c hc α β h
    constructor
    · rintro ⟨z, hxz, hz⟩
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hxz
      · exact hxz.trans hadj.symm.reachable
    · intro hxu
      exact ⟨u, hxu, by simp⟩
  constructor
  · dsimp only [kempeSwap]
    cases hce : c s(u, v) with
    | none =>
      split_ifs <;> simp
    | some b =>
      by_cases hbα : b = α
      · subst b
        have hr := hreach_iff (Or.inl hce)
        by_cases hxu : (kempeGraph c α β).Reachable x u
        · rw [if_pos (hr.mpr hxu)]
          simp [hxu, hαβ.symm, hαβ]
        · rw [if_neg (mt hr.mp hxu)]
          simp [hxu]
      · by_cases hbβ : b = β
        · subst b
          have hr := hreach_iff (Or.inr hce)
          by_cases hxu : (kempeGraph c α β).Reachable x u
          · rw [if_pos (hr.mpr hxu)]
            simp [hxu, hbα]
          · rw [if_neg (mt hr.mp hxu)]
            simp [hxu, hbα]
        · split_ifs <;> simp [hbα, hbβ]
  · dsimp only [kempeSwap]
    cases hce : c s(u, v) with
    | none =>
      split_ifs <;> simp
    | some b =>
      by_cases hbα : b = α
      · subst b
        have hr := hreach_iff (Or.inl hce)
        by_cases hxu : (kempeGraph c α β).Reachable x u
        · rw [if_pos (hr.mpr hxu)]
          simp [hxu, hαβ]
        · rw [if_neg (mt hr.mp hxu)]
          simp [hxu, hαβ]
      · by_cases hbβ : b = β
        · subst b
          have hr := hreach_iff (Or.inr hce)
          by_cases hxu : (kempeGraph c α β).Reachable x u
          · rw [if_pos (hr.mpr hxu)]
            simp [hxu, hbα, hαβ]
          · rw [if_neg (mt hr.mp hxu)]
            simp [hxu, hbα]
        · split_ifs <;> simp [hbα, hbβ]

private lemma kempeSwap_isProper (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) (hαβ : α ≠ β) (x : V) :
    IsProper (kempeSwap c α β x) := by
  refine ⟨fun u => (kempeSwap_eq_none c α β x s(u, u)).mpr (hc.1 u), fun u v w a hv hw => ?_⟩
  by_cases haα : a = α
  · subst a
    rw [(kempeSwap_eq_alpha_beta c hc α β hαβ x u v).1] at hv
    rw [(kempeSwap_eq_alpha_beta c hc α β hαβ x u w).1] at hw
    rcases hv with ⟨hr, hv'⟩ | ⟨hnr, hv'⟩ <;> rcases hw with ⟨hr', hw'⟩ | ⟨hnr', hw'⟩
    · exact hc.2 u v w β hv' hw'
    · exact absurd hr hnr'
    · exact absurd hr' hnr
    · exact hc.2 u v w α hv' hw'
  · by_cases haβ : a = β
    · subst a
      rw [(kempeSwap_eq_alpha_beta c hc α β hαβ x u v).2] at hv
      rw [(kempeSwap_eq_alpha_beta c hc α β hαβ x u w).2] at hw
      rcases hv with ⟨hr, hv'⟩ | ⟨hnr, hv'⟩ <;> rcases hw with ⟨hr', hw'⟩ | ⟨hnr', hw'⟩
      · exact hc.2 u v w α hv' hw'
      · exact absurd hr hnr'
      · exact absurd hr' hnr
      · exact hc.2 u v w β hv' hw'
    · rw [kempeSwap_eq_of_ne c α β x s(u, v) a haα haβ] at hv
      rw [kempeSwap_eq_of_ne c α β x s(u, w) a haα haβ] at hw
      exact hc.2 u v w a hv hw

private lemma kempeSwap_free_of_ne (c : Sym2 V → Option (Fin k)) (α β : Fin k) (x v : V)
    (a : Fin k) (haα : a ≠ α) (haβ : a ≠ β) :
    IsFree (kempeSwap c α β x) v a ↔ IsFree c v a := by
  constructor <;> intro h w hw
  · exact h w ((kempeSwap_eq_of_ne c α β x s(v, w) a haα haβ).mpr hw)
  · exact h w ((kempeSwap_eq_of_ne c α β x s(v, w) a haα haβ).mp hw)

private lemma kempeSwap_free_in (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) (hαβ : α ≠ β) (x v : V) (hr : (kempeGraph c α β).Reachable x v) :
    (IsFree (kempeSwap c α β x) v α ↔ IsFree c v β) ∧
    (IsFree (kempeSwap c α β x) v β ↔ IsFree c v α) := by
  constructor
  · constructor <;> intro h w hw
    · exact h w ((kempeSwap_eq_alpha_beta c hc α β hαβ x v w).1.mpr (Or.inl ⟨hr, hw⟩))
    · rcases (kempeSwap_eq_alpha_beta c hc α β hαβ x v w).1.mp hw with ⟨_, hw'⟩ | ⟨hnr, _⟩
      · exact h w hw'
      · exact hnr hr
  · constructor <;> intro h w hw
    · exact h w ((kempeSwap_eq_alpha_beta c hc α β hαβ x v w).2.mpr (Or.inl ⟨hr, hw⟩))
    · rcases (kempeSwap_eq_alpha_beta c hc α β hαβ x v w).2.mp hw with ⟨_, hw'⟩ | ⟨hnr, _⟩
      · exact h w hw'
      · exact hnr hr

private lemma kempeSwap_free_out (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (α β : Fin k) (hαβ : α ≠ β) (x v : V) (hnr : ¬ (kempeGraph c α β).Reachable x v) :
    (IsFree (kempeSwap c α β x) v α ↔ IsFree c v α) ∧
    (IsFree (kempeSwap c α β x) v β ↔ IsFree c v β) := by
  constructor
  · constructor <;> intro h w hw
    · exact h w ((kempeSwap_eq_alpha_beta c hc α β hαβ x v w).1.mpr (Or.inr ⟨hnr, hw⟩))
    · rcases (kempeSwap_eq_alpha_beta c hc α β hαβ x v w).1.mp hw with ⟨hr, _⟩ | ⟨_, hw'⟩
      · exact hnr hr
      · exact h w hw'
  · constructor <;> intro h w hw
    · exact h w ((kempeSwap_eq_alpha_beta c hc α β hαβ x v w).2.mpr (Or.inr ⟨hnr, hw⟩))
    · rcases (kempeSwap_eq_alpha_beta c hc α β hαβ x v w).2.mp hw with ⟨hr, _⟩ | ⟨_, hw'⟩
      · exact hnr hr
      · exact h w hw'

private def setEdge (c : Sym2 V → Option (Fin k)) (e₀ : Sym2 V) (val : Option (Fin k)) :
    Sym2 V → Option (Fin k) :=
  fun e => if e = e₀ then val else c e

omit [Fintype V] in
private lemma setEdge_some_isProper (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    {x y : V} (hxy : x ≠ y) (γ : Fin k) (hx : IsFree c x γ) (hy : IsFree c y γ) :
    IsProper (setEdge c s(x, y) (some γ)) := by
  refine ⟨fun u => ?_, fun u v w a hv hw => ?_⟩
  · dsimp only [setEdge]
    rw [if_neg]
    · exact hc.1 u
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy rfl
  · dsimp only [setEdge] at hv hw
    by_cases h1 : s(u, v) = s(x, y) <;> by_cases h2 : s(u, w) = s(x, y)
    · have heq : s(u, v) = s(u, w) := h1.trans h2.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rw [if_pos h1] at hv
      rw [if_neg h2] at hw
      have ha : a = γ := (Option.some.inj hv).symm
      subst ha
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hw (hx w)
      · exact absurd hw (hy w)
    · rw [if_neg h1] at hv
      rw [if_pos h2] at hw
      have ha : a = γ := (Option.some.inj hw).symm
      subst ha
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hv (hx v)
      · exact absurd hv (hy v)
    · rw [if_neg h1] at hv
      rw [if_neg h2] at hw
      exact hc.2 u v w a hv hw

omit [Fintype V] in
private lemma setEdge_none_isProper (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (e₀ : Sym2 V) : IsProper (setEdge c e₀ none) := by
  refine ⟨fun u => ?_, fun u v w a hv hw => ?_⟩
  · dsimp only [setEdge]
    split_ifs
    · rfl
    · exact hc.1 u
  · dsimp only [setEdge] at hv hw
    split_ifs at hv
    split_ifs at hw
    exact hc.2 u v w a hv hw

/-- A Vizing fan `[y₀, y₁, ..., y_r]` around center `x` with uncolored first edge `s(x, y₀)`. -/
private def IsFan (c : Sym2 V → Option (Fin k)) (S : Finset (Sym2 V)) (x y₀ : V)
    (L : List V) : Prop :=
  L.Nodup ∧
  (∃ tail : List V, L = y₀ :: tail) ∧
  (∀ y ∈ L, y ≠ x) ∧
  (∀ i : ℕ, (hi : i + 1 < L.length) →
    ∃ a : Fin k, s(x, L[i + 1]) ∈ S ∧ c s(x, L[i + 1]) = some a ∧ IsFree c (L[i]'(by omega)) a)

omit [Fintype V] in
private lemma shift_fan_extend (x : V) :
    ∀ (L : List V) (S : Finset (Sym2 V)) (y₀ : V) (c : Sym2 V → Option (Fin k)),
      IsProper c →
      (∀ e : Sym2 V, (c e).isSome ↔ e ∈ S) →
      s(x, y₀) ∉ S →
      (hfan : IsFan c S x y₀ L) →
      ∀ γ : Fin k, IsFree c x γ → IsFree c (L.getLast (by rcases hfan.2.1 with ⟨t, rfl⟩; simp)) γ →
      ∃ c' : Sym2 V → Option (Fin k),
        IsProper c' ∧ ∀ e : Sym2 V, (c' e).isSome ↔ e ∈ insert s(x, y₀) S := by
  intro L
  induction L with
  | nil =>
    intro S y₀ c _ _ _ hfan
    rcases hfan.2.1 with ⟨t, ht⟩
    cases ht
  | cons u rest ih =>
    intro S y₀ c hc hsupp hnotS hfan γ hxγ hlastγ
    rcases hfan.2.1 with ⟨t, ht⟩
    have hu : u = y₀ := (List.cons.inj ht).1
    subst u
    cases rest with
    | nil =>
      have hxy₀ : x ≠ y₀ := (hfan.2.2.1 y₀ (by simp)).symm
      have hy₀γ : IsFree c y₀ γ := by simpa using hlastγ
      refine ⟨setEdge c s(x, y₀) (some γ), setEdge_some_isProper c hc hxy₀ γ hxγ hy₀γ, fun e => ?_⟩
      dsimp only [setEdge]
      by_cases he : e = s(x, y₀)
      · subst he
        simp
      · rw [if_neg he, hsupp e]
        simp [he]
    | cons y₁ rest' =>
      have hxy₀ : x ≠ y₀ := (hfan.2.2.1 y₀ (by simp)).symm
      have hxy₁ : x ≠ y₁ := (hfan.2.2.1 y₁ (by simp)).symm
      have hy₀y₁ : y₀ ≠ y₁ := by
        have hnd := List.nodup_cons.mp hfan.1
        intro heq
        exact hnd.1 (heq ▸ List.mem_cons_self)
      obtain ⟨a, haS, hca, hfa⟩ := hfan.2.2.2 0 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at haS hca hfa
      -- Move color `a` from `s(x, y₁)` to `s(x, y₀)`
      let c₁ := setEdge c s(x, y₁) none
      let c₂ := setEdge c₁ s(x, y₀) (some a)
      let S' := insert s(x, y₀) (S.erase s(x, y₁))
      have hne_edges : s(x, y₀) ≠ s(x, y₁) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hy₀y₁ h
        · exact hxy₁ h
      have hc₁_prop : IsProper c₁ := setEdge_none_isProper c hc s(x, y₁)
      have hc₁_free_x : IsFree c₁ x a := by
        intro w hw
        dsimp only [c₁, setEdge] at hw
        split_ifs at hw with h
        have hw_eq : w = y₁ := hc.2 x w y₁ a hw hca
        subst hw_eq
        exact h rfl
      have hc₁_free_y₀ : IsFree c₁ y₀ a := by
        intro w hw
        dsimp only [c₁, setEdge] at hw
        split_ifs at hw with h
        exact hfa w hw
      have hc₂_prop : IsProper c₂ :=
        setEdge_some_isProper c₁ hc₁_prop hxy₀ a hc₁_free_x hc₁_free_y₀
      have hc₂_supp : ∀ e : Sym2 V, (c₂ e).isSome ↔ e ∈ S' := by
        intro e
        dsimp only [c₂, c₁, setEdge, S']
        by_cases he0 : e = s(x, y₀)
        · subst he0
          simp
        · by_cases he1 : e = s(x, y₁)
          · subst he1
            simp [hne_edges.symm]
          · rw [if_neg he0, if_neg he1, hsupp e]
            simp [he0, he1]
      have hnotS' : s(x, y₁) ∉ S' := by
        simp [S', hne_edges.symm]
      have hS'_ins : insert s(x, y₁) S' = insert s(x, y₀) S := by
        ext e
        simp only [S', Finset.mem_insert, Finset.mem_erase]
        by_cases he1 : e = s(x, y₁)
        · subst he1
          simp [haS]
        · by_cases he0 : e = s(x, y₀)
          · subst he0
            simp
          · simp [he0, he1]
      have haγ : a ≠ γ := by
        intro heq
        subst heq
        exact hxγ y₁ hca
      have hc₂_free_xγ : IsFree c₂ x γ := by
        intro w hw
        dsimp only [c₂, c₁, setEdge] at hw
        by_cases h0 : s(x, w) = s(x, y₀)
        · rw [if_pos h0] at hw
          exact haγ (Option.some.inj hw)
        · rw [if_neg h0] at hw
          split_ifs at hw
          exact hxγ w hw
      have hc₂_free_lastγ : IsFree c₂ ((y₁ :: rest').getLast (by simp)) γ := by
        intro w hw
        dsimp only [c₂, c₁, setEdge] at hw
        by_cases h0 : s((y₁ :: rest').getLast (by simp), w) = s(x, y₀)
        · rw [if_pos h0] at hw
          exact haγ (Option.some.inj hw)
        · rw [if_neg h0] at hw
          split_ifs at hw
          exact hlastγ w hw
      have hfan' : IsFan c₂ S' x y₁ (y₁ :: rest') := by
        refine ⟨(List.nodup_cons.mp hfan.1).2, ⟨rest', rfl⟩,
          fun y hy => hfan.2.2.1 y (List.mem_cons_of_mem y₀ hy), ?_⟩
        intro i hi
        obtain ⟨b, hbS, hcb, hfb⟩ := hfan.2.2.2 (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at hbS hcb hfb
        have hy_ne_y₁ : (y₁ :: rest')[i + 1] ≠ y₁ := by
          have hnd := (List.nodup_cons.mp hfan.1).2
          intro heq
          have := nodup_getElem_inj hnd hi (by simp : 0 < (y₁ :: rest').length) heq
          omega
        have hy_ne_y₀ : (y₁ :: rest')[i + 1] ≠ y₀ := by
          intro heq
          have hmem : (y₁ :: rest')[i + 1] ∈ y₁ :: rest' := List.getElem_mem hi
          rw [heq] at hmem
          exact (List.nodup_cons.mp hfan.1).1 hmem
        have he_ne1 : s(x, (y₁ :: rest')[i + 1]) ≠ s(x, y₁) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy_ne_y₁ h
          · exact hxy₁ h
        have he_ne0 : s(x, (y₁ :: rest')[i + 1]) ≠ s(x, y₀) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy_ne_y₀ h
          · exact hxy₀ h
        have hb_ne_a : b ≠ a := by
          intro heq
          subst heq
          exact hy_ne_y₁ (hc.2 x _ y₁ b hcb hca)
        refine ⟨b, ?_, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne1, hbS⟩)
        · dsimp only [c₂, c₁, setEdge]
          rw [if_neg he_ne0, if_neg he_ne1]
          exact hcb
        · intro w hw
          dsimp only [c₂, c₁, setEdge] at hw
          by_cases h0 : s((y₁ :: rest')[i], w) = s(x, y₀)
          · rw [if_pos h0] at hw
            exact hb_ne_a (Option.some.inj hw).symm
          · rw [if_neg h0] at hw
            split_ifs at hw
            exact hfb w hw
      obtain ⟨c', hc'p, hc's⟩ := ih S' y₁ c₂ hc₂_prop hc₂_supp hnotS' hfan' γ hc₂_free_xγ hc₂_free_lastγ
      refine ⟨c', hc'p, fun e => ?_⟩
      rw [hc's e, hS'_ins]

private lemma extend_one_edge (A S : Finset (Sym2 V))
    (hloop : ∀ e ∈ A, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (A.filter fun e => v ∈ e).card < k)
    (hSA : S ⊆ A) {e₀ : Sym2 V} (he₀A : e₀ ∈ A) (he₀S : e₀ ∉ S)
    (c : Sym2 V → Option (Fin k)) (hc : IsProper c)
    (hsupp : ∀ e : Sym2 V, (c e).isSome ↔ e ∈ S) :
    ∃ c' : Sym2 V → Option (Fin k),
      IsProper c' ∧ ∀ e : Sym2 V, (c' e).isSome ↔ e ∈ insert e₀ S := by
  classical
  have hex_xy : ∃ x y₀ : V, e₀ = s(x, y₀) := by
    induction e₀ using Sym2.ind with
    | h u w => exact ⟨u, w, rfl⟩
  obtain ⟨x, y₀, rfl⟩ := hex_xy
  have hxy₀ : x ≠ y₀ := by
    have hnd := hloop s(x, y₀) he₀A
    simpa using hnd
  have hsuppA : ∀ e : Sym2 V, (c e).isSome → e ∈ A := fun e he => hSA ((hsupp e).mp he)
  -- Pick a fan of maximum length
  let fans : Set ℕ := {m | ∃ L : List V, L.length = m ∧ IsFan c S x y₀ L}
  have h1_mem : 1 ∈ fans := by
    refine ⟨[y₀], rfl, List.nodup_singleton y₀, ⟨[], rfl⟩, ?_, ?_⟩
    · intro y hy
      rw [List.mem_singleton.mp hy]
      exact hxy₀.symm
    · intro i hi
      simp at hi
  have hbdd : ∀ m ∈ fans, m ≤ Fintype.card V := by
    rintro m ⟨L, rfl, hfan⟩
    exact hfan.1.length_le_card
  have hex_max : ∃ m ∈ fans, ∀ m' ∈ fans, m' ≤ m := by
    have hfin : (Finset.Icc 1 (Fintype.card V)).filter (fun m => m ∈ fans) |>.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, h1_mem⟩⟩
      exact hbdd 1 h1_mem
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id hfin
    refine ⟨m, (Finset.mem_filter.mp hm).2, fun m' hm' => ?_⟩
    have hm'1 : 1 ≤ m' := by
      rcases hm' with ⟨L, rfl, hfan⟩
      rcases hfan.2.1 with ⟨t, rfl⟩
      simp
    exact hmax m' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'1, hbdd m' hm'⟩, hm'⟩)
  obtain ⟨m, ⟨L, hLlen, hfan⟩, hLmax⟩ := hex_max
  have hLne : L ≠ [] := by
    rcases hfan.2.1 with ⟨t, rfl⟩
    simp
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  let r : ℕ := L.length - 1
  have hr_lt : r < L.length := by omega
  have hlast_eq : L.getLast hLne = L[r] := by
    rw [List.getLast_eq_getElem]
  obtain ⟨α, hαx⟩ := exists_free A hdeg c hsuppA x
  obtain ⟨β, hβr⟩ := exists_free A hdeg c hsuppA (L[r])
  by_cases hβx : IsFree c x β
  · exact shift_fan_extend x L S y₀ c hc hsupp he₀S hfan β hβx (by rwa [hlast_eq])
  · have hαβ : α ≠ β := fun h => hβx (h ▸ hαx)
    have hex_w : ∃ w : V, c s(x, w) = some β := by
      by_contra hno
      apply hβx
      intro w hw
      exact hno ⟨w, hw⟩
    obtain ⟨w, hcw⟩ := hex_w
    have hwS : s(x, w) ∈ S := (hsupp s(x, w)).mp (by simp [hcw])
    have hwx : w ≠ x := fun h => by
      rw [h, hc.1 x] at hcw
      cases hcw
    -- By maximality of L, w ∈ L
    have hwL : w ∈ L := by
      by_contra hwNot
      have hfan_ext : IsFan c S x y₀ (L ++ [w]) := by
        refine ⟨List.nodup_append.mpr ⟨hfan.1, List.nodup_singleton w, ?_⟩, ?_, ?_, ?_⟩
        · intro a ha b hb
          rw [List.mem_singleton.mp hb]
          rintro rfl
          exact hwNot ha
        · rcases hfan.2.1 with ⟨t, rfl⟩
          exact ⟨t ++ [w], rfl⟩
        · intro y hy
          rcases List.mem_append.mp hy with hyL | hyw
          · exact hfan.2.2.1 y hyL
          · rw [List.mem_singleton.mp hyw]
            exact hwx
        · intro i hi
          have hi' : i + 1 < L.length + 1 := by simpa using hi
          by_cases hilt : i + 1 < L.length
          · obtain ⟨a, haS, hca, hfa⟩ := hfan.2.2.2 i hilt
            refine ⟨a, ?_, ?_, ?_⟩
            · rwa [List.getElem_append_left hilt]
            · rwa [List.getElem_append_left hilt]
            · rwa [List.getElem_append_left (by omega)]
          · have hi_eq : i = r := by omega
            refine ⟨β, ?_, ?_, ?_⟩
            · have hget : (L ++ [w])[i + 1]'hi = w := by
                rw [List.getElem_append_right (by omega)]
                have hidx : i + 1 - L.length = 0 := by omega
                simp [hidx]
              rw [hget]
              exact hwS
            · have hget : (L ++ [w])[i + 1]'hi = w := by
                rw [List.getElem_append_right (by omega)]
                have hidx : i + 1 - L.length = 0 := by omega
                simp [hidx]
              rw [hget]
              exact hcw
            · have hget : (L ++ [w])[i]'(by omega) = L[r] := by
                rw [List.getElem_append_left (by omega)]
                congr 1
              rw [hget]
              exact hβr
      have hle := hLmax (L.length + 1) ⟨L ++ [w], by simp, hfan_ext⟩
      omega
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hwL
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rcases hfan.2.1 with ⟨t, hLt⟩
      have hL0 : L[0] = y₀ := by simp [hLt]
      have hwy₀ : w = y₀ := by
        rw [← hj_eq]
        simpa [hj0] using hL0
      have hnone : c s(x, y₀) = none := by
        cases h : c s(x, y₀) with
        | none => rfl
        | some a => exact False.elim (he₀S ((hsupp s(x, y₀)).mp (by simp [h])))
      rw [hwy₀, hnone] at hcw
      cases hcw
    have hj_lt_r : j < r := by
      by_contra hge
      have hjr : j = r := by omega
      have hwr : w = L[r] := by
        rw [← hj_eq]
        congr 1
      rw [hwr] at hcw
      exact hβr x (by rw [Sym2.eq_swap]; exact hcw)
    -- In the fan, the edge s(x, L[j]) has color β, which must be free at L[j - 1]
    have hβ_jm1 : IsFree c (L[j - 1]'(by omega)) β := by
      obtain ⟨a, _, hca, hfa⟩ := hfan.2.2.2 (j - 1) (by omega)
      have hidx : j - 1 + 1 = j := by omega
      have hL_eq : L[j - 1 + 1]'(by omega) = w := by
        rw [← hj_eq]
        congr 1
      rw [hL_eq, hcw] at hca
      have haβ : a = β := (Option.some.inj hca).symm
      rw [← haβ]
      exact hfa
    let c' := kempeSwap c α β x
    have hc'_prop : IsProper c' := kempeSwap_isProper c hc α β hαβ x
    have hc'_supp : ∀ e : Sym2 V, (c' e).isSome ↔ e ∈ S := fun e =>
      (kempeSwap_isSome c α β x e).trans (hsupp e)
    have hc'_free_xβ : IsFree c' x β :=
      (kempeSwap_free_in c hc α β hαβ x x (SimpleGraph.Reachable.refl x)).2.mpr hαx
    by_cases hr_jm1 : (kempeGraph c α β).Reachable x (L[j - 1]'(by omega))
    · -- Case 2b: L[j-1] is in the Kempe component K, so L[r] ∉ K
      have hne_jm1_r : L[j - 1]'(by omega) ≠ L[r] := by
        intro heq
        have := nodup_getElem_inj hfan.1 (by omega) hr_lt heq
        omega
      have hne_jm1_x : L[j - 1]'(by omega) ≠ x := hfan.2.2.1 _ (List.getElem_mem _)
      have hne_r_x : L[r] ≠ x := hfan.2.2.1 _ (List.getElem_mem _)
      have hnr_r : ¬ (kempeGraph c α β).Reachable x (L[r]) := fun hr_r =>
        hne_jm1_r (kempe_component_at_most_two_endpoints c hc α β
          (Or.inl hαx) (Or.inr hβ_jm1) (Or.inr hβr) hne_jm1_x hne_r_x hr_jm1 hr_r)
      have hc'_free_rβ : IsFree c' (L[r]) β :=
        (kempeSwap_free_out c hc α β hαβ x (L[r]) hnr_r).2.mpr hβr
      have hc'_free_jm1α : IsFree c' (L[j - 1]'(by omega)) α :=
        (kempeSwap_free_in c hc α β hαβ x (L[j - 1]'(by omega)) hr_jm1).1.mpr hβ_jm1
      -- Full fan L remains a valid fan in c'
      have hfan' : IsFan c' S x y₀ L := by
        refine ⟨hfan.1, hfan.2.1, hfan.2.2.1, fun i hi => ?_⟩
        by_cases hij : i + 1 = j
        · refine ⟨α, ?_, ?_, ?_⟩
          · have hL_eq : L[i + 1]'hi = w := by rw [← hj_eq]; congr 1
            rw [hL_eq]; exact hwS
          · have hL_eq : L[i + 1]'hi = w := by rw [← hj_eq]; congr 1
            rw [hL_eq]
            exact (kempeSwap_eq_alpha_beta c hc α β hαβ x x w).1.mpr
              (Or.inl ⟨SimpleGraph.Reachable.refl x, hcw⟩)
          · have hL_eq : L[i]'(by omega) = L[j - 1]'(by omega) := by congr 1; omega
            rw [hL_eq]
            exact hc'_free_jm1α
        · obtain ⟨a, haS, hca, hfa⟩ := hfan.2.2.2 i hi
          have haα : a ≠ α := fun h => hαx (L[i + 1]'hi) (h ▸ hca)
          have haβ : a ≠ β := by
            intro h
            subst h
            have heq_w : L[i + 1]'hi = w := hc.2 x _ w a hca hcw
            rw [← hj_eq] at heq_w
            have := nodup_getElem_inj hfan.1 hi hj_lt heq_w
            omega
          refine ⟨a, haS, (kempeSwap_eq_of_ne c α β x _ a haα haβ).mpr hca,
            (kempeSwap_free_of_ne c α β x _ a haα haβ).mpr hfa⟩
      exact shift_fan_extend x L S y₀ c' hc'_prop hc'_supp he₀S hfan' β hc'_free_xβ
        (by rwa [hlast_eq])
    · -- Case 2a: L[j-1] ∉ K, so prefix L.take j is a valid fan in c' with β free at x and L[j-1]
      let L' := L.take j
      have hL'len : L'.length = j := List.length_take_of_le (by omega)
      have hL'ne : L' ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [hL'len] at this
        omega
      have hL'last : L'.getLast hL'ne = L[j - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp [L', hL'len]
      have hc'_free_jm1β : IsFree c' (L[j - 1]'(by omega)) β :=
        (kempeSwap_free_out c hc α β hαβ x (L[j - 1]'(by omega)) hr_jm1).2.mpr hβ_jm1
      have hfan' : IsFan c' S x y₀ L' := by
        refine ⟨hfan.1.take, ?_, fun y hy => hfan.2.2.1 y (List.mem_of_mem_take hy), fun i hi => ?_⟩
        · rcases hfan.2.1 with ⟨t, hLt⟩
          refine ⟨t.take (j - 1), ?_⟩
          have hj_eq1 : j = (j - 1) + 1 := by omega
          dsimp only [L']
          conv_lhs => rw [hLt, hj_eq1, List.take_succ_cons]
        · have hilt : i + 1 < L.length := by omega
          have hij : i + 1 ≠ j := by omega
          obtain ⟨a, haS, hca, hfa⟩ := hfan.2.2.2 i hilt
          have haα : a ≠ α := fun h => hαx (L[i + 1]'hilt) (h ▸ hca)
          have haβ : a ≠ β := by
            intro h
            subst h
            have heq_w : L[i + 1]'hilt = w := hc.2 x _ w a hca hcw
            rw [← hj_eq] at heq_w
            have := nodup_getElem_inj hfan.1 hilt hj_lt heq_w
            omega
          refine ⟨a, ?_, ?_, ?_⟩
          · simpa [L'] using haS
          · simpa [L'] using (kempeSwap_eq_of_ne c α β x _ a haα haβ).mpr hca
          · simpa [L'] using (kempeSwap_free_of_ne c α β x _ a haα haβ).mpr hfa
      exact shift_fan_extend x L' S y₀ c' hc'_prop hc'_supp he₀S hfan' β hc'_free_xβ
        (by rwa [hL'last])

private lemma vizing_finset (A : Finset (Sym2 V))
    (hloop : ∀ e ∈ A, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (A.filter fun e => v ∈ e).card < k) :
    ∀ S : Finset (Sym2 V), S ⊆ A →
      ∃ c : Sym2 V → Option (Fin k),
        IsProper c ∧ ∀ e : Sym2 V, (c e).isSome ↔ e ∈ S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => none, ⟨fun _ => rfl, fun _ _ _ _ h => by cases h⟩, fun _ => by simp⟩
  | @insert e₀ S he₀ ih =>
    intro hsub
    have he₀A : e₀ ∈ A := hsub (Finset.mem_insert_self e₀ S)
    have hSA : S ⊆ A := fun e he => hsub (Finset.mem_insert_of_mem he)
    obtain ⟨c, hc, hsupp⟩ := ih hSA
    exact extend_one_edge A S hloop hdeg hSA he₀A he₀ c hc hsupp

end Vizing

end OMA_opg_seymours_r_graph_conjecture_R1_H2_R1_H1

open OMA_opg_seymours_r_graph_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1.H1 := by
  intro V E _ _ _ ends hloop k _ hdeg _ _ hsimple
  classical
  let A : Finset (Sym2 V) := Finset.univ.image ends
  have hloopA : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
    exact hloop f
  have hdegA : ∀ v : V, (A.filter fun e => v ∈ e).card < k := by
    intro v
    have hcard : (A.filter fun e => v ∈ e).card ≤ (Finset.univ.filter fun f : E => v ∈ ends f).card := by
      have hsub : A.filter (fun e => v ∈ e) ⊆ (Finset.univ.filter fun f : E => v ∈ ends f).image ends := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heA, hv⟩
        rcases Finset.mem_image.mp heA with ⟨f, _, rfl⟩
        exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hv⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have := hdeg v
    omega
  obtain ⟨c, hc, hsupp⟩ := vizing_finset A hloopA hdegA A Finset.Subset.rfl
  have hex_col : ∀ e : E, ∃ a : Fin k, c (ends e) = some a := fun e =>
    Option.isSome_iff_exists.mp ((hsupp (ends e)).mpr (Finset.mem_image_of_mem ends (Finset.mem_univ e)))
  choose col hcol using hex_col
  refine ⟨col, fun e f hef ⟨v, hve, hvf⟩ heq => ?_⟩
  have hex_pair : ∀ z : Sym2 V, v ∈ z → ∃ w : V, z = s(v, w) := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨b, rfl⟩
      · exact ⟨a, Sym2.eq_swap⟩
  obtain ⟨w₁, hw₁⟩ := hex_pair (ends e) hve
  obtain ⟨w₂, hw₂⟩ := hex_pair (ends f) hvf
  have hce : c s(v, w₁) = some (col e) := hw₁ ▸ hcol e
  have hcf : c s(v, w₂) = some (col e) := heq ▸ (hw₂ ▸ hcol f)
  have hw_eq : w₁ = w₂ := hc.2 v w₁ w₂ (col e) hce hcf
  exact hsimple e f hef (by rw [hw₁, hw₂, hw_eq])
