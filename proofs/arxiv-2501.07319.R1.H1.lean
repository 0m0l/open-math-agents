import OMAReductions.R_arxiv_2501_07319_R1

-- Adapted from the Apache-2.0 open batch PR #187120 by pmaster.

/-!
# arxiv-2501.07319.R1.H1

Persistence of associated primes for powers of the edge ideal `I` of a graph on `Fin n`
(Martinez-Bernal, Morey, Villarreal, Collect. Math. 63 (2012), arXiv:1103.0992):
`Ass (R / I ^ k) ⊆ Ass (R / I ^ (k + 1))`.

Outline.

* A packing is a multiset `M` of ordered pairs `(u, v)` with `G.Adj u v`. Its degree vector is
  `dg M`. `Pk G a k` says that some packing with `k` pairs has `dg M ≤ a`.
* `mem_pow_iff`: `f ∈ I ^ k` iff every exponent `s` in the support of `f` has `Pk G s k`.
* `colon_comb` (the combinatorial core, Lemma 2.12 of the paper in monomial form): if `G` has an
  edge and `¬ Pk G a k`, then some edge `u v` has `¬ Pk G (a + e_u + e_v) (k + 1)`.
  The paper uses the Berge formula. Here the proof is an induction on the total degree of `a`
  (`good_edge`). If some vertex `x` with `a x > 0` is saturated by every maximum packing, remove
  one unit of capacity at `x` and use induction. Otherwise every vertex of the support is exposed
  by some maximum packing (`caseB`); then an edge inside the support works, by the exchange
  lemma `exchange` (a form of the Gallai lemma, proved by induction on the size of `M - N`).
* `colon_le`: `(I ^ (k + 1) : I) ≤ I ^ k`.
* `persistence`: if `P = (I ^ k : f)` is prime, then `P` is the intersection of the finitely many
  ideals `(I ^ (k + 1) : f * X u * X v)` over the edges `u v`, so `P` is one of them.
-/

namespace OMA.Aux_2501_07319_H1

open OMA.S_arxiv_2501_07319

variable {n : ℕ}

/-- The exponent vector of an ordered pair of vertices. -/
noncomputable def ev (p : Fin n × Fin n) : Fin n →₀ ℕ :=
  Finsupp.single p.1 1 + Finsupp.single p.2 1

/-- The degree vector of a multiset of ordered pairs. -/
noncomputable def dg (M : Multiset (Fin n × Fin n)) : Fin n →₀ ℕ :=
  (M.map ev).sum

theorem ev_mk (u v : Fin n) : ev (u, v) = Finsupp.single u 1 + Finsupp.single v 1 := rfl

theorem dg_zero : dg (0 : Multiset (Fin n × Fin n)) = 0 := by
  simp [dg]

theorem dg_cons (p : Fin n × Fin n) (M : Multiset (Fin n × Fin n)) :
    dg (p ::ₘ M) = ev p + dg M := by
  simp [dg]

theorem dg_add (M N : Multiset (Fin n × Fin n)) : dg (M + N) = dg M + dg N := by
  simp [dg]

theorem dg_erase {p : Fin n × Fin n} {M : Multiset (Fin n × Fin n)} (h : p ∈ M) :
    ev p + dg (M.erase p) = dg M := by
  rw [← dg_cons, Multiset.cons_erase h]

theorem dg_mono {M N : Multiset (Fin n × Fin n)} (h : M ≤ N) : dg M ≤ dg N := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [dg_add]
  exact le_self_add

theorem ev_le_dg {p : Fin n × Fin n} {M : Multiset (Fin n × Fin n)} (h : p ∈ M) :
    ev p ≤ dg M := by
  rw [← dg_erase h]
  exact le_self_add

theorem degree_ev (p : Fin n × Fin n) : Finsupp.degree (ev p) = 2 := by
  rw [ev, map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem degree_dg (M : Multiset (Fin n × Fin n)) :
    Finsupp.degree (dg M) = 2 * Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty => rw [dg_zero, map_zero, Multiset.card_zero, Nat.mul_zero]
  | cons p M ih => rw [dg_cons, map_add, degree_ev, ih, Multiset.card_cons]; ring

theorem degree_mono {a b : Fin n →₀ ℕ} (h : a ≤ b) : Finsupp.degree a ≤ Finsupp.degree b := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum (fun i _ => Finsupp.le_def.mp h i)

theorem add_single_le_iff {f a : Fin n →₀ ℕ} {z : Fin n} :
    f + Finsupp.single z 1 ≤ a ↔ f ≤ a ∧ f z < a z := by
  constructor
  · intro h
    refine ⟨le_trans le_self_add h, ?_⟩
    have h1 := Finsupp.le_def.mp h z
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    omega
  · rintro ⟨h1, h2⟩
    rw [Finsupp.le_def]
    intro t
    rw [Finsupp.add_apply]
    have h3 := Finsupp.le_def.mp h1 t
    by_cases ht : t = z
    · subst ht
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne ht]
      omega

theorem add_two_single_le_iff {f a : Fin n →₀ ℕ} {p q : Fin n} :
    f + Finsupp.single p 1 + Finsupp.single q 1 ≤ a ↔
      f ≤ a ∧ f p < a p ∧ f q + Finsupp.single p 1 q < a q := by
  rw [add_single_le_iff, add_single_le_iff, Finsupp.add_apply, and_assoc]

/-- A vertex of positive degree lies on some pair of the multiset. -/
theorem exists_mem_of_dg_pos {M : Multiset (Fin n × Fin n)} {x : Fin n} (h : 0 < dg M x) :
    ∃ p ∈ M, p.1 = x ∨ p.2 = x := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [dg_zero] at h
    exact absurd h (lt_irrefl 0)
  | cons q M ih =>
    by_cases hq : q.1 = x ∨ q.2 = x
    · exact ⟨q, Multiset.mem_cons_self q M, hq⟩
    · have h1 : x ≠ q.1 := fun e => hq (Or.inl e.symm)
      have h2 : x ≠ q.2 := fun e => hq (Or.inr e.symm)
      rw [dg_cons, Finsupp.add_apply, ev, Finsupp.add_apply, Finsupp.single_eq_of_ne h1,
        Finsupp.single_eq_of_ne h2] at h
      obtain ⟨p, hp, hpx⟩ := ih (by omega)
      exact ⟨p, Multiset.mem_cons_of_mem hp, hpx⟩

/-- The other end of a pair that contains `x`. -/
theorem other_end (G : SimpleGraph (Fin n)) {p : Fin n × Fin n} {x : Fin n}
    (hadj : G.Adj p.1 p.2) (h : p.1 = x ∨ p.2 = x) :
    ∃ y, G.Adj x y ∧ ev p = Finsupp.single x 1 + Finsupp.single y 1 := by
  rcases h with h | h
  · exact ⟨p.2, h ▸ hadj, by rw [ev, h]⟩
  · exact ⟨p.1, h ▸ hadj.symm, by rw [ev, h, add_comm]⟩

/-- `M` consists of `k` pairs, each one an edge of `G`. -/
structure IsPk (G : SimpleGraph (Fin n)) (M : Multiset (Fin n × Fin n)) (k : ℕ) : Prop where
  adj : ∀ p ∈ M, G.Adj p.1 p.2
  card : Multiset.card M = k

/-- The capacity vector `a` admits `k` edges (with repetition) whose degree vector is `≤ a`. -/
def Pk (G : SimpleGraph (Fin n)) (a : Fin n →₀ ℕ) (k : ℕ) : Prop :=
  ∃ M, IsPk G M k ∧ dg M ≤ a

theorem IsPk.cons {G : SimpleGraph (Fin n)} {M : Multiset (Fin n × Fin n)} {k : ℕ}
    (hM : IsPk G M k) {p : Fin n × Fin n} (hp : G.Adj p.1 p.2) : IsPk G (p ::ₘ M) (k + 1) := by
  refine ⟨?_, by rw [Multiset.card_cons, hM.card]⟩
  intro r hr
  rcases Multiset.mem_cons.mp hr with rfl | hr
  · exact hp
  · exact hM.adj r hr

theorem IsPk.erase {G : SimpleGraph (Fin n)} {M : Multiset (Fin n × Fin n)} {k : ℕ}
    (hM : IsPk G M (k + 1)) {p : Fin n × Fin n} (hp : p ∈ M) : IsPk G (M.erase p) k := by
  refine ⟨fun r hr => hM.adj r (Multiset.mem_of_mem_erase hr), ?_⟩
  have h1 := Multiset.card_erase_add_one hp
  have h2 := hM.card
  omega

theorem Pk_zero (G : SimpleGraph (Fin n)) (a : Fin n →₀ ℕ) : Pk G a 0 :=
  ⟨0, ⟨fun p hp => absurd hp (Multiset.notMem_zero p), Multiset.card_zero⟩, by
    rw [dg_zero]; exact Finsupp.le_def.mpr (fun i => Nat.zero_le (a i))⟩

theorem Pk_pred (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {k : ℕ} (h : Pk G a (k + 1)) :
    Pk G a k := by
  obtain ⟨M, hM, hle⟩ := h
  obtain ⟨p, hp⟩ : ∃ p, p ∈ M := Multiset.card_pos_iff_exists_mem.mp (by
    have := hM.card
    omega)
  exact ⟨M.erase p, hM.erase hp, le_trans (dg_mono (Multiset.erase_le p M)) hle⟩

theorem Pk_anti (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {j : ℕ} :
    ∀ d : ℕ, Pk G a (j + d) → Pk G a j
  | 0, h => h
  | d + 1, h => Pk_anti G d (Pk_pred G h)

/-- One more unit of capacity gives at most one more edge. -/
theorem Pk_of_add_single (G : SimpleGraph (Fin n)) {b : Fin n →₀ ℕ} {x : Fin n} {j : ℕ}
    (h : Pk G (b + Finsupp.single x 1) (j + 1)) : Pk G b j := by
  obtain ⟨M, hM, hle⟩ := h
  by_cases hx : dg M x ≤ b x
  · have hMb : dg M ≤ b := by
      rw [Finsupp.le_def] at hle ⊢
      intro t
      have h1 := hle t
      rw [Finsupp.add_apply] at h1
      by_cases ht : t = x
      · subst ht
        exact hx
      · rw [Finsupp.single_eq_of_ne ht] at h1
        omega
    exact Pk_pred G ⟨M, hM, hMb⟩
  · obtain ⟨p, hp, hpx⟩ := exists_mem_of_dg_pos (M := M) (x := x) (by omega)
    obtain ⟨y, -, hev⟩ := other_end G (hM.adj p hp) hpx
    refine ⟨M.erase p, hM.erase hp, ?_⟩
    have he := dg_erase hp
    rw [hev] at he
    rw [Finsupp.le_def] at hle ⊢
    intro t
    have h1 := hle t
    have h2 := DFunLike.congr_fun he t
    simp only [Finsupp.add_apply] at h1 h2
    omega

/-- In a maximum packing, every neighbour of an exposed vertex is saturated. -/
theorem sat_of_adj (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {m : ℕ}
    (hmax : ¬ Pk G a (m + 1)) {N : Multiset (Fin n × Fin n)} (hN : IsPk G N m) {z x : Fin n}
    (hNz : dg N + Finsupp.single z 1 ≤ a) (hzx : G.Adj z x) : dg N x = a x := by
  obtain ⟨hNa, hz⟩ := add_single_le_iff.mp hNz
  by_contra hne
  have hlt : dg N x < a x := lt_of_le_of_ne (Finsupp.le_def.mp hNa x) hne
  apply hmax
  refine ⟨(z, x) ::ₘ N, hN.cons hzx, ?_⟩
  rw [dg_cons, ev_mk, add_comm, ← add_assoc, add_two_single_le_iff]
  refine ⟨hNa, hz, ?_⟩
  rw [Finsupp.single_eq_of_ne hzx.ne']
  omega

/-- Exchange lemma. Let `M` be a maximum packing that exposes `p` and `q` together, and let `z`
be a vertex such that every maximum packing exposing `z` saturates `p` and `q`. Then no maximum
packing exposes `z`. -/
theorem exchange (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {m : ℕ}
    (hmax : ¬ Pk G a (m + 1)) {z p q : Fin n}
    (hsat : ∀ N, IsPk G N m → dg N + Finsupp.single z 1 ≤ a → dg N p = a p ∧ dg N q = a q)
    {M : Multiset (Fin n × Fin n)} (hM : IsPk G M m)
    (hMpq : dg M + Finsupp.single p 1 + Finsupp.single q 1 ≤ a) :
    ∀ (d : ℕ) (N : Multiset (Fin n × Fin n)), Multiset.card (M - N) = d → IsPk G N m →
      dg N + Finsupp.single z 1 ≤ a → False := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro N hd hN hNz
    obtain ⟨hNp, hNq⟩ := hsat N hN hNz
    obtain ⟨hNa, hNz'⟩ := add_single_le_iff.mp hNz
    obtain ⟨hMa, hMp, hMq⟩ := add_two_single_le_iff.mp hMpq
    -- a vertex `y` where `M` has larger degree than `N`, and `N` stays `z`-exposed after `+ y`
    obtain ⟨y, hy1, hy2⟩ : ∃ y, dg N y < dg M y ∧ (y = z → dg N z + 2 ≤ a z) := by
      by_contra hcon
      push Not at hcon
      have hpt : dg M + Finsupp.single p 1 + Finsupp.single q 1 ≤ dg N + Finsupp.single z 1 := by
        rw [add_two_single_le_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [Finsupp.le_def]
          intro t
          rw [Finsupp.add_apply]
          by_contra hlt
          have h1 : dg N t < dg M t := by omega
          have h2 := hcon t h1
          have h3 := Finsupp.le_def.mp hMa t
          obtain ⟨rfl, h4⟩ := h2
          rw [Finsupp.single_eq_same] at hlt
          omega
        · rw [Finsupp.add_apply]
          omega
        · rw [Finsupp.add_apply]
          omega
      have hdeg := degree_mono hpt
      rw [map_add, map_add, map_add, degree_dg, degree_dg, Finsupp.degree_single,
        Finsupp.degree_single, Finsupp.degree_single, hM.card, hN.card] at hdeg
      omega
    -- a pair `p₁` of `M - N` at `y`, with other end `y'`
    have hsub : dg M ≤ dg (M - N) + dg N := by
      rw [← dg_add]
      exact dg_mono Multiset.le_sub_add
    have hpos : 0 < dg (M - N) y := by
      have h1 := Finsupp.le_def.mp hsub y
      rw [Finsupp.add_apply] at h1
      omega
    obtain ⟨p₁, hp₁, hp₁y⟩ := exists_mem_of_dg_pos hpos
    have hp₁M : p₁ ∈ M := Multiset.mem_of_le (Multiset.sub_le_self M N) hp₁
    obtain ⟨y', hyy', hev₁⟩ := other_end G (hM.adj p₁ hp₁M) hp₁y
    have hMy := Finsupp.le_def.mp hMa y
    -- `y'` is saturated by `N`
    have hy'sat : dg N y' = a y' := by
      by_contra hne
      have hlt : dg N y' < a y' := lt_of_le_of_ne (Finsupp.le_def.mp hNa y') hne
      apply hmax
      refine ⟨p₁ ::ₘ N, hN.cons (hM.adj p₁ hp₁M), ?_⟩
      rw [dg_cons, hev₁, add_comm, ← add_assoc, add_two_single_le_iff]
      refine ⟨hNa, by omega, ?_⟩
      rw [Finsupp.single_eq_of_ne hyy'.ne']
      omega
    -- a pair `q₁` of `N - M` at `y'`, with other end `y''`
    have hident : dg N + dg (M - N) = dg M + dg (N - M) := by
      rw [← dg_add, ← dg_add]
      congr 1
      ext r
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    have h1 : 1 ≤ dg (M - N) y' := by
      have h2 := Finsupp.le_def.mp (ev_le_dg hp₁) y'
      rw [hev₁, Finsupp.add_apply, Finsupp.single_eq_same] at h2
      omega
    have hpos' : 0 < dg (N - M) y' := by
      have h2 := DFunLike.congr_fun hident y'
      simp only [Finsupp.add_apply] at h2
      have h3 := Finsupp.le_def.mp hMa y'
      omega
    obtain ⟨q₁, hq₁, hq₁y'⟩ := exists_mem_of_dg_pos hpos'
    have hq₁N : q₁ ∈ N := Multiset.mem_of_le (Multiset.sub_le_self N M) hq₁
    obtain ⟨y'', -, hev₂⟩ := other_end G (hN.adj q₁ hq₁N) hq₁y'
    -- the new packing
    have hN' : IsPk G (p₁ ::ₘ N.erase q₁) m := by
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · exact hM.adj _ hp₁M
        · exact hN.adj r (Multiset.mem_of_mem_erase hr)
      · rw [Multiset.card_cons, ← hN.card]
        exact Multiset.card_erase_add_one hq₁N
    have hdgN' : dg (p₁ ::ₘ N.erase q₁) + Finsupp.single y'' 1 = dg N + Finsupp.single y 1 := by
      have he := dg_erase hq₁N
      rw [dg_cons, hev₁, ← he, hev₂]
      abel
    have hN'z : dg (p₁ ::ₘ N.erase q₁) + Finsupp.single z 1 ≤ a := by
      have hle : dg (p₁ ::ₘ N.erase q₁) ≤ dg N + Finsupp.single y 1 := by
        rw [← hdgN']
        exact le_self_add
      refine le_trans (add_le_add hle le_rfl) ?_
      rw [add_two_single_le_iff]
      refine ⟨hNa, by omega, ?_⟩
      by_cases hyz : y = z
      · have h2 := hy2 hyz
        subst hyz
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm hyz)]
        omega
    -- the distance to `M` drops
    have hp₁c := Multiset.mem_sub.mp hp₁
    have hq₁c := Multiset.mem_sub.mp hq₁
    have hEq : M - (p₁ ::ₘ N.erase q₁) = (M - N).erase p₁ := by
      ext r
      by_cases hr : r = q₁
      · subst hr
        have hne : r ≠ p₁ := by
          rintro rfl
          omega
        rw [Multiset.count_sub, Multiset.count_cons_of_ne hne, Multiset.count_erase_self,
          Multiset.count_erase_of_ne hne, Multiset.count_sub]
        omega
      · by_cases hr' : r = p₁
        · subst hr'
          rw [Multiset.count_sub, Multiset.count_cons_self, Multiset.count_erase_of_ne hr,
            Multiset.count_erase_self, Multiset.count_sub]
          omega
        · rw [Multiset.count_sub, Multiset.count_cons_of_ne hr', Multiset.count_erase_of_ne hr,
            Multiset.count_erase_of_ne hr', Multiset.count_sub]
    have hcard : Multiset.card (M - (p₁ ::ₘ N.erase q₁)) < d := by
      rw [hEq, ← hd]
      have h2 := Multiset.card_erase_add_one hp₁
      omega
    exact ih _ hcard _ rfl hN' hN'z

/-- Two neighbours of a vertex that some maximum packing exposes are never exposed together. -/
theorem no_two_nbrs (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {m : ℕ}
    (hmax : ¬ Pk G a (m + 1)) {z p q : Fin n} (hzp : G.Adj z p) (hzq : G.Adj z q)
    {N₀ : Multiset (Fin n × Fin n)} (hN₀ : IsPk G N₀ m) (hN₀z : dg N₀ + Finsupp.single z 1 ≤ a)
    {M : Multiset (Fin n × Fin n)} (hM : IsPk G M m) :
    ¬ (dg M + Finsupp.single p 1 + Finsupp.single q 1 ≤ a) := by
  intro hMpq
  refine exchange G hmax (z := z) (p := p) (q := q) ?_ hM hMpq _ N₀ rfl hN₀ hN₀z
  intro N hN hNz
  exact ⟨sat_of_adj G hmax hN hNz hzp, sat_of_adj G hmax hN hNz hzq⟩

/-- For an edge `u v` whose ends are both exposed by maximum packings, a neighbour `w ≠ v` of `u`
and a neighbour `w'` of `v` are never exposed together. -/
theorem no_exposed_pair (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {m : ℕ}
    (hmax : ¬ Pk G a (m + 1)) {u v w w' : Fin n}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw' : G.Adj v w') (hwv : w ≠ v)
    {Nu : Multiset (Fin n × Fin n)} (hNu : IsPk G Nu m) (hNuu : dg Nu + Finsupp.single u 1 ≤ a)
    {Nv : Multiset (Fin n × Fin n)} (hNv : IsPk G Nv m) (hNvv : dg Nv + Finsupp.single v 1 ≤ a)
    {M : Multiset (Fin n × Fin n)} (hM : IsPk G M m) :
    ¬ (dg M + Finsupp.single w 1 + Finsupp.single w' 1 ≤ a) := by
  intro hMww'
  refine exchange G hmax (z := v) (p := w) (q := w') ?_ hM hMww' _ Nv rfl hNv hNvv
  intro N hN hNz
  refine ⟨?_, sat_of_adj G hmax hN hNz hvw'⟩
  by_contra hne
  obtain ⟨hNa, hv⟩ := add_single_le_iff.mp hNz
  have hlt : dg N w < a w := lt_of_le_of_ne (Finsupp.le_def.mp hNa w) hne
  refine no_two_nbrs G hmax huw huv hNu hNuu hN ?_
  rw [add_two_single_le_iff]
  refine ⟨hNa, hlt, ?_⟩
  rw [Finsupp.single_eq_of_ne (Ne.symm hwv)]
  omega

/-- If adding the edge `u v` to the capacity raises the packing number by two, then some maximum
packing exposes a neighbour `w ≠ v` of `u` together with a neighbour `w' ≠ u` of `v`. -/
theorem two_more (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} {m : ℕ}
    (hmax : ¬ Pk G a (m + 1)) {u v : Fin n} (huv : G.Adj u v)
    (h : Pk G (a + Finsupp.single u 1 + Finsupp.single v 1) (m + 2)) :
    ∃ w w' M, G.Adj u w ∧ G.Adj v w' ∧ w ≠ v ∧ w' ≠ u ∧ IsPk G M m ∧
      dg M + Finsupp.single w 1 + Finsupp.single w' 1 ≤ a := by
  obtain ⟨M', hM', hle⟩ := h
  have hu : a u < dg M' u := by
    by_contra hcon
    apply hmax
    apply Pk_of_add_single G (x := v)
    refine ⟨M', hM', ?_⟩
    rw [Finsupp.le_def] at hle ⊢
    intro t
    have h1 := hle t
    simp only [Finsupp.add_apply] at h1 ⊢
    by_cases ht : t = u
    · subst ht
      omega
    · rw [Finsupp.single_eq_of_ne ht] at h1
      omega
  have hv : a v < dg M' v := by
    by_contra hcon
    apply hmax
    apply Pk_of_add_single G (x := u)
    refine ⟨M', hM', ?_⟩
    rw [Finsupp.le_def] at hle ⊢
    intro t
    have h1 := hle t
    simp only [Finsupp.add_apply] at h1 ⊢
    by_cases ht : t = v
    · subst ht
      omega
    · rw [Finsupp.single_eq_of_ne ht] at h1
      omega
  obtain ⟨p, hp, hpu⟩ := exists_mem_of_dg_pos (M := M') (x := u) (by omega)
  obtain ⟨w, huw, hevp⟩ := other_end G (hM'.adj p hp) hpu
  have he := dg_erase hp
  rw [hevp] at he
  have hwv : w ≠ v := by
    rintro rfl
    apply hmax
    refine ⟨M'.erase p, hM'.erase hp, ?_⟩
    rw [Finsupp.le_def] at hle ⊢
    intro t
    have h1 := hle t
    have h2 := DFunLike.congr_fun he t
    simp only [Finsupp.add_apply] at h1 h2
    omega
  have hv1 : 0 < dg (M'.erase p) v := by
    have h2 := DFunLike.congr_fun he v
    simp only [Finsupp.add_apply] at h2
    rw [Finsupp.single_eq_of_ne huv.ne', Finsupp.single_eq_of_ne (Ne.symm hwv)] at h2
    omega
  obtain ⟨q, hq, hqv⟩ := exists_mem_of_dg_pos hv1
  have hqM' : q ∈ M' := Multiset.mem_of_mem_erase hq
  obtain ⟨w', hvw', hevq⟩ := other_end G (hM'.adj q hqM') hqv
  have he2 := dg_erase hq
  rw [hevq] at he2
  have hw'u : w' ≠ u := by
    rintro rfl
    apply hmax
    refine ⟨M'.erase q, hM'.erase hqM', ?_⟩
    have he3 := dg_erase hqM'
    rw [hevq] at he3
    rw [Finsupp.le_def] at hle ⊢
    intro t
    have h1 := hle t
    have h2 := DFunLike.congr_fun he3 t
    simp only [Finsupp.add_apply] at h1 h2
    omega
  have hcardp : IsPk G (M'.erase p) (m + 1) := hM'.erase hp
  refine ⟨w, w', (M'.erase p).erase q, huw, hvw', hwv, hw'u, hcardp.erase hq, ?_⟩
  rw [Finsupp.le_def] at hle ⊢
  intro t
  have h1 := hle t
  have h2 := DFunLike.congr_fun he t
  have h3 := DFunLike.congr_fun he2 t
  simp only [Finsupp.add_apply] at h1 h2 h3 ⊢
  omega

/-- The case where every vertex of the support is exposed by some maximum packing. -/
theorem caseB (G : SimpleGraph (Fin n)) (hG : ∃ u v, G.Adj u v) {a : Fin n →₀ ℕ} {m : ℕ}
    (hmax : ¬ Pk G a (m + 1))
    (hall : ∀ x, 0 < a x → ∃ N, IsPk G N m ∧ dg N + Finsupp.single x 1 ≤ a) :
    ∃ u v, G.Adj u v ∧ ¬ Pk G (a + Finsupp.single u 1 + Finsupp.single v 1) (m + 2) := by
  by_cases h1 : ∃ u v, G.Adj u v ∧ 0 < a u ∧ 0 < a v
  · obtain ⟨u, v, huv, hau, hav⟩ := h1
    refine ⟨u, v, huv, fun hP => ?_⟩
    obtain ⟨w, w', M, huw, hvw', hwv, -, hM, hMww'⟩ := two_more G hmax huv hP
    obtain ⟨Nu, hNu, hNuu⟩ := hall u hau
    obtain ⟨Nv, hNv, hNvv⟩ := hall v hav
    exact no_exposed_pair G hmax huv huw hvw' hwv hNu hNuu hNv hNvv hM hMww'
  · by_cases h2 : ∃ u v, G.Adj u v ∧ 0 < a v
    · obtain ⟨u, v, huv, hav⟩ := h2
      refine ⟨u, v, huv, fun hP => ?_⟩
      obtain ⟨w, w', M, -, hvw', -, -, -, hMww'⟩ := two_more G hmax huv hP
      obtain ⟨-, -, hw'⟩ := add_two_single_le_iff.mp hMww'
      exact h1 ⟨v, w', hvw', hav, by omega⟩
    · obtain ⟨u, v, huv⟩ := hG
      refine ⟨u, v, huv, fun hP => ?_⟩
      obtain ⟨w, w', M, huw, -, -, -, -, hMww'⟩ := two_more G hmax huv hP
      obtain ⟨-, hw, -⟩ := add_two_single_le_iff.mp hMww'
      exact h2 ⟨u, w, huw, by omega⟩

/-- Some edge raises the packing number by exactly one. -/
theorem good_edge (G : SimpleGraph (Fin n)) (hG : ∃ u v, G.Adj u v) :
    ∀ (d : ℕ) (a : Fin n →₀ ℕ) (m : ℕ), Finsupp.degree a = d → Pk G a m → ¬ Pk G a (m + 1) →
      ∃ u v, G.Adj u v ∧ ¬ Pk G (a + Finsupp.single u 1 + Finsupp.single v 1) (m + 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a m hd hP hmax
    by_cases hall : ∀ x, 0 < a x → ∃ N, IsPk G N m ∧ dg N + Finsupp.single x 1 ≤ a
    · exact caseB G hG hmax hall
    · push Not at hall
      obtain ⟨x, hx, hno⟩ := hall
      obtain ⟨b, rfl⟩ : ∃ b, a = b + Finsupp.single x 1 :=
        ⟨a - Finsupp.single x 1,
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt hx))).symm⟩
      have hbm : ¬ Pk G b m := by
        rintro ⟨N, hN, hNb⟩
        exact hno N hN (add_le_add hNb le_rfl)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        cases m with
        | zero => exact absurd (Pk_zero G b) hbm
        | succ m' => exact ⟨m', rfl⟩
      have hbm' : Pk G b m' := Pk_of_add_single G hP
      have hdb : Finsupp.degree b < d := by
        rw [← hd, map_add, Finsupp.degree_single]
        omega
      obtain ⟨u, v, huv, hnot⟩ := ih _ hdb b m' rfl hbm' hbm
      refine ⟨u, v, huv, fun hP2 => hnot ?_⟩
      apply Pk_of_add_single G (x := x)
      have hcomm : b + Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single x 1 =
          b + Finsupp.single x 1 + Finsupp.single u 1 + Finsupp.single v 1 := by
        abel
      rw [hcomm]
      exact hP2

theorem exists_max (G : SimpleGraph (Fin n)) {a : Fin n →₀ ℕ} :
    ∀ k : ℕ, ¬ Pk G a k → ∃ m, m < k ∧ Pk G a m ∧ ¬ Pk G a (m + 1)
  | 0, h => absurd (Pk_zero G a) h
  | k + 1, h => by
    by_cases hk : Pk G a k
    · exact ⟨k, Nat.lt_succ_self k, hk, h⟩
    · obtain ⟨m, hm, h1, h2⟩ := exists_max G k hk
      exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩

/-- The combinatorial core: Lemma 2.12 of Martinez-Bernal, Morey, Villarreal for monomials. -/
theorem colon_comb (G : SimpleGraph (Fin n)) (hG : ∃ u v, G.Adj u v) {a : Fin n →₀ ℕ} {k : ℕ}
    (hk : ¬ Pk G a k) :
    ∃ u v, G.Adj u v ∧ ¬ Pk G (a + Finsupp.single u 1 + Finsupp.single v 1) (k + 1) := by
  obtain ⟨m, hm, hPm, hmax⟩ := exists_max G k hk
  obtain ⟨u, v, huv, hnot⟩ := good_edge G hG _ a m rfl hPm hmax
  refine ⟨u, v, huv, fun hP => hnot ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, k + 1 = m + 2 + d := ⟨k - 1 - m, by omega⟩
  rw [hd] at hP
  exact Pk_anti G d hP

/-! ### The algebra -/

theorem monomial_dg_mem (K : Type) [Field K] (G : SimpleGraph (Fin n))
    (M : Multiset (Fin n × Fin n)) (hM : ∀ p ∈ M, G.Adj p.1 p.2) :
    MvPolynomial.monomial (dg M) (1 : K) ∈ (edgeIdeal K G) ^ (Multiset.card M) := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons p M ih =>
    rw [dg_cons, Multiset.card_cons, pow_succ']
    have h1 : MvPolynomial.monomial (ev p) (1 : K) ∈ edgeIdeal K G := by
      apply Ideal.subset_span
      refine ⟨p.1, p.2, hM p (Multiset.mem_cons_self p M), ?_⟩
      rw [ev, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    have h2 := ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq))
    have h3 := Ideal.mul_mem_mul h1 h2
    rwa [MvPolynomial.monomial_mul, mul_one] at h3

theorem pow_le_span (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ) :
    (edgeIdeal K G) ^ k ≤ Ideal.span ((fun s => MvPolynomial.monomial s (1 : K)) ''
      {s | ∃ M, IsPk G M k ∧ dg M = s}) := by
  induction k with
  | zero =>
    intro f _
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ Ideal.span
        ((fun s => MvPolynomial.monomial s (1 : K)) '' {s | ∃ M, IsPk G M 0 ∧ dg M = s}) := by
      apply Ideal.subset_span
      exact ⟨0, ⟨0, ⟨fun p hp => absurd hp (Multiset.notMem_zero p), Multiset.card_zero⟩,
        dg_zero⟩, rfl⟩
    have h2 := Ideal.mul_mem_left _ f h1
    rwa [mul_one] at h2
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono ih le_rfl) ?_
    rw [edgeIdeal, Ideal.span_mul_span']
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, _, ⟨u, v, huv, rfl⟩, rfl⟩
    apply Ideal.subset_span
    refine ⟨dg ((u, v) ::ₘ M), ⟨(u, v) ::ₘ M, hM.cons huv, rfl⟩, ?_⟩
    change MvPolynomial.monomial (dg ((u, v) ::ₘ M)) (1 : K) =
      MvPolynomial.monomial (dg M) 1 * (MvPolynomial.X u * MvPolynomial.X v)
    rw [dg_cons, ev_mk, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.monomial_mul, mul_one, mul_one, add_comm]

theorem pow_eq_span (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ) :
    (edgeIdeal K G) ^ k = Ideal.span ((fun s => MvPolynomial.monomial s (1 : K)) ''
      {s | ∃ M, IsPk G M k ∧ dg M = s}) := by
  apply le_antisymm (pow_le_span K G k)
  apply Ideal.span_le.mpr
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  have h1 := monomial_dg_mem K G M hM.adj
  rw [hM.card] at h1
  exact h1

theorem mem_pow_iff (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ)
    (f : MvPolynomial (Fin n) K) :
    f ∈ (edgeIdeal K G) ^ k ↔ ∀ s ∈ f.support, Pk G s k := by
  rw [pow_eq_span, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h s hs
    obtain ⟨_, ⟨M, hM, rfl⟩, hle⟩ := h s hs
    exact ⟨M, hM, hle⟩
  · intro h s hs
    obtain ⟨M, hM, hle⟩ := h s hs
    exact ⟨dg M, ⟨M, hM, rfl⟩, hle⟩

/-- `(I ^ (k + 1) : I) ≤ I ^ k` for the edge ideal of a graph with at least one edge. -/
theorem colon_le (K : Type) [Field K] (G : SimpleGraph (Fin n)) (hG : ∃ u v, G.Adj u v) (k : ℕ)
    (f : MvPolynomial (Fin n) K)
    (h : ∀ u v, G.Adj u v →
      f * (MvPolynomial.X u * MvPolynomial.X v) ∈ (edgeIdeal K G) ^ (k + 1)) :
    f ∈ (edgeIdeal K G) ^ k := by
  rw [mem_pow_iff]
  intro s hs
  by_contra hns
  obtain ⟨u, v, huv, hnot⟩ := colon_comb G hG hns
  apply hnot
  have h1 := (mem_pow_iff K G (k + 1) _).mp (h u v huv)
  have hX : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin n) K) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [hX] at h1
  have h2 := h1 (s + (Finsupp.single u 1 + Finsupp.single v 1)) (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial, mul_one]
    exact MvPolynomial.mem_support_iff.mp hs)
  rwa [← add_assoc] at h2

theorem persistence (K : Type) [Field K] (G : SimpleGraph (Fin n)) (hG : ∃ u v, G.Adj u v)
    (k : ℕ) :
    associatedToQuotient ((edgeIdeal K G) ^ k) ⊆
      associatedToQuotient ((edgeIdeal K G) ^ (k + 1)) := by
  classical
  intro P hP
  have hP' : IsAssociatedPrime P (MvPolynomial (Fin n) K ⧸ (edgeIdeal K G) ^ k) := hP
  rw [isAssociatedPrime_iff] at hP'
  obtain ⟨hprime, x, hx⟩ := hP'
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : ∀ r, r ∈ P ↔ r * f ∈ (edgeIdeal K G) ^ k := by
    intro r
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    rfl
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n × Fin n), ∀ q, q ∈ S ↔ G.Adj q.1 q.2 :=
    ⟨Finset.univ.filter (fun q => G.Adj q.1 q.2), fun q => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin n × Fin n → Ideal (MvPolynomial (Fin n) K), ∀ q, J q =
      (⊥ : Submodule (MvPolynomial (Fin n) K)
        (MvPolynomial (Fin n) K ⧸ (edgeIdeal K G) ^ (k + 1))).colon
        {Ideal.Quotient.mk ((edgeIdeal K G) ^ (k + 1))
          (f * (MvPolynomial.X q.1 * MvPolynomial.X q.2))} :=
    ⟨_, fun _ => rfl⟩
  have hJmem : ∀ q r, r ∈ J q ↔
      r * (f * (MvPolynomial.X q.1 * MvPolynomial.X q.2)) ∈ (edgeIdeal K G) ^ (k + 1) := by
    intro q r
    rw [hJ, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hle : S.inf J ≤ P := by
    intro r hr
    rw [Submodule.mem_finsetInf] at hr
    rw [hmem]
    apply colon_le K G hG k
    intro u v huv
    have h1 := (hJmem (u, v) r).mp (hr (u, v) ((hS (u, v)).mpr huv))
    rwa [← mul_assoc] at h1
  obtain ⟨q, hqS, hqP⟩ := (Ideal.IsPrime.inf_le' hprime).mp hle
  have hq : G.Adj q.1 q.2 := (hS q).mp hqS
  have hPq : P ≤ J q := by
    intro r hr
    rw [hJmem]
    have h1 := (hmem r).mp hr
    have h2 : MvPolynomial.X q.1 * MvPolynomial.X q.2 ∈ edgeIdeal K G :=
      Ideal.subset_span ⟨q.1, q.2, hq, rfl⟩
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_succ, mul_assoc] at h3
    exact h3
  have hEq : P = J q := le_antisymm hPq hqP
  rw [hJ] at hEq
  have hgoal : IsAssociatedPrime P (MvPolynomial (Fin n) K ⧸ (edgeIdeal K G) ^ (k + 1)) := by
    rw [isAssociatedPrime_iff]
    exact ⟨hprime, _, hEq⟩
  exact hgoal

end OMA.Aux_2501_07319_H1

theorem OMA.solution : OMA.R_arxiv_2501_07319_R1.H1 := by
  intro n K _ G k hG _
  exact OMA.Aux_2501_07319_H1.persistence K G (SimpleGraph.ne_bot_iff_exists_adj.mp hG) k
