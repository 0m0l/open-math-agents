import OMAReductions.R_opg_forcing_a_2_regular_minor_R1

/-!
Proof of `opg-forcing-a-2-regular-minor.R1.H2`: every connected 2-regular graph `H` on `Fin t`
is a minor of every graph `G` containing a cycle `c` of length at least `t`, obtained by
enumerating `H` along its unique cycle and contracting the tail arc of `c` into the last branch set.
-/

-- Problem: opg-forcing-a-2-regular-minor.R1.H2
-- Upstream: reductions/opg-forcing-a-2-regular-minor.R1.lean
-- Credit: @ppleskov


open SimpleGraph Finset OMA.S_opg_forcing_a_2_regular_minor

private lemma q1 {t : ℕ} (H : SimpleGraph (Fin t)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 2) (p x : Fin t) (hpx : H.Adj p x) :
    ∃ y : Fin t, H.Adj x y ∧ y ≠ p ∧ ∀ z : Fin t, H.Adj x z → z = p ∨ z = y := by
  have z32 : p ∈ H.neighborFinset x := (mem_neighborFinset H x p).mpr hpx.symm
  have z22 : ((H.neighborFinset x).erase p).card = 1 := by
    rw [card_erase_of_mem z32, card_neighborFinset_eq_degree, hreg x]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp z22
  have z34 : y ∈ (H.neighborFinset x).erase p := by rw [hy_eq]; exact mem_singleton_self y
  obtain ⟨z61, hy_nbr⟩ := mem_erase.mp z34
  refine ⟨y, (mem_neighborFinset H x y).mp hy_nbr, z61, fun z hz => ?_⟩
  by_cases hzp : z = p
  · exact Or.inl hzp
  · right
    have z28 : z ∈ (H.neighborFinset x).erase p :=
      mem_erase.mpr ⟨hzp, (mem_neighborFinset H x z).mpr hz⟩
    rw [hy_eq, mem_singleton] at z28
    exact z28

private lemma q2 {t : ℕ}
    (H : SimpleGraph (Fin t)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 2) (hconn : H.Connected) :
    3 ≤ t ∧ ∃ σ : Fin t ≃ Fin t,
      ∀ i j : Fin t, H.Adj (σ i) (σ j) → (i.val + 1) % t = j.val ∨ (j.val + 1) % t = i.val := by
  classical
  have z58 : 3 ≤ t := by
    obtain ⟨v⟩ := hconn.nonempty
    have z51 : v ∉ H.neighborFinset v := by simp
    have z35 : (insert v (H.neighborFinset v)).card = 3 := by
      rw [card_insert_of_notMem z51, card_neighborFinset_eq_degree, hreg v]
    have z25 := card_le_univ (insert v (H.neighborFinset v))
    rw [z35, Fintype.card_fin] at z25
    exact z25
  let v₀ : Fin t := ⟨0, by omega⟩
  have z30 : (H.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree, hreg v₀]; omega
  obtain ⟨v₁, hv₁_mem⟩ := z30
  have z53 : H.Adj v₀ v₁ := (mem_neighborFinset H v₀ v₁).mp hv₁_mem
  let z8 : Fin t × Fin t → Fin t × Fin t := fun p =>
    if h : H.Adj p.1 p.2 then (p.2, Classical.choose (q1 H hreg p.1 p.2 h))
    else (p.2, p.1)
  let z0 : ℕ → Fin t × Fin t := fun k => Nat.rec (v₀, v₁) (fun _ p => z8 p) k
  let w : ℕ → Fin t := fun k => (z0 k).1
  have z5 : ∀ k, H.Adj (z0 k).1 (z0 k).2 := by
    intro k
    induction k with
    | zero => exact z53
    | succ k ih =>
      show H.Adj (z8 (z0 k)).1 (z8 (z0 k)).2
      simp only [z8, dif_pos ih]
      exact (Classical.choose_spec (q1 H hreg (z0 k).1 (z0 k).2 ih)).1
  have z6 : ∀ k, (z0 k).2 = w (k + 1) := by
    intro k
    have ih := z5 k
    change (z0 k).2 = (z8 (z0 k)).1
    simp only [z8, dif_pos ih]
  have z7 : ∀ k, H.Adj (w k) (w (k + 1)) := by
    intro k
    rw [← z6 k]
    exact z5 k
  have z11 : ∀ k, w (k + 2) ≠ w k ∧ ∀ z, H.Adj (w (k + 1)) z → z = w k ∨ z = w (k + 2) := by
    intro k
    have z19 := z5 k
    have z26 := Classical.choose_spec (q1 H hreg (z0 k).1 (z0 k).2 z19)
    have z60 : w (k + 2) = Classical.choose (q1 H hreg (z0 k).1 (z0 k).2 z19) := by
      rw [← z6 (k + 1)]
      change (z8 (z0 k)).2 = _
      simp only [z8, dif_pos z19]
    have z59 : w (k + 1) = (z0 k).2 := (z6 k).symm
    rw [z60, z59]
    exact ⟨z26.2.1, z26.2.2⟩
  -- By pigeonhole on `Fin (t + 1) → Fin t`, `w` has a repeat.
  have z24 : ∃ b : ℕ, ∃ a < b, w a = w b := by
    by_contra! hno
    have z50 : Function.Injective (fun i : Fin (t + 1) => w i.val) := by
      intro i j z4
      rcases lt_trichotomy i.val j.val with z10 | z1 | z14
      · exact (hno j.val i.val z10 z4).elim
      · exact Fin.ext z1
      · exact (hno i.val j.val z14 z4.symm).elim
    have z25 := Fintype.card_le_of_injective _ z50
    simp at z25
  let L : ℕ := Nat.find z24
  obtain ⟨a₀, ha₀_lt, ha₀_eq⟩ := Nat.find_spec z24
  change a₀ < L at ha₀_lt
  change w a₀ = w L at ha₀_eq
  have z9 : ∀ i j, i < j → j < L → w i ≠ w j := by
    intro i j z4 z57 z1
    exact Nat.find_min z24 z57 ⟨i, z4, z1⟩
  have z20 : a₀ = 0 := by
    by_contra ha_pos
    have z55 : 1 ≤ a₀ := Nat.pos_of_ne_zero ha_pos
    have z43 : 1 ≤ L := by omega
    have z56 : H.Adj (w a₀) (w (L - 1)) := by
      rw [ha₀_eq]
      have := z7 (L - 1)
      rw [Nat.sub_add_cancel z43] at this
      exact this.symm
    have z12 := (z11 (a₀ - 1)).2 (w (L - 1)) (by rwa [Nat.sub_add_cancel z55])
    rcases z12 with h1 | h2
    · exact z9 (a₀ - 1) (L - 1) (by omega) (by omega) h1.symm
    · rw [show a₀ - 1 + 2 = a₀ + 1 by omega] at h2
      by_cases hcmp : a₀ + 1 = L - 1
      · have z44 : L = a₀ + 2 := by omega
        rw [z44] at ha₀_eq
        exact (z11 a₀).1 ha₀_eq.symm
      · rcases lt_or_gt_of_ne hcmp with z10 | z14
        · exact z9 (a₀ + 1) (L - 1) z10 (by omega) h2.symm
        · have z47 : L = a₀ + 1 := by omega
          rw [z47] at ha₀_eq
          exact (z7 a₀).ne ha₀_eq
  subst z20
  have z65 : 3 ≤ L := by
    by_contra! z10
    have z64 : L ≠ 0 := by omega
    have z43 : L ≠ 1 := by
      intro h1; rw [h1] at ha₀_eq; exact (z7 0).ne ha₀_eq
    have z44 : L ≠ 2 := by
      intro h2; rw [h2] at ha₀_eq; exact (z11 0).1 ha₀_eq.symm
    omega
  -- The image `S = {w k | k < L}` is closed under `H.Adj`.
  have z13 : ∀ k < L, ∀ z : Fin t, H.Adj (w k) z →
      z = w ((k + 1) % L) ∨ z = w ((k + L - 1) % L) := by
    intro k hk z hz
    by_cases hk0 : k = 0
    · subst hk0
      have z37 : H.Adj (w 0) (w 1) := z7 0
      have z38 : H.Adj (w 0) (w (L - 1)) := by
        rw [ha₀_eq]
        have := z7 (L - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
        exact this.symm
      have z39 : w 1 ≠ w (L - 1) := z9 1 (L - 1) (by omega) (by omega)
      have z52 : ({w 1, w (L - 1)} : Finset (Fin t)) ⊆ H.neighborFinset (w 0) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_neighborFinset H _ _).mpr z37
        · exact (mem_neighborFinset H _ _).mpr z38
      have z21 : ({w 1, w (L - 1)} : Finset (Fin t)).card = (H.neighborFinset (w 0)).card := by
        rw [card_pair z39, card_neighborFinset_eq_degree, hreg (w 0)]
      have z29 : ({w 1, w (L - 1)} : Finset (Fin t)) = H.neighborFinset (w 0) :=
        Finset.eq_of_subset_of_card_le z52 (le_of_eq z21.symm)
      have z18 : z ∈ ({w 1, w (L - 1)} : Finset (Fin t)) := by
        rw [z29]; exact (mem_neighborFinset H _ _).mpr hz
      simp only [mem_insert, mem_singleton] at z18
      rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < L), Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)]
      simpa using z18
    · have z12 := (z11 (k - 1)).2 z (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
      rcases z12 with z40 | z15
      · right
        rw [show (k + L - 1) % L = k - 1 by
          have : k + L - 1 = (k - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        exact z40
      · left
        rw [show k - 1 + 2 = k + 1 by omega] at z15
        by_cases hlast : k + 1 = L
        · rw [hlast, Nat.mod_self, z15, hlast]
          exact ha₀_eq.symm
        · rw [Nat.mod_eq_of_lt (by omega : k + 1 < L)]
          exact z15
  have z27 : ∀ x : Fin t, ∃ k < L, w k = x := by
    have z41 : ∀ {a b : Fin t}, H.Adj a b → (∃ k < L, w k = a) → ∃ k < L, w k = b := by
      rintro a b z31 ⟨k, hk, rfl⟩
      rcases z13 k hk b z31 with h1 | h2
      · exact ⟨(k + 1) % L, Nat.mod_lt _ (by omega), h1.symm⟩
      · exact ⟨(k + L - 1) % L, Nat.mod_lt _ (by omega), h2.symm⟩
    have z42 : ∀ {a b : Fin t}, H.Walk a b → (∃ k < L, w k = a) → ∃ k < L, w k = b := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c z31 _ ih => intro ha; exact ih (z41 z31 ha)
    intro x
    obtain ⟨p⟩ := hconn (w 0) x
    exact z42 p ⟨0, by omega, rfl⟩
  have z2 : L = t := by
    have z36 : Function.Injective (fun i : Fin L => w i.val) := by
      intro i j z4
      rcases lt_trichotomy i.val j.val with z10 | z1 | z14
      · exact (z9 i.val j.val z10 j.isLt z4).elim
      · exact Fin.ext z1
      · exact (z9 j.val i.val z14 i.isLt z4.symm).elim
    have z62 : L ≤ t := by
      simpa using Fintype.card_le_of_injective _ z36
    have z33 : Function.Surjective (fun i : Fin L => w i.val) := by
      intro x
      obtain ⟨k, hk, rfl⟩ := z27 x
      exact ⟨⟨k, hk⟩, rfl⟩
    have z63 : t ≤ L := by
      simpa using Fintype.card_le_of_surjective _ z33
    omega
  have z48 : Function.Bijective (fun i : Fin t => w i.val) := by
    constructor
    · intro i j z4
      rcases lt_trichotomy i.val j.val with z10 | z1 | z14
      · exact (z9 i.val j.val z10 (z2.symm ▸ j.isLt) z4).elim
      · exact Fin.ext z1
      · exact (z9 j.val i.val z14 (z2.symm ▸ i.isLt) z4.symm).elim
    · intro x
      obtain ⟨k, hk, rfl⟩ := z27 x
      exact ⟨⟨k, z2 ▸ hk⟩, rfl⟩
  let σ : Fin t ≃ Fin t := Equiv.ofBijective (fun i : Fin t => w i.val) z48
  refine ⟨z58, σ, fun i j z4 => ?_⟩
  rcases z13 i.val (z2.symm ▸ i.isLt) (σ j) z4 with h1 | h2
  · left
    have z1 : σ j = σ ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
      simpa [σ, z2] using h1
    have z23 := σ.injective z1
    exact (congrArg Fin.val z23).symm
  · right
    have z1 : σ j = σ ⟨(i.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩ := by
      simpa [σ, z2] using h2
    have z23 : j.val = (i.val + t - 1) % t := congrArg Fin.val (σ.injective z1)
    rw [z23]
    have hi : i.val < t := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0, show (0 + t - 1) % t = t - 1 by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]]
      rw [show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [show (i.val + t - 1) % t = i.val - 1 by
        have : i.val + t - 1 = (i.val - 1) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma q3 {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hcyc : c.IsCycle) :
    ∀ i j : ℕ, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j := by
  intro i j hi hj z1
  by_contra hne
  wlog z10 : i < j generalizing i j
  · exact this j i hj hi z1.symm (Ne.symm hne) (by omega)
  have z17 : c.support.tail.Nodup := hcyc.support_nodup
  have z16 : c.support.length = c.length + 1 := c.length_support
  have z46 : c.support.tail.length = c.length := by
    rw [List.length_tail, z16]; omega
  have z3 : ∀ k : ℕ, (hk : 1 ≤ k) → (z45 : k ≤ c.length) →
      c.support.tail[k - 1]'(by omega) = c.getVert k := by
    intro k hk z45
    rw [List.getElem_tail]
    have h2 := (c.getVert_eq_support_getElem (n := k) z45).symm
    convert h2 using 2
    omega
  by_cases hi0 : i = 0
  · subst hi0
    have z54 : c.getVert 0 = c.getVert c.length := by
      rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    rw [z54] at z1
    have h1 : c.support.tail[c.length - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [z3 c.length (by omega) le_rfl, z3 j (by omega) hj.le, z1]
    have z49 := (List.Nodup.getElem_inj_iff z17).mp h1
    omega
  · have h1 : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [z3 i (by omega) hi.le, z3 j (by omega) hj.le, z1]
    have z49 := (List.Nodup.getElem_inj_iff z17).mp h1
    omega


open SimpleGraph OMA.S_opg_forcing_a_2_regular_minor

theorem OMA.solution : OMA.R_opg_forcing_a_2_regular_minor_R1.H2 := by
  intro t H _ z20 z13 V G u c z18 z19
  obtain ⟨z28, σ, hσ⟩ := q2 H z20 z13
  let L : ℕ := c.length
  have z24 : t ≤ L := z19
  let B' : Fin t → Set V := fun k =>
    if k.val < t - 1 then {c.getVert k.val}
    else {x : V | ∃ j : ℕ, t - 1 ≤ j ∧ j < L ∧ x = c.getVert j}
  let B : Fin t → Set V := fun v => B' (σ.symm v)
  have z1 : ∀ (k : Fin t), k.val < t - 1 → ∀ x, x ∈ B' k ↔ x = c.getVert k.val := by
    intro k hk x
    simp [B', hk]
  have z0 : ∀ (k : Fin t), ¬ k.val < t - 1 →
      ∀ x, x ∈ B' k ↔ ∃ j : ℕ, t - 1 ≤ j ∧ j < L ∧ x = c.getVert j := by
    intro k hk x
    simp [B', hk]
  have z4 : ∀ (k : Fin t) (x : V), x ∈ B' k →
      ∃ j : ℕ, j < L ∧ x = c.getVert j ∧ (if k.val < t - 1 then j = k.val else t - 1 ≤ j) := by
    intro k x hx
    by_cases hk : k.val < t - 1
    · rw [z1 k hk] at hx
      exact ⟨k.val, by omega, hx, by simp [hk]⟩
    · rw [z0 k hk] at hx
      obtain ⟨j, hj1, hj2, rfl⟩ := hx
      exact ⟨j, hj2, rfl, by simp [hk, hj1]⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro v
    let k := σ.symm v
    change (G.induce (B' k)).Connected
    by_cases hk : k.val < t - 1
    · have z9 : Nonempty (B' k) := ⟨⟨c.getVert k.val, (z1 k hk _).mpr rfl⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have ha : a.val = c.getVert k.val := (z1 k hk _).mp a.property
      have hb : b.val = c.getVert k.val := (z1 k hk _).mp b.property
      have z21 : a = b := Subtype.ext (ha.trans hb.symm)
      subst z21
      exact SimpleGraph.Reachable.refl a
    · have z8 : c.getVert (t - 1) ∈ B' k :=
        (z0 k hk _).mpr ⟨t - 1, le_rfl, by omega, rfl⟩
      let z7 : B' k := ⟨c.getVert (t - 1), z8⟩
      have z2 : ∀ (d : ℕ) (hd : t - 1 + d < L),
          (G.induce (B' k)).Reachable z7
            ⟨c.getVert (t - 1 + d), (z0 k hk _).mpr ⟨t - 1 + d, by omega, hd, rfl⟩⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          simp [z7]
        | succ d ih =>
          intro hd
          have z15 := ih (by omega)
          have z5 : G.Adj (c.getVert (t - 1 + d)) (c.getVert (t - 1 + d + 1)) :=
            c.adj_getVert_succ (by omega)
          have z16 : (G.induce (B' k)).Adj
              ⟨c.getVert (t - 1 + d), (z0 k hk _).mpr ⟨t - 1 + d, by omega, by omega, rfl⟩⟩
              ⟨c.getVert (t - 1 + (d + 1)), (z0 k hk _).mpr ⟨t - 1 + (d + 1), by omega, hd, rfl⟩⟩ := by
            simpa [Nat.add_assoc] using z5
          exact z15.trans z16.reachable
      have z9 : Nonempty (B' k) := ⟨z7⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have ha : (G.induce (B' k)).Reachable z7 a := by
        obtain ⟨j, hj1, hj2, hj_eq⟩ := (z0 k hk _).mp a.property
        have h1 := z2 (j - (t - 1)) (by omega)
        have z11 : (⟨c.getVert (t - 1 + (j - (t - 1))),
            (z0 k hk _).mpr ⟨t - 1 + (j - (t - 1)), by omega, by omega, rfl⟩⟩ : B' k) = a := by
          apply Subtype.ext
          simp only [Nat.add_sub_cancel' hj1]
          exact hj_eq.symm
        exact z11 ▸ h1
      have hb : (G.induce (B' k)).Reachable z7 b := by
        obtain ⟨j, hj1, hj2, hj_eq⟩ := (z0 k hk _).mp b.property
        have h1 := z2 (j - (t - 1)) (by omega)
        have z12 : (⟨c.getVert (t - 1 + (j - (t - 1))),
            (z0 k hk _).mpr ⟨t - 1 + (j - (t - 1)), by omega, by omega, rfl⟩⟩ : B' k) = b := by
          apply Subtype.ext
          simp only [Nat.add_sub_cancel' hj1]
          exact hj_eq.symm
        exact z12 ▸ h1
      exact ha.symm.trans hb
  · intro v₁ v₂ z9
    rw [Set.disjoint_left]
    intro x z22 z23
    obtain ⟨j₁, hj1L, hx1eq, hj1k⟩ := z4 (σ.symm v₁) x z22
    obtain ⟨j₂, hj2L, hx2eq, hj2k⟩ := z4 (σ.symm v₂) x z23
    have hj_eq : j₁ = j₂ :=
      q3 z18 j₁ j₂ hj1L hj2L (hx1eq.symm.trans hx2eq)
    have z25 : (σ.symm v₁).val ≠ (σ.symm v₂).val := fun h =>
      z9 (σ.symm.injective (Fin.ext h))
    by_cases h1 : (σ.symm v₁).val < t - 1 <;> by_cases h2 : (σ.symm v₂).val < t - 1
    · simp only [h1, ite_true] at hj1k
      simp only [h2, ite_true] at hj2k
      omega
    · simp only [h1, ite_true] at hj1k
      simp only [h2, ite_false] at hj2k
      omega
    · simp only [h1, ite_false] at hj1k
      simp only [h2, ite_true] at hj2k
      omega
    · have z26 := (σ.symm v₁).isLt
      have z27 := (σ.symm v₂).isLt
      omega
  · have z3 : ∀ (i j : Fin t), (i.val + 1) % t = j.val →
        ∃ x ∈ B' i, ∃ y ∈ B' j, G.Adj x y := by
      intro i j z17
      by_cases hi : i.val < t - 1
      · have z6 : j.val = i.val + 1 := by
          rw [← z17, Nat.mod_eq_of_lt (by omega)]
        have hx : c.getVert i.val ∈ B' i := (z1 i hi _).mpr rfl
        have hy : c.getVert (i.val + 1) ∈ B' j := by
          by_cases hj : j.val < t - 1
          · rw [z1 j hj, z6]
          · rw [z0 j hj]
            exact ⟨i.val + 1, by omega, by omega, rfl⟩
        exact ⟨c.getVert i.val, hx, c.getVert (i.val + 1), hy, c.adj_getVert_succ (by omega)⟩
      · have z14 : i.val = t - 1 := by have := i.isLt; omega
        have z6 : j.val = 0 := by
          rw [← z17, z14, show t - 1 + 1 = t by omega, Nat.mod_self]
        have hx : c.getVert (L - 1) ∈ B' i :=
          (z0 i hi _).mpr ⟨L - 1, by omega, by omega, rfl⟩
        have hy : c.getVert 0 ∈ B' j := by
          have hj : j.val < t - 1 := by omega
          rw [z1 j hj, z6]
        have z5 : G.Adj (c.getVert (L - 1)) (c.getVert 0) := by
          have h1 : G.Adj (c.getVert (L - 1)) (c.getVert L) := by
            have := c.adj_getVert_succ (i := L - 1) (by omega)
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
          rw [c.getVert_zero]
          rwa [c.getVert_length] at h1
        exact ⟨c.getVert (L - 1), hx, c.getVert 0, hy, z5⟩
    intro v₁ v₂ z5
    have z10 : H.Adj (σ (σ.symm v₁)) (σ (σ.symm v₂)) := by simpa using z5
    rcases hσ (σ.symm v₁) (σ.symm v₂) z10 with h1 | h2
    · exact z3 (σ.symm v₁) (σ.symm v₂) h1
    · obtain ⟨y, hy, x, hx, hyx⟩ := z3 (σ.symm v₂) (σ.symm v₁) h2
      exact ⟨x, hx, y, hy, hyx.symm⟩

