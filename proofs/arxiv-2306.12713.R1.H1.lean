import OMAReductions.R_arxiv_2306_12713_R1

-- Credit: @dynamicwebpaige

/-!
Complete proof of `OMA.R_arxiv_2306_12713_R1.H1` (Walecki's theorem, 1892):
for every `v ≥ 3` and every connected 2-regular graph `F` on `Fin v`, `K_v` (when `v` is odd) or
`K_v` minus a perfect matching (when `v` is even) decomposes into edge-disjoint copies of `F`.

Proof structure:
1. Any connected 2-regular graph `F` on `Fin v` (`v ≥ 3`) is isomorphic to the canonical cycle
   `cycleZMod v` on `ZMod v`, constructed by greedily walking around `F` until the minimal repeat.
2. Odd case `v = 2 * m + 1` (`m ≥ 1`): Walecki's zig-zag cycle decomposition on
   `Option (ZMod (2 * m))`, rotating the base zig-zag Hamiltonian cycle by `i : Fin m`.
   Spokes partition via `a.val % m`, and non-spoke edges partition via `(a + b).val / 2`.
3. Even case `v = 2 * q + 2` (`q ≥ 1`): Walecki's even zig-zag decomposition on
   `Bool ⊕ ZMod (2 * q)`, cutting the unique diameter edge `{zig q (q - 1), zig q q}` of the
   zig-zag path to insert the two infinity vertices, rotating by `i : Fin q`, and placing the
   removed diameter edges together with `{inl false, inl true}` into the perfect matching `M`.
4. Transporting the decomposition along `Fintype.equivFinOfCardEq` yields the decomposition on
   `Fin v` into isomorphic copies of `F`.
-/

namespace OMA.Proof_arxiv_2306_12713_R1_H1

/-! ### Section 1: Canonical cycle graph and transport helpers -/

private def cycleZMod (v : ℕ) : SimpleGraph (ZMod v) where
  Adj x y := x ≠ y ∧ (y = x + 1 ∨ x = y + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma cycleZMod_adj_iff {v : ℕ} (hv : 3 ≤ v) (x y : ZMod v) :
    (cycleZMod v).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  have _ : NeZero v := ⟨by omega⟩
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro hxy
    subst hxy
    have h1 : (1 : ZMod v) = 0 := by
      rcases h with h | h <;> simpa using h.symm
    have hv1 : ((1 : ZMod v)).val = (0 : ZMod v).val := congrArg ZMod.val h1
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero] at hv1
    have hmod : 1 % v = 1 := Nat.mod_eq_of_lt (by omega)
    omega

private lemma disjoint_of_not_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) : Disjoint G₁ G₂ := by
  rw [disjoint_iff]
  ext u v
  exact ⟨fun ⟨h1, h2⟩ => h u v h1 h2, False.elim⟩

private lemma iSup_sup_eq_top {V ι : Type*} {H : ι → SimpleGraph V} {M : SimpleGraph V}
    (h : ∀ u v, u ≠ v → (∃ i, (H i).Adj u v) ∨ M.Adj u v) : (⨆ i, H i) ⊔ M = ⊤ := by
  ext u v
  constructor
  · intro hadj
    exact ((⨆ i, H i) ⊔ M).ne_of_adj hadj
  · intro hne
    simpa [SimpleGraph.sup_adj, SimpleGraph.iSup_adj] using h u v hne

private lemma transport_decomposition {v : ℕ} {V : Type*} [Fintype V]
    (F : SimpleGraph (Fin v)) (hF : Nonempty (F ≃g cycleZMod v))
    (e : V ≃ Fin v)
    (M : SimpleGraph V) (k : ℕ) (H : Fin k → SimpleGraph V)
    (hodd : v % 2 = 1 → M = ⊥)
    (heven : v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1)
    (hiso : ∀ i, Nonempty (cycleZMod v ≃g H i))
    (hdisjH : Pairwise (fun i j => Disjoint (H i) (H j)))
    (hdisjM : ∀ i, Disjoint (H i) M)
    (hcover : (⨆ i, H i) ⊔ M = ⊤) :
    ∃ (M' : SimpleGraph (Fin v)) (k' : ℕ) (H' : Fin k' → SimpleGraph (Fin v)),
      (v % 2 = 1 → M' = ⊥) ∧ (v % 2 = 0 → ∀ x, (M'.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H' i)) ∧ Pairwise (fun i j => Disjoint (H' i) (H' j)) ∧
      (∀ i, Disjoint (H' i) M') ∧ (⨆ i, H' i) ⊔ M' = ⊤ := by
  refine ⟨M.comap e.symm, k, fun i => (H i).comap e.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmod
    rw [hodd hmod]
    ext a b
    simp
  · intro hmod x
    have hset : (M.comap e.symm).neighborSet x = e '' M.neighborSet (e.symm x) := by
      ext y
      constructor
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        exact hy
      · rintro ⟨z, hz, rfl⟩
        change M.Adj (e.symm x) (e.symm (e z))
        simpa using hz
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    exact heven hmod (e.symm x)
  · intro i
    obtain ⟨φ⟩ := hF
    obtain ⟨ψ⟩ := hiso i
    let τ : H i ≃g (H i).comap e.symm :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp }
    exact ⟨φ.trans (ψ.trans τ)⟩
  · intro i j hij
    apply disjoint_of_not_adj
    intro a b h1 h2
    have hd : Disjoint (H i) (H j) := hdisjH hij
    rw [disjoint_iff] at hd
    have hbot : (H i ⊓ H j).Adj (e.symm a) (e.symm b) := ⟨h1, h2⟩
    rw [hd] at hbot
    exact hbot
  · intro i
    apply disjoint_of_not_adj
    intro a b h1 h2
    have hd : Disjoint (H i) M := hdisjM i
    rw [disjoint_iff] at hd
    have hbot : (H i ⊓ M).Adj (e.symm a) (e.symm b) := ⟨h1, h2⟩
    rw [hd] at hbot
    exact hbot
  · apply iSup_sup_eq_top
    intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    have htop : ((⨆ i, H i) ⊔ M).Adj (e.symm a) (e.symm b) := by
      rw [hcover]
      exact hne
    simpa [SimpleGraph.sup_adj, SimpleGraph.iSup_adj] using htop

/-! ### Section 2: Every connected 2-regular graph on `Fin v` (`v ≥ 3`) is isomorphic to `cycleZMod v` -/

private lemma exists_other_neighbor {v : ℕ} (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) {x y : Fin v} (hxy : F.Adj x y) :
    ∃ z : Fin v, F.Adj x z ∧ z ≠ y ∧ ∀ w, F.Adj x w ↔ w = y ∨ w = z := by
  obtain ⟨a, b, hab, hnbr⟩ := Set.ncard_eq_two.mp (hreg x)
  have hy_mem : y ∈ ({a, b} : Set (Fin v)) := by
    rw [← hnbr]
    exact hxy
  rcases hy_mem with rfl | rfl
  · refine ⟨b, ?_, hab.symm, fun w => ?_⟩
    · change b ∈ F.neighborSet x
      rw [hnbr]
      simp
    · change w ∈ F.neighborSet x ↔ _
      rw [hnbr]
      simp
  · refine ⟨a, ?_, hab, fun w => ?_⟩
    · change a ∈ F.neighborSet x
      rw [hnbr]
      simp
    · change w ∈ F.neighborSet x ↔ _
      rw [hnbr]
      simp [or_comm]

private noncomputable def nextVert {v : ℕ} (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) (a b : Fin v) : Fin v :=
  @dite _ (F.Adj a b) (Classical.propDecidable _)
    (fun h => Classical.choose (exists_other_neighbor F hreg h.symm))
    (fun _ => b)

private lemma nextVert_spec {v : ℕ} (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) {a b : Fin v} (hab : F.Adj a b) :
    F.Adj b (nextVert F hreg a b) ∧ nextVert F hreg a b ≠ a ∧
      ∀ w, F.Adj b w ↔ w = a ∨ w = nextVert F hreg a b := by
  unfold nextVert
  rw [dif_pos hab]
  exact Classical.choose_spec (exists_other_neighbor F hreg hab.symm)

private noncomputable def walkPair {v : ℕ} (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) (x₀ x₁ : Fin v) : ℕ → Fin v × Fin v
  | 0 => (x₀, x₁)
  | n + 1 =>
      let p := walkPair F hreg x₀ x₁ n
      (p.2, nextVert F hreg p.1 p.2)

private lemma walkPair_adj {v : ℕ} (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) {x₀ x₁ : Fin v} (h01 : F.Adj x₀ x₁) (n : ℕ) :
    F.Adj (walkPair F hreg x₀ x₁ n).1 (walkPair F hreg x₀ x₁ n).2 := by
  induction n with
  | zero => exact h01
  | succ n ih => exact (nextVert_spec F hreg ih).1

private lemma mem_of_walk_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {a b : V} (w : G.Walk a b) (ha : a ∈ S) :
    b ∈ S := by
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)

private lemma exists_iso_cycleZMod {v : ℕ} (hv : 3 ≤ v) (F : SimpleGraph (Fin v))
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) (hconn : F.Connected) :
    Nonempty (F ≃g cycleZMod v) := by
  classical
  have _ : NeZero v := ⟨by omega⟩
  let x₀ : Fin v := ⟨0, by omega⟩
  have hne0 : (F.neighborSet x₀).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), hreg x₀]
    omega
  obtain ⟨x₁, h01⟩ := hne0
  let u : ℕ → Fin v := fun n => (walkPair F hreg x₀ x₁ n).1
  have hu_adj : ∀ n, F.Adj (u n) (u (n + 1)) := fun n => walkPair_adj F hreg h01 n
  have hu_ne2 : ∀ n, u (n + 2) ≠ u n := fun n =>
    (nextVert_spec F hreg (walkPair_adj F hreg h01 n)).2.1
  have hu_nbr : ∀ n w, F.Adj (u (n + 1)) w ↔ w = u n ∨ w = u (n + 2) := fun n w =>
    (nextVert_spec F hreg (walkPair_adj F hreg h01 n)).2.2 w
  have hex : ∃ j : ℕ, 0 < j ∧ ∃ i < j, u i = u j := by
    have hcard : Fintype.card (Fin v) < Fintype.card (Fin (v + 1)) := by simp
    obtain ⟨a, b, hab, huab⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (v + 1) => u k.val) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨b.val, by omega, a.val, hlt, huab⟩
    · exact ⟨a.val, by omega, b.val, hgt, huab.symm⟩
  let j : ℕ := Nat.find hex
  have hj_spec : 0 < j ∧ ∃ i < j, u i = u j := Nat.find_spec hex
  have hj_pos : 0 < j := hj_spec.1
  have hj_min : ∀ j' < j, 0 < j' → ∀ i' < j', u i' ≠ u j' := by
    intro j' hj' hj'pos i' hi' heq
    exact Nat.find_min hex hj' ⟨hj'pos, i', hi', heq⟩
  have hu_inj : ∀ a < j, ∀ b < j, u a = u b → a = b := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj_min b hb (by omega) a hlt hab
    · exact hj_min a ha (by omega) b hgt hab.symm
  have huj : u j = u 0 := by
    obtain ⟨i, hij, hui⟩ := hj_spec.2
    by_cases hi0 : i = 0
    · simpa [hi0] using hui.symm
    · exfalso
      have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hi_eq : i = (i - 1) + 1 := by omega
      have hj_eq : j = (j - 1) + 1 := by omega
      have hadj_j : F.Adj (u j) (u (j - 1)) := by
        have h1 := hu_adj (j - 1)
        rw [← hj_eq] at h1
        exact h1.symm
      rw [← hui, hi_eq] at hadj_j
      have hcase := (hu_nbr (i - 1) (u (j - 1))).mp hadj_j
      have hsucc : (i - 1) + 2 = i + 1 := by omega
      rw [hsucc] at hcase
      rcases hcase with h1 | h2
      · exact hj_min (j - 1) (by omega) (by omega) (i - 1) (by omega) h1.symm
      · by_cases hlt : i + 1 < j - 1
        · exact hj_min (j - 1) (by omega) (by omega) (i + 1) hlt h2.symm
        · by_cases heq : i + 1 = j - 1
          · have hj2 : j = i + 2 := by omega
            rw [hj2] at hui
            exact hu_ne2 i hui.symm
          · have hj1 : j = i + 1 := by omega
            have hadj_ij : F.Adj (u i) (u j) := by
              rw [hj1]
              exact hu_adj i
            exact hadj_ij.ne hui
  have hj3 : 3 ≤ j := by
    by_contra hlt
    have hle : j = 1 ∨ j = 2 := by omega
    rcases hle with hj1 | hj2
    · have h1 : F.Adj (u 0) (u 1) := hu_adj 0
      rw [← hj1, huj] at h1
      exact h1.ne rfl
    · have h2 : u 2 ≠ u 0 := hu_ne2 0
      rw [← hj2] at h2
      exact h2 huj
  have hu0_nbr : ∀ w, F.Adj (u 0) w ↔ w = u 1 ∨ w = u (j - 1) := by
    have h0_1 : F.Adj (u 0) (u 1) := hu_adj 0
    have h0_jm1 : F.Adj (u 0) (u (j - 1)) := by
      have h := hu_adj (j - 1)
      have hj_eq : (j - 1) + 1 = j := by omega
      rw [hj_eq, huj] at h
      exact h.symm
    obtain ⟨z, _, hz_ne, hz_iff⟩ := exists_other_neighbor F hreg h0_1
    have hjm1_ne : u (j - 1) ≠ u 1 := fun h => by
      have := hu_inj (j - 1) (by omega) 1 (by omega) h
      omega
    have hzeq : u (j - 1) = z := by
      rcases (hz_iff (u (j - 1))).mp h0_jm1 with h | h
      · exact False.elim (hjm1_ne h)
      · exact h
    intro w
    rw [hz_iff w, hzeq]
  let S : Set (Fin v) := {w | ∃ t < j, u t = w}
  have hS_closed : ∀ x ∈ S, ∀ y, F.Adj x y → y ∈ S := by
    rintro _ ⟨t, ht, rfl⟩ y hxy
    by_cases ht0 : t = 0
    · subst ht0
      rcases (hu0_nbr y).mp hxy with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨j - 1, by omega, rfl⟩
    · have ht_eq : t = (t - 1) + 1 := by omega
      rw [ht_eq] at hxy
      rcases (hu_nbr (t - 1) y).mp hxy with rfl | rfl
      · exact ⟨t - 1, by omega, rfl⟩
      · have hsucc : (t - 1) + 2 = t + 1 := by omega
        rw [hsucc]
        by_cases ht1 : t + 1 < j
        · exact ⟨t + 1, ht1, rfl⟩
        · have heq : t + 1 = j := by omega
          rw [heq, huj]
          exact ⟨0, hj_pos, rfl⟩
  have hu_surj : ∀ y : Fin v, ∃ t < j, u t = y := by
    intro y
    obtain ⟨w⟩ := hconn (u 0) y
    exact mem_of_walk_of_closed hS_closed w ⟨0, hj_pos, rfl⟩
  have hj_eq_v : j = v := by
    let g : Fin j → Fin v := fun t => u t.val
    have hg_bij : Function.Bijective g := by
      refine ⟨fun a b hab => Fin.ext (hu_inj a.val a.isLt b.val b.isLt hab), fun y => ?_⟩
      obtain ⟨t, ht, rfl⟩ := hu_surj y
      exact ⟨⟨t, ht⟩, rfl⟩
    have hcard := Fintype.card_congr (Equiv.ofBijective g hg_bij)
    simpa using hcard
  have hu_inj_v : ∀ a < v, ∀ b < v, u a = u b → a = b := by
    simpa [hj_eq_v] using hu_inj
  have hu_surj_v : ∀ y : Fin v, ∃ t < v, u t = y := by
    simpa [hj_eq_v] using hu_surj
  have huv : u v = u 0 := by simpa [hj_eq_v] using huj
  have hu0_nbr_v : ∀ w, F.Adj (u 0) w ↔ w = u 1 ∨ w = u (v - 1) := by
    simpa [hj_eq_v] using hu0_nbr
  let fZ : ZMod v → Fin v := fun a => u a.val
  have hfZ_bij : Function.Bijective fZ := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · have hval : a.val = b.val := hu_inj_v a.val (ZMod.val_lt a) b.val (ZMod.val_lt b) hab
      calc
        a = (a.val : ZMod v) := (ZMod.natCast_zmod_val a).symm
        _ = (b.val : ZMod v) := by rw [hval]
        _ = b := ZMod.natCast_zmod_val b
    · obtain ⟨t, ht, rfl⟩ := hu_surj_v y
      refine ⟨(t : ZMod v), ?_⟩
      change u ((t : ZMod v).val) = u t
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  let eZ : ZMod v ≃ Fin v := Equiv.ofBijective fZ hfZ_bij
  have hmap : ∀ a b : ZMod v, F.Adj (eZ a) (eZ b) ↔ (cycleZMod v).Adj a b := by
    intro a b
    rw [cycleZMod_adj_iff hv]
    change F.Adj (u a.val) (u b.val) ↔ b = a + 1 ∨ a = b + 1
    have hplus : (a + 1).val = if a.val + 1 < v then a.val + 1 else 0 := by
      have h1 : (a + 1 : ZMod v) = ((a.val + 1 : ℕ) : ZMod v) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h1, ZMod.val_natCast]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hav : a.val < v := ZMod.val_lt a
        have heq : a.val + 1 = v := by omega
        rw [heq, Nat.mod_self]
    have hminus : (a - 1).val = if 0 < a.val then a.val - 1 else v - 1 := by
      split_ifs with hpos
      · have h1 : (a - 1 : ZMod v) = ((a.val - 1 : ℕ) : ZMod v) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt a; omega)]
      · have ha0 : a = 0 := by
          have hav0 : a.val = 0 := by omega
          calc
            a = (a.val : ZMod v) := (ZMod.natCast_zmod_val a).symm
            _ = 0 := by simp [hav0]
        rw [ha0, zero_sub]
        have h1 : (-1 : ZMod v) = ((v - 1 : ℕ) : ZMod v) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hadj_iff : F.Adj (u a.val) (u b.val) ↔ u b.val = u (a + 1).val ∨ u b.val = u (a - 1).val := by
      by_cases ha0 : a.val = 0
      · rw [ha0, hu0_nbr_v]
        have hp : (a + 1).val = 1 := by rw [hplus, ha0]; simp [show 1 < v by omega]
        have hm : (a - 1).val = v - 1 := by rw [hminus, ha0]; simp
        rw [hp, hm]
      · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
        have ha_eq : a.val = (a.val - 1) + 1 := by omega
        have h1 : F.Adj (u a.val) (u b.val) ↔
            u b.val = u (a.val - 1) ∨ u b.val = u (a.val + 1) := by
          conv_lhs => rw [ha_eq]
          rw [hu_nbr (a.val - 1)]
          have h2 : (a.val - 1) + 2 = a.val + 1 := by omega
          rw [h2]
        rw [h1, hminus, if_pos ha_pos, hplus]
        by_cases hlt : a.val + 1 < v
        · rw [if_pos hlt, or_comm]
        · have heq : a.val + 1 = v := by have := ZMod.val_lt a; omega
          rw [if_neg hlt, heq, huv, or_comm]
    rw [hadj_iff]
    constructor
    · intro h
      rcases h with h1 | h2
      · left
        exact hfZ_bij.1 h1
      · right
        have hba : b = a - 1 := hfZ_bij.1 h2
        rw [hba, sub_add_cancel]
    · intro h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · right
        rw [add_sub_cancel_right]
  exact ⟨{ toEquiv := eZ.symm
           map_rel_iff' := by
             intro x y
             have := (hmap (eZ.symm x) (eZ.symm y)).symm
             simpa using this }⟩

/-! ### Section 3: Zig-zag bijection and shared `ZMod (2 * m)` arithmetic -/

private lemma zmod_val_neg_natCast {n r : ℕ} [NeZero n] (hr0 : 0 < r) (hrn : r < n) :
    (-(r : ZMod n)).val = n - r := by
  have hEq : (-(r : ZMod n)) = ((n - r : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hrn.le, ZMod.natCast_self, zero_sub]
  rw [hEq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private def zig (m : ℕ) (t : ℕ) : ZMod (2 * m) :=
  if t % 2 = 0 then -((t / 2 : ℕ) : ZMod (2 * m))
  else ((t / 2 + 1 : ℕ) : ZMod (2 * m))

private lemma zig_zero (m : ℕ) : zig m 0 = 0 := by
  simp [zig]

private lemma zig_last {m : ℕ} (hm : 1 ≤ m) : zig m (2 * m - 1) = (m : ZMod (2 * m)) := by
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  have hdiv : (2 * m - 1) / 2 + 1 = m := by omega
  simp [zig, hmod, hdiv]

private lemma zig_even (m r : ℕ) : zig m (2 * r) = -(r : ZMod (2 * m)) := by
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp [zig, hmod, hdiv]

private lemma zig_odd (m r : ℕ) : zig m (2 * r + 1) = ((r + 1 : ℕ) : ZMod (2 * m)) := by
  have hmod : (2 * r + 1) % 2 = 1 := by omega
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [zig, hmod, hdiv]

private lemma zig_val {m t : ℕ} (hm : 1 ≤ m) (ht : t < 2 * m) :
    (zig m t).val =
      if t = 0 then 0
      else if t % 2 = 0 then 2 * m - t / 2
      else t / 2 + 1 := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp [zig_zero]
  · simp only [ht0, ↓reduceIte]
    by_cases hev : t % 2 = 0
    · simp only [zig, hev, ↓reduceIte]
      exact zmod_val_neg_natCast (by omega) (by omega)
    · simp only [zig, hev, ↓reduceIte]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zig_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun t : Fin (2 * m) => zig m t.val) := by
  intro a b hab
  have hv := congrArg ZMod.val hab
  rw [zig_val hm a.isLt, zig_val hm b.isLt] at hv
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · omega
  · simp only [ha0, hb0, ↓reduceIte] at hv
    by_cases hbmod : b.val % 2 = 0
    · rw [if_pos hbmod] at hv; omega
    · rw [if_neg hbmod] at hv; omega
  · simp only [ha0, hb0, ↓reduceIte] at hv
    by_cases hamod : a.val % 2 = 0
    · rw [if_pos hamod] at hv; omega
    · rw [if_neg hamod] at hv; omega
  · simp only [ha0, hb0, ↓reduceIte] at hv
    split_ifs at hv <;> omega

private lemma zig_eq_iff {m a b : ℕ} (hm : 1 ≤ m) (ha : a < 2 * m) (hb : b < 2 * m)
    (h : zig m a = zig m b) : a = b :=
  congrArg Fin.val (zig_injective hm (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

private lemma zig_adj_sum {m t : ℕ} :
    zig m t + zig m (t + 1) = 0 ∨ zig m t + zig m (t + 1) = 1 := by
  by_cases hev : t % 2 = 0
  · right
    have ht : t = 2 * (t / 2) := by omega
    rw [ht, zig_even, zig_odd]
    push_cast
    ring
  · left
    have ht : t = 2 * (t / 2) + 1 := by omega
    have h2 : 2 * (t / 2) + 1 + 1 = 2 * (t / 2 + 1) := by omega
    rw [ht, h2, zig_odd, zig_even]
    ring

private lemma exists_zig_consec_of_sum_zero_or_one {m : ℕ} (hm : 1 ≤ m)
    {a b : ZMod (2 * m)} (hab : a ≠ b) (hsum : a + b = 0 ∨ a + b = 1) :
    ∃ t : ℕ, t + 1 < 2 * m ∧
      ((zig m t = a ∧ zig m (t + 1) = b) ∨ (zig m t = b ∧ zig m (t + 1) = a)) := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have ha_lt : a.val < 2 * m := ZMod.val_lt a
  have hb_lt : b.val < 2 * m := ZMod.val_lt b
  rcases hsum with h0 | h1
  · have ha0 : a.val ≠ 0 := by
      intro h
      have ha_eq : a = 0 := by
        calc
          a = (a.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val a).symm
          _ = 0 := by simp [h]
      have hb_eq : b = 0 := by
        have := h0
        rw [ha_eq, zero_add] at this
        exact this
      exact hab (ha_eq.trans hb_eq.symm)
    have ham : a.val ≠ m := by
      intro h
      have ha_eq : a = (m : ZMod (2 * m)) := by
        calc
          a = (a.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val a).symm
          _ = (m : ZMod (2 * m)) := by rw [h]
      have h2m : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
        have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
        push_cast at this
        linear_combination this
      have hb_eq : b = a := by
        rw [ha_eq] at h0 ⊢
        linear_combination h0 - h2m
      exact hab hb_eq.symm
    have hsum_val : a.val + b.val = 2 * m := by
      have hb_neg : b = -a := eq_neg_of_add_eq_zero_right h0
      have hb_val : b.val = 2 * m - a.val := by
        rw [hb_neg]
        have h1 : (-a : ZMod (2 * m)) = -(a.val : ZMod (2 * m)) := by
          rw [ZMod.natCast_zmod_val]
        rw [h1]
        exact zmod_val_neg_natCast (by omega) ha_lt
      omega
    by_cases ha_sm : a.val < m
    · refine ⟨2 * (a.val - 1) + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [zig_odd]
        have h1 : a.val - 1 + 1 = a.val := by omega
        rw [h1, ZMod.natCast_zmod_val]
      · have h2 : 2 * (a.val - 1) + 1 + 1 = 2 * a.val := by omega
        rw [h2, zig_even, ZMod.natCast_zmod_val]
        exact (eq_neg_of_add_eq_zero_right h0).symm
    · refine ⟨2 * (b.val - 1) + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [zig_odd]
        have h1 : b.val - 1 + 1 = b.val := by omega
        rw [h1, ZMod.natCast_zmod_val]
      · have h2 : 2 * (b.val - 1) + 1 + 1 = 2 * b.val := by omega
        rw [h2, zig_even, ZMod.natCast_zmod_val]
        exact (eq_neg_of_add_eq_zero_left h0).symm
  · have hcase : (1 ≤ b.val ∧ b.val ≤ m) ∨ (1 ≤ a.val ∧ a.val ≤ m) := by
      by_cases hb0 : b.val = 0
      · right
        have hb_eq : b = 0 := by
          calc
            b = (b.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val b).symm
            _ = 0 := by simp [hb0]
        have ha_eq : a = 1 := by simpa [hb_eq] using h1
        have ha_val : a.val = 1 := by
          rw [ha_eq, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hbm : b.val ≤ m
        · exact Or.inl ⟨by omega, hbm⟩
        · right
          have ha_eq : a = 1 - b := eq_sub_of_add_eq h1
          have ha_nat : a = ((2 * m + 1 - b.val : ℕ) : ZMod (2 * m)) := by
            rw [ha_eq, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
              Nat.cast_one, ZMod.natCast_zmod_val]
          have ha_val : a.val = 2 * m + 1 - b.val := by
            rw [ha_nat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
    rcases hcase with ⟨hb1, hbm⟩ | ⟨ha1, ham⟩
    · refine ⟨2 * (b.val - 1), by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [zig_even]
        have hb_sub : ((b.val - 1 : ℕ) : ZMod (2 * m)) = b - 1 := by
          rw [Nat.cast_sub hb1, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [hb_sub]
        linear_combination -h1
      · rw [zig_odd]
        have hb_add : b.val - 1 + 1 = b.val := by omega
        rw [hb_add, ZMod.natCast_zmod_val]
    · refine ⟨2 * (a.val - 1), by omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [zig_even]
        have ha_sub : ((a.val - 1 : ℕ) : ZMod (2 * m)) = a - 1 := by
          rw [Nat.cast_sub ha1, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [ha_sub]
        linear_combination -h1
      · rw [zig_odd]
        have ha_add : a.val - 1 + 1 = a.val := by omega
        rw [ha_add, ZMod.natCast_zmod_val]

private lemma spoke_iff_mod {m : ℕ} (hm : 1 ≤ m) (a : ZMod (2 * m)) (i : Fin m) :
    (a = (i.val : ZMod (2 * m)) ∨ a = (i.val : ZMod (2 * m)) + (m : ZMod (2 * m))) ↔
      a.val % m = i.val := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have ha := ZMod.val_lt a
  have hi := i.isLt
  have h1 : ((i.val : ZMod (2 * m))).val = i.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((i.val : ZMod (2 * m)) + (m : ZMod (2 * m))).val = i.val + m := by
    rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro (rfl | rfl)
    · rw [h1, Nat.mod_eq_of_lt hi]
    · rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · intro hmod
    by_cases hlt : a.val < m
    · left
      have heq : a.val = i.val := by rw [← hmod, Nat.mod_eq_of_lt hlt]
      calc
        a = (a.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val a).symm
        _ = (i.val : ZMod (2 * m)) := by rw [heq]
    · right
      have heq : a.val = i.val + m := by
        have hsub : a.val % m = a.val - m := by
          have : a.val = (a.val - m) + m := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      calc
        a = (a.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val a).symm
        _ = ((i.val + m : ℕ) : ZMod (2 * m)) := by rw [heq]
        _ = (i.val : ZMod (2 * m)) + (m : ZMod (2 * m)) := by push_cast; rfl

private lemma sum_pair_iff_div {m : ℕ} (hm : 1 ≤ m) (s : ZMod (2 * m)) (i : Fin m) :
    (s = 2 * (i.val : ZMod (2 * m)) ∨ s = 2 * (i.val : ZMod (2 * m)) + 1) ↔
      s.val / 2 = i.val := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have hs := ZMod.val_lt s
  have hi := i.isLt
  have h1 : (2 * (i.val : ZMod (2 * m))).val = 2 * i.val := by
    have : (2 * (i.val : ZMod (2 * m))) = ((2 * i.val : ℕ) : ZMod (2 * m)) := by push_cast; rfl
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 * (i.val : ZMod (2 * m)) + 1).val = 2 * i.val + 1 := by
    have : (2 * (i.val : ZMod (2 * m)) + 1) = ((2 * i.val + 1 : ℕ) : ZMod (2 * m)) := by
      push_cast; rfl
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro (rfl | rfl)
    · rw [h1]; omega
    · rw [h2]; omega
  · intro hdiv
    by_cases hev : s.val % 2 = 0
    · left
      have heq : s.val = 2 * i.val := by omega
      calc
        s = (s.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val s).symm
        _ = ((2 * i.val : ℕ) : ZMod (2 * m)) := by rw [heq]
        _ = 2 * (i.val : ZMod (2 * m)) := by push_cast; rfl
    · right
      have heq : s.val = 2 * i.val + 1 := by omega
      calc
        s = (s.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val s).symm
        _ = ((2 * i.val + 1 : ℕ) : ZMod (2 * m)) := by rw [heq]
        _ = 2 * (i.val : ZMod (2 * m)) + 1 := by push_cast; rfl

/-! ### Section 4: Walecki's odd construction (`v = 2 * m + 1`, `m ≥ 1`) -/

private def cycOddFun (m : ℕ) (k : ZMod (2 * m + 1)) : Option (ZMod (2 * m)) :=
  if k.val = 0 then none else some (zig m (k.val - 1))

private lemma cycOddFun_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (cycOddFun m) := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b hab
  unfold cycOddFun at hab
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · have hval : a.val = b.val := by omega
    calc
      a = (a.val : ZMod (2 * m + 1)) := (ZMod.natCast_zmod_val a).symm
      _ = (b.val : ZMod (2 * m + 1)) := by rw [hval]
      _ = b := ZMod.natCast_zmod_val b
  · simp only [ha0, hb0, ↓reduceIte] at hab
    cases hab
  · simp only [ha0, hb0, ↓reduceIte] at hab
    cases hab
  · simp only [ha0, hb0, ↓reduceIte] at hab
    have hzig := Option.some.inj hab
    have ha_lt := ZMod.val_lt a
    have hb_lt := ZMod.val_lt b
    have hsub := zig_eq_iff hm (by omega) (by omega) hzig
    have hval : a.val = b.val := by omega
    calc
      a = (a.val : ZMod (2 * m + 1)) := (ZMod.natCast_zmod_val a).symm
      _ = (b.val : ZMod (2 * m + 1)) := by rw [hval]
      _ = b := ZMod.natCast_zmod_val b

private noncomputable def cycOddEquiv {m : ℕ} (hm : 1 ≤ m) :
    ZMod (2 * m + 1) ≃ Option (ZMod (2 * m)) :=
  Equiv.ofBijective (cycOddFun m) (cycOddFun_bijective hm)

private def rotOdd (m : ℕ) (i : ZMod (2 * m)) :
    Option (ZMod (2 * m)) ≃ Option (ZMod (2 * m)) where
  toFun
    | none => none
    | some a => some (a + i)
  invFun
    | none => none
    | some a => some (a - i)
  left_inv
    | none => rfl
    | some a => by simp
  right_inv
    | none => rfl
    | some a => by simp

private noncomputable def baseOdd {m : ℕ} (hm : 1 ≤ m) :
    SimpleGraph (Option (ZMod (2 * m))) :=
  (cycleZMod (2 * m + 1)).comap (cycOddEquiv hm).symm

private noncomputable def waleckiOdd {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    SimpleGraph (Option (ZMod (2 * m))) :=
  (baseOdd hm).comap (rotOdd m (i.val : ZMod (2 * m))).symm

private lemma baseOdd_adj_none_some {m : ℕ} (hm : 1 ≤ m) (a : ZMod (2 * m)) :
    (baseOdd hm).Adj none (some a) ↔ a = 0 ∨ a = (m : ZMod (2 * m)) := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have h0 : cycOddEquiv hm 0 = none := by
    change cycOddFun m 0 = none
    simp [cycOddFun]
  have h1 : cycOddEquiv hm 1 = some 0 := by
    change cycOddFun m 1 = some 0
    have hv1 : (1 : ZMod (2 * m + 1)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    simp [cycOddFun, hv1, zig_zero]
  have hlast : cycOddEquiv hm (-1) = some (m : ZMod (2 * m)) := by
    change cycOddFun m (-1) = some (m : ZMod (2 * m))
    have hvm : (-1 : ZMod (2 * m + 1)).val = 2 * m := by
      have : (-1 : ZMod (2 * m + 1)) = -((1 : ℕ) : ZMod (2 * m + 1)) := by simp
      rw [this, zmod_val_neg_natCast (by omega) (by omega)]
      omega
    have hne : 2 * m ≠ 0 := by omega
    simp [cycOddFun, hvm, hne, zig_last hm]
  have hsym0 : (cycOddEquiv hm).symm none = 0 := by
    rw [Equiv.symm_apply_eq]
    exact h0.symm
  change (cycleZMod (2 * m + 1)).Adj ((cycOddEquiv hm).symm none) ((cycOddEquiv hm).symm (some a)) ↔ _
  rw [hsym0, cycleZMod_adj_iff (by omega), zero_add]
  constructor
  · rintro (heq | heq)
    · left
      have := congrArg (cycOddEquiv hm) heq
      rw [Equiv.apply_symm_apply, h1] at this
      exact Option.some.inj this
    · right
      have hneg : (cycOddEquiv hm).symm (some a) = -1 := by linear_combination -heq
      have := congrArg (cycOddEquiv hm) hneg
      rw [Equiv.apply_symm_apply, hlast] at this
      exact Option.some.inj this
  · rintro (rfl | rfl)
    · left
      rw [Equiv.symm_apply_eq]
      exact h1.symm
    · right
      have hneg : (cycOddEquiv hm).symm (some (m : ZMod (2 * m))) = -1 := by
        rw [Equiv.symm_apply_eq]
        exact hlast.symm
      rw [hneg]
      ring

private lemma baseOdd_adj_some_some {m : ℕ} (hm : 1 ≤ m) (a b : ZMod (2 * m)) :
    (baseOdd hm).Adj (some a) (some b) ↔ a ≠ b ∧ (a + b = 0 ∨ a + b = 1) := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  change (cycleZMod (2 * m + 1)).Adj ((cycOddEquiv hm).symm (some a))
    ((cycOddEquiv hm).symm (some b)) ↔ _
  rw [cycleZMod_adj_iff (by omega)]
  set ka := (cycOddEquiv hm).symm (some a)
  set kb := (cycOddEquiv hm).symm (some b)
  have hka_app : cycOddFun m ka = some a := (cycOddEquiv hm).apply_symm_apply (some a)
  have hkb_app : cycOddFun m kb = some b := (cycOddEquiv hm).apply_symm_apply (some b)
  have hka0 : ka.val ≠ 0 := by
    intro h
    simp [cycOddFun, h] at hka_app
  have hkb0 : kb.val ≠ 0 := by
    intro h
    simp [cycOddFun, h] at hkb_app
  have ha_eq : zig m (ka.val - 1) = a := by
    simpa [cycOddFun, hka0] using hka_app
  have hb_eq : zig m (kb.val - 1) = b := by
    simpa [cycOddFun, hkb0] using hkb_app
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hab
      have hkeq : ka = kb := by simp [ka, kb, hab]
      have h1 : (1 : ZMod (2 * m + 1)) = 0 := by
        rcases h with h | h <;> rw [hkeq] at h <;> linear_combination h.symm
      have hv1 := congrArg ZMod.val h1
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv1
      omega
    · rcases h with h | h
      · have hkb_val : kb.val = ka.val + 1 := by
          have hka_lt := ZMod.val_lt ka
          have hsum : kb = ((ka.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
            rw [h, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hsum, ZMod.val_natCast]
          by_cases hlt : ka.val + 1 < 2 * m + 1
          · exact Nat.mod_eq_of_lt hlt
          · exfalso
            have heq : ka.val + 1 = 2 * m + 1 := by omega
            have : kb.val = 0 := by rw [hsum, ZMod.val_natCast, heq, Nat.mod_self]
            exact hkb0 this
        have hstep : kb.val - 1 = (ka.val - 1) + 1 := by omega
        rw [← ha_eq, ← hb_eq, hstep]
        exact zig_adj_sum
      · have hka_val : ka.val = kb.val + 1 := by
          have hkb_lt := ZMod.val_lt kb
          have hsum : ka = ((kb.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
            rw [h, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hsum, ZMod.val_natCast]
          by_cases hlt : kb.val + 1 < 2 * m + 1
          · exact Nat.mod_eq_of_lt hlt
          · exfalso
            have heq : kb.val + 1 = 2 * m + 1 := by omega
            have : ka.val = 0 := by rw [hsum, ZMod.val_natCast, heq, Nat.mod_self]
            exact hka0 this
        have hstep : ka.val - 1 = (kb.val - 1) + 1 := by omega
        rw [← ha_eq, ← hb_eq, hstep, add_comm]
        exact zig_adj_sum
  · rintro ⟨hab, hsum⟩
    obtain ⟨t, ht, hpair⟩ := exists_zig_consec_of_sum_zero_or_one hm hab hsum
    have hct : cycOddEquiv hm ((t + 1 : ℕ) : ZMod (2 * m + 1)) = some (zig m t) := by
      change cycOddFun m ((t + 1 : ℕ) : ZMod (2 * m + 1)) = some (zig m t)
      have hv : ((t + 1 : ℕ) : ZMod (2 * m + 1)).val = t + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      dsimp only [cycOddFun]
      rw [hv]
      simp
    have hct1 : cycOddEquiv hm ((t + 2 : ℕ) : ZMod (2 * m + 1)) = some (zig m (t + 1)) := by
      change cycOddFun m ((t + 2 : ℕ) : ZMod (2 * m + 1)) = some (zig m (t + 1))
      have hv : ((t + 2 : ℕ) : ZMod (2 * m + 1)).val = t + 2 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      dsimp only [cycOddFun]
      rw [hv]
      simp
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have h1 : ka = ((t + 1 : ℕ) : ZMod (2 * m + 1)) := by
        rw [Equiv.symm_apply_eq]; exact hct.symm
      have h2 : kb = ((t + 2 : ℕ) : ZMod (2 * m + 1)) := by
        rw [Equiv.symm_apply_eq]; exact hct1.symm
      rw [h1, h2]
      push_cast
      ring
    · right
      have h1 : kb = ((t + 1 : ℕ) : ZMod (2 * m + 1)) := by
        rw [Equiv.symm_apply_eq]; exact hct.symm
      have h2 : ka = ((t + 2 : ℕ) : ZMod (2 * m + 1)) := by
        rw [Equiv.symm_apply_eq]; exact hct1.symm
      rw [h1, h2]
      push_cast
      ring

private lemma waleckiOdd_adj_none_some {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (a : ZMod (2 * m)) :
    (waleckiOdd hm i).Adj none (some a) ↔ a.val % m = i.val := by
  change (baseOdd hm).Adj none (some (a - (i.val : ZMod (2 * m)))) ↔ _
  rw [baseOdd_adj_none_some hm, ← spoke_iff_mod hm a i]
  constructor
  · rintro (h | h)
    · left; exact sub_eq_zero.mp h
    · right; linear_combination h
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

private lemma waleckiOdd_adj_some_some {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (a b : ZMod (2 * m)) :
    (waleckiOdd hm i).Adj (some a) (some b) ↔ a ≠ b ∧ (a + b).val / 2 = i.val := by
  change (baseOdd hm).Adj (some (a - (i.val : ZMod (2 * m)))) (some (b - (i.val : ZMod (2 * m)))) ↔ _
  rw [baseOdd_adj_some_some hm, ← sum_pair_iff_div hm (a + b) i]
  constructor
  · rintro ⟨hne, hsum⟩
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    rcases hsum with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro ⟨hne, hsum⟩
    refine ⟨fun h => hne (by linear_combination h), ?_⟩
    rcases hsum with h | h
    · left; linear_combination h
    · right; linear_combination h

private lemma walecki_odd_decomp {m : ℕ} (hm : 1 ≤ m) :
    (∀ i : Fin m, Nonempty (cycleZMod (2 * m + 1) ≃g waleckiOdd hm i)) ∧
    Pairwise (fun i j : Fin m => Disjoint (waleckiOdd hm i) (waleckiOdd hm j)) ∧
    (⨆ i : Fin m, waleckiOdd hm i) ⊔ ⊥ = ⊤ := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let e := (cycOddEquiv hm).trans (rotOdd m (i.val : ZMod (2 * m)))
    exact ⟨{ toEquiv := e
             map_rel_iff' := by
               intro x y
               change (cycleZMod (2 * m + 1)).Adj
                 ((cycOddEquiv hm).symm ((rotOdd m _).symm (e x)))
                 ((cycOddEquiv hm).symm ((rotOdd m _).symm (e y))) ↔ _
               simp [e] }⟩
  · intro i j hij
    apply disjoint_of_not_adj
    intro x y h1 h2
    cases x with
    | none =>
      cases y with
      | none => exact h1.ne rfl
      | some b =>
        rw [waleckiOdd_adj_none_some hm] at h1 h2
        exact hij (Fin.ext (h1.symm.trans h2))
    | some a =>
      cases y with
      | none =>
        have h1' := h1.symm
        have h2' := h2.symm
        rw [waleckiOdd_adj_none_some hm] at h1' h2'
        exact hij (Fin.ext (h1'.symm.trans h2'))
      | some b =>
        rw [waleckiOdd_adj_some_some hm] at h1 h2
        exact hij (Fin.ext (h1.2.symm.trans h2.2))
  · apply iSup_sup_eq_top
    intro x y hxy
    left
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hxy rfl)
      | some b =>
        refine ⟨⟨b.val % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [waleckiOdd_adj_none_some hm]
    | some a =>
      cases y with
      | none =>
        refine ⟨⟨a.val % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [SimpleGraph.adj_comm, waleckiOdd_adj_none_some hm]
      | some b =>
        have hab : a ≠ b := fun h => hxy (by rw [h])
        have hlt : (a + b).val / 2 < m := by
          have := ZMod.val_lt (a + b)
          omega
        refine ⟨⟨(a + b).val / 2, hlt⟩, ?_⟩
        rw [waleckiOdd_adj_some_some hm]
        exact ⟨hab, rfl⟩

/-! ### Section 5: Walecki's even construction (`v = 2 * q + 2`, `q ≥ 1`) -/

private lemma zig_mid_diameter {q : ℕ} (hq : 1 ≤ q) :
    zig q q = zig q (q - 1) + (q : ZMod (2 * q)) := by
  by_cases hev : q % 2 = 0
  · set s := q / 2
    have hq2 : q = 2 * s := by omega
    have hqm1 : q - 1 = 2 * (s - 1) + 1 := by omega
    have h1 : zig q q = -(s : ZMod (2 * q)) := by
      conv_lhs => arg 2; rw [hq2]
      exact zig_even q s
    have h2 : zig q (q - 1) = (s : ZMod (2 * q)) := by
      rw [hqm1, zig_odd]
      have : s - 1 + 1 = s := by omega
      rw [this]
    rw [h1, h2]
    have h2q : ((2 * q : ℕ) : ZMod (2 * q)) = 0 := ZMod.natCast_self (2 * q)
    have hq_cast : (q : ZMod (2 * q)) = 2 * (s : ZMod (2 * q)) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (2 * q)) hq2
    push_cast at h2q
    linear_combination -h2q + hq_cast
  · set s := q / 2
    have hq2 : q = 2 * s + 1 := by omega
    have hqm1 : q - 1 = 2 * s := by omega
    have h1 : zig q q = ((s + 1 : ℕ) : ZMod (2 * q)) := by
      conv_lhs => arg 2; rw [hq2]
      exact zig_odd q s
    have h2 : zig q (q - 1) = -(s : ZMod (2 * q)) := by
      rw [hqm1, zig_even]
    have hq_cast : (q : ZMod (2 * q)) = 2 * (s : ZMod (2 * q)) + 1 := by
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (2 * q)) hq2
    rw [h1, h2, hq_cast]
    push_cast
    ring

private lemma diameter_sum_unique {q : ℕ} (hq : 1 ≤ q) {a b : ZMod (2 * q)}
    (hsum : a + b = 0 ∨ a + b = 1) (hdiam : b = a + (q : ZMod (2 * q))) :
    (a = zig q (q - 1) ∧ b = zig q q) ∨ (a = zig q q ∧ b = zig q (q - 1)) := by
  have _ : NeZero (2 * q) := ⟨by omega⟩
  have ha_lt : a.val < 2 * q := ZMod.val_lt a
  have h2q_zero : ((2 * q : ℕ) : ZMod (2 * q)) = 0 := ZMod.natCast_self (2 * q)
  have hqq : (q : ZMod (2 * q)) + (q : ZMod (2 * q)) = 0 := by
    push_cast at h2q_zero
    linear_combination h2q_zero
  by_cases hev : q % 2 = 0
  · set s := q / 2
    have hq2 : q = 2 * s := by omega
    have hqm1 : q - 1 = 2 * (s - 1) + 1 := by omega
    have hzm : zig q (q - 1) = (s : ZMod (2 * q)) := by
      rw [hqm1, zig_odd]
      have : s - 1 + 1 = s := by omega
      rw [this]
    have hzp : zig q q = -(s : ZMod (2 * q)) := by
      conv_lhs => arg 2; rw [hq2]
      exact zig_even q s
    have hsum0 : a + b = 0 := by
      rcases hsum with h0 | h1
      · exact h0
      · exfalso
        have heq : ((2 * a.val + q : ℕ) : ZMod (2 * q)) = (1 : ZMod (2 * q)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          linear_combination h1 - hdiam
        have hv := congrArg ZMod.val heq
        have h1val : (1 : ZMod (2 * q)).val = 1 := by
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
        rw [ZMod.val_natCast, h1val] at hv
        have : (2 * a.val + q) % (2 * q) % 2 = 1 % 2 := congrArg (· % 2) hv
        have hdvd2 : 2 ∣ 2 * q := ⟨q, rfl⟩
        rw [Nat.mod_mod_of_dvd _ hdvd2] at this
        omega
    have hzero : ((2 * a.val + q : ℕ) : ZMod (2 * q)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination hsum0 - hdiam
    have hdvd : (2 * q) ∣ (2 * a.val + q) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    obtain ⟨k, hk⟩ := hdvd
    have haval : a.val = s ∨ a.val = 3 * s := by
      rcases k with _ | _ | _ | k
      · ring_nf at hk; omega
      · ring_nf at hk; omega
      · ring_nf at hk; omega
      · exfalso; nlinarith
    rcases haval with h1 | h2
    · left
      have ha_eq : a = (s : ZMod (2 * q)) := by
        calc
          a = (a.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val a).symm
          _ = (s : ZMod (2 * q)) := by rw [h1]
      refine ⟨by rw [ha_eq, hzm], ?_⟩
      rw [hdiam, ha_eq, ← hzm, ← zig_mid_diameter hq]
    · right
      have ha_eq : a = -(s : ZMod (2 * q)) := by
        have : a.val = 2 * q - s := by omega
        calc
          a = (a.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val a).symm
          _ = ((2 * q - s : ℕ) : ZMod (2 * q)) := by rw [this]
          _ = -(s : ZMod (2 * q)) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      refine ⟨by rw [ha_eq, hzp], ?_⟩
      rw [hdiam, ha_eq, ← hzp, zig_mid_diameter hq, add_assoc, hqq, add_zero]
  · set s := q / 2
    have hq2 : q = 2 * s + 1 := by omega
    have hqm1 : q - 1 = 2 * s := by omega
    have hzm : zig q (q - 1) = -(s : ZMod (2 * q)) := by rw [hqm1, zig_even]
    have hzp : zig q q = ((s + 1 : ℕ) : ZMod (2 * q)) := by
      conv_lhs => arg 2; rw [hq2]
      exact zig_odd q s
    have hsum1 : a + b = 1 := by
      rcases hsum with h0 | h1
      · exfalso
        have heq : ((2 * a.val + q : ℕ) : ZMod (2 * q)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          linear_combination h0 - hdiam
        have hdvd : (2 * q) ∣ (2 * a.val + q) := (ZMod.natCast_eq_zero_iff _ _).mp heq
        obtain ⟨k, hk⟩ := hdvd
        have hmod : (2 * a.val + q) % 2 = (2 * q * k) % 2 := congrArg (· % 2) hk
        rw [Nat.mul_assoc, Nat.mul_mod_right] at hmod
        omega
      · exact h1
    have hzero : ((2 * a.val + 2 * s : ℕ) : ZMod (2 * q)) = 0 := by
      have : ((2 * a.val + q : ℕ) : ZMod (2 * q)) = 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination hsum1 - hdiam
      have hqcast : ((2 * a.val + q : ℕ) : ZMod (2 * q)) =
          ((2 * a.val + 2 * s : ℕ) : ZMod (2 * q)) + 1 := by
        have : 2 * a.val + q = (2 * a.val + 2 * s) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      linear_combination this - hqcast
    have hdvd : (2 * q) ∣ (2 * a.val + 2 * s) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    obtain ⟨k, hk⟩ := hdvd
    have haval : a.val = s + 1 ∨ (s = 0 ∧ a.val = 0) ∨ (0 < s ∧ a.val = 2 * q - s) := by
      rcases k with _ | _ | _ | k
      · ring_nf at hk; omega
      · ring_nf at hk; omega
      · ring_nf at hk; omega
      · exfalso; nlinarith
    rcases haval with h1 | ⟨hs0, ha0⟩ | ⟨hspos, h2⟩
    · right
      have ha_eq : a = ((s + 1 : ℕ) : ZMod (2 * q)) := by
        calc
          a = (a.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val a).symm
          _ = ((s + 1 : ℕ) : ZMod (2 * q)) := by rw [h1]
      refine ⟨by rw [ha_eq, hzp], ?_⟩
      rw [hdiam, ha_eq, ← hzp, zig_mid_diameter hq, add_assoc, hqq, add_zero]
    · left
      have ha_eq : a = 0 := by
        calc
          a = (a.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val a).symm
          _ = 0 := by simp [ha0]
      have ha_zm : a = zig q (q - 1) := by simp [ha_eq, hzm, hs0]
      refine ⟨ha_zm, ?_⟩
      rw [hdiam, ha_zm, zig_mid_diameter hq]
    · left
      have ha_eq : a = -(s : ZMod (2 * q)) := by
        calc
          a = (a.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val a).symm
          _ = ((2 * q - s : ℕ) : ZMod (2 * q)) := by rw [h2]
          _ = -(s : ZMod (2 * q)) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      refine ⟨by rw [ha_eq, hzm], ?_⟩
      rw [hdiam, ha_eq, ← hzm, zig_mid_diameter hq]

private def cycEvenFun (q : ℕ) (k : ZMod (2 * q + 2)) : Bool ⊕ ZMod (2 * q) :=
  if k.val = 0 then Sum.inl false
  else if k.val ≤ q then Sum.inr (zig q (k.val - 1))
  else if k.val = q + 1 then Sum.inl true
  else Sum.inr (zig q (k.val - 2))

private lemma cycEvenFun_bijective {q : ℕ} (hq : 1 ≤ q) :
    Function.Bijective (cycEvenFun q) := by
  have _ : NeZero (2 * q) := ⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp; omega⟩
  intro a b hab
  have ha_lt := ZMod.val_lt a
  have hb_lt := ZMod.val_lt b
  unfold cycEvenFun at hab
  split_ifs at hab with ha0 haq haq1 hb0 hbq hbq1 hb0 hbq hbq1 hb0 hbq hbq1 hb0 hbq hbq1
  · have hval : a.val = b.val := by omega
    calc
      a = (a.val : ZMod (2 * q + 2)) := (ZMod.natCast_zmod_val a).symm
      _ = (b.val : ZMod (2 * q + 2)) := by rw [hval]
      _ = b := ZMod.natCast_zmod_val b
  all_goals
    try cases hab
  · have hzig := Sum.inr.inj hab
    have hsub := zig_eq_iff hq (by omega) (by omega) hzig
    have hval : a.val = b.val := by omega
    calc
      a = (a.val : ZMod (2 * q + 2)) := (ZMod.natCast_zmod_val a).symm
      _ = (b.val : ZMod (2 * q + 2)) := by rw [hval]
      _ = b := ZMod.natCast_zmod_val b
  · have hzig := Sum.inr.inj hab
    have hsub := zig_eq_iff hq (by omega) (by omega) hzig
    omega
  · have hval : a.val = b.val := by omega
    calc
      a = (a.val : ZMod (2 * q + 2)) := (ZMod.natCast_zmod_val a).symm
      _ = (b.val : ZMod (2 * q + 2)) := by rw [hval]
      _ = b := ZMod.natCast_zmod_val b
  · have hzig := Sum.inr.inj hab
    have hsub := zig_eq_iff hq (by omega) (by omega) hzig
    omega
  · have hzig := Sum.inr.inj hab
    have hsub := zig_eq_iff hq (by omega) (by omega) hzig
    have hval : a.val = b.val := by omega
    calc
      a = (a.val : ZMod (2 * q + 2)) := (ZMod.natCast_zmod_val a).symm
      _ = (b.val : ZMod (2 * q + 2)) := by rw [hval]
      _ = b := ZMod.natCast_zmod_val b

private noncomputable def cycEvenEquiv {q : ℕ} (hq : 1 ≤ q) :
    ZMod (2 * q + 2) ≃ Bool ⊕ ZMod (2 * q) :=
  Equiv.ofBijective (cycEvenFun q) (cycEvenFun_bijective hq)

private def rotEven (q : ℕ) (i : ZMod (2 * q)) :
    Bool ⊕ ZMod (2 * q) ≃ Bool ⊕ ZMod (2 * q) where
  toFun
    | Sum.inl b => Sum.inl b
    | Sum.inr a => Sum.inr (a + i)
  invFun
    | Sum.inl b => Sum.inl b
    | Sum.inr a => Sum.inr (a - i)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr a => by simp
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr a => by simp

private noncomputable def baseEven {q : ℕ} (hq : 1 ≤ q) :
    SimpleGraph (Bool ⊕ ZMod (2 * q)) :=
  (cycleZMod (2 * q + 2)).comap (cycEvenEquiv hq).symm

private noncomputable def waleckiEven {q : ℕ} (hq : 1 ≤ q) (i : Fin q) :
    SimpleGraph (Bool ⊕ ZMod (2 * q)) :=
  (baseEven hq).comap (rotEven q (i.val : ZMod (2 * q))).symm

private def matchingEven {q : ℕ} (hq : 1 ≤ q) : SimpleGraph (Bool ⊕ ZMod (2 * q)) where
  Adj x y :=
    match x, y with
    | Sum.inl b₁, Sum.inl b₂ => b₁ ≠ b₂
    | Sum.inr a, Sum.inr b => b = a + (q : ZMod (2 * q))
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · have h2q : ((2 * q : ℕ) : ZMod (2 * q)) = 0 := ZMod.natCast_self (2 * q)
      push_cast at h2q
      linear_combination -h - h2q⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl b => exact h rfl
    | inr a =>
      have _ : NeZero (2 * q) := ⟨by omega⟩
      have hq0 : (q : ZMod (2 * q)) = 0 := by linear_combination h.symm
      have hv := congrArg ZMod.val hq0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega⟩

private lemma matchingEven_ncard {q : ℕ} (hq : 1 ≤ q) (x : Bool ⊕ ZMod (2 * q)) :
    ((matchingEven hq).neighborSet x).ncard = 1 := by
  cases x with
  | inl b =>
    have hset : (matchingEven hq).neighborSet (Sum.inl b) = {Sum.inl (!b)} := by
      ext y
      cases y with
      | inl b' =>
        change b ≠ b' ↔ Sum.inl b' = Sum.inl (!b)
        simp only [Sum.inl.injEq]
        cases b <;> cases b' <;> decide
      | inr a =>
        change False ↔ Sum.inr a = Sum.inl (!b)
        simp
    rw [hset, Set.ncard_singleton]
  | inr a =>
    have hset : (matchingEven hq).neighborSet (Sum.inr a) = {Sum.inr (a + (q : ZMod (2 * q)))} := by
      ext y
      cases y with
      | inl b =>
        change False ↔ Sum.inl b = Sum.inr _
        simp
      | inr b =>
        change b = a + (q : ZMod (2 * q)) ↔ Sum.inr b = Sum.inr (a + (q : ZMod (2 * q)))
        simp
    rw [hset, Set.ncard_singleton]

private lemma cycEven_zero {q : ℕ} (hq : 1 ≤ q) :
    cycEvenEquiv hq 0 = Sum.inl false := by
  change cycEvenFun q 0 = Sum.inl false
  simp [cycEvenFun]

private lemma cycEven_q1 {q : ℕ} (hq : 1 ≤ q) :
    cycEvenEquiv hq ((q + 1 : ℕ) : ZMod (2 * q + 2)) = Sum.inl true := by
  change cycEvenFun q ((q + 1 : ℕ) : ZMod (2 * q + 2)) = Sum.inl true
  have hv : ((q + 1 : ℕ) : ZMod (2 * q + 2)).val = q + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  dsimp only [cycEvenFun]
  rw [hv]
  have h2 : ¬ q + 1 ≤ q := by omega
  simp [h2]

private lemma baseEven_adj_inl_inl {q : ℕ} (hq : 1 ≤ q) (b₁ b₂ : Bool) :
    ¬ (baseEven hq).Adj (Sum.inl b₁) (Sum.inl b₂) := by
  change ¬ (cycleZMod (2 * q + 2)).Adj
    ((cycEvenEquiv hq).symm (Sum.inl b₁)) ((cycEvenEquiv hq).symm (Sum.inl b₂))
  rw [cycleZMod_adj_iff (by omega)]
  have hf : (cycEvenEquiv hq).symm (Sum.inl false) = 0 := by
    rw [Equiv.symm_apply_eq]; exact (cycEven_zero hq).symm
  have ht : (cycEvenEquiv hq).symm (Sum.inl true) = ((q + 1 : ℕ) : ZMod (2 * q + 2)) := by
    rw [Equiv.symm_apply_eq]; exact (cycEven_q1 hq).symm
  have hval_q1 : (((q + 1 : ℕ) : ZMod (2 * q + 2))).val = q + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hval_1 : (1 : ZMod (2 * q + 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hval_q2 : ((((q + 1 : ℕ) : ZMod (2 * q + 2)) + 1)).val = q + 2 := by
    have heq : (((q + 1 : ℕ) : ZMod (2 * q + 2)) + 1) = ((q + 2 : ℕ) : ZMod (2 * q + 2)) := by
      push_cast
      ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  cases b₁ <;> cases b₂
  · rw [hf]
    rintro (h | h)
    · have := congrArg ZMod.val h; rw [zero_add, ZMod.val_zero, hval_1] at this; omega
    · have := congrArg ZMod.val h; rw [zero_add, ZMod.val_zero, hval_1] at this; omega
  · rw [hf, ht]
    rintro (h | h)
    · have := congrArg ZMod.val h; rw [zero_add, hval_q1, hval_1] at this; omega
    · have := congrArg ZMod.val h; rw [ZMod.val_zero, hval_q2] at this; omega
  · rw [hf, ht]
    rintro (h | h)
    · have := congrArg ZMod.val h; rw [ZMod.val_zero, hval_q2] at this; omega
    · have := congrArg ZMod.val h; rw [zero_add, hval_q1, hval_1] at this; omega
  · rw [ht]
    rintro (h | h)
    · have := congrArg ZMod.val h; rw [hval_q1, hval_q2] at this; omega
    · have := congrArg ZMod.val h; rw [hval_q1, hval_q2] at this; omega

private lemma baseEven_adj_inl_false_inr {q : ℕ} (hq : 1 ≤ q) (a : ZMod (2 * q)) :
    (baseEven hq).Adj (Sum.inl false) (Sum.inr a) ↔ a = 0 ∨ a = (q : ZMod (2 * q)) := by
  have _ : NeZero (2 * q) := ⟨by omega⟩
  have hf : (cycEvenEquiv hq).symm (Sum.inl false) = 0 := by
    rw [Equiv.symm_apply_eq]; exact (cycEven_zero hq).symm
  have h1 : cycEvenEquiv hq 1 = Sum.inr 0 := by
    change cycEvenFun q 1 = Sum.inr 0
    have hv : (1 : ZMod (2 * q + 2)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [cycEvenFun]
    rw [hv]
    simp [hq, zig_zero]
  have hlast : cycEvenEquiv hq (-1) = Sum.inr (q : ZMod (2 * q)) := by
    change cycEvenFun q (-1) = Sum.inr (q : ZMod (2 * q))
    have hv : (-1 : ZMod (2 * q + 2)).val = 2 * q + 1 := by
      have : (-1 : ZMod (2 * q + 2)) = -((1 : ℕ) : ZMod (2 * q + 2)) := by simp
      rw [this, zmod_val_neg_natCast (by omega) (by omega)]
      omega
    dsimp only [cycEvenFun]
    rw [hv]
    have hnotle : ¬ 2 * q + 1 ≤ q := by omega
    have h2qq : 2 * q ≠ q := by omega
    have hsub : 2 * q + 1 - 2 = 2 * q - 1 := by omega
    simp [hnotle, h2qq, hsub, zig_last hq]
  change (cycleZMod (2 * q + 2)).Adj
    ((cycEvenEquiv hq).symm (Sum.inl false)) ((cycEvenEquiv hq).symm (Sum.inr a)) ↔ _
  rw [hf, cycleZMod_adj_iff (by omega), zero_add]
  constructor
  · rintro (heq | heq)
    · left
      have := congrArg (cycEvenEquiv hq) heq
      rw [Equiv.apply_symm_apply, h1] at this
      exact Sum.inr.inj this
    · right
      have hneg : (cycEvenEquiv hq).symm (Sum.inr a) = -1 := by linear_combination -heq
      have := congrArg (cycEvenEquiv hq) hneg
      rw [Equiv.apply_symm_apply, hlast] at this
      exact Sum.inr.inj this
  · rintro (rfl | rfl)
    · left
      rw [Equiv.symm_apply_eq]; exact h1.symm
    · right
      have hneg : (cycEvenEquiv hq).symm (Sum.inr (q : ZMod (2 * q))) = -1 := by
        rw [Equiv.symm_apply_eq]; exact hlast.symm
      rw [hneg]
      ring

private lemma baseEven_adj_inl_true_inr {q : ℕ} (hq : 1 ≤ q) (a : ZMod (2 * q)) :
    (baseEven hq).Adj (Sum.inl true) (Sum.inr a) ↔
      a = zig q (q - 1) ∨ a = zig q (q - 1) + (q : ZMod (2 * q)) := by
  have _ : NeZero (2 * q) := ⟨by omega⟩
  have ht : (cycEvenEquiv hq).symm (Sum.inl true) = ((q + 1 : ℕ) : ZMod (2 * q + 2)) := by
    rw [Equiv.symm_apply_eq]; exact (cycEven_q1 hq).symm
  have hprev : cycEvenEquiv hq ((q : ℕ) : ZMod (2 * q + 2)) = Sum.inr (zig q (q - 1)) := by
    change cycEvenFun q ((q : ℕ) : ZMod (2 * q + 2)) = Sum.inr (zig q (q - 1))
    have hv : ((q : ℕ) : ZMod (2 * q + 2)).val = q := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [cycEvenFun]
    rw [hv]
    have hq0 : q ≠ 0 := by omega
    simp [hq0]
  have hnext : cycEvenEquiv hq ((q + 2 : ℕ) : ZMod (2 * q + 2)) = Sum.inr (zig q q) := by
    change cycEvenFun q ((q + 2 : ℕ) : ZMod (2 * q + 2)) = Sum.inr (zig q q)
    have hv : ((q + 2 : ℕ) : ZMod (2 * q + 2)).val = q + 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [cycEvenFun]
    rw [hv]
    have h2 : ¬ q + 2 ≤ q := by omega
    simp [h2]
  rw [← zig_mid_diameter hq]
  change (cycleZMod (2 * q + 2)).Adj
    ((cycEvenEquiv hq).symm (Sum.inl true)) ((cycEvenEquiv hq).symm (Sum.inr a)) ↔ _
  rw [ht, cycleZMod_adj_iff (by omega)]
  constructor
  · rintro (heq | heq)
    · right
      have h2 : (cycEvenEquiv hq).symm (Sum.inr a) = ((q + 2 : ℕ) : ZMod (2 * q + 2)) := by
        rw [heq]; push_cast; ring
      have := congrArg (cycEvenEquiv hq) h2
      rw [Equiv.apply_symm_apply, hnext] at this
      exact Sum.inr.inj this
    · left
      have h2 : (cycEvenEquiv hq).symm (Sum.inr a) = ((q : ℕ) : ZMod (2 * q + 2)) := by
        push_cast at heq; linear_combination -heq
      have := congrArg (cycEvenEquiv hq) h2
      rw [Equiv.apply_symm_apply, hprev] at this
      exact Sum.inr.inj this
  · rintro (rfl | rfl)
    · right
      have h1 : (cycEvenEquiv hq).symm (Sum.inr (zig q (q - 1))) = ((q : ℕ) : ZMod (2 * q + 2)) := by
        rw [Equiv.symm_apply_eq]; exact hprev.symm
      rw [h1]; push_cast; ring
    · left
      have h1 : (cycEvenEquiv hq).symm (Sum.inr (zig q q)) = ((q + 2 : ℕ) : ZMod (2 * q + 2)) := by
        rw [Equiv.symm_apply_eq]; exact hnext.symm
      rw [h1]; push_cast; ring

private lemma baseEven_adj_inr_inr {q : ℕ} (hq : 1 ≤ q) (a b : ZMod (2 * q)) :
    (baseEven hq).Adj (Sum.inr a) (Sum.inr b) ↔
      a ≠ b ∧ (a + b = 0 ∨ a + b = 1) ∧ b ≠ a + (q : ZMod (2 * q)) := by
  have _ : NeZero (2 * q) := ⟨by omega⟩
  change (cycleZMod (2 * q + 2)).Adj
    ((cycEvenEquiv hq).symm (Sum.inr a)) ((cycEvenEquiv hq).symm (Sum.inr b)) ↔ _
  rw [cycleZMod_adj_iff (by omega)]
  set ka := (cycEvenEquiv hq).symm (Sum.inr a)
  set kb := (cycEvenEquiv hq).symm (Sum.inr b)
  have hka_app : cycEvenFun q ka = Sum.inr a := (cycEvenEquiv hq).apply_symm_apply (Sum.inr a)
  have hkb_app : cycEvenFun q kb = Sum.inr b := (cycEvenEquiv hq).apply_symm_apply (Sum.inr b)
  have hka0 : ka.val ≠ 0 := by intro h; simp [cycEvenFun, h] at hka_app
  have hkb0 : kb.val ≠ 0 := by intro h; simp [cycEvenFun, h] at hkb_app
  have hkaq1 : ka.val ≠ q + 1 := by
    intro h
    have h2 : ¬ q + 1 ≤ q := by omega
    simp [cycEvenFun, h, h2] at hka_app
  have hkbq1 : kb.val ≠ q + 1 := by
    intro h
    have h2 : ¬ q + 1 ≤ q := by omega
    simp [cycEvenFun, h, h2] at hkb_app
  have hka_lt := ZMod.val_lt ka
  have hkb_lt := ZMod.val_lt kb
  have ha_zig : zig q (if ka.val ≤ q then ka.val - 1 else ka.val - 2) = a := by
    unfold cycEvenFun at hka_app
    simp only [hka0, hkaq1, ↓reduceIte] at hka_app
    split_ifs at hka_app ⊢ <;> exact Sum.inr.inj hka_app
  have hb_zig : zig q (if kb.val ≤ q then kb.val - 1 else kb.val - 2) = b := by
    unfold cycEvenFun at hkb_app
    simp only [hkb0, hkbq1, ↓reduceIte] at hkb_app
    split_ifs at hkb_app ⊢ <;> exact Sum.inr.inj hkb_app
  let ta : ℕ := if ka.val ≤ q then ka.val - 1 else ka.val - 2
  let tb : ℕ := if kb.val ≤ q then kb.val - 1 else kb.val - 2
  have hta_lt : ta < 2 * q := by dsimp [ta]; split_ifs <;> omega
  have htb_lt : tb < 2 * q := by dsimp [tb]; split_ifs <;> omega
  constructor
  · intro h
    have hne : a ≠ b := by
      intro hab
      have hkeq : ka = kb := by simp [ka, kb, hab]
      have h1 : (1 : ZMod (2 * q + 2)) = 0 := by
        rcases h with h | h <;> rw [hkeq] at h <;> linear_combination h.symm
      have hv1 := congrArg ZMod.val h1
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv1
      omega
    have hstep : (tb = ta + 1 ∧ ta ≠ q - 1) ∨ (ta = tb + 1 ∧ tb ≠ q - 1) := by
      rcases h with h | h
      · left
        have hkb_val : kb.val = ka.val + 1 := by
          have hsum : kb = ((ka.val + 1 : ℕ) : ZMod (2 * q + 2)) := by
            rw [h, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hsum, ZMod.val_natCast]
          by_cases hlt : ka.val + 1 < 2 * q + 2
          · exact Nat.mod_eq_of_lt hlt
          · exfalso
            have heq : ka.val + 1 = 2 * q + 2 := by omega
            have : kb.val = 0 := by rw [hsum, ZMod.val_natCast, heq, Nat.mod_self]
            exact hkb0 this
        dsimp [ta, tb]
        split_ifs <;> omega
      · right
        have hka_val : ka.val = kb.val + 1 := by
          have hsum : ka = ((kb.val + 1 : ℕ) : ZMod (2 * q + 2)) := by
            rw [h, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hsum, ZMod.val_natCast]
          by_cases hlt : kb.val + 1 < 2 * q + 2
          · exact Nat.mod_eq_of_lt hlt
          · exfalso
            have heq : kb.val + 1 = 2 * q + 2 := by omega
            have : ka.val = 0 := by rw [hsum, ZMod.val_natCast, heq, Nat.mod_self]
            exact hka0 this
        dsimp [ta, tb]
        split_ifs <;> omega
    have hsum : a + b = 0 ∨ a + b = 1 := by
      rcases hstep with ⟨htb, _⟩ | ⟨hta, _⟩
      · rw [← ha_zig, ← hb_zig]; change zig q ta + zig q tb = 0 ∨ zig q ta + zig q tb = 1
        rw [htb]; exact zig_adj_sum
      · rw [← ha_zig, ← hb_zig]; change zig q ta + zig q tb = 0 ∨ zig q ta + zig q tb = 1
        rw [hta, add_comm]; exact zig_adj_sum
    refine ⟨hne, hsum, ?_⟩
    intro hdiam
    have huniq := diameter_sum_unique hq hsum hdiam
    rcases huniq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · have hta_eq : ta = q - 1 := zig_eq_iff hq hta_lt (by omega) (ha_zig.trans ha1)
      have htb_eq : tb = q := zig_eq_iff hq htb_lt (by omega) (hb_zig.trans hb1)
      omega
    · have hta_eq : ta = q := zig_eq_iff hq hta_lt (by omega) (ha_zig.trans ha1)
      have htb_eq : tb = q - 1 := zig_eq_iff hq htb_lt (by omega) (hb_zig.trans hb1)
      omega
  · rintro ⟨hne, hsum, hndiam⟩
    obtain ⟨t, ht, hpair⟩ := exists_zig_consec_of_sum_zero_or_one hq hne hsum
    have ht_ne : t ≠ q - 1 := by
      intro htq
      subst htq
      have hq1 : (q - 1) + 1 = q := by omega
      rw [hq1] at hpair
      have h2q : ((2 * q : ℕ) : ZMod (2 * q)) = 0 := ZMod.natCast_self (2 * q)
      have hqq : (q : ZMod (2 * q)) + (q : ZMod (2 * q)) = 0 := by
        push_cast at h2q; linear_combination h2q
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply hndiam
        rw [← h1, ← h2, zig_mid_diameter hq]
      · apply hndiam
        rw [← h1, ← h2, zig_mid_diameter hq, add_assoc, hqq, add_zero]
    have hidx : ∀ r < 2 * q,
        cycEvenEquiv hq (((if r < q then r + 1 else r + 2 : ℕ) : ZMod (2 * q + 2))) =
          Sum.inr (zig q r) := by
      intro r hr
      change cycEvenFun q (((if r < q then r + 1 else r + 2 : ℕ) : ZMod (2 * q + 2))) =
        Sum.inr (zig q r)
      split_ifs with hrq
      · have hv : ((r + 1 : ℕ) : ZMod (2 * q + 2)).val = r + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        dsimp only [cycEvenFun]
        rw [hv]
        have h2 : r + 1 ≤ q := by omega
        simp [h2]
      · have hv : ((r + 2 : ℕ) : ZMod (2 * q + 2)).val = r + 2 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        dsimp only [cycEvenFun]
        rw [hv]
        have h2 : ¬ r + 2 ≤ q := by omega
        have h3 : r + 2 ≠ q + 1 := by omega
        simp [h2, h3]
    have hconsec :
        (if t + 1 < q then (t + 1) + 1 else (t + 1) + 2) =
          (if t < q then t + 1 else t + 2) + 1 := by
      split_ifs <;> omega
    have hct := hidx t (by omega)
    have hct1 := hidx (t + 1) ht
    rw [hconsec] at hct1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have h1 : ka = (((if t < q then t + 1 else t + 2 : ℕ) : ZMod (2 * q + 2))) := by
        rw [Equiv.symm_apply_eq]; exact hct.symm
      have h2 : kb = ((((if t < q then t + 1 else t + 2) + 1 : ℕ) : ZMod (2 * q + 2))) := by
        rw [Equiv.symm_apply_eq]; exact hct1.symm
      rw [h1, h2, Nat.cast_add, Nat.cast_one]
    · right
      have h1 : kb = (((if t < q then t + 1 else t + 2 : ℕ) : ZMod (2 * q + 2))) := by
        rw [Equiv.symm_apply_eq]; exact hct.symm
      have h2 : ka = ((((if t < q then t + 1 else t + 2) + 1 : ℕ) : ZMod (2 * q + 2))) := by
        rw [Equiv.symm_apply_eq]; exact hct1.symm
      rw [h1, h2, Nat.cast_add, Nat.cast_one]

private lemma waleckiEven_adj_inl_inl {q : ℕ} (hq : 1 ≤ q) (i : Fin q) (b₁ b₂ : Bool) :
    ¬ (waleckiEven hq i).Adj (Sum.inl b₁) (Sum.inl b₂) :=
  baseEven_adj_inl_inl hq b₁ b₂

private lemma waleckiEven_adj_inl_false_inr {q : ℕ} (hq : 1 ≤ q) (i : Fin q) (a : ZMod (2 * q)) :
    (waleckiEven hq i).Adj (Sum.inl false) (Sum.inr a) ↔ a.val % q = i.val := by
  change (baseEven hq).Adj (Sum.inl false) (Sum.inr (a - (i.val : ZMod (2 * q)))) ↔ _
  rw [baseEven_adj_inl_false_inr hq, ← spoke_iff_mod hq a i]
  constructor
  · rintro (h | h)
    · left; exact sub_eq_zero.mp h
    · right; linear_combination h
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

private lemma waleckiEven_adj_inl_true_inr {q : ℕ} (hq : 1 ≤ q) (i : Fin q) (a : ZMod (2 * q)) :
    (waleckiEven hq i).Adj (Sum.inl true) (Sum.inr a) ↔
      (a - zig q (q - 1)).val % q = i.val := by
  change (baseEven hq).Adj (Sum.inl true) (Sum.inr (a - (i.val : ZMod (2 * q)))) ↔ _
  rw [baseEven_adj_inl_true_inr hq, ← spoke_iff_mod hq (a - zig q (q - 1)) i]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

private lemma waleckiEven_adj_inr_inr {q : ℕ} (hq : 1 ≤ q) (i : Fin q) (a b : ZMod (2 * q)) :
    (waleckiEven hq i).Adj (Sum.inr a) (Sum.inr b) ↔
      a ≠ b ∧ (a + b).val / 2 = i.val ∧ b ≠ a + (q : ZMod (2 * q)) := by
  change (baseEven hq).Adj
    (Sum.inr (a - (i.val : ZMod (2 * q)))) (Sum.inr (b - (i.val : ZMod (2 * q)))) ↔ _
  rw [baseEven_adj_inr_inr hq, ← sum_pair_iff_div hq (a + b) i]
  constructor
  · rintro ⟨hne, hsum, hndiam⟩
    refine ⟨fun h => hne (by rw [h]), ?_, fun h => hndiam (by rw [h]; ring)⟩
    rcases hsum with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro ⟨hne, hsum, hndiam⟩
    refine ⟨fun h => hne (by linear_combination h), ?_, fun h => hndiam (by linear_combination h)⟩
    rcases hsum with h | h
    · left; linear_combination h
    · right; linear_combination h

private lemma walecki_even_decomp {q : ℕ} (hq : 1 ≤ q) :
    (∀ x, ((matchingEven hq).neighborSet x).ncard = 1) ∧
    (∀ i : Fin q, Nonempty (cycleZMod (2 * q + 2) ≃g waleckiEven hq i)) ∧
    Pairwise (fun i j : Fin q => Disjoint (waleckiEven hq i) (waleckiEven hq j)) ∧
    (∀ i : Fin q, Disjoint (waleckiEven hq i) (matchingEven hq)) ∧
    (⨆ i : Fin q, waleckiEven hq i) ⊔ matchingEven hq = ⊤ := by
  have _ : NeZero (2 * q) := ⟨by omega⟩
  refine ⟨matchingEven_ncard hq, ?_, ?_, ?_, ?_⟩
  · intro i
    let e := (cycEvenEquiv hq).trans (rotEven q (i.val : ZMod (2 * q)))
    exact ⟨{ toEquiv := e
             map_rel_iff' := by
               intro x y
               change (cycleZMod (2 * q + 2)).Adj
                 ((cycEvenEquiv hq).symm ((rotEven q _).symm (e x)))
                 ((cycEvenEquiv hq).symm ((rotEven q _).symm (e y))) ↔ _
               simp [e] }⟩
  · intro i j hij
    apply disjoint_of_not_adj
    intro x y h1 h2
    cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ => exact waleckiEven_adj_inl_inl hq i b₁ b₂ h1
      | inr a =>
        cases b₁
        · rw [waleckiEven_adj_inl_false_inr hq] at h1 h2
          exact hij (Fin.ext (h1.symm.trans h2))
        · rw [waleckiEven_adj_inl_true_inr hq] at h1 h2
          exact hij (Fin.ext (h1.symm.trans h2))
    | inr a =>
      cases y with
      | inl b₂ =>
        have h1' := h1.symm
        have h2' := h2.symm
        cases b₂
        · rw [waleckiEven_adj_inl_false_inr hq] at h1' h2'
          exact hij (Fin.ext (h1'.symm.trans h2'))
        · rw [waleckiEven_adj_inl_true_inr hq] at h1' h2'
          exact hij (Fin.ext (h1'.symm.trans h2'))
      | inr b =>
        rw [waleckiEven_adj_inr_inr hq] at h1 h2
        exact hij (Fin.ext (h1.2.1.symm.trans h2.2.1))
  · intro i
    apply disjoint_of_not_adj
    intro x y h1 h2
    cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ => exact waleckiEven_adj_inl_inl hq i b₁ b₂ h1
      | inr a => exact (show False from h2)
    | inr a =>
      cases y with
      | inl b₂ => exact (show False from h2)
      | inr b =>
        rw [waleckiEven_adj_inr_inr hq] at h1
        exact h1.2.2 h2
  · apply iSup_sup_eq_top
    intro x y hxy
    cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ =>
        right
        change b₁ ≠ b₂
        exact fun h => hxy (by rw [h])
      | inr a =>
        left
        cases b₁
        · refine ⟨⟨a.val % q, Nat.mod_lt _ (by omega)⟩, ?_⟩
          rw [waleckiEven_adj_inl_false_inr hq]
        · refine ⟨⟨(a - zig q (q - 1)).val % q, Nat.mod_lt _ (by omega)⟩, ?_⟩
          rw [waleckiEven_adj_inl_true_inr hq]
    | inr a =>
      cases y with
      | inl b₂ =>
        left
        cases b₂
        · refine ⟨⟨a.val % q, Nat.mod_lt _ (by omega)⟩, ?_⟩
          rw [SimpleGraph.adj_comm, waleckiEven_adj_inl_false_inr hq]
        · refine ⟨⟨(a - zig q (q - 1)).val % q, Nat.mod_lt _ (by omega)⟩, ?_⟩
          rw [SimpleGraph.adj_comm, waleckiEven_adj_inl_true_inr hq]
      | inr b =>
        by_cases hdiam : b = a + (q : ZMod (2 * q))
        · right
          exact hdiam
        · left
          have hab : a ≠ b := fun h => hxy (by rw [h])
          have hlt : (a + b).val / 2 < q := by
            have := ZMod.val_lt (a + b)
            omega
          refine ⟨⟨(a + b).val / 2, hlt⟩, ?_⟩
          rw [waleckiEven_adj_inr_inr hq]
          exact ⟨hab, rfl, hdiam⟩

/-! ### Section 6: Assembly for all `v ≥ 3` -/

private lemma walecki_theorem (v : ℕ) (F : SimpleGraph (Fin v)) (hv : 3 ≤ v)
    (hreg : ∀ x, (F.neighborSet x).ncard = 2) (hconn : F.Connected) :
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤ := by
  by_cases hodd : v % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, v = 2 * m + 1 := ⟨v / 2, by omega⟩
    have hm : 1 ≤ m := by omega
    have hF : Nonempty (F ≃g cycleZMod (2 * m + 1)) := exists_iso_cycleZMod hv F hreg hconn
    have _ : NeZero (2 * m) := ⟨by omega⟩
    let e : Option (ZMod (2 * m)) ≃ Fin (2 * m + 1) :=
      Fintype.equivFinOfCardEq (by simp)
    obtain ⟨hiso, hdisjH, hcover⟩ := walecki_odd_decomp hm
    exact transport_decomposition F hF e ⊥ m (waleckiOdd hm)
      (fun _ => rfl)
      (fun hev => by omega)
      hiso hdisjH (fun _ => disjoint_bot_right) hcover
  · obtain ⟨q, rfl⟩ : ∃ q, v = 2 * q + 2 := ⟨v / 2 - 1, by omega⟩
    have hq : 1 ≤ q := by omega
    have hF : Nonempty (F ≃g cycleZMod (2 * q + 2)) := exists_iso_cycleZMod hv F hreg hconn
    have _ : NeZero (2 * q) := ⟨by omega⟩
    let e : Bool ⊕ ZMod (2 * q) ≃ Fin (2 * q + 2) :=
      Fintype.equivFinOfCardEq (by simp; omega)
    obtain ⟨hdegM, hiso, hdisjH, hdisjM, hcover⟩ := walecki_even_decomp hq
    exact transport_decomposition F hF e (matchingEven hq) q (waleckiEven hq)
      (fun hmod => by omega)
      (fun _ => hdegM)
      hiso hdisjH hdisjM hcover

end OMA.Proof_arxiv_2306_12713_R1_H1

theorem OMA.solution : OMA.R_arxiv_2306_12713_R1.H1 :=
  OMA.Proof_arxiv_2306_12713_R1_H1.walecki_theorem
