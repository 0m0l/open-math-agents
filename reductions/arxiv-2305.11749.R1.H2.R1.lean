import OMAReductions.R_arxiv_2305_11749_R1

-- Credit: @dynamicwebpaige
-- Sub-reduction of H2: proves finite hypergraph Ramsey, exact reversal symmetry,
-- AM-GM forward/backward squared-degree dichotomy, and 4-uniform Ramsey upgrade
-- to supersaturated forward K_4^(3)- configurations.

namespace OMA.R_arxiv_2305_11749_R1_H2_R1

open OMA.S_arxiv_2305_11749

/-!
### Section 1: Finite hypergraph Ramsey theorem (arbitrary uniformity k)
-/

lemma ramsey_fin_sub_card {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < a)).card = a := by
  have hbij : Finset.univ.filter (fun x : Fin n => x.val < a) =
      Finset.univ.map ⟨fun i : Fin a => ⟨i.val, lt_of_lt_of_le i.isLt ha⟩,
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma map_preimage_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {U : Finset α} {s : Finset β} (hs : s ⊆ U.map f) :
    ∃ s' : Finset α, s' ⊆ U ∧ s'.card = s.card ∧ s'.map f = s := by
  let s' : Finset α := U.filter (fun x => f x ∈ s)
  have hsub : s' ⊆ U := Finset.filter_subset _ _
  have hmap : s'.map f = s := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, s']
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
      exact hfx
    · intro hy
      rcases Finset.mem_map.mp (hs hy) with ⟨x, hxU, rfl⟩
      exact ⟨x, ⟨hxU, hy⟩, rfl⟩
  refine ⟨s', hsub, ?_, hmap⟩
  rw [← Finset.card_map f, hmap]

theorem ramsey_hypergraph :
    ∀ (k a b : ℕ), ∃ N : ℕ, ∀ c : Finset (Fin N) → Bool,
      (∃ S : Finset (Fin N), S.card = a ∧ ∀ s ⊆ S, s.card = k → c s = true) ∨
      (∃ S : Finset (Fin N), S.card = b ∧ ∀ s ⊆ S, s.card = k → c s = false) := by
  intro k
  induction k with
  | zero =>
    intro a b
    refine ⟨max a b, fun c => ?_⟩
    cases hc : c ∅
    · right
      refine ⟨Finset.univ.filter (fun x : Fin (max a b) => x.val < b),
        ramsey_fin_sub_card (le_max_right a b), ?_⟩
      intro s _ hs
      rw [Finset.card_eq_zero.mp hs, hc]
    · left
      refine ⟨Finset.univ.filter (fun x : Fin (max a b) => x.val < a),
        ramsey_fin_sub_card (le_max_left a b), ?_⟩
      intro s _ hs
      rw [Finset.card_eq_zero.mp hs, hc]
  | succ k ihk =>
    intro a b
    suffices h : ∀ m a b : ℕ, a + b = m →
        ∃ N : ℕ, ∀ c : Finset (Fin N) → Bool,
          (∃ S : Finset (Fin N), S.card = a ∧ ∀ s ⊆ S, s.card = k + 1 → c s = true) ∨
          (∃ S : Finset (Fin N), S.card = b ∧ ∀ s ⊆ S, s.card = k + 1 → c s = false) by
      exact h (a + b) a b rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro a b hab
      by_cases ha : a < k + 1
      · refine ⟨a, fun c => Or.inl ⟨Finset.univ, by simp, ?_⟩⟩
        intro s _ hs
        have hle : s.card ≤ a := by simpa using Finset.card_le_univ s
        omega
      by_cases hb : b < k + 1
      · refine ⟨b, fun c => Or.inr ⟨Finset.univ, by simp, ?_⟩⟩
        intro s _ hs
        have hle : s.card ≤ b := by simpa using Finset.card_le_univ s
        omega
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      obtain ⟨N₁, hN₁⟩ := ihm (a - 1 + b) (by omega) (a - 1) b rfl
      obtain ⟨N₂, hN₂⟩ := ihm (a + (b - 1)) (by omega) a (b - 1) rfl
      obtain ⟨M, hM⟩ := ihk N₁ N₂
      refine ⟨M + 1, fun c => ?_⟩
      let succE : Fin M ↪ Fin (M + 1) := ⟨Fin.succ, Fin.succ_injective M⟩
      let c' : Finset (Fin M) → Bool := fun s => c (insert 0 (s.map succE))
      rcases hM c' with ⟨T, hTcard, hTmono⟩ | ⟨T, hTcard, hTmono⟩
      · let o : Fin N₁ ≃o T := T.orderIsoOfFin hTcard
        let f : Fin N₁ ↪ Fin M := ⟨fun i => (o i).val,
          fun i j h => o.injective (Subtype.ext h)⟩
        let g : Fin N₁ ↪ Fin (M + 1) := f.trans succE
        have hg_ne0 : ∀ x : Fin N₁, g x ≠ 0 := fun x => Fin.succ_ne_zero _
        let cT : Finset (Fin N₁) → Bool := fun s => c (s.map g)
        rcases hN₁ cT with ⟨U, hUcard, hUmono⟩ | ⟨U, hUcard, hUmono⟩
        · left
          refine ⟨insert 0 (U.map g), ?_, ?_⟩
          · have hnot0 : (0 : Fin (M + 1)) ∉ U.map g := by
              simp only [Finset.mem_map]
              rintro ⟨x, _, hx⟩
              exact hg_ne0 x hx
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, hUcard]
            omega
          · intro s hs hscard
            by_cases h0 : (0 : Fin (M + 1)) ∈ s
            · have hs_erase : s.erase 0 ⊆ U.map g := by
                intro y hy
                have hne : y ≠ 0 := Finset.ne_of_mem_erase hy
                have hmem := hs (Finset.mem_of_mem_erase hy)
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · exact False.elim (hne rfl)
                · exact hmem'
              have hs_subT : s.erase 0 ⊆ T.map succE := by
                intro y hy
                rcases Finset.mem_map.mp (hs_erase hy) with ⟨x, _, rfl⟩
                exact Finset.mem_map.mpr ⟨f x, (o x).2, rfl⟩
              obtain ⟨s', hs'T, hs'card, hs'map⟩ := map_preimage_subset succE hs_subT
              have hcard_k : s'.card = k := by
                have he := Finset.card_erase_of_mem h0
                omega
              have hs_eq : s = insert 0 (s'.map succE) := by
                rw [hs'map, Finset.insert_erase h0]
              rw [hs_eq]
              exact hTmono s' hs'T hcard_k
            · have hs_sub : s ⊆ U.map g := by
                intro y hy
                rcases Finset.mem_insert.mp (hs hy) with rfl | hy'
                · exact False.elim (h0 hy)
                · exact hy'
              obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs_sub
              rw [← hs'map]
              exact hUmono s' hs'U (by omega)
        · right
          refine ⟨U.map g, by rw [Finset.card_map, hUcard], ?_⟩
          intro s hs hscard
          obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs
          rw [← hs'map]
          exact hUmono s' hs'U (by omega)
      · let o : Fin N₂ ≃o T := T.orderIsoOfFin hTcard
        let f : Fin N₂ ↪ Fin M := ⟨fun i => (o i).val,
          fun i j h => o.injective (Subtype.ext h)⟩
        let g : Fin N₂ ↪ Fin (M + 1) := f.trans succE
        have hg_ne0 : ∀ x : Fin N₂, g x ≠ 0 := fun x => Fin.succ_ne_zero _
        let cT : Finset (Fin N₂) → Bool := fun s => c (s.map g)
        rcases hN₂ cT with ⟨U, hUcard, hUmono⟩ | ⟨U, hUcard, hUmono⟩
        · left
          refine ⟨U.map g, by rw [Finset.card_map, hUcard], ?_⟩
          intro s hs hscard
          obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs
          rw [← hs'map]
          exact hUmono s' hs'U (by omega)
        · right
          refine ⟨insert 0 (U.map g), ?_, ?_⟩
          · have hnot0 : (0 : Fin (M + 1)) ∉ U.map g := by
              simp only [Finset.mem_map]
              rintro ⟨x, _, hx⟩
              exact hg_ne0 x hx
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, hUcard]
            omega
          · intro s hs hscard
            by_cases h0 : (0 : Fin (M + 1)) ∈ s
            · have hs_erase : s.erase 0 ⊆ U.map g := by
                intro y hy
                have hne : y ≠ 0 := Finset.ne_of_mem_erase hy
                have hmem := hs (Finset.mem_of_mem_erase hy)
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · exact False.elim (hne rfl)
                · exact hmem'
              have hs_subT : s.erase 0 ⊆ T.map succE := by
                intro y hy
                rcases Finset.mem_map.mp (hs_erase hy) with ⟨x, _, rfl⟩
                exact Finset.mem_map.mpr ⟨f x, (o x).2, rfl⟩
              obtain ⟨s', hs'T, hs'card, hs'map⟩ := map_preimage_subset succE hs_subT
              have hcard_k : s'.card = k := by
                have he := Finset.card_erase_of_mem h0
                omega
              have hs_eq : s = insert 0 (s'.map succE) := by
                rw [hs'map, Finset.insert_erase h0]
              rw [hs_eq]
              exact hTmono s' hs'T hcard_k
            · have hs_sub : s ⊆ U.map g := by
                intro y hy
                rcases Finset.mem_insert.mp (hs hy) with rfl | hy'
                · exact False.elim (h0 hy)
                · exact hy'
              obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs_sub
              rw [← hs'map]
              exact hUmono s' hs'U (by omega)

lemma card_triple_fin {n : ℕ} {i j k : Fin n} (h1 : i < j) (h2 : j < k) :
    ({i, j, k} : Finset (Fin n)).card = 3 := by
  have hij : i ≠ j := ne_of_lt h1
  have hik : i ≠ k := ne_of_lt (lt_trans h1 h2)
  have hjk : j ≠ k := ne_of_lt h2
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]),
      Finset.card_singleton]

lemma card_quad_fin {n : ℕ} {i j k l : Fin n} (h1 : i < j) (h2 : j < k) (h3 : k < l) :
    ({i, j, k, l} : Finset (Fin n)).card = 4 := by
  have hij : i ≠ j := ne_of_lt h1
  have hik : i ≠ k := ne_of_lt (lt_trans h1 h2)
  have hil : i ≠ l := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
  have hjk : j ≠ k := ne_of_lt h2
  have hjl : j ≠ l := ne_of_lt (lt_trans h2 h3)
  have hkl : k ≠ l := ne_of_lt h3
  rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
      Finset.card_insert_of_notMem (by simp [hjk, hjl]),
      Finset.card_insert_of_notMem (by simp [hkl]),
      Finset.card_singleton]

lemma sorted_triple_eq {n : ℕ} {a b c x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (heq : ({a, b, c} : Finset (Fin n)) = {x, y, z}) :
    a = x ∧ b = y ∧ c = z := by
  have ha : a ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hx : x ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ by simp
  have hz : z ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hx hz
  have hac : a < c := lt_trans hab hbc
  have hxz : x < z := lt_trans hxy hyz
  have hax : a = x := le_antisymm
    (by
      rcases hx with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab
      · exact le_of_lt hac)
    (by
      rcases ha with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hxy
      · exact le_of_lt hxz)
  have hcz : c = z := le_antisymm
    (by
      rcases hc with rfl | rfl | rfl
      · exact le_of_lt hxz
      · exact le_of_lt hyz
      · exact le_rfl)
    (by
      rcases hz with rfl | rfl | rfl
      · exact le_of_lt hac
      · exact le_of_lt hbc
      · exact le_rfl)
  have hby : b = y := by
    rcases hb with rfl | rfl | rfl
    · exfalso; rw [hax] at hab; exact lt_irrefl _ hab
    · rfl
    · exfalso; rw [hcz] at hbc; exact lt_irrefl _ hbc
  exact ⟨hax, hby, hcz⟩

lemma sorted_quad_eq {n : ℕ} {a b c d w x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hwx : w < x) (hxy : x < y) (hyz : y < z)
    (heq : ({a, b, c, d} : Finset (Fin n)) = {w, x, y, z}) :
    a = w ∧ b = x ∧ c = y ∧ d = z := by
  have ha : a ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hb : b ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hc : c ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hd : d ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hw : w ∈ ({a, b, c, d} : Finset (Fin n)) := heq.symm ▸ by simp
  have hx : x ∈ ({a, b, c, d} : Finset (Fin n)) := heq.symm ▸ by simp
  have hz : z ∈ ({a, b, c, d} : Finset (Fin n)) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd hw hx hz
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have hwy : w < y := lt_trans hwx hxy
  have hwz : w < z := lt_trans hwy hyz
  have hxz : x < z := lt_trans hxy hyz
  have haw : a = w := le_antisymm
    (by
      rcases hw with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab
      · exact le_of_lt hac
      · exact le_of_lt had)
    (by
      rcases ha with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hwx
      · exact le_of_lt hwy
      · exact le_of_lt hwz)
  have hdz : d = z := le_antisymm
    (by
      rcases hd with rfl | rfl | rfl | rfl
      · exact le_of_lt hwz
      · exact le_of_lt hxz
      · exact le_of_lt hyz
      · exact le_rfl)
    (by
      rcases hz with rfl | rfl | rfl | rfl
      · exact le_of_lt had
      · exact le_of_lt hbd
      · exact le_of_lt hcd
      · exact le_rfl)
  have hbx : b = x := le_antisymm
    (by rcases hx with rfl | rfl | rfl | rfl
        · exfalso; rw [haw] at hwx; exact lt_irrefl _ hwx
        · exact le_rfl
        · exact le_of_lt hbc
        · exfalso; rw [hdz] at hxz; exact lt_irrefl _ hxz)
    (by rcases hb with rfl | rfl | rfl | rfl
        · exfalso; rw [haw] at hab; exact lt_irrefl _ hab
        · exact le_rfl
        · exact le_of_lt hxy
        · exact le_of_lt hxz)
  have hcy : c = y := by
    rcases hc with rfl | rfl | rfl | rfl
    · exfalso; rw [haw] at hac; exact lt_irrefl _ hac
    · exfalso; rw [hbx] at hbc; exact lt_irrefl _ hbc
    · rfl
    · exfalso; rw [hdz] at hcd; exact lt_irrefl _ hcd
  exact ⟨haw, hbx, hcy, hdz⟩

lemma ramsey_ordered_triples (a b : ℕ) :
    ∃ N : ℕ, ∀ P : Fin N → Fin N → Fin N → Prop,
      (∃ φ : Fin a → Fin N, StrictMono φ ∧
        ∀ i j k : Fin a, i < j → j < k → P (φ i) (φ j) (φ k)) ∨
      (∃ φ : Fin b → Fin N, StrictMono φ ∧
        ∀ i j k : Fin b, i < j → j < k → ¬ P (φ i) (φ j) (φ k)) := by
  obtain ⟨N, hN⟩ := ramsey_hypergraph 3 a b
  refine ⟨N, fun P => ?_⟩
  classical
  let c : Finset (Fin N) → Bool := fun s =>
    if hs : s.card = 3 then
      let o : Fin 3 ≃o s := s.orderIsoOfFin hs
      decide (P (o 0).val (o 1).val (o 2).val)
    else false
  have hc_eval : ∀ x y z : Fin N, x < y → y < z →
      c {x, y, z} = decide (P x y z) := by
    intro x y z hxy hyz
    have hcard : ({x, y, z} : Finset (Fin N)).card = 3 := card_triple_fin hxy hyz
    dsimp only [c]
    rw [dif_pos hcard]
    let o := ({x, y, z} : Finset (Fin N)).orderIsoOfFin hcard
    have h01 : (o 0).val < (o 1).val := o.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : (o 1).val < (o 2).val := o.strictMono (by decide : (1 : Fin 3) < 2)
    have hset : ({(o 0).val, (o 1).val, (o 2).val} : Finset (Fin N)) = {x, y, z} := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (o 0).2
        · exact (o 1).2
        · exact (o 2).2
      · rw [hcard, card_triple_fin h01 h12]
    obtain ⟨h0eq, h1eq, h2eq⟩ := sorted_triple_eq h01 h12 hxy hyz hset
    change decide (P (o 0).val (o 1).val (o 2).val) = decide (P x y z)
    rw [h0eq, h1eq, h2eq]
  rcases hN c with ⟨S, hScard, hSmono⟩ | ⟨S, hScard, hSmono⟩
  · left
    let o : Fin a ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k hij hjk
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have hsub : ({(o i).val, (o j).val, (o k).val} : Finset (Fin N)) ⊆ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
    have ht := hSmono _ hsub (card_triple_fin h1 h2)
    rw [hc_eval _ _ _ h1 h2] at ht
    exact of_decide_eq_true ht
  · right
    let o : Fin b ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k hij hjk
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have hsub : ({(o i).val, (o j).val, (o k).val} : Finset (Fin N)) ⊆ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
    have hf := hSmono _ hsub (card_triple_fin h1 h2)
    rw [hc_eval _ _ _ h1 h2] at hf
    exact of_decide_eq_false hf

lemma ramsey_ordered_quads (a b : ℕ) :
    ∃ N : ℕ, ∀ P : Fin N → Fin N → Fin N → Fin N → Prop,
      (∃ φ : Fin a → Fin N, StrictMono φ ∧
        ∀ i j k l : Fin a, i < j → j < k → k < l → P (φ i) (φ j) (φ k) (φ l)) ∨
      (∃ φ : Fin b → Fin N, StrictMono φ ∧
        ∀ i j k l : Fin b, i < j → j < k → k < l → ¬ P (φ i) (φ j) (φ k) (φ l)) := by
  obtain ⟨N, hN⟩ := ramsey_hypergraph 4 a b
  refine ⟨N, fun P => ?_⟩
  classical
  let c : Finset (Fin N) → Bool := fun s =>
    if hs : s.card = 4 then
      let o : Fin 4 ≃o s := s.orderIsoOfFin hs
      decide (P (o 0).val (o 1).val (o 2).val (o 3).val)
    else false
  have hc_eval : ∀ w x y z : Fin N, w < x → x < y → y < z →
      c {w, x, y, z} = decide (P w x y z) := by
    intro w x y z hwx hxy hyz
    have hcard : ({w, x, y, z} : Finset (Fin N)).card = 4 := card_quad_fin hwx hxy hyz
    dsimp only [c]
    rw [dif_pos hcard]
    let o := ({w, x, y, z} : Finset (Fin N)).orderIsoOfFin hcard
    have h01 : (o 0).val < (o 1).val := o.strictMono (by decide : (0 : Fin 4) < 1)
    have h12 : (o 1).val < (o 2).val := o.strictMono (by decide : (1 : Fin 4) < 2)
    have h23 : (o 2).val < (o 3).val := o.strictMono (by decide : (2 : Fin 4) < 3)
    have hset : ({(o 0).val, (o 1).val, (o 2).val, (o 3).val} : Finset (Fin N)) = {w, x, y, z} := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact (o 0).2
        · exact (o 1).2
        · exact (o 2).2
        · exact (o 3).2
      · rw [hcard, card_quad_fin h01 h12 h23]
    obtain ⟨h0eq, h1eq, h2eq, h3eq⟩ := sorted_quad_eq h01 h12 h23 hwx hxy hyz hset
    change decide (P (o 0).val (o 1).val (o 2).val (o 3).val) = decide (P w x y z)
    rw [h0eq, h1eq, h2eq, h3eq]
  rcases hN c with ⟨S, hScard, hSmono⟩ | ⟨S, hScard, hSmono⟩
  · left
    let o : Fin a ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k l hij hjk hkl
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have h3 : (o k).val < (o l).val := o.strictMono hkl
    have hsub : ({(o i).val, (o j).val, (o k).val, (o l).val} : Finset (Fin N)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
      · exact (o l).2
    have ht := hSmono _ hsub (card_quad_fin h1 h2 h3)
    rw [hc_eval _ _ _ _ h1 h2 h3] at ht
    exact of_decide_eq_true ht
  · right
    let o : Fin b ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k l hij hjk hkl
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have h3 : (o k).val < (o l).val := o.strictMono hkl
    have hsub : ({(o i).val, (o j).val, (o k).val, (o l).val} : Finset (Fin N)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
      · exact (o l).2
    have hf := hSmono _ hsub (card_quad_fin h1 h2 h3)
    rw [hc_eval _ _ _ _ h1 h2 h3] at hf
    exact of_decide_eq_false hf

/-!
### Section 2: Reversal symmetry and AM-GM forward/backward dichotomy
-/

lemma embed_of_sub_embed {m M N t : ℕ} {F : Edges m}
    {A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t)}
    {ψ : Fin M → Fin N} (hψ : StrictMono ψ)
    (hemb : ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin M) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c i j, c j k, c i k) ∈ A (ψ (φ i)) (ψ (φ j)) (ψ (φ k))) :
    ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k) := by
  rcases hemb with ⟨e, φ, c, hφ, hmem⟩
  exact ⟨e, fun i => ψ (φ i), c, hψ.comp hφ, hmem⟩

lemma embed_of_rev_embed {m M N t : ℕ} {F : Edges m}
    {A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t)}
    {ψ : Fin M → Fin N} (hψ : StrictMono ψ)
    (hemb : ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin M) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c j k, c i j, c i k) ∈ A (ψ (φ k).rev) (ψ (φ j).rev) (ψ (φ i).rev)) :
    ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k) := by
  rcases hemb with ⟨e, φ, c, hφ, hmem⟩
  let e' : Fin m ≃ Fin m := Fin.revPerm.trans e
  let φ' : Fin m → Fin N := fun i => ψ (φ i.rev).rev
  let c' : Fin m → Fin m → Fin t := fun i j => c j.rev i.rev
  have hφ' : StrictMono φ' := by
    intro i j hij
    apply hψ
    exact Fin.rev_lt_rev.mpr (hφ (Fin.rev_lt_rev.mpr hij))
  refine ⟨e', φ', c', hφ', ?_⟩
  intro i j k hij hjk hF
  have hk'j' : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
  have hj'i' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hF' : ({e k.rev, e j.rev, e i.rev} : Finset (Fin m)) ∈ F := by
    have hset : ({e k.rev, e j.rev, e i.rev} : Finset (Fin m)) = {e' i, e' j, e' k} := by
      ext x
      simp only [e', Equiv.trans_apply, Fin.revPerm_apply, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    exact hF
  have h := hmem k.rev j.rev i.rev hk'j' hj'i' hF'
  simpa [φ', c'] using h

lemma triple_amgm_dichotomy {t : ℕ}
    (S : Finset (Fin t × Fin t × Fin t)) {d η : ℝ} (hη : 0 < η)
    (hS : (d + 2 * η) * (t : ℝ) ^ 3 ≤ (S.card : ℝ)) :
    d * (t : ℝ) ^ 3 ≤
      ∑ γ : Fin t, (((Finset.univ.filter (fun α : Fin t =>
        η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ S)).card : ℝ))).card : ℝ) ^ 2) ∨
    d * (t : ℝ) ^ 3 ≤
      ∑ γ : Fin t, (((Finset.univ.filter (fun β : Fin t =>
        η * (t : ℝ) ≤ ((Finset.univ.filter (fun α : Fin t => (α, β, γ) ∈ S)).card : ℝ))).card : ℝ) ^ 2) := by
  let P1 : Fin t → Finset (Fin t) := fun γ =>
    Finset.univ.filter (fun α : Fin t =>
      η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ S)).card : ℝ))
  let P2 : Fin t → Finset (Fin t) := fun γ =>
    Finset.univ.filter (fun β : Fin t =>
      η * (t : ℝ) ≤ ((Finset.univ.filter (fun α : Fin t => (α, β, γ) ∈ S)).card : ℝ))
  have hslice : ∀ γ : Fin t,
      (((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => (p.1, p.2, γ) ∈ S)).card : ℝ) ≤
      ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) + 2 * η * (t : ℝ) ^ 2 := by
    intro γ
    let E := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => (p.1, p.2, γ) ∈ S)
    let E0 := E.filter (fun p => p.1 ∈ P1 γ ∧ p.2 ∈ P2 γ)
    let E1 := E.filter (fun p => p.1 ∉ P1 γ)
    let E2 := E.filter (fun p => p.2 ∉ P2 γ)
    have hcov : E ⊆ E0 ∪ (E1 ∪ E2) := by
      intro p hp
      simp only [Finset.mem_union, E0, E1, E2, Finset.mem_filter]
      by_cases h1 : p.1 ∈ P1 γ
      · by_cases h2 : p.2 ∈ P2 γ
        · exact Or.inl ⟨hp, h1, h2⟩
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
      · exact Or.inr (Or.inl ⟨hp, h1⟩)
    have hEcard : E.card ≤ E0.card + E1.card + E2.card := by
      calc E.card ≤ (E0 ∪ (E1 ∪ E2)).card := Finset.card_le_card hcov
        _ ≤ E0.card + (E1 ∪ E2).card := Finset.card_union_le _ _
        _ ≤ E0.card + (E1.card + E2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = E0.card + E1.card + E2.card := by omega
    have hE0 : E0.card ≤ (P1 γ).card * (P2 γ).card := by
      have hsub : E0 ⊆ P1 γ ×ˢ P2 γ := by
        intro p hp
        simp only [E0, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact hp.2
      calc E0.card ≤ (P1 γ ×ˢ P2 γ).card := Finset.card_le_card hsub
        _ = (P1 γ).card * (P2 γ).card := Finset.card_product _ _
    have hE1 : (E1.card : ℝ) ≤ η * (t : ℝ) ^ 2 := by
      have hfib : E1.card = ∑ α ∈ Finset.univ.filter (fun α : Fin t => α ∉ P1 γ),
          (Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ S)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (fun α : Fin t => α ∉ P1 γ)) (g := Prod.fst)]
        · apply Finset.sum_congr rfl
          intro α hα
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
          rw [← Finset.card_eq_sum_ones]
          apply Finset.card_bij (fun p _ => p.2)
          · intro p hp
            simp only [E1, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
            rw [← hp.2]
            exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
          · intro β hβ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
            refine ⟨(α, β), ?_, rfl⟩
            simp [E1, E, hβ, hα]
        · intro p hp
          simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2
      rw [hfib, Nat.cast_sum]
      calc ∑ α ∈ Finset.univ.filter (fun α : Fin t => α ∉ P1 γ),
              ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ S)).card : ℝ)
          ≤ ∑ _α ∈ Finset.univ.filter (fun α : Fin t => α ∉ P1 γ), η * (t : ℝ) := by
            apply Finset.sum_le_sum
            intro α hα
            simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hα
            exact le_of_lt hα
        _ = ((Finset.univ.filter (fun α : Fin t => α ∉ P1 γ)).card : ℝ) * (η * (t : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (t : ℝ) * (η * (t : ℝ)) := by
            have hle : ((Finset.univ.filter (fun α : Fin t => α ∉ P1 γ)).card : ℝ) ≤ (t : ℝ) := by
              have h1 : (Finset.univ.filter (fun α : Fin t => α ∉ P1 γ)).card ≤ Fintype.card (Fin t) :=
                Finset.card_le_univ _
              simpa using (Nat.cast_le (α := ℝ)).mpr h1
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg hη.le (Nat.cast_nonneg t))
        _ = η * (t : ℝ) ^ 2 := by ring
    have hE2 : (E2.card : ℝ) ≤ η * (t : ℝ) ^ 2 := by
      have hfib : E2.card = ∑ β ∈ Finset.univ.filter (fun β : Fin t => β ∉ P2 γ),
          (Finset.univ.filter (fun α : Fin t => (α, β, γ) ∈ S)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (fun β : Fin t => β ∉ P2 γ)) (g := Prod.snd)]
        · apply Finset.sum_congr rfl
          intro β hβ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
          rw [← Finset.card_eq_sum_ones]
          apply Finset.card_bij (fun p _ => p.1)
          · intro p hp
            simp only [E2, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
            rw [← hp.2]
            exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
          · intro α hα
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
            refine ⟨(α, β), ?_, rfl⟩
            simp [E2, E, hα, hβ]
        · intro p hp
          simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2
      rw [hfib, Nat.cast_sum]
      calc ∑ β ∈ Finset.univ.filter (fun β : Fin t => β ∉ P2 γ),
              ((Finset.univ.filter (fun α : Fin t => (α, β, γ) ∈ S)).card : ℝ)
          ≤ ∑ _β ∈ Finset.univ.filter (fun β : Fin t => β ∉ P2 γ), η * (t : ℝ) := by
            apply Finset.sum_le_sum
            intro β hβ
            simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hβ
            exact le_of_lt hβ
        _ = ((Finset.univ.filter (fun β : Fin t => β ∉ P2 γ)).card : ℝ) * (η * (t : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (t : ℝ) * (η * (t : ℝ)) := by
            have hle : ((Finset.univ.filter (fun β : Fin t => β ∉ P2 γ)).card : ℝ) ≤ (t : ℝ) := by
              have h1 : (Finset.univ.filter (fun β : Fin t => β ∉ P2 γ)).card ≤ Fintype.card (Fin t) :=
                Finset.card_le_univ _
              simpa using (Nat.cast_le (α := ℝ)).mpr h1
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg hη.le (Nat.cast_nonneg t))
        _ = η * (t : ℝ) ^ 2 := by ring
    have hE0r : (E0.card : ℝ) ≤ ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) := by
      exact_mod_cast hE0
    have hEcardr : (E.card : ℝ) ≤ (E0.card : ℝ) + (E1.card : ℝ) + (E2.card : ℝ) := by
      exact_mod_cast hEcard
    linarith
  have hSsum : S.card = ∑ γ : Fin t,
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => (p.1, p.2, γ) ∈ S)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun p : Fin t × Fin t × Fin t => p.2.2)]
    · apply Finset.sum_congr rfl
      intro γ _
      rw [← Finset.card_eq_sum_ones]
      apply Finset.card_bij (fun p _ => (p.1, p.2.1))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        rcases p with ⟨α, β, γ'⟩
        dsimp only at hp ⊢
        rw [← hp.2]
        exact hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        rcases p₁ with ⟨α₁, β₁, γ₁⟩
        rcases p₂ with ⟨α₂, β₂, γ₂⟩
        dsimp only at hp₁ hp₂ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rw [h1, h2, hp₁.2, hp₂.2]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        refine ⟨(p.1, p.2, γ), ?_, rfl⟩
        simp [hp]
    · intro _ _; exact Finset.mem_univ _
  have hprod : d * (t : ℝ) ^ 3 ≤ ∑ γ : Fin t, ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) := by
    have hsum_le : (S.card : ℝ) ≤
        ∑ γ : Fin t, (((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) + 2 * η * (t : ℝ) ^ 2) := by
      rw [hSsum, Nat.cast_sum]
      exact Finset.sum_le_sum (fun γ _ => hslice γ)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith
  have hamgm : ∑ γ : Fin t, ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) ≤
      (1 / 2 : ℝ) * (∑ γ : Fin t, ((P1 γ).card : ℝ) ^ 2) +
      (1 / 2 : ℝ) * (∑ γ : Fin t, ((P2 γ).card : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro γ _
    nlinarith [sq_nonneg (((P1 γ).card : ℝ) - ((P2 γ).card : ℝ))]
  by_contra hboth
  push Not at hboth
  linarith

/-!
### Section 3: Sub-reduction hypotheses and 4-uniform Ramsey assembly
-/

/-- Supersaturated multipartite squared-degree Mantel theorem (Reiher-Rodl-Schacht):
    for every eps > 0 there exist M and zeta > 0 such that every M-partite graph
    on parts of size t whose backward squared-degree average exceeds 1 / 4 + eps
    on every pair j < k contains a triple j < k < l with at least zeta * t ^ 3 triangles. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (t : ℕ), 0 < t →
        ∀ G : Fin M → Fin M → Finset (Fin t × Fin t),
          (∀ j k : Fin M, j < k →
            ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
              ∑ v : Fin t, (((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2)) →
          ∃ j k l : Fin M, j < k ∧ k < l ∧
            ζ * (t : ℝ) ^ 3 ≤
              (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
                (fun p : Fin t × Fin t × Fin t =>
                  (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ)

/-- Palette embedding from supersaturated forward K_4^(3)- configurations:
    every triple system fitting the six-color layered palette embeds into every
    sufficiently large reduced 3-graph in which every 4-tuple i < j < k < l
    supports at least theta * t ^ 6 forward K_4^(3)- configurations. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → FitsSixColors F →
    ∀ θ : ℝ, 0 < θ →
      ∃ M : ℕ, ∀ (t : ℕ), 0 < t →
        ∀ A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t),
          (∀ i j k l : Fin M, i < j → j < k → k < l →
            θ * (t : ℝ) ^ 6 ≤
              ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
                (((Finset.univ.filter (fun cy : Fin t => (g, cy, b) ∈ A i j k)).card : ℝ) *
                 ((Finset.univ.filter (fun bl : Fin t => (g, bl, r) ∈ A i j l)).card : ℝ) *
                 ((Finset.univ.filter (fun v : Fin t => (b, v, r) ∈ A i k l)).card : ℝ))) →
          ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin M) (c : Fin m → Fin m → Fin t),
            StrictMono φ ∧
            ∀ i j k : Fin m, i < j → j < k →
              ({e i, e j, e k} : Finset (Fin m)) ∈ F →
              (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k)

lemma dense_k4m_from_forward_sq_deg {M₁ M_target : ℕ} {ε η ζ : ℝ}
    (hη : 0 < η)
    (hM₁ : ∀ (t : ℕ), 0 < t →
      ∀ G : Fin M₁ → Fin M₁ → Finset (Fin t × Fin t),
        (∀ j k : Fin M₁, j < k →
          ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
            ∑ v : Fin t, (((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2)) →
        ∃ j k l : Fin M₁, j < k ∧ k < l ∧
          ζ * (t : ℝ) ^ 3 ≤
            (((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
              (fun p : Fin t × Fin t × Fin t =>
                (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ)) :
    ∃ N : ℕ,
      ∀ (t : ℕ), 0 < t →
        ∀ A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t),
          (∀ i j k : Fin N, i < j → j < k →
            ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
              ∑ γ : Fin t, (((Finset.univ.filter (fun α : Fin t =>
                η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ A i j k)).card : ℝ))).card : ℝ) ^ 2)) →
          ∃ ψ : Fin M_target → Fin N, StrictMono ψ ∧
            ∀ i j k l : Fin M_target, i < j → j < k → k < l →
              (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤
                ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
                  (((Finset.univ.filter (fun cy : Fin t => (g, cy, b) ∈ A (ψ i) (ψ j) (ψ k))).card : ℝ) *
                   ((Finset.univ.filter (fun bl : Fin t => (g, bl, r) ∈ A (ψ i) (ψ j) (ψ l))).card : ℝ) *
                   ((Finset.univ.filter (fun v : Fin t => (b, v, r) ∈ A (ψ i) (ψ k) (ψ l))).card : ℝ)) := by
  obtain ⟨N, hN⟩ := ramsey_ordered_quads M_target (M₁ + 1)
  refine ⟨N, ?_⟩
  intro t ht A hsq
  let K4count : Fin N → Fin N → Fin N → Fin N → ℝ := fun i j k l =>
    ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
      (((Finset.univ.filter (fun cy : Fin t => (g, cy, b) ∈ A i j k)).card : ℝ) *
       ((Finset.univ.filter (fun bl : Fin t => (g, bl, r) ∈ A i j l)).card : ℝ) *
       ((Finset.univ.filter (fun v : Fin t => (b, v, r) ∈ A i k l)).card : ℝ))
  let P : Fin N → Fin N → Fin N → Fin N → Prop := fun i j k l =>
    (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤ K4count i j k l
  rcases hN P with ⟨ψ, hψ, hgood⟩ | ⟨ψ, hψ, hbad⟩
  · exact ⟨ψ, hψ, hgood⟩
  · exfalso
    let x₀ : Fin N := ψ 0
    let G : Fin M₁ → Fin M₁ → Finset (Fin t × Fin t) := fun j k =>
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t =>
        η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (p.1, β, p.2) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ))
    have hG : ∀ j k : Fin M₁, j < k →
        ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
          ∑ v : Fin t, (((Finset.univ.filter (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2) := by
      intro j k hjk
      have h1' : x₀ < ψ j.succ := hψ (Fin.succ_pos j)
      have h2' : ψ j.succ < ψ k.succ := hψ (Fin.succ_lt_succ_iff.mpr hjk)
      have h := hsq x₀ (ψ j.succ) (ψ k.succ) h1' h2'
      refine h.trans_eq ?_
      apply Finset.sum_congr rfl
      intro v _
      have hfeq : Finset.univ.filter (fun α : Fin t =>
            η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, v) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ)) =
          Finset.univ.filter (fun u : Fin t => (u, v) ∈ G j k) := by
        ext u
        simp [G]
      rw [hfeq]
    obtain ⟨j, k, l, hjk, hkl, htri⟩ := hM₁ t ht G hG
    have hnotP := hbad 0 j.succ k.succ l.succ (Fin.succ_pos j)
      (Fin.succ_lt_succ_iff.mpr hjk) (Fin.succ_lt_succ_iff.mpr hkl)
    apply hnotP
    dsimp only [P, K4count]
    let Tris := (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun p : Fin t × Fin t × Fin t =>
        (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)
    have hsum_eq :
        ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
          (((Finset.univ.filter (fun cy : Fin t => (g, cy, b) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
           ((Finset.univ.filter (fun bl : Fin t => (g, bl, r) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
           ((Finset.univ.filter (fun v : Fin t => (b, v, r) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) =
        ∑ p ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) : Finset (Fin t × Fin t × Fin t)),
          (((Finset.univ.filter (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
           ((Finset.univ.filter (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
           ((Finset.univ.filter (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
      simp only [Finset.sum_product]
    change (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤
      ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
        (((Finset.univ.filter (fun cy : Fin t => (g, cy, b) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
         ((Finset.univ.filter (fun bl : Fin t => (g, bl, r) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
         ((Finset.univ.filter (fun v : Fin t => (b, v, r) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ))
    rw [hsum_eq]
    have hge_tris :
        ∑ p ∈ Tris, (η * (t : ℝ)) ^ 3 ≤
        ∑ p ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) : Finset (Fin t × Fin t × Fin t)),
          (((Finset.univ.filter (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
           ((Finset.univ.filter (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
           ((Finset.univ.filter (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
      calc ∑ p ∈ Tris, (η * (t : ℝ)) ^ 3
          ≤ ∑ p ∈ Tris,
              (((Finset.univ.filter (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
               ((Finset.univ.filter (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
               ((Finset.univ.filter (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Tris, G, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
            have hηt : 0 ≤ η * (t : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg t)
            have h12 : (η * (t : ℝ)) * (η * (t : ℝ)) ≤
                ((Finset.univ.filter (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
                ((Finset.univ.filter (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) :=
              mul_le_mul hp.1 hp.2.1 hηt (le_trans hηt hp.1)
            have h123 := mul_le_mul h12 hp.2.2 hηt (mul_nonneg (le_trans hηt hp.1) (le_trans hηt hp.2.1))
            linarith [show (η * (t : ℝ)) ^ 3 = (η * (t : ℝ)) * (η * (t : ℝ)) * (η * (t : ℝ)) by ring]
        _ ≤ ∑ p ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) : Finset (Fin t × Fin t × Fin t)),
              (((Finset.univ.filter (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
               ((Finset.univ.filter (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
               ((Finset.univ.filter (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro p _ _
            positivity
    have hconst : ∑ _p ∈ Tris, (η * (t : ℝ)) ^ 3 = (Tris.card : ℝ) * (η * (t : ℝ)) ^ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hge_tris
    have hmul : (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤ (Tris.card : ℝ) * (η * (t : ℝ)) ^ 3 := by
      have hpow : 0 ≤ (η * (t : ℝ)) ^ 3 := pow_nonneg (mul_nonneg hη.le (Nat.cast_nonneg t)) 3
      have hstep : (ζ * (t : ℝ) ^ 3) * (η * (t : ℝ)) ^ 3 ≤ (Tris.card : ℝ) * (η * (t : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right htri hpow
      linarith [show (ζ * (t : ℝ) ^ 3) * (η * (t : ℝ)) ^ 3 = (ζ * η ^ 3) * (t : ℝ) ^ 6 by ring]
    exact hmul.trans hge_tris

theorem main : H1 → H2 → OMA.R_arxiv_2305_11749_R1.H2 := by
  intro h1 h2 m F hT hSix δ hδ
  let ε : ℝ := δ / 2
  let η : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨M₁, ζ, hζ, hM₁⟩ := h1 ε hε
  obtain ⟨M₂, hM₂⟩ := h2 m F hT hSix (ζ * η ^ 3) (mul_pos hζ (pow_pos hη 3))
  obtain ⟨N₁, hN₁⟩ := dense_k4m_from_forward_sq_deg (M_target := M₂) hη hM₁
  obtain ⟨N, hN⟩ := ramsey_ordered_triples N₁ N₁
  refine ⟨N, fun t ht A hA => ?_⟩
  let P_fwd : Fin N → Fin N → Fin N → Prop := fun i j k =>
    ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
      ∑ γ : Fin t, (((Finset.univ.filter (fun α : Fin t =>
        η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ A i j k)).card : ℝ))).card : ℝ) ^ 2)
  rcases hN P_fwd with ⟨ψ, hψ, hfwd⟩ | ⟨ψ, hψ, hbwd⟩
  · let A' : Fin N₁ → Fin N₁ → Fin N₁ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k => A (ψ i) (ψ j) (ψ k)
    obtain ⟨ρ, hρ, hK4⟩ := hN₁ t ht A' (fun i j k hij hjk => hfwd i j k hij hjk)
    let A'' : Fin M₂ → Fin M₂ → Fin M₂ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k => A' (ρ i) (ρ j) (ρ k)
    have hemb := hM₂ t ht A'' hK4
    exact embed_of_sub_embed (hψ.comp hρ) hemb
  · let A_rev : Fin N₁ → Fin N₁ → Fin N₁ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k =>
        (A (ψ k.rev) (ψ j.rev) (ψ i.rev)).image (fun p => (p.2.1, p.1, p.2.2))
    have hmem_rev : ∀ (i j k : Fin N₁) (α β γ : Fin t),
        (α, β, γ) ∈ A_rev i j k ↔ (β, α, γ) ∈ A (ψ k.rev) (ψ j.rev) (ψ i.rev) := by
      intro i j k α β γ
      simp only [A_rev, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, b, c⟩, hmem, heq⟩
        have h1 : b = α := congrArg Prod.fst heq
        have h2 : a = β := congrArg (fun x => x.2.1) heq
        have h3 : c = γ := congrArg (fun x => x.2.2) heq
        rwa [← h1, ← h2, ← h3]
      · intro hmem
        exact ⟨(β, α, γ), hmem, rfl⟩
    have hA_rev : ∀ i j k : Fin N₁, i < j → j < k →
        ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
          ∑ γ : Fin t, (((Finset.univ.filter (fun α : Fin t =>
            η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ A_rev i j k)).card : ℝ))).card : ℝ) ^ 2) := by
      intro i j k hij hjk
      have hkj' : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
      have hji' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hnot := hbwd k.rev j.rev i.rev hkj' hji'
      have hdens : (((1 : ℝ) / 4 + ε) + 2 * η) * (t : ℝ) ^ 3 ≤
          ((A (ψ k.rev) (ψ j.rev) (ψ i.rev)).card : ℝ) := by
        have h := hA (ψ k.rev) (ψ j.rev) (ψ i.rev) (hψ hkj') (hψ hji')
        have heq : ((1 : ℝ) / 4 + ε) + 2 * η = (1 : ℝ) / 4 + δ := by
          dsimp only [ε, η]; ring
        rw [heq]
        exact h
      rcases triple_amgm_dichotomy (A (ψ k.rev) (ψ j.rev) (ψ i.rev)) hη hdens with hf | hb
      · exact False.elim (hnot hf)
      · refine hb.trans_eq ?_
        apply Finset.sum_congr rfl
        intro γ _
        have hfeq : Finset.univ.filter (fun β : Fin t =>
              η * (t : ℝ) ≤ ((Finset.univ.filter (fun α : Fin t => (α, β, γ) ∈ A (ψ k.rev) (ψ j.rev) (ψ i.rev))).card : ℝ)) =
            Finset.univ.filter (fun α : Fin t =>
              η * (t : ℝ) ≤ ((Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ A_rev i j k)).card : ℝ)) := by
          ext α
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hfeq' : Finset.univ.filter (fun β : Fin t => (β, α, γ) ∈ A (ψ k.rev) (ψ j.rev) (ψ i.rev)) =
              Finset.univ.filter (fun β : Fin t => (α, β, γ) ∈ A_rev i j k) := by
            ext β
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hmem_rev i j k α β γ).symm
          rw [hfeq']
        rw [hfeq]
    obtain ⟨ρ, hρ, hK4⟩ := hN₁ t ht A_rev hA_rev
    let A'' : Fin M₂ → Fin M₂ → Fin M₂ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k => A_rev (ρ i) (ρ j) (ρ k)
    obtain ⟨e, φ, c, hφ, hmem⟩ := hM₂ t ht A'' hK4
    refine embed_of_rev_embed hψ ⟨e, fun i => ρ (φ i), c, hρ.comp hφ, ?_⟩
    intro i j k hij hjk hF
    exact (hmem_rev (ρ (φ i)) (ρ (φ j)) (ρ (φ k)) (c i j) (c j k) (c i k)).mp (hmem i j k hij hjk hF)

end OMA.R_arxiv_2305_11749_R1_H2_R1
