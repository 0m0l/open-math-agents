import OMAStatements.S_mo_313558

-- Problem: Minimal number of colours in distinguishing colouring of biconnected graphs
-- Source: https://mathoverflow.net/questions/313558
-- Credit: @Lavi246
-- Historical question: Imrich, Kalinowski and Pilsniak, Lviv Scottish Book (2018).
-- Prior claimed bound: Alikhani and Soltani, arXiv:1705.05758, Theorem 2.3.
-- Imrich, Kalinowski, Pilsniak and Wozniak, Ars Math. Contemp. 18 (2020), settle
-- the square-root bound and document gaps in the earlier argument.
-- This proof uses a marked normal spanning tree, finite code sets, and a
-- separate construction breaking reversal when the marked tree is a path.

namespace Mo313558

universe u

/-- A rooted normal spanning path system for a finite simple graph. -/
structure NormalPaths {V : Type u} (G : SimpleGraph V) (r : V) where
  path : V → List V
  nodup (v : V) : (path v).Nodup
  head_path (v : V) : (path v).head? = some r
  last_path (v : V) : (path v).getLast? = some v
  chain (v : V) : (path v).IsChain G.Adj
  prefix_of_mem {u v : V} : u ∈ path v → (path u).IsPrefix (path v)
  comparable {u v : V} : G.Adj u v → u ∈ path v ∨ v ∈ path u

namespace NormalPaths

variable {V : Type u} {G : SimpleGraph V} {r : V} (P : NormalPaths G r)

theorem self_mem_path (v : V) : v ∈ P.path v :=
  List.mem_of_getLast? (P.last_path v)

theorem root_mem_path (v : V) : r ∈ P.path v :=
  List.mem_of_head? (P.head_path v)

theorem mem_path_iff_prefix {u v : V} :
    u ∈ P.path v ↔ (P.path u).IsPrefix (P.path v) :=
  ⟨P.prefix_of_mem, fun h => h.subset (P.self_mem_path u)⟩

theorem mem_path_trans {u v w : V} (hu : u ∈ P.path v) (hv : v ∈ P.path w) :
    u ∈ P.path w :=
  (P.prefix_of_mem hv).subset hu

theorem path_root : P.path r = [r] := by
  have hh := P.head_path r
  have hl := P.last_path r
  have hn := P.nodup r
  cases hp : P.path r with
  | nil => simp [hp] at hh
  | cons a as =>
    simp only [hp, List.head?_cons, Option.some.injEq] at hh
    subst a
    by_cases ht : as = []
    · simp [ht]
    · have hl' : as.getLast? = some r := by
        simpa [hp, List.getLast?_cons_of_ne_nil ht] using hl
      have hn' : (r :: as).Nodup := by simpa [hp] using hn
      exact ((List.nodup_cons.mp hn').1 (List.mem_of_getLast? hl')).elim

end NormalPaths

private theorem walk_crossing {V : Type u} {G : SimpleGraph V} (S : Set V)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons a b c hab rest IH =>
    by_cases hb : b ∈ S
    · exact IH hb hv
    · exact ⟨a, hu, b, hb, hab⟩

private theorem normalPaths_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (r : V),
      Fintype.card V = n → G.Connected → Nonempty (NormalPaths G r) := by
  induction n using Nat.strong_induction_on with
  | h n IH =>
    classical
    intro V _ G r hn hG
    let W : Set V := {v | v ≠ r}
    let H : SimpleGraph W := G.induce W
    let f (C : H.ConnectedComponent) : C → V := fun x => x.val.val
    have f_inj (C : H.ConnectedComponent) : Function.Injective (f C) := by
      intro a b h
      exact Subtype.ext (Subtype.ext h)
    have f_ne (C : H.ConnectedComponent) (v : C) : f C v ≠ r := v.val.property
    have f_adj (C : H.ConnectedComponent) {a b : C} (h : C.toSimpleGraph.Adj a b) :
        G.Adj (f C a) (f C b) := h
    have root_neighbor (C : H.ConnectedComponent) : ∃ c : C, G.Adj r (f C c) := by
      obtain ⟨w, hw⟩ := C.nonempty_supp
      let S : Set V := Set.range (f C)
      have hwr : f C ⟨w, hw⟩ ∈ S := ⟨_, rfl⟩
      have hrS : r ∉ S := by
        rintro ⟨z, hz⟩
        exact f_ne C z hz
      obtain ⟨a, ha, b, hb, hab⟩ := walk_crossing S
        (hG.preconnected (f C ⟨w, hw⟩) r).some hwr hrS
      rcases ha with ⟨a', rfl⟩
      have hbr : b = r := by
        by_contra hne
        have hmem : (⟨b, hne⟩ : W) ∈ C.supp :=
          C.mem_supp_of_adj_mem_supp a'.property hab
        exact hb ⟨⟨⟨b, hne⟩, hmem⟩, rfl⟩
      exact ⟨a', hbr ▸ hab.symm⟩
    let root (C : H.ConnectedComponent) : C := (root_neighbor C).choose
    have root_adj (C : H.ConnectedComponent) : G.Adj r (f C (root C)) :=
      (root_neighbor C).choose_spec
    let parts (C : H.ConnectedComponent) : NormalPaths C.toSimpleGraph (root C) := by
      letI : Fintype W := Fintype.ofFinite W
      letI : Fintype C := Fintype.ofFinite C
      have hltW : Fintype.card W < Fintype.card V := by
        apply Fintype.card_lt_of_injective_of_notMem (fun a : W => a.val)
          Subtype.val_injective (b := r)
        rintro ⟨a, ha⟩
        exact a.property ha
      have hltC : Fintype.card C < n :=
        (Fintype.card_le_of_injective (fun z : C => z.val) Subtype.val_injective).trans_lt
          (hn ▸ hltW)
      exact (IH _ hltC C C.toSimpleGraph (root C) rfl C.connected_toSimpleGraph).some
    let P (v : V) : List V :=
      if h : v = r then [r]
      else
        let z : W := ⟨v, h⟩
        let C := H.connectedComponentMk z
        r :: ((parts C).path ⟨z, rfl⟩).map (f C)
    have at_root : P r = [r] := by simp [P]
    have at_part (C : H.ConnectedComponent) (v : C) :
        P (f C v) = r :: ((parts C).path v).map (f C) := by
      obtain ⟨v, hv⟩ := v
      change H.connectedComponentMk v = C at hv
      subst C
      have hne : v.val ≠ r := v.property
      simp [P, f, hne]
    have outside (v : V) (hv : v ≠ r) : ∃ (C : H.ConnectedComponent) (v' : C), f C v' = v := by
      let z : W := ⟨v, hv⟩
      exact ⟨H.connectedComponentMk z, ⟨z, rfl⟩, rfl⟩
    refine ⟨⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro v
      by_cases hv : v = r
      · simp [hv, at_root]
      · obtain ⟨C, w, rfl⟩ := outside v hv
        rw [at_part, List.nodup_cons]
        refine ⟨?_, List.Nodup.map (f_inj C) ((parts C).nodup w)⟩
        intro hmem
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
        exact f_ne C a ha
    · intro v
      by_cases hv : v = r
      · simp [hv, at_root]
      · obtain ⟨C, w, rfl⟩ := outside v hv
        simp [at_part]
    · intro v
      by_cases hv : v = r
      · simp [hv, at_root]
      · obtain ⟨C, w, rfl⟩ := outside v hv
        rw [at_part, List.getLast?_cons, List.getLast?_map, (parts C).last_path]
        rfl
    · intro v
      by_cases hv : v = r
      · simp [hv, at_root]
      · obtain ⟨C, w, rfl⟩ := outside v hv
        rw [at_part, List.isChain_cons]
        constructor
        · intro a ha
          simp only [List.head?_map, (parts C).head_path, Option.map_some,
            Option.mem_some_iff] at ha
          simpa [ha] using root_adj C
        · exact List.isChain_map_of_isChain (f C) (fun _ _ h => f_adj C h) ((parts C).chain w)
    · intro u v huv
      by_cases hv : v = r
      · subst v
        rw [at_root] at huv
        have hu : u = r := List.mem_singleton.mp huv
        simp [hu]
      · obtain ⟨C, w, rfl⟩ := outside v hv
        rw [at_part] at huv ⊢
        rcases List.mem_cons.mp huv with hu | hu
        · subst u
          simp [at_root]
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
          rw [at_part, List.prefix_cons_inj]
          exact ((parts C).prefix_of_mem ha).map (f C)
    · intro u v huv
      by_cases hu : u = r
      · subst u
        left
        by_cases hv : v = r
        · simp [hv, at_root]
        · obtain ⟨C, w, rfl⟩ := outside v hv
          simp [at_part]
      · by_cases hv : v = r
        · subst v
          right
          obtain ⟨C, w, rfl⟩ := outside u hu
          simp [at_part]
        · let a : W := ⟨u, hu⟩
          let b : W := ⟨v, hv⟩
          let C := H.connectedComponentMk a
          have hab : H.Adj a b := huv
          have hb : H.connectedComponentMk b = C :=
            (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
          let a' : C := ⟨a, rfl⟩
          let b' : C := ⟨b, hb⟩
          change C.toSimpleGraph.Adj a' b' at hab
          change f C a' ∈ P (f C b') ∨ f C b' ∈ P (f C a')
          rw [at_part C b', at_part C a']
          rcases (parts C).comparable hab with h | h
          · exact Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩))
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩))

theorem exists_normalPaths {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) : Nonempty (NormalPaths G r) :=
  normalPaths_aux (Fintype.card V) V G r rfl hG

end Mo313558

namespace OMA.MO313558Private

open SimpleGraph

/-- A walk from inside a set to outside it contains a crossing edge. -/
theorem walk_crossing {V : Type*} {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : G.Walk x y) :
    x ∈ S → y ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  classical
  induction p with
  | nil =>
    intro hx hy
    exact (hy hx).elim
  | @cons a b c hab trail ih =>
    intro ha hc
    by_cases hb : b ∈ S
    · exact ih hb hc
    · exact ⟨a, ha, b, hb, hab⟩

/-- Connectedness after deleting a vertex gives a crossing whose endpoints avoid it. -/
theorem deletion_crossing {V : Type*} {G : SimpleGraph V} {v x y : V} {S : Set V}
    (h : (G.induce {u : V | u ≠ v}).Connected)
    (hxv : x ≠ v) (hyv : y ≠ v) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, a ≠ v ∧ b ≠ v ∧ G.Adj a b := by
  let x' : {u : V | u ≠ v} := ⟨x, hxv⟩
  let y' : {u : V | u ≠ v} := ⟨y, hyv⟩
  obtain ⟨p⟩ := h x' y'
  obtain ⟨a, ha, b, hb, hab⟩ :=
    walk_crossing (S := Subtype.val ⁻¹' S) p hx hy
  exact ⟨a, ha, b, hb, a.property, b.property, hab⟩

/-- Every vertex in a graph with at least three vertices which remains connected
after each vertex deletion has at least two neighbors. -/
theorem two_le_degree_of_delete_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hdel : ∀ x : V, (G.induce {u : V | u ≠ x}).Connected) (v : V) :
    2 ≤ G.degree v := by
  classical
  by_contra! hsmall
  have hout (x : V) (hx : x ≠ v) : ∃ y, y ≠ v ∧ y ≠ x := by
    have hbig : 2 < (Finset.univ : Finset V).card := by
      simpa only [Finset.card_univ] using Nat.lt_of_succ_le hcard
    let s := (Finset.univ : Finset V).erase v |>.erase x
    have hcard1 : 1 < ((Finset.univ : Finset V).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      omega
    have hcard2 : 0 < s.card := by
      change 0 < (((Finset.univ : Finset V).erase v).erase x).card
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard2
    exact ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1,
      (Finset.mem_erase.mp hy).1⟩
  by_cases hnb : ∃ x, G.Adj v x
  · obtain ⟨x, hx⟩ := hnb
    have hxv : x ≠ v := G.ne_of_adj hx.symm
    obtain ⟨y, hyv, hyx⟩ := hout x hxv
    obtain ⟨a, ha, b, hb, hax, hbx, hab⟩ :=
      deletion_crossing (S := {v}) (hdel x) (Ne.symm hxv) hyx (by simp) (by simpa using hyv)
    have hav : a = v := ha
    subst a
    have hxmem : x ∈ G.neighborFinset v := by simpa using hx
    have hbmem : b ∈ G.neighborFinset v := by simpa using hab
    have hc : 1 < (G.neighborFinset v).card :=
      Finset.one_lt_card_iff.mpr ⟨b, x, hbmem, hxmem, hbx⟩
    change 1 < G.degree v at hc
    omega
  · have hbig : 0 < ((Finset.univ : Finset V).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hbig
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    obtain ⟨y, hyv, hyx⟩ := hout x hxv
    obtain ⟨a, ha, b, hb, hax, hbx, hab⟩ :=
      deletion_crossing (S := {v}) (hdel x) (Ne.symm hxv) hyx (by simp) (by simpa using hyv)
    have hav : a = v := ha
    subst a
    exact hnb ⟨b, hab⟩

end OMA.MO313558Private

namespace OMA.MO313558Private

/-- The exact ceiling palette supplies enough normal colors and enough words. -/
theorem palette_count {δ Δ : ℕ} (hd : 2 ≤ δ) (hD : δ ≤ Δ) :
    let q := ⌈(Δ : ℝ) ^ ((1 : ℝ) / δ)⌉₊
    2 ≤ q ∧ Δ ≤ q ^ δ := by
  have hh : 1 < (Δ : ℝ) := by exact_mod_cast (show 1 < Δ by omega)
  have hdpos : 0 < (δ : ℝ) := by exact_mod_cast (show 0 < δ by omega)
  have hpos : 0 < (1 : ℝ) / δ := div_pos zero_lt_one hdpos
  dsimp
  constructor
  · apply Nat.add_one_le_ceil_iff.mpr
    simpa only [Nat.cast_one] using Real.one_lt_rpow hh hpos
  · have hp := pow_le_pow_left₀
      (Real.rpow_nonneg (by positivity : 0 ≤ (Δ : ℝ)) ((1 : ℝ) / δ))
      (Nat.le_ceil ((Δ : ℝ) ^ ((1 : ℝ) / δ))) δ
    have hpow : ((Δ : ℝ) ^ ((1 : ℝ) / δ)) ^ δ = (Δ : ℝ) := by
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    rw [hpow] at hp
    exact_mod_cast hp

end OMA.MO313558Private

namespace OMA.MO313558Private

private theorem labels_from_head {V C : Type*} {R : V → V → Prop}
    {v : V} {label : V → C}
    (edge : ∀ {a b}, R a b → a ≠ v → b ≠ v → label a = label b) :
    ∀ {l : List V} {u : V}, l.head? = some u → l.IsChain R → v ∉ l →
      ∀ z ∈ l, label z = label u := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro u hu hc hv z hz
    have hau : a = u := by simpa using hu
    subst u
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    cases l with
    | nil => simp at hz
    | cons b l =>
      have hab := (List.isChain_cons_cons.mp hc).1
      have htail := (List.isChain_cons_cons.mp hc).2
      have hav : a ≠ v := fun h => hv (h ▸ List.mem_cons_self)
      have hbv : b ≠ v := fun h => hv (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      have hrest : v ∉ b :: l := fun h => hv (List.mem_cons_of_mem a h)
      exact (ih rfl htail hrest z hz).trans (edge hab hav hbv).symm

private theorem labels_equal_of_chain {V C : Type*} {R : V → V → Prop}
    {v : V} {label : V → C} {l : List V}
    (edge : ∀ {a b}, R a b → a ≠ v → b ≠ v → label a = label b)
    (hc : l.IsChain R) (hv : v ∉ l) {x y : V} (hx : x ∈ l) (hy : y ∈ l) :
    label x = label y := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    exact (labels_from_head edge rfl hc hv x hx).trans
      (labels_from_head edge rfl hc hv y hy).symm

/-- A simple path using at most one occurrence of the separator cannot visit three
distinct components of its deletion when its first vertex avoids the separator. -/
theorem path_three_branches {V C : Type*} {R : V → V → Prop}
    {v : V} {label : V → C} {l : List V} {r x y : V}
    (edge : ∀ {a b}, R a b → a ≠ v → b ≠ v → label a = label b)
    (hc : l.IsChain R) (hn : l.Nodup) (hh : l.head? = some r)
    (hr : r ≠ v) (hxv : x ≠ v) (hyv : y ≠ v)
    (hx : x ∈ l) (hy : y ∈ l)
    (hx0 : label x ≠ label r) (hy0 : label y ≠ label r) :
    label x = label y := by
  classical
  by_cases hv : v ∈ l
  · obtain ⟨before, after, rfl⟩ := List.append_of_mem hv
    have hparts := List.nodup_append.mp hn
    have hv1 : v ∉ before := fun hv' => (hparts.2.2 v hv' v (by simp)) rfl
    have hv2 : v ∉ after := (List.nodup_cons.mp hparts.2.1).1
    have hc1 := (List.isChain_append.mp hc).1
    have hc2 := (List.isChain_append.mp hc).2.1.tail
    have hh' : before.head? = some r := by
      cases before with
      | nil => simp at hh; exact (hr hh.symm).elim
      | cons a l => simpa using hh
    have strip (z : V) (hz : z ∈ before ++ v :: after)
        (hzv : z ≠ v) (hzr : label z ≠ label r) : z ∈ after := by
      rcases List.mem_append.mp hz with hb | hafter
      · exact (hzr (labels_from_head edge hh' hc1 hv1 z hb)).elim
      · simpa [hzv] using hafter
    exact labels_equal_of_chain edge hc2 hv2 (strip x hx hxv hx0) (strip y hy hyv hy0)
  · exact (hx0 (labels_from_head edge hh hc hv x hx)).elim

end OMA.MO313558Private

namespace Mo313558

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {r : V}

namespace NormalPaths

variable (N : NormalPaths G r)

abbrev Ancestor (a b : V) : Prop := a ∈ N.path b

abbrev Child (a b : V) : Prop := N.path b = N.path a ++ [b]

abbrev Internal (a : V) : Prop := ∃ b, N.Child a b

abbrev MarkedEdge (a b : V) : Prop :=
  N.Internal a ∧ N.Internal b ∧ (N.Child a b ∨ N.Child b a)

theorem root_ancestor (b : V) : N.Ancestor r b :=
  List.mem_of_head? (N.head_path b)

theorem ancestor_self (b : V) : N.Ancestor b b :=
  List.mem_of_getLast? (N.last_path b)

theorem path_prefix_iff {a b : V} : (N.path a).IsPrefix (N.path b) ↔ N.Ancestor a b :=
  ⟨fun h => h.subset (N.ancestor_self a), N.prefix_of_mem⟩

theorem ancestor_trans {a b c : V} (h₁ : N.Ancestor a b) (h₂ : N.Ancestor b c) :
    N.Ancestor a c :=
  (N.prefix_of_mem h₂).subset h₁

theorem ancestor_antisymm {a b : V} (h₁ : N.Ancestor a b) (h₂ : N.Ancestor b a) :
    a = b := by
  have he := (N.prefix_of_mem h₁).eq_of_length_le (N.prefix_of_mem h₂).length_le
  simpa [N.last_path] using congrArg List.getLast? he

theorem ancestor_comparable {a b c : V} (ha : N.Ancestor a c) (hb : N.Ancestor b c) :
    N.Ancestor a b ∨ N.Ancestor b a := by
  exact (List.prefix_or_prefix_of_prefix (N.prefix_of_mem ha) (N.prefix_of_mem hb)).imp
    N.path_prefix_iff.mp N.path_prefix_iff.mp

theorem child_ancestor {a b : V} (h : N.Child a b) : N.Ancestor a b := by
  change N.path b = N.path a ++ [b] at h
  change a ∈ N.path b
  rw [h]
  exact List.mem_append_left _ (N.ancestor_self a)

theorem child_ne {a b : V} (h : N.Child a b) : a ≠ b := by
  rintro rfl
  have hl := congrArg List.length h
  simp at hl

theorem child_unique_parent {a b c : V} (ha : N.Child a c) (hb : N.Child b c) :
    a = b := by
  have h := ha.symm.trans hb
  have ht : N.path a = N.path b := List.append_cancel_right h
  simpa [N.last_path] using congrArg List.getLast? ht

theorem child_adj {a b : V} (h : N.Child a b) : G.Adj a b := by
  have hc := N.chain b
  change N.path b = N.path a ++ [b] at h
  rw [h] at hc
  exact (List.isChain_append.mp hc).2.2 a (by simp [N.last_path]) b (by simp)

theorem ancestor_child_iff {a b c : V} (h : N.Child b c) :
    N.Ancestor a c ↔ N.Ancestor a b ∨ a = c := by
  change N.path c = N.path b ++ [c] at h
  simp [Ancestor, h]

private theorem prefix_eq_of_matching_last {s t : List V} {a : V}
    (hp : s.IsPrefix t) (hn : t.Nodup) (hs : s.getLast? = some a)
    (ht : t.getLast? = some a) : s = t := by
  obtain ⟨suffix, rfl⟩ := hp
  cases suffix with
  | nil => simp
  | cons b l =>
    exfalso
    have hc := List.getLast?_eq_some_getLast (l := b :: l) (List.cons_ne_nil b l)
    have ht' : (b :: l).getLast? = some a := by
      simpa [List.getLast?_append, hc] using ht
    exact (List.nodup_append.mp hn).2.2 a (List.mem_of_getLast? hs)
      a (List.mem_of_getLast? ht') rfl

theorem path_eq_prefix_of_last {s : List V} {v a : V}
    (hp : s.IsPrefix (N.path v)) (hl : s.getLast? = some a) :
    N.path a = s := by
  have hpath : (N.path a).IsPrefix (N.path v) :=
    N.prefix_of_mem (hp.subset (List.mem_of_getLast? hl))
  rcases List.prefix_or_prefix_of_prefix hpath hp with h | h
  · exact prefix_eq_of_matching_last h (hp.sublist.nodup (N.nodup v)) (N.last_path a) hl
  · exact (prefix_eq_of_matching_last h (N.nodup a) hl (N.last_path a)).symm

theorem parent_exists {b : V} (hb : b ≠ r) : ∃ a, N.Child a b := by
  obtain ⟨before, hbefore⟩ := List.getLast?_eq_some_iff.mp (N.last_path b)
  have hne : before ≠ [] := by
    rintro rfl
    apply hb
    simpa [hbefore] using N.head_path b
  let a := before.getLast hne
  have hlast : before.getLast? = some a := List.getLast?_eq_some_getLast hne
  have hp : before.IsPrefix (N.path b) := ⟨[b], hbefore.symm⟩
  exact ⟨a, hbefore.trans (congrArg (· ++ [b]) (N.path_eq_prefix_of_last hp hlast).symm)⟩

theorem child_length {a b : V} (h : N.Child a b) :
    (N.path b).length = (N.path a).length + 1 := by
  exact (congrArg List.length h).trans (by simp)

theorem child_on_path {a b : V} (h : N.Ancestor a b) (hne : a ≠ b) :
    ∃ c, N.Child a c ∧ N.Ancestor c b := by
  suffices aux : ∀ (n : ℕ) (b : V), (N.path b).length = n →
      N.Ancestor a b → a ≠ b → ∃ c, N.Child a c ∧ N.Ancestor c b from
    aux _ _ rfl h hne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb hab hne
    have hbr : b ≠ r := by
      rintro rfl
      apply hne
      exact N.ancestor_antisymm hab (N.root_ancestor a)
    obtain ⟨p, hp⟩ := N.parent_exists hbr
    rcases (N.ancestor_child_iff hp).mp hab with hap | hab
    · by_cases he : a = p
      · subst p
        exact ⟨b, hp, N.ancestor_self b⟩
      · have hlt : (N.path p).length < n := by
          have hlen := N.child_length hp
          omega
        obtain ⟨c, hc, hcp⟩ := ih _ hlt _ rfl hap he
        exact ⟨c, hc, N.ancestor_trans hcp (N.child_ancestor hp)⟩
    · exact (hne hab).elim

theorem internal_of_ancestor {a b : V} (ha : N.Ancestor a b) (hb : N.Internal b) :
    N.Internal a := by
  by_cases he : a = b
  · exact he.symm ▸ hb
  · obtain ⟨c, hc, -⟩ := N.child_on_path ha he
    exact ⟨c, hc⟩

theorem chain_marked {b : V} (hb : N.Internal b) : (N.path b).IsChain N.MarkedEdge := by
  suffices aux : ∀ (n : ℕ) (b : V), (N.path b).length = n →
      N.Internal b → (N.path b).IsChain N.MarkedEdge from aux _ _ rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb hi
    by_cases hbr : b = r
    · subst b; simp [N.path_root]
    · obtain ⟨p, hp⟩ := N.parent_exists hbr
      have hlen := N.child_length hp
      have hlt : (N.path p).length < n := by omega
      have hpi : N.Internal p := ⟨b, hp⟩
      have hpchain := ih _ hlt _ rfl hpi
      change N.path b = N.path p ++ [b] at hp
      rw [hp]
      refine hpchain.append (List.IsChain.singleton b) ?_
      intro x hx y hy
      have hx' : p = x := by simpa [N.last_path] using hx
      have hy' : b = y := by simpa using hy
      subst x; subst y
      exact ⟨hpi, hi, Or.inl hp⟩

theorem child_subtree_boundary {a b x y : V} (hab : N.Child a b)
    (hx : N.Ancestor b x) (hy : ¬ N.Ancestor b y) (hxy : N.MarkedEdge x y) :
    y = a := by
  rcases hxy.2.2 with h | h
  · exact (hy (N.ancestor_trans hx (N.child_ancestor h))).elim
  · rcases (N.ancestor_child_iff h).mp hx with ha | he
    · exact (hy ha).elim
    · subst x
      exact N.child_unique_parent h hab

/-- Biconnectivity forces a strict upward back edge from every off-path child
branch, even when its inside endpoint is a true DFS leaf. -/
theorem strict_backedge_from_outside {a b z : V} (hab : N.Child a b)
    (hza : z ≠ a) (hz : ¬ N.Ancestor b z)
    (hdel : (G.induce {x : V | x ≠ a}).Connected) :
    ∃ x y, N.Ancestor b x ∧ N.Ancestor y a ∧ y ≠ a ∧ G.Adj x y := by
  obtain ⟨x, hx, y, hy, hxa, hya, hxy⟩ :=
    OMA.MO313558Private.deletion_crossing (S := {z | N.Ancestor b z})
      hdel (N.child_ne hab).symm hza (N.ancestor_self b) hz
  have hyx : N.Ancestor y x := by
    rcases N.comparable hxy with h | h
    · exact (hy (N.ancestor_trans hx h)).elim
    · exact h
  have hyb : N.Ancestor y b := by
    rcases N.ancestor_comparable hyx hx with h | h
    · exact h
    · exact (hy h).elim
  rcases (N.ancestor_child_iff hab).mp hyb with h | h
  · exact ⟨x, y, hx, h, hya, hxy⟩
  · exact (hy (h ▸ N.ancestor_self b)).elim

theorem strict_backedge {a b : V} (hab : N.Child a b) (har : a ≠ r)
    (hdel : (G.induce {x : V | x ≠ a}).Connected) :
    ∃ x y, N.Ancestor b x ∧ N.Ancestor y a ∧ y ≠ a ∧ G.Adj x y := by
  have hroot : ¬ N.Ancestor b r := by
    intro h
    have h' := N.ancestor_trans h (N.root_ancestor a)
    exact N.child_ne hab (N.ancestor_antisymm (N.child_ancestor hab) h')
  exact N.strict_backedge_from_outside hab har.symm hroot hdel

theorem incomparable_children {a b c : V} (hb : N.Child a b) (hc : N.Child a c)
    (hne : b ≠ c) : ¬ N.Ancestor b c := by
  intro h
  rcases (N.ancestor_child_iff hc).mp h with h | h
  · exact N.child_ne hb (N.ancestor_antisymm (N.child_ancestor hb) h)
  · exact hne h

theorem root_child_unique (h : (G.induce {x : V | x ≠ r}).Connected)
    {a b : V} (ha : N.Child r a) (hb : N.Child r b) : a = b := by
  by_contra hne
  obtain ⟨x, y, -, hy, hyne, -⟩ :=
    N.strict_backedge_from_outside ha (N.child_ne hb).symm (N.incomparable_children ha hb hne) h
  exact hyne (N.ancestor_antisymm hy (N.root_ancestor y))

theorem leaf_neighbor_ancestor {a b p : V} (hb : ¬ N.Internal b) (hp : N.Child p b)
    (hab : G.Adj a b) : N.Ancestor a p := by
  rcases N.comparable hab with h | h
  · exact ((N.ancestor_child_iff hp).mp h).resolve_right (G.ne_of_adj hab)
  · obtain ⟨c, hc, -⟩ := N.child_on_path h (G.ne_of_adj hab.symm)
    exact (hb ⟨c, hc⟩).elim

theorem map_path_of_fixed_root (e : V ≃ V) (hr : e r = r)
    (hmark : ∀ {a b}, N.MarkedEdge a b → N.MarkedEdge (e a) (e b)) {b : V}
    (hb : N.Internal b) : (N.path b).map e = N.path (e b) := by
  suffices aux : ∀ (n : ℕ) (b : V), (N.path b).length = n →
      N.Internal b → (N.path b).map e = N.path (e b) from aux _ _ rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb hi
    by_cases hbr : b = r
    · subst b; simp [hr, N.path_root]
    · obtain ⟨p, hp⟩ := N.parent_exists hbr
      have hlen := N.child_length hp
      have hlt : (N.path p).length < n := by omega
      have hpi : N.Internal p := ⟨b, hp⟩
      have hmap := ih _ hlt _ rfl hpi
      rcases (hmark ⟨hpi, hi, Or.inl hp⟩).2.2 with h | h
      · change N.path (e b) = N.path (e p) ++ [e b] at h
        change N.path b = N.path p ++ [b] at hp
        simp [hp, hmap, h]
      · have hmem := N.child_ancestor h
        change e b ∈ N.path (e p) at hmem
        rw [← hmap, List.mem_map] at hmem
        obtain ⟨a, ha, hae⟩ := hmem
        have hb' : N.Ancestor b p := e.injective hae ▸ ha
        exact (N.child_ne hp (N.ancestor_antisymm (N.child_ancestor hp) hb')).elim

end NormalPaths
end Mo313558

namespace Mo313558.NormalPaths

variable {V : Type*} {G : SimpleGraph V} {r : V} (N : NormalPaths G r)

/-- A vertex in one child subtree does not belong to another child subtree. -/
theorem child_subtrees_disjoint {a b c z : V} (hb : N.Child a b) (hc : N.Child a c)
    (hne : b ≠ c) (hz : N.Ancestor c z) : ¬ N.Ancestor b z := by
  intro hbz
  rcases N.ancestor_comparable hbz hz with h | h
  · exact N.incomparable_children hb hc hne h
  · exact N.incomparable_children hc hb hne.symm h

/-- Incomparable vertices have distinct child branches at their last common ancestor. -/
theorem fork_at_common_ancestor [Fintype V] {x y : V} (hxy : ¬ N.Ancestor x y)
    (hyx : ¬ N.Ancestor y x) :
    ∃ a b c, N.Child a b ∧ N.Child a c ∧ b ≠ c ∧
      N.Ancestor b x ∧ N.Ancestor c y := by
  classical
  let common := (Finset.univ : Finset V).filter
    (fun a => N.Ancestor a x ∧ N.Ancestor a y)
  have hex : common.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.root_ancestor x, N.root_ancestor y⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image common (fun a => (N.path a).length) hex
  have hac := (Finset.mem_filter.mp ha).2
  have hax : a ≠ x := fun h => hxy (h ▸ hac.2)
  have hay : a ≠ y := fun h => hyx (h ▸ hac.1)
  obtain ⟨b, hb, hbx⟩ := N.child_on_path hac.1 hax
  obtain ⟨c, hc, hcy⟩ := N.child_on_path hac.2 hay
  refine ⟨a, b, c, hb, hc, ?_, hbx, hcy⟩
  intro h
  subst c
  have hmem : b ∈ common :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx, hcy⟩
  have hle := hmax b hmem
  have hl := N.child_length hb
  omega

private noncomputable def branchLabel (b c z : V) : ℕ := by
  classical
  exact if N.Ancestor b z then 1 else if N.Ancestor c z then 2 else 0

private theorem branchLabel_edge {a b c x y : V} (hb : N.Child a b) (hc : N.Child a c)
    (he : N.MarkedEdge x y) (hx : x ≠ a) (hy : y ≠ a) :
    N.branchLabel b c x = N.branchLabel b c y := by
  have sym : N.MarkedEdge y x := ⟨he.2.1, he.1, he.2.2.symm⟩
  have steady {w : V} (hw : N.Child a w) : N.Ancestor w x ↔ N.Ancestor w y := by
    constructor
    · intro h
      by_contra hn
      exact hy (N.child_subtree_boundary hw h hn he)
    · intro h
      by_contra hn
      exact hx (N.child_subtree_boundary hw h hn sym)
  classical
  by_cases hb' : N.Ancestor b x
  · have hby := (steady hb).mp hb'
    simp [branchLabel, hb', hby]
  · have hby := mt (steady hb).mpr hb'
    by_cases hc' : N.Ancestor c x
    · have hcy := (steady hc).mp hc'
      simp [branchLabel, hb', hby, hc', hcy]
    · have hcy := mt (steady hc).mpr hc'
      simp [branchLabel, hb', hby, hc', hcy]

/-- After starting down one child branch, a simple marked path cannot meet both
the other child branch and the strict original ancestor side. -/
theorem cannot_visit_two_other_branches {a b c s x y : V} {l : List V}
    (hb : N.Child a b) (hc : N.Child a c) (hne : b ≠ c)
    (hs : N.Ancestor c s) (hx : N.Ancestor b x)
    (hy : N.Ancestor y a) (hya : y ≠ a) (hhead : l.head? = some s)
    (hxmem : x ∈ l) (hymem : y ∈ l) (hn : l.Nodup) (hchain : l.IsChain N.MarkedEdge) :
    False := by
  have houtside {w z : V} (hw : N.Child a w) (hz : N.Ancestor z a) :
      ¬ N.Ancestor w z := by
    intro h
    exact N.child_ne hw
      (N.ancestor_antisymm (N.child_ancestor hw) (N.ancestor_trans h hz))
  have hbs := N.child_subtrees_disjoint hb hc hne hs
  have ht1 : N.branchLabel b c s = 2 := by simp [branchLabel, hbs, hs]
  have ht2 : N.branchLabel b c x = 1 := by simp [branchLabel, hx]
  have ht3 : N.branchLabel b c y = 0 := by
    simp [branchLabel, houtside hb hy, houtside hc hy]
  have hsa : s ≠ a := fun h => houtside hc (N.ancestor_self a) (h ▸ hs)
  have hxa : x ≠ a := fun h => houtside hb (N.ancestor_self a) (h ▸ hx)
  have he := OMA.MO313558Private.path_three_branches
    (v := a) (label := N.branchLabel b c) (N.branchLabel_edge hb hc)
    hchain hn hhead hsa hxa hya hxmem hymem
    (by simp [ht2, ht1]) (by simp [ht3, ht1])
  simp [ht2, ht3] at he

end Mo313558.NormalPaths

namespace Mo313558.NormalPaths

variable {V : Type*} {G : SimpleGraph V} {r : V} (N : NormalPaths G r)

theorem marked_symm {a b : V} (h : N.MarkedEdge a b) : N.MarkedEdge b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem root_marked_child_exists [Fintype V] (hcard : 3 ≤ Fintype.card V)
    (hd : (G.induce {x : V | x ≠ r}).Connected) :
    ∃ p, N.Child r p ∧ N.Internal p := by
  classical
  have hn : 1 < ((Finset.univ : Finset V).erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp hn
  have hxr := (Finset.mem_erase.mp hx).1
  have hyr := (Finset.mem_erase.mp hy).1
  obtain ⟨p, hp, hpx⟩ := N.child_on_path (N.root_ancestor x) hxr.symm
  obtain ⟨q, hq, hqy⟩ := N.child_on_path (N.root_ancestor y) hyr.symm
  have hpq := N.root_child_unique hd hp hq
  subst q
  refine ⟨p, hp, ?_⟩
  by_cases h : p = x
  · subst x
    obtain ⟨a, ha, -⟩ := N.child_on_path hqy hne
    exact ⟨a, ha⟩
  · obtain ⟨a, ha, -⟩ := N.child_on_path hpx h
    exact ⟨a, ha⟩

theorem internal_iff_incident {p : V} (hp : N.Child r p) (hpi : N.Internal p) {a : V} :
    N.Internal a ↔ ∃ b, N.MarkedEdge a b := by
  constructor
  · intro ha
    by_cases har : a = r
    · subst a
      exact ⟨p, ha, hpi, Or.inl hp⟩
    · obtain ⟨b, hb⟩ := N.parent_exists har
      exact ⟨b, ha, ⟨a, hb⟩, Or.inr hb⟩
  · rintro ⟨b, hb⟩
    exact hb.1

theorem root_marked_child_unique (hd : (G.induce {x : V | x ≠ r}).Connected)
    {p b : V} (hp : N.Child r p) (hb : N.MarkedEdge r b) :
    b = p := by
  rcases hb.2.2 with h | h
  · exact N.root_child_unique hd h hp
  · have h' := N.ancestor_antisymm (N.child_ancestor h) (N.root_ancestor b)
    exact (N.child_ne h h').elim

theorem internal_congr {p : V} (hp : N.Child r p) (hpi : N.Internal p)
    (e : V ≃ V) (he : ∀ a b, N.MarkedEdge (e a) (e b) ↔ N.MarkedEdge a b) {a : V} :
    N.Internal (e a) ↔ N.Internal a := by
  simp only [N.internal_iff_incident hp hpi]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨e.symm b, (he a (e.symm b)).mp (by simpa using hb)⟩
  · rintro ⟨b, hb⟩
    exact ⟨e b, (he a b).mpr hb⟩

theorem relabel_marked_path (e : V ≃ V)
    (he : ∀ a b, N.MarkedEdge a b → N.MarkedEdge (e a) (e b)) {a b c : V}
    (hc : N.Internal c) (ha : N.Ancestor a c) (hb : N.Ancestor b c) :
    ∃ l : List V, l.Nodup ∧ l.IsChain N.MarkedEdge ∧ l.head? = some (e r) ∧
      e a ∈ l ∧ e b ∈ l := by
  refine ⟨(N.path c).map e, ?_, ?_, ?_, ?_, ?_⟩
  · exact (N.nodup c).map e.injective
  · exact List.isChain_map_of_isChain e he (N.chain_marked hc)
  · simp [N.head_path]
  · exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · exact List.mem_map.mpr ⟨b, hb, rfl⟩

/-- The marked spanning tree in the branching case determines its old root. -/
theorem root_fixed_of_branching [Fintype V]
    (hcard : 3 ≤ Fintype.card V)
    (hdel : ∀ v, (G.induce {x : V | x ≠ v}).Connected)
    (e : G ≃g G)
    (he : ∀ a b, N.MarkedEdge (e a) (e b) ↔ N.MarkedEdge a b)
    (hbranch : ∃ x y, N.Internal x ∧ N.Internal y ∧
      ¬ N.Ancestor x y ∧ ¬ N.Ancestor y x) :
    e r = r := by
  classical
  by_contra hr
  let E : V ≃ V := e.toEquiv
  have he' : ∀ a b, N.MarkedEdge (E a) (E b) ↔ N.MarkedEdge a b := he
  obtain ⟨p, hp, hpi⟩ := N.root_marked_child_exists hcard (hdel r)
  have hInt {v : V} : N.Internal (E v) ↔ N.Internal v :=
    N.internal_congr hp hpi E he'
  have hInv {v : V} : N.Internal (E.symm v) ↔ N.Internal v := by
    simpa using (hInt (v := E.symm v)).symm
  have hir : N.Internal (E r) := hInt.mpr ⟨p, hp⟩
  change E r ≠ r at hr
  obtain ⟨w, hw⟩ := N.parent_exists hr
  have hnchild {c : V} (hc : N.Child (E r) c) (hci : N.Internal c) : False := by
    have h₁ : N.MarkedEdge (E r) w := ⟨hir, ⟨E r, hw⟩, Or.inr hw⟩
    have h₂ : N.MarkedEdge (E r) c := ⟨hir, hci, Or.inl hc⟩
    have hback₁ : N.MarkedEdge r (E.symm w) :=
      (he' r (E.symm w)).mp (by simpa using h₁)
    have hback₂ : N.MarkedEdge r (E.symm c) :=
      (he' r (E.symm c)).mp (by simpa using h₂)
    have hEq : w = c := E.symm.injective
      ((N.root_marked_child_unique (hdel r) hp hback₁).trans
        (N.root_marked_child_unique (hdel r) hp hback₂).symm)
    have hL := N.child_length hw
    have hR := N.child_length hc
    rw [hEq] at hL
    omega
  have hbad : ∃ b, N.Internal b ∧ ¬ N.Ancestor b (E r) := by
    obtain ⟨u, v, hu, hv, huv, hvu⟩ := hbranch
    by_cases hu' : N.Ancestor u (E r)
    · by_cases hv' : N.Ancestor v (E r)
      · exact ((N.ancestor_comparable hu' hv').elim huv hvu).elim
      · exact ⟨v, hv, hv'⟩
    · exact ⟨u, hu, hu'⟩
  obtain ⟨b, hbi, hbr⟩ := hbad
  have hrb : ¬ N.Ancestor (E r) b := by
    intro h
    have hne : E r ≠ b := fun heq => hbr (heq ▸ N.ancestor_self _)
    obtain ⟨c, hc, hcb⟩ := N.child_on_path h hne
    exact hnchild hc (N.internal_of_ancestor hcb hbi)
  obtain ⟨a, u, v, hu, hv, huv, hub, hvr⟩ := N.fork_at_common_ancestor hbr hrb
  have har : a ≠ r := by
    intro h
    exact huv (N.root_child_unique (hdel r) (h ▸ hu) (h ▸ hv))
  obtain ⟨x, y, hx, hy, hya, hxy⟩ := N.strict_backedge hu har (hdel a)
  have hyi : N.Internal y := N.internal_of_ancestor hy ⟨u, hu⟩
  have hui : N.Internal u := N.internal_of_ancestor hub hbi
  have hpath {c' d' z : V} (hz : N.Internal z) (hc' : N.Ancestor c' z)
      (hd' : N.Ancestor d' z) (hx' : N.Ancestor u (E c')) (hy' : E d' = y) : False := by
    obtain ⟨l, hn, hchain, hhead, hm1, hm2⟩ :=
      N.relabel_marked_path E (fun a b => (he' a b).mpr) hz hc' hd'
    rw [hy'] at hm2
    exact N.cannot_visit_two_other_branches hu hv huv hvr hx' hy hya hhead hm1 hm2 hn hchain
  have hab : G.Adj (E.symm x) (E.symm y) := e.symm.map_rel_iff.mpr hxy
  by_cases hxi : N.Internal x
  · rcases N.comparable hab with h | h
    · exact hpath (hInv.mpr hyi) h (N.ancestor_self _) (by simpa) (E.apply_symm_apply y)
    · exact hpath (hInv.mpr hxi) (N.ancestor_self _) h (by simpa) (E.apply_symm_apply y)
  · have hhx : x ≠ u := fun h => hxi (h.symm ▸ hui)
    have hxn : x ≠ r := fun h => hxi (h.symm ▸ ⟨p, hp⟩)
    obtain ⟨xp, hxp⟩ := N.parent_exists hxn
    have hxpc : N.Ancestor u xp :=
      ((N.ancestor_child_iff hxp).mp hx).resolve_right hhx.symm
    have hpre : E.symm x ≠ r := fun h => hxi (by
      have h' : E r = x := by rw [← h, E.apply_symm_apply]
      exact h' ▸ hir)
    obtain ⟨z, hz⟩ := N.parent_exists hpre
    have hleaf : ¬ N.Internal (E.symm x) := mt hInv.mp hxi
    have hz1 : N.Ancestor (E.symm xp) z :=
      N.leaf_neighbor_ancestor hleaf hz (e.symm.map_rel_iff.mpr (N.child_adj hxp))
    have hz2 : N.Ancestor (E.symm y) z := N.leaf_neighbor_ancestor hleaf hz hab.symm
    exact hpath ⟨_, hz⟩ hz1 hz2 (by simpa) (E.apply_symm_apply y)

end Mo313558.NormalPaths

namespace Mo313558

private theorem le_choose_of_pos_lt {n k : ℕ} (hpos : 0 < k) (hlt : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => exact (Nat.not_lt_zero k hlt).elim
  | succ n ih =>
    by_cases hOne : k = 1
    · simp [hOne]
    by_cases hLast : k = n
    · subst k
      rw [Nat.choose_succ_self_right]
    have hkn : k < n := lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hLast
    cases k with
    | zero => exact (Nat.not_lt_zero 0 hpos).elim
    | succ j =>
      rw [Nat.choose_succ_succ]
      have hbig := ih (k := j + 1) (Nat.succ_pos j) hkn
      have hsmall : 1 ≤ n.choose j :=
        Nat.choose_pos ((Nat.le_succ j).trans (Nat.le_of_lt hkn))
      exact (Nat.add_comm n 1).le.trans (Nat.add_le_add hsmall hbig)

/-- A palette of size `K` supports `K` distinct sets of any positive size below `K`. -/
theorem subsetCodes {K t : ℕ} (hpos : 0 < t) (hlt : t < K) :
    ∃ f : Fin K → Finset (Fin K), Function.Injective f ∧ ∀ x, (f x).card = t := by
  classical
  let codes := (Finset.univ : Finset (Fin K)).powersetCard t
  have hcard : K ≤ codes.card := by
    change K ≤ (Finset.powersetCard t (Finset.univ : Finset (Fin K))).card
    rw [Finset.card_powersetCard]
    simpa using le_choose_of_pos_lt hpos hlt
  let e : Fin K ↪ ↥codes := (Fin.castLEEmb hcard).trans codes.equivFin.symm.toEmbedding
  refine ⟨fun x => (e x).val, ?_, ?_⟩
  · intro x y h
    exact e.injective (Subtype.ext h)
  · intro x
    exact (Finset.mem_powersetCard.mp (e x).property).2

/-- A finite child type can be assigned exactly the elements of a code of matching size. -/
theorem assignSubset {K : ℕ} {Child : Type*} [Fintype Child]
    (s : Finset (Fin K)) (hs : s.card = Fintype.card Child) :
    ∃ e : Child ↪ Fin K, Finset.univ.map e = s := by
  classical
  let equiv : Child ≃ ↥s := (Fintype.equivFin Child).trans (s.equivFinOfCardEq hs).symm
  let e : Child ↪ Fin K := equiv.toEmbedding.trans (Function.Embedding.subtype fun a => a ∈ s)
  refine ⟨e, Finset.ext fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨child, -, rfl⟩ := Finset.mem_map.mp ha
    exact (equiv child).property
  · intro ha
    refine Finset.mem_map.mpr ⟨equiv.symm ⟨a, ha⟩, Finset.mem_univ _, ?_⟩
    change (equiv (equiv.symm ⟨a, ha⟩)).val = a
    rw [Equiv.apply_symm_apply]

end Mo313558

namespace Mo313558.LeafWords

private noncomputable def depthEquiv {V : Type*} (s : Finset V) (depth : V → ℕ)
    (hdepth : Set.InjOn depth s) : ↥s ≃ ↥(s.image depth) := by
  refine Equiv.ofBijective
    (fun x : ↥s => ⟨depth x.val, Finset.mem_image_of_mem depth x.property⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (hdepth x.property y.property (congrArg Subtype.val h))
  · intro d
    obtain ⟨x, hx, hxd⟩ := Finset.mem_image.mp d.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxd⟩

theorem depthImageLarge {V : Type*} {δ : ℕ} {s : Finset V} {depth : V → ℕ}
    (hdepth : Set.InjOn depth s) (hδ : δ ≤ s.card) :
    δ ≤ (s.image depth).card := by
  rwa [Finset.card_image_of_injOn hdepth]

/-- Enumerate the first `δ` distinct depths in increasing order. -/
noncomputable def depthAt {δ : ℕ} (depths : Finset ℕ) (hδ : δ ≤ depths.card)
    (i : Fin δ) : ↥depths :=
  depths.orderIsoOfFin rfl (Fin.castLE hδ i)

private theorem depthAt_val_congr {δ : ℕ} {depths depths' : Finset ℕ}
    (h : depths = depths') (hδ : δ ≤ depths.card) (hδ' : δ ≤ depths'.card)
    (i : Fin δ) : (depthAt depths hδ i).val = (depthAt depths' hδ' i).val := by
  subst depths'
  rfl

/-- Select one neighbor of each of the first `δ` depths, in increasing depth order. -/
noncomputable def select {V : Type*} {δ : ℕ} (s : Finset V) (depth : V → ℕ)
    (hdepth : Set.InjOn depth s) (hδ : δ ≤ s.card) : Fin δ ↪ ↥s :=
  (Fin.castLEEmb (depthImageLarge hdepth hδ)).trans
    (((s.image depth).orderIsoOfFin rfl).toEquiv.toEmbedding.trans
      (depthEquiv s depth hdepth).symm.toEmbedding)

theorem select_depth {V : Type*} {δ : ℕ} (s : Finset V) (depth : V → ℕ)
    (hdepth : Set.InjOn depth s) (hδ : δ ≤ s.card) (i : Fin δ) :
    depth (select s depth hdepth hδ i).val =
      (depthAt (s.image depth) (depthImageLarge hdepth hδ) i).val := by
  change depth ((depthEquiv s depth hdepth).symm
    (depthAt (s.image depth) (depthImageLarge hdepth hδ) i)).val = _
  exact congrArg Subtype.val ((depthEquiv s depth hdepth).apply_symm_apply _)

/-- A depth-preserving equivalence that transports the neighborhood transports each coordinate. -/
theorem select_natural {V W : Type*} {δ : ℕ}
    (s : Finset V) (t : Finset W) (depth : V → ℕ) (depth' : W → ℕ)
    (hdepth : Set.InjOn depth s) (hdepth' : Set.InjOn depth' t)
    (hδ : δ ≤ s.card) (hδ' : δ ≤ t.card)
    (e : V ≃ W) (hmap : s.map e.toEmbedding = t)
    (he : ∀ x ∈ s, depth' (e x) = depth x) (i : Fin δ) :
    e (select s depth hdepth hδ i).val = (select t depth' hdepth' hδ' i).val := by
  have hmem (x : V) (hx : x ∈ s) : e x ∈ t := by
    rw [← hmap]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have himage : s.image depth = t.image depth' := by
    ext d
    constructor
    · intro hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨e x, hmem x hx, he x hx⟩
    · intro hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      rw [← hmap] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_image.mpr ⟨x, hx, (he x hx).symm⟩
  let x := select s depth hdepth hδ i
  let y := select t depth' hdepth' hδ' i
  change e x.val = y.val
  apply hdepth' (hmem x.val x.property) y.property
  calc
    depth' (e x.val) = depth x.val := he x.val x.property
    _ = (depthAt (s.image depth) (depthImageLarge hdepth hδ) i).val :=
      select_depth s depth hdepth hδ i
    _ = (depthAt (t.image depth') (depthImageLarge hdepth' hδ') i).val :=
      depthAt_val_congr himage _ _ i
    _ = depth' y.val := (select_depth t depth' hdepth' hδ' i).symm

/-- Extend a word on the selected coordinates by a fixed color at other neighbors. -/
noncomputable def extendWord {V Color : Type*} {δ : ℕ}
    (s : Finset V) (depth : V → ℕ) (hdepth : Set.InjOn depth s)
    (hδ : δ ≤ s.card) (word : Fin δ → Color) (fallback : Color) : ↥s → Color :=
  Function.extend (select s depth hdepth hδ) word (fun _ => fallback)

@[simp] theorem extendWord_select {V Color : Type*} {δ : ℕ}
    (s : Finset V) (depth : V → ℕ) (hdepth : Set.InjOn depth s)
    (hδ : δ ≤ s.card) (word : Fin δ → Color) (fallback : Color) (i : Fin δ) :
    extendWord s depth hdepth hδ word fallback (select s depth hdepth hδ i) = word i := by
  unfold extendWord
  exact (select s depth hdepth hδ).injective.extend_apply word (fun _ => fallback) i

end Mo313558.LeafWords

namespace Mo313558

universe u

/-- Children of one type, with the root excluded from its own children. -/
abbrev TypedChild {V : Type u} (r : V) (parent : V → V) (kind : V → Bool)
    (v : V) (b : Bool) :=
  { w : V // w ≠ r ∧ parent w = v ∧ kind w = b }

/-- The child-type bijection induced by a symmetry preserving the rooted tree and types. -/
def typedChildEquiv {V : Type u} {r : V} {parent : V → V} {kind : V → Bool}
    (σ : Equiv.Perm V) (hr : σ r = r) (hp : ∀ v, parent (σ v) = σ (parent v))
    (hk : ∀ v, kind (σ v) = kind v) (v : V) (b : Bool) :
    TypedChild r parent kind v b ≃ TypedChild r parent kind (σ v) b where
  toFun x := ⟨σ x.val, fun h => x.property.1 (σ.injective (h.trans hr.symm)),
    (hp x.val).trans (congrArg σ x.property.2.1), (hk x.val).trans x.property.2.2⟩
  invFun x := ⟨σ.symm x.val, by
    intro h
    apply x.property.1
    simpa only [Equiv.apply_symm_apply] using (congrArg σ h).trans hr,
    by
      apply σ.injective
      rw [← hp, Equiv.apply_symm_apply]
      exact x.property.2.1,
    by
      have h := hk (σ.symm x.val)
      exact (by simpa only [Equiv.apply_symm_apply] using h.symm :
        kind (σ.symm x.val) = kind x.val).trans x.property.2.2⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

private noncomputable def descendCodes {V : Type u} [DecidableEq V] {K : ℕ}
    (rootCode : Fin K) (r : V) (parent : V → V) (depth : V → ℕ) (kind : V → Bool)
    (step : (v : V) → Fin K → (b : Bool) → TypedChild r parent kind v b ↪ Fin K)
    (depth_step : ∀ v, v ≠ r → depth (parent v) < depth v) (v : V) : Fin K :=
  if h : v = r then rootCode
  else step (parent v) (descendCodes rootCode r parent depth kind step depth_step (parent v))
      (kind v) ⟨v, h, rfl, rfl⟩
termination_by depth v
decreasing_by exact depth_step v h

/-- Finite rooted-tree codes using only disjoint child-type injections and recoverable
sets at nonroot internal vertices. It takes the two finite subset facts as parameters
to keep the abstract tree construction independent of any graph and codebook implementation. -/
theorem exists_reconstructible_tree_codes {V : Type u} [Fintype V] [DecidableEq V]
    {K : ℕ} (hK : 0 < K)
    (r : V) (parent : V → V) (depth : V → ℕ) (kind picked : V → Bool)
    (depth_step : ∀ v, v ≠ r → depth (parent v) < depth v)
    (child_bound : ∀ v b, Fintype.card (TypedChild r parent kind v b) ≤ K)
    (nonroot_bound : ∀ v, v ≠ r → ∀ b, Fintype.card (TypedChild r parent kind v b) < K)
    (picked_nonempty : ∀ v, v ≠ r → (∃ w, w ≠ r ∧ parent w = v) →
      0 < Fintype.card (TypedChild r parent kind v (picked v)))
    (subsetCodes : ∀ t, 0 < t → t < K →
      ∃ f : Fin K → Finset (Fin K), Function.Injective f ∧ ∀ x, (f x).card = t)
    (assignSubset : ∀ (Child : Type u) [Fintype Child] (s : Finset (Fin K)),
      s.card = Fintype.card Child → ∃ e : Child ↪ Fin K, Finset.univ.map e = s) :
    ∃ code : V → Fin K,
      (∀ v b, Function.Injective (fun x : TypedChild r parent kind v b => code x.val)) ∧
      ∀ (σ : Equiv.Perm V), σ r = r → (∀ v, parent (σ v) = σ (parent v)) →
        (∀ v, kind (σ v) = kind v) → (∀ v, picked (σ v) = picked v) →
        (∀ v, (¬ ∃ w, w ≠ r ∧ parent w = v) → code (σ v) = code v) →
        ∀ v, σ v = v := by
  classical
  let N (v : V) (b : Bool) := Fintype.card (TypedChild r parent kind v b)
  let family (t : ℕ) (ht : 0 < t) (hlt : t < K) :
      Fin K → Finset (Fin K) := (subsetCodes t ht hlt).choose
  have family_inj (t : ℕ) (ht : 0 < t) (hlt : t < K) :
      Function.Injective (family t ht hlt) :=
    (subsetCodes t ht hlt).choose_spec.1
  have family_card (t : ℕ) (ht : 0 < t) (hlt : t < K) (c : Fin K) :
      (family t ht hlt c).card = t :=
    (subsetCodes t ht hlt).choose_spec.2 c
  let step (v : V) (c : Fin K) (b : Bool) : TypedChild r parent kind v b ↪ Fin K :=
    if hp : v ≠ r ∧ b = picked v ∧ 0 < N v b then
      (assignSubset (TypedChild r parent kind v b)
        (family (N v b) hp.2.2 (nonroot_bound v hp.1 b) c)
        (family_card (N v b) hp.2.2 (nonroot_bound v hp.1 b) c)).choose
    else
      (Fintype.equivFin (TypedChild r parent kind v b)).toEmbedding.trans
        (Fin.castLEEmb (child_bound v b))
  have step_image (v : V) (hv : v ≠ r) (c : Fin K)
      (ht : 0 < N v (picked v)) :
      Finset.univ.map (step v c (picked v)) =
        family (N v (picked v)) ht (nonroot_bound v hv (picked v)) c := by
    have h : v ≠ r ∧ picked v = picked v ∧ 0 < N v (picked v) := ⟨hv, rfl, ht⟩
    simp only [step, dif_pos h]
    exact (assignSubset (TypedChild r parent kind v (picked v))
      (family (N v (picked v)) ht (nonroot_bound v hv (picked v)) c)
      (family_card (N v (picked v)) ht (nonroot_bound v hv (picked v)) c)).choose_spec
  let code := descendCodes ⟨0, hK⟩ r parent depth kind step depth_step
  have code_child (v : V) (b : Bool) (w : TypedChild r parent kind v b) :
      code w.val = step v (code v) b w := by
    obtain ⟨w, hn, hp, hb⟩ := w
    change descendCodes ⟨0, hK⟩ r parent depth kind step depth_step w = _
    rw [descendCodes, dif_neg hn]
    subst v
    subst b
    rfl
  have child_injective (v : V) (b : Bool) :
      Function.Injective (fun x : TypedChild r parent kind v b => code x.val) := by
    intro x y h
    apply (step v (code v) b).injective
    simpa only [code_child] using h
  refine ⟨code, child_injective, ?_⟩
  intro σ hroot hparent hkind hpicked hleaf
  have codes_preserved (z : V) : code (σ z) = code z := by
    by_contra hz
    let bad : Finset V := Finset.univ.filter (fun v => code (σ v) ≠ code v)
    have hzbad : z ∈ bad := by simp [bad, hz]
    obtain ⟨v, hv_bad, vmax⟩ := Finset.exists_max_image bad depth ⟨z, hzbad⟩
    have badv : code (σ v) ≠ code v := (Finset.mem_filter.mp hv_bad).2
    have child_preserved (w : V) (hw : w ≠ r) (hpar : parent w = v) :
        code (σ w) = code w := by
      by_contra he
      have hwb : w ∈ bad := by simp [bad, he]
      exact (not_lt_of_ge (vmax w hwb)) (hpar ▸ depth_step w hw)
    apply badv
    by_cases hv : v = r
    · subst v
      rw [hroot]
    by_cases hl : ∃ w, w ≠ r ∧ parent w = v
    · have hσv : σ v ≠ r := fun h => hv (σ.injective (h.trans hroot.symm))
      have ht0 : 0 < N v (picked v) := picked_nonempty v hv hl
      let e : TypedChild r parent kind v (picked v) ≃
          TypedChild r parent kind (σ v) (picked v) :=
        typedChildEquiv σ hroot hparent hkind v (picked v)
      have hN : N (σ v) (picked (σ v)) = N v (picked v) := by
        rw [hpicked]
        exact (Fintype.card_congr e).symm
      have ht1 : 0 < N (σ v) (picked (σ v)) := hN.symm ▸ ht0
      have himage : Finset.univ.map (step (σ v) (code (σ v)) (picked (σ v))) =
          Finset.univ.map (step v (code v) (picked v)) := by
        rw [hpicked]
        ext j
        simp only [Finset.mem_map, Finset.mem_univ, true_and, ← code_child]
        constructor
        · rintro ⟨w, hw⟩
          let a := e.symm w
          have he : σ a.val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          have hc := child_preserved a.val a.property.1 a.property.2.1
          exact ⟨a, hc.symm.trans ((congrArg code he).trans hw)⟩
        · rintro ⟨w, hw⟩
          exact ⟨e w, (child_preserved w.val w.property.1 w.property.2.1).trans hw⟩
      rw [step_image (σ v) hσv _ ht1, step_image v hv _ ht0] at himage
      apply family_inj (N v (picked v)) ht0 (nonroot_bound v hv (picked v))
      simpa only [hN] using himage
    · exact hleaf v hl
  intro v
  generalize hd : depth v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n IH =>
    by_cases hv : v = r
    · simpa [hv] using hroot
    have hσv : σ v ≠ r := fun h => hv (σ.injective (h.trans hroot.symm))
    have hlt : depth (parent v) < n := hd ▸ depth_step v hv
    have hf := IH _ hlt (parent v) rfl
    let v₀ : TypedChild r parent kind (parent v) (kind v) := ⟨v, hv, rfl, rfl⟩
    let v₁ : TypedChild r parent kind (parent v) (kind v) :=
      ⟨σ v, hσv, (hparent v).trans hf, hkind v⟩
    exact congrArg Subtype.val (child_injective _ _ (show code v₁.val = code v₀.val from
      codes_preserved v))

end Mo313558

namespace Mo313558

/-- The two possible orientations of a step between consecutive positions in a list. -/
def StepAdj {n : ℕ} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

theorem stepAdj_rev {n : ℕ} (a b : Fin n) :
    StepAdj a.rev b.rev ↔ StepAdj a b := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [StepAdj, Fin.val_rev]
  omega

private theorem fix_zero_forces_identity {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hAdj : ∀ a b, StepAdj (σ a) (σ b) ↔ StepAdj a b)
    (hz : σ 0 = 0) : ∀ i, σ i = i := by
  suffices aux : ∀ (j : ℕ) (hj : j < n + 1), (σ ⟨j, hj⟩).val = j by
    intro i
    exact Fin.ext (aux i.val i.isLt)
  intro j
  induction j using Nat.strong_induction_on with
  | h j IH =>
    intro hj
    by_cases hzero : j = 0
    · subst j
      exact congrArg Fin.val hz
    have hjpos : 0 < j := Nat.pos_of_ne_zero hzero
    let prev : Fin (n + 1) := ⟨j - 1, by omega⟩
    let cur : Fin (n + 1) := ⟨j, hj⟩
    have hprev : (σ prev).val = j - 1 := IH (j - 1) (by omega) prev.isLt
    have hs : StepAdj prev cur := by
      left
      change j - 1 + 1 = j
      omega
    have hs' := (hAdj prev cur).mpr hs
    change (σ prev).val + 1 = (σ cur).val ∨ (σ cur).val + 1 = (σ prev).val at hs'
    rcases hs' with hs' | hs'
    · change (σ cur).val = j
      omega
    · let prevprev : Fin (n + 1) := ⟨j - 2, by omega⟩
      have hp' : (σ prevprev).val = j - 2 := IH (j - 2) (by omega) prevprev.isLt
      have he : σ cur = σ prevprev := Fin.ext (by omega)
      have hj' : j = j - 2 := congrArg Fin.val (σ.injective he)
      omega

private theorem image_zero_is_endpoint {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hAdj : ∀ a b, StepAdj (σ a) (σ b) ↔ StepAdj a b) :
    σ 0 = 0 ∨ σ 0 = Fin.last n := by
  by_cases hzero : σ 0 = 0
  · exact Or.inl hzero
  by_cases hlast : σ 0 = Fin.last n
  · exact Or.inr hlast
  exfalso
  have h0 : 0 < (σ 0).val := Nat.pos_of_ne_zero (fun e => hzero (Fin.ext e))
  have hend : (σ 0).val < n := by
    have hn : (σ 0).val < n + 1 := (σ 0).isLt
    by_contra hh
    apply hlast
    apply Fin.ext
    change (σ 0).val = n
    omega
  let lo : Fin (n + 1) := ⟨(σ 0).val - 1, by omega⟩
  let hi : Fin (n + 1) := ⟨(σ 0).val + 1, by omega⟩
  have hlo : StepAdj (σ 0) lo := by
    right
    change (σ 0).val - 1 + 1 = (σ 0).val
    omega
  have hhi : StepAdj (σ 0) hi := Or.inl rfl
  let a := σ.symm lo
  let b := σ.symm hi
  have ha : StepAdj 0 a := (hAdj 0 a).mp (by simpa [a] using hlo)
  have hb : StepAdj 0 b := (hAdj 0 b).mp (by simpa [b] using hhi)
  have he : a = b := by
    apply Fin.ext
    simp only [StepAdj, Fin.val_zero] at ha hb
    omega
  have hlohi : lo = hi := σ.symm.injective he
  have hv : (σ 0).val - 1 = (σ 0).val + 1 := congrArg Fin.val hlohi
  omega

/-- The automorphisms of the consecutive-index relation are identity and reversal. -/
theorem pathEquiv_eq_id_or_rev {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hAdj : ∀ a b, StepAdj (σ a) (σ b) ↔ StepAdj a b) :
    (∀ i, σ i = i) ∨ (∀ i, σ i = i.rev) := by
  cases n with
  | zero => exact Or.inl fun i => Fin.elim0 i
  | succ n =>
    rcases image_zero_is_endpoint σ hAdj with hzero | hlast
    · exact Or.inl (fix_zero_forces_identity σ hAdj hzero)
    · let τ := σ.trans Fin.revPerm
      have hτ : ∀ a b, StepAdj (τ a) (τ b) ↔ StepAdj a b := by
        intro a b
        change StepAdj (σ a).rev (σ b).rev ↔ StepAdj a b
        exact (stepAdj_rev (σ a) (σ b)).trans (hAdj a b)
      have hτ0 : τ 0 = 0 := by
        change (σ 0).rev = 0
        simp [hlast]
      refine Or.inr fun i => ?_
      have hi := fix_zero_forces_identity τ hτ hτ0 i
      change (σ i).rev = i at hi
      simpa only [Fin.rev_rev] using congrArg Fin.rev hi

/-- Reversal of a finite path has at most one fixed position. -/
theorem rev_fixed_unique {n : ℕ} {a b : Fin n} (ha : a.rev = a) (hb : b.rev = b) :
    a = b := by
  have ha' : n - (a.val + 1) = a.val := congrArg Fin.val ha
  have hb' : n - (b.val + 1) = b.val := congrArg Fin.val hb
  have hna := a.isLt
  have hnb := b.isLt
  apply Fin.ext
  omega

theorem pathEquiv_fixed_unique {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hAdj : ∀ a b, StepAdj (σ a) (σ b) ↔ StepAdj a b)
    (hne : ∃ a, σ a ≠ a) {a b : Fin n} (ha : σ a = a) (hb : σ b = b) :
    a = b := by
  rcases pathEquiv_eq_id_or_rev σ hAdj with hid | hrev
  · obtain ⟨i, hi⟩ := hne
    exact (hi (hid i)).elim
  · exact rev_fixed_unique ((hrev a).symm.trans ha) ((hrev b).symm.trans hb)

private theorem orderedPath_forward_iff {α : Type*} (xs : List α) (route : α → List α)
    (hr : ∀ i : Fin xs.length, route (xs.get i) = xs.take (i.val + 1))
    (i j : Fin xs.length) :
    route (xs.get j) = route (xs.get i) ++ [xs.get j] ↔ i.val + 1 = j.val := by
  constructor
  · intro h
    have hlen (a : Fin xs.length) : (route (xs.get a)).length = a.val + 1 := by
      rw [hr, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt a.isLt)]
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton, hlen] at hl
    omega
  · intro h
    calc
      route (xs.get j) = xs.take (j.val + 1) := hr j
      _ = xs.take j.val ++ [xs.get j] := List.take_succ_eq_append_getElem j.isLt
      _ = route (xs.get i) ++ [xs.get j] := by rw [hr i, h]

/-- When each route is the prefix ending at its index, the unoriented child-edge relation
on the ordered vertices is exactly consecutive-index adjacency. -/
theorem orderedPath_step_iff {α : Type*} (xs : List α) (route : α → List α)
    (hr : ∀ i : Fin xs.length, route (xs.get i) = xs.take (i.val + 1))
    (i j : Fin xs.length) :
    (route (xs.get j) = route (xs.get i) ++ [xs.get j] ∨
      route (xs.get i) = route (xs.get j) ++ [xs.get i]) ↔ StepAdj i j :=
  or_congr (orderedPath_forward_iff xs route hr i j) (orderedPath_forward_iff xs route hr j i)

/-- The positions of the two ends of any ordered consecutive pair are unique
when the vertex list is simple. -/
theorem listPath_adj_iff {α : Type*} {xs : List α} (hn : xs.Nodup)
    (i j : Fin xs.length) :
    (∃ a b : Fin xs.length, StepAdj a b ∧ xs.get a = xs.get i ∧ xs.get b = xs.get j) ↔
      StepAdj i j := by
  constructor
  · rintro ⟨a, b, hab, hai, hbj⟩
    obtain rfl := hn.injective_get hai
    obtain rfl := hn.injective_get hbj
    exact hab
  · intro h
    exact ⟨i, j, h, rfl, rfl⟩

end Mo313558

namespace Mo313558.NormalPaths

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : V} (N : NormalPaths G r)

theorem exists_leaf : ∃ a, ¬ N.Internal a := by
  classical
  have hex : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ _⟩
  obtain ⟨a, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun x => (N.path x).length) hex
  refine ⟨a, ?_⟩
  rintro ⟨b, hb⟩
  have hle := hmax b (Finset.mem_univ b)
  have hlt := N.child_length hb
  omega

omit [Fintype V] in
theorem marked_adj {a b : V} (h : N.MarkedEdge a b) : G.Adj a b :=
  h.2.2.elim (fun h => N.child_adj h) (fun h => (N.child_adj h).symm)

omit [Fintype V] in
theorem neighbor_of_leaf_is_marked {a b : V} (ha : ¬ N.Internal a) (hab : G.Adj a b) :
    N.Internal b := by
  rcases N.comparable hab with h | h
  · obtain ⟨c, hc, -⟩ := N.child_on_path h (G.ne_of_adj hab)
    exact (ha ⟨c, hc⟩).elim
  · obtain ⟨c, hc, -⟩ := N.child_on_path h (G.ne_of_adj hab.symm)
    exact ⟨c, hc⟩

/-- When all marked vertices are comparable, enumerate the marked path from its
original root. Its marked adjacencies are precisely successive coordinates. -/
theorem exists_marked_order (hr : N.Internal r)
    (hc : ∀ a b, N.Internal a → N.Internal b → N.Ancestor a b ∨ N.Ancestor b a) :
    ∃ n, ∃ order : Fin n ≃ {a : V // N.Internal a},
      ∀ i j, N.MarkedEdge (order i).val (order j).val ↔ Mo313558.StepAdj i j := by
  classical
  let marked := (Finset.univ : Finset V).filter N.Internal
  have hex : marked.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image marked (fun a => (N.path a).length) hex
  have hti : N.Internal t := (Finset.mem_filter.mp ht).2
  let l := N.path t
  have hI (a : V) : a ∈ l ↔ N.Internal a := by
    constructor
    · intro ha
      exact N.internal_of_ancestor ha hti
    · intro ha
      rcases hc a t ha hti with h | h
      · exact h
      · have hle := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        have he := (N.prefix_of_mem h).eq_of_length_le hle
        have ha' : a = t := by
          simpa [N.last_path] using (congrArg List.getLast? he).symm
        subst a
        exact N.ancestor_self t
  let changeSubtype : {a : V // a ∈ l} ≃ {a : V // N.Internal a} :=
    Equiv.subtypeEquiv (Equiv.refl V) hI
  let order := ((N.nodup t).getEquiv l).trans changeSubtype
  have hget (i : Fin l.length) : (order i).val = l.get i := rfl
  have hroute (i : Fin l.length) : N.path (l.get i) = l.take (i.val + 1) := by
    apply N.path_eq_prefix_of_last (List.take_prefix _ _)
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem i.isLt)).trans
      List.getLast?_concat
  refine ⟨l.length, order, ?_⟩
  intro i j
  rw [hget, hget]
  have hi := (hI (l.get i)).mp (List.get_mem l i)
  have hj := (hI (l.get j)).mp (List.get_mem l j)
  change (N.Internal (l.get i) ∧ N.Internal (l.get j) ∧ _) ↔ _
  rw [and_iff_right hi, and_iff_right hj]
  exact Mo313558.orderedPath_step_iff l N.path hroute i j

end Mo313558.NormalPaths

namespace Mo313558.ReflectionWords

private theorem subset_contains_avoids {Word : Type*} [DecidableEq Word]
    {catalog : Finset Word} {m : ℕ} {a b : Word}
    (ha : a ∈ catalog) (hb : b ∈ catalog) (hab : a ≠ b)
    (hpos : 0 < m) (hsmall : m < catalog.card) :
    ∃ picked : Finset Word,
      picked ⊆ catalog ∧ picked.card = m ∧ a ∈ picked ∧ b ∉ picked := by
  let rest := (catalog.erase b).erase a
  have haAfter : a ∈ catalog.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hroom : m - 1 ≤ rest.card := by
    change m - 1 ≤ ((catalog.erase b).erase a).card
    rw [Finset.card_erase_of_mem haAfter, Finset.card_erase_of_mem hb]
    exact Nat.sub_le_sub_right (Nat.le_sub_one_of_lt hsmall) 1
  obtain ⟨picked, hsub, hcard⟩ := Finset.exists_subset_card_eq hroom
  have haOut : a ∉ picked := fun h => Finset.notMem_erase a (catalog.erase b) (hsub h)
  have hbOut : b ∉ picked := fun h =>
    Finset.notMem_erase b catalog (Finset.mem_of_mem_erase (hsub h))
  refine ⟨insert a picked, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ha
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub hw))
  · rw [Finset.card_insert_of_notMem haOut, hcard, Nat.sub_add_cancel hpos]
  · intro h
    rcases Finset.mem_insert.mp h with heq | hw
    · exact hab heq.symm
    · exact hbOut hw

/-- Break transport from one occupied group, either by changing its image group or by
separating a moved word from its image in the same group. -/
theorem preventCatalogTransport {Group Word : Type*} [DecidableEq Word]
    (catalog : Group → Finset Word) (size : Group → ℕ)
    (moveGroup : Group → Group) (moveWord : Word ↪ Word)
    (hcatalog : ∀ g, (catalog g).map moveWord = catalog (moveGroup g))
    (hsmall : ∀ g, size g < (catalog g).card)
    (anchor : Group) (hpos : 0 < size anchor)
    (hmoves : moveGroup anchor ≠ anchor ∨
      ∃ w ∈ catalog anchor, moveWord w ≠ w) :
    ∃ picked : Group → Finset Word,
      (∀ g, picked g ⊆ catalog g ∧ (picked g).card = size g) ∧
      (picked anchor).map moveWord ≠ picked (moveGroup anchor) := by
  classical
  have hexists (g : Group) : ∃ s ⊆ catalog g, s.card = size g :=
    Finset.exists_subset_card_eq (Nat.le_of_lt (hsmall g))
  let base (g : Group) := Classical.choose (hexists g)
  have hbase (g : Group) : base g ⊆ catalog g ∧ (base g).card = size g :=
    Classical.choose_spec (hexists g)
  have hupdate (g : Group) (s : Finset Word) (hsub : s ⊆ catalog g)
      (hcard : s.card = size g) :
      ∀ j, Function.update base g s j ⊆ catalog j ∧
        (Function.update base g s j).card = size j := by
    intro j
    by_cases hj : j = g
    · subst j
      simpa only [Function.update_self] using And.intro hsub hcard
    · simpa only [Function.update_of_ne hj] using hbase j
  by_cases hfix : moveGroup anchor = anchor
  · obtain ⟨w, hw, hne⟩ := hmoves.resolve_left (fun h => h hfix)
    have hmap : moveWord w ∈ catalog anchor := by
      rw [← hfix, ← hcatalog anchor]
      exact Finset.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨s, hsub, hcard, hwin, hout⟩ :=
      subset_contains_avoids hw hmap hne.symm hpos (hsmall anchor)
    refine ⟨Function.update base anchor s, hupdate anchor s hsub hcard, ?_⟩
    rw [hfix, Function.update_self]
    intro h
    apply hout
    rw [← h]
    exact Finset.mem_map.mpr ⟨w, hwin, rfl⟩
  · have hnonempty : (base anchor).Nonempty := Finset.card_pos.mp (by
      rw [(hbase anchor).2]
      exact hpos)
    obtain ⟨w, hw⟩ := hnonempty
    have hmap : moveWord w ∈ catalog (moveGroup anchor) := by
      rw [← hcatalog anchor]
      exact Finset.mem_map.mpr ⟨w, (hbase anchor).1 hw, rfl⟩
    have hroom : size (moveGroup anchor) ≤ ((catalog (moveGroup anchor)).erase (moveWord w)).card := by
      rw [Finset.card_erase_of_mem hmap]
      exact Nat.le_sub_one_of_lt (hsmall (moveGroup anchor))
    obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hroom
    refine ⟨Function.update base (moveGroup anchor) s,
      hupdate (moveGroup anchor) s (fun _ ha => Finset.mem_of_mem_erase (hsub ha)) hcard, ?_⟩
    have hne : anchor ≠ moveGroup anchor := fun h => hfix h.symm
    rw [Function.update_of_ne hne, Function.update_self]
    intro h
    have hin : moveWord w ∈ (base anchor).map moveWord :=
      Finset.mem_map.mpr ⟨w, hw, rfl⟩
    exact Finset.notMem_erase (moveWord w) (catalog (moveGroup anchor)) (hsub (h ▸ hin))

/-- Number the leaves of each group by the elements of its selected catalog. -/
theorem assignCatalogs {Group Word : Type*} {Leaves : Group → Type*}
    [∀ g, Fintype (Leaves g)] (picked : Group → Finset Word)
    (hcard : ∀ g, (picked g).card = Fintype.card (Leaves g)) :
    ∃ color : ∀ g, Leaves g ↪ Word, ∀ g, Finset.univ.map (color g) = picked g := by
  classical
  let number (g : Group) : Leaves g ≃ ↥(picked g) :=
    (Fintype.equivFin (Leaves g)).trans ((picked g).equivFinOfCardEq (hcard g)).symm
  let color (g : Group) : Leaves g ↪ Word :=
    (number g).toEmbedding.trans (Function.Embedding.subtype fun w => w ∈ picked g)
  refine ⟨color, fun g => Finset.ext fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hw
    exact (number g l).property
  · intro hw
    refine Finset.mem_map.mpr ⟨(number g).symm ⟨w, hw⟩, Finset.mem_univ _, ?_⟩
    change (number g ((number g).symm ⟨w, hw⟩)).val = w
    rw [Equiv.apply_symm_apply]

/-- A bijection of two leaf groups preserving transported words also transports their catalogs. -/
theorem map_catalog_of_words {Word A B : Type*} [Fintype A] [Fintype B]
    (a : A ↪ Word) (b : B ↪ Word) (moveWord : Word ↪ Word)
    (e : A ≃ B) (he : ∀ x, moveWord (a x) = b (e x)) :
    (Finset.univ.map a).map moveWord = Finset.univ.map b := by
  apply Finset.ext
  intro w
  constructor
  · intro hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨e x, Finset.mem_univ _, (he x).symm⟩
  · intro hw
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hw
    refine Finset.mem_map.mpr ⟨a (e.symm y), Finset.mem_map.mpr
      ⟨e.symm y, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [he, Equiv.apply_symm_apply]

/-- A full word is set to the fallback color off the chosen neighbor set. -/
noncomputable def wordCatalog {V Color : Type*} [Fintype V] [Fintype Color]
    (neighbors : Finset V) (fallback : Color) : Finset (V → Color) := by
  classical
  exact Finset.univ.filter (fun w => ∀ v ∉ neighbors, w v = fallback)

theorem mem_wordCatalog {V Color : Type*} [Fintype V] [Fintype Color]
    {neighbors : Finset V} {fallback : Color} {w : V → Color} :
    w ∈ wordCatalog neighbors fallback ↔ ∀ v ∉ neighbors, w v = fallback := by
  classical
  simp [wordCatalog]

theorem wordCatalog_card {V Color : Type*} [Fintype V] [Fintype Color]
    (neighbors : Finset V) (fallback : Color) :
    (wordCatalog neighbors fallback).card = Fintype.card Color ^ neighbors.card := by
  classical
  let extend (w : ↥neighbors → Color) (v : V) :=
    if hv : v ∈ neighbors then w ⟨v, hv⟩ else fallback
  have hmem (w : ↥neighbors → Color) : extend w ∈ wordCatalog neighbors fallback :=
    mem_wordCatalog.mpr (by intro v hv; simp [extend, hv])
  let eqv : (↥neighbors → Color) ≃ ↥(wordCatalog neighbors fallback) :=
    { toFun := fun w => ⟨extend w, hmem w⟩
      invFun := fun w v => w.val v.val
      left_inv := by
        intro w
        change (fun v : ↥neighbors => extend w v.val) = w
        funext v
        simp [extend, v.property]
      right_inv := by
        intro w
        apply Subtype.ext
        change extend (fun v : ↥neighbors => w.val v.val) = w.val
        funext v
        by_cases hv : v ∈ neighbors
        · simp [extend, hv]
        · simpa [extend, hv] using ((mem_wordCatalog.mp w.property) v hv).symm }
  have h := Fintype.card_congr eqv
  rw [Fintype.card_coe] at h
  have h' := Fintype.card_congr (Equiv.arrowCongr neighbors.equivFin (Equiv.refl Color))
  rw [Fintype.card_pi_const] at h'
  exact h.symm.trans h'

/-- Transport a full word by renaming its coordinates. -/
def reflectWord {V Color : Type*} (reflection : V ≃ V) : (V → Color) ≃ (V → Color) :=
  Equiv.arrowCongr reflection (Equiv.refl Color)

theorem reflectWord_apply {V Color : Type*} (reflection : V ≃ V)
    (w : V → Color) (v : V) : reflectWord reflection w v = w (reflection.symm v) := by
  simp [reflectWord]

theorem wordCatalog_map {V Color : Type*} [Fintype V] [Fintype Color]
    (neighbors : Finset V) (fallback : Color) (reflection : V ≃ V) :
    (wordCatalog neighbors fallback).map (reflectWord reflection).toEmbedding =
      wordCatalog (neighbors.map reflection.toEmbedding) fallback := by
  apply Finset.ext
  intro w
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
    apply mem_wordCatalog.mpr
    intro v hv
    change u (reflection.symm v) = fallback
    apply mem_wordCatalog.mp hu
    intro hn
    exact hv (Finset.mem_map.mpr ⟨_, hn, reflection.apply_symm_apply v⟩)
  · intro h
    refine Finset.mem_map.mpr ⟨(reflectWord reflection).symm w, ?_,
      (reflectWord reflection).apply_symm_apply w⟩
    apply mem_wordCatalog.mpr
    intro v hv
    change w (reflection v) = fallback
    apply mem_wordCatalog.mp h
    intro hn
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hn
    exact hv ((reflection.injective he) ▸ hx)

private theorem wordCatalog_has_moved {V Color : Type*} [Fintype V] [Fintype Color]
    (neighbors : Finset V) (fallback other : Color) (hdifferent : other ≠ fallback)
    (reflection : V ≃ V) (hmove : ∃ v ∈ neighbors, reflection v ≠ v) :
    ∃ w ∈ wordCatalog neighbors fallback, reflectWord reflection w ≠ w := by
  classical
  obtain ⟨v, hv, hne⟩ := hmove
  let w (x : V) := if x = v then other else fallback
  refine ⟨w, mem_wordCatalog.mpr ?_, ?_⟩
  · intro x hx
    have h : x ≠ v := fun he => hx (he.symm ▸ hv)
    simp [w, h]
  · intro he
    have h := congrFun he (reflection v)
    change w (reflection.symm (reflection v)) = w (reflection v) at h
    rw [Equiv.symm_apply_apply] at h
    exact hdifferent (by simpa [w, hne] using h)

/-- On the path, a nontrivial reversal has at most one fixed coordinate. Each occupied
neighborhood has at least two coordinates. Choose full words so a word-preserving
bijection between every leaf group and its reversed image is impossible. -/
theorem breakPathReflection {V Color : Type*} [Fintype V] [Fintype Color]
    {Leaves : Finset V → Type*} [∀ s, Fintype (Leaves s)]
    (fallback other : Color) (hdifferent : other ≠ fallback) (reflection : V ≃ V)
    (hfix : ∀ x y, reflection x = x → reflection y = y → x = y)
    (hsmall : ∀ s : Finset V, Fintype.card (Leaves s) < Fintype.card Color ^ s.card)
    (anchor : Finset V) (hanchor : 1 < anchor.card) (hpos : 0 < Fintype.card (Leaves anchor)) :
    ∃ color : ∀ s, Leaves s ↪ (V → Color),
      (∀ s l v, v ∉ s → color s l v = fallback) ∧
      ¬ ∃ transport : ∀ s, Leaves s ≃ Leaves (s.map reflection.toEmbedding),
        ∀ s l, reflectWord reflection (color s l) =
          color (s.map reflection.toEmbedding) (transport s l) := by
  classical
  have hmove : ∃ v ∈ anchor, reflection v ≠ v := by
    by_contra h
    have hf (v : V) (hv : v ∈ anchor) : reflection v = v := by
      by_contra hn
      exact h ⟨v, hv, hn⟩
    have hnonempty : anchor.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hanchor)
    obtain ⟨x, hx⟩ := hnonempty
    have hsub : anchor ⊆ {x} := by
      intro y hy
      exact Finset.mem_singleton.mpr (hfix y x (hf y hy) (hf x hx))
    exact (not_le_of_gt hanchor) (by simpa only [Finset.card_singleton] using Finset.card_le_card hsub)
  obtain ⟨picked, hpicked, hbreak⟩ :=
    preventCatalogTransport (fun s => wordCatalog s fallback) (fun s => Fintype.card (Leaves s))
      (fun s => s.map reflection.toEmbedding) (reflectWord reflection).toEmbedding
      (fun s => wordCatalog_map s fallback reflection)
      (fun s => by rw [wordCatalog_card]; exact hsmall s)
      anchor hpos (Or.inr (wordCatalog_has_moved anchor fallback other hdifferent reflection hmove))
  obtain ⟨color, hcolor⟩ := assignCatalogs picked (fun s => (hpicked s).2)
  refine ⟨color, ?_, ?_⟩
  · intro s l v hv
    have h : color s l ∈ picked s := by
      rw [← hcolor s]
      exact Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩
    exact mem_wordCatalog.mp ((hpicked s).1 h) v hv
  · rintro ⟨transport, htransport⟩
    apply hbreak
    rw [← hcolor anchor, ← hcolor (anchor.map reflection.toEmbedding)]
    exact map_catalog_of_words (color anchor) (color (anchor.map reflection.toEmbedding))
      (reflectWord reflection).toEmbedding (transport anchor) (htransport anchor)

end Mo313558.ReflectionWords

namespace Mo313558

universe u

open SimpleGraph

private theorem marked_symm {V : Type u} {G : SimpleGraph V} {r a b : V}
    (N : NormalPaths G r) : N.MarkedEdge a b ↔ N.MarkedEdge b a :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

private theorem marked_adj {V : Type u} {G : SimpleGraph V} {r a b : V}
    (N : NormalPaths G r) (h : N.MarkedEdge a b) : G.Adj a b :=
  h.2.2.elim N.child_adj (fun h => (N.child_adj h).symm)

private theorem child_target_ne_root {V : Type u} {G : SimpleGraph V} {r a b : V}
    (N : NormalPaths G r) (h : N.Child a b) : b ≠ r := by
  intro he
  subst b
  exact (N.child_ne h) (N.ancestor_antisymm (N.child_ancestor h) (N.root_ancestor a))

private noncomputable def rootedParent {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r : V} (N : NormalPaths G r) (v : V) : V :=
  if h : v = r then r else (N.parent_exists h).choose

private theorem rootedParent_child {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r v : V} (N : NormalPaths G r) (hv : v ≠ r) :
    N.Child (rootedParent N v) v := by
  simpa [rootedParent, hv] using (N.parent_exists hv).choose_spec

private theorem rootedParent_eq_of_child {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r a b : V} (N : NormalPaths G r) (h : N.Child a b) :
    rootedParent N b = a :=
  N.child_unique_parent (rootedParent_child N (child_target_ne_root N h)) h

private theorem marked_incident {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r p v : V} (N : NormalPaths G r) (hp : N.Child r p)
    (hpi : N.Internal p) (hv : N.Internal v) : ∃ w, N.MarkedEdge v w := by
  by_cases he : v = r
  · subst v
    exact ⟨p, ⟨p, hp⟩, hpi, Or.inl hp⟩
  · have hc := rootedParent_child N he
    exact ⟨rootedParent N v, hv, ⟨v, hc⟩, Or.inr hc⟩

private theorem leaf_ne_root {V : Type u} {G : SimpleGraph V} {r p v : V}
    (N : NormalPaths G r) (hp : N.Child r p) (hv : ¬ N.Internal v) : v ≠ r := by
  intro h
  subst v
  exact hv ⟨p, hp⟩

private theorem leaf_neighbor_internal {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r p v w : V} (N : NormalPaths G r) (hp : N.Child r p)
    (hv : ¬ N.Internal v) (h : G.Adj v w) : N.Internal w := by
  have hc := rootedParent_child N (leaf_ne_root N hp hv)
  exact N.internal_of_ancestor (N.leaf_neighbor_ancestor hv hc h.symm) ⟨v, hc⟩

private theorem leaf_depth_inj {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r p v : V}
    (N : NormalPaths G r) (hp : N.Child r p) (hv : ¬ N.Internal v) :
    Set.InjOn (fun w => (N.path w).length) (G.neighborFinset v) := by
  intro a ha b hb hlen
  have hc := rootedParent_child N (leaf_ne_root N hp hv)
  have ha' := N.leaf_neighbor_ancestor hv hc ((G.mem_neighborFinset v a).mp ha).symm
  have hb' := N.leaf_neighbor_ancestor hv hc ((G.mem_neighborFinset v b).mp hb).symm
  rcases N.ancestor_comparable ha' hb' with h | h
  · have he := (N.prefix_of_mem h).eq_of_length_le hlen.symm.le
    simpa [N.last_path] using congrArg List.getLast? he
  · have he := (N.prefix_of_mem h).eq_of_length_le hlen.le
    simpa [N.last_path] using congrArg List.getLast? he.symm

private theorem internal_preserved {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r p : V} (N : NormalPaths G r) (hp : N.Child r p)
    (hpi : N.Internal p) (e : V ≃ V)
    (hmark : ∀ a b, N.MarkedEdge (e a) (e b) ↔ N.MarkedEdge a b) (a : V) :
    N.Internal (e a) ↔ N.Internal a := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := marked_incident N hp hpi ha
    have h : N.MarkedEdge (e a) (e (e.symm b)) := by simpa using hb
    exact ((hmark a (e.symm b)).mp h).1
  · intro ha
    obtain ⟨b, hb⟩ := marked_incident N hp hpi ha
    exact ((hmark a b).mpr hb).1

private theorem parent_preserved {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {r : V} (N : NormalPaths G r) (e : G ≃g G)
    (hr : e r = r) (hinternal : ∀ a, N.Internal (e a) ↔ N.Internal a)
    (hpath : ∀ a, N.Internal a → (N.path a).map e.toEquiv = N.path (e a)) (v : V) :
    rootedParent N (e v) = e (rootedParent N v) := by
  by_cases hv : v = r
  · subst v
    simp [hr, rootedParent]
  · have hσv : e v ≠ r := fun h => hv (e.injective (h.trans hr.symm))
    have hc := rootedParent_child N hv
    have hcp := rootedParent_child N hσv
    have hi : N.Internal (rootedParent N v) := ⟨v, hc⟩
    by_cases hiv : N.Internal v
    · apply rootedParent_eq_of_child N
      change N.path v = N.path (rootedParent N v) ++ [v] at hc
      change N.path (e v) = N.path (e (rootedParent N v)) ++ [e v]
      rw [← hpath v hiv, hc, List.map_append, hpath _ hi]
      rfl
    · have hLeaf : ¬ N.Internal (e v) := fun h => hiv ((hinternal v).mp h)
      have hforward : N.Ancestor (e (rootedParent N v)) (rootedParent N (e v)) :=
        N.leaf_neighbor_ancestor hLeaf hcp (e.map_adj_iff.mpr (N.child_adj hc))
      let z := e.symm (rootedParent N (e v))
      have hez : e z = rootedParent N (e v) := e.apply_symm_apply _
      have hzadj : G.Adj z v := e.map_adj_iff.mp (by rw [hez]; exact N.child_adj hcp)
      have hzanc : N.Ancestor z (rootedParent N v) :=
        N.leaf_neighbor_ancestor hiv hc hzadj
      have hzmem : e z ∈ (N.path (rootedParent N v)).map e.toEquiv :=
        List.mem_map.mpr ⟨z, hzanc, rfl⟩
      rw [hpath _ hi] at hzmem
      change e z ∈ N.path (e (rootedParent N v)) at hzmem
      rw [hez] at hzmem
      exact N.ancestor_antisymm hzmem hforward

private theorem decide_of_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · exact (decide_eq_true hp).trans (decide_eq_true (h.mp hp)).symm
  · exact (decide_eq_false hp).trans (decide_eq_false (fun hq => hp (h.mpr hq))).symm

/-- Use the marked DFS subtree and ordinary leaf words to eliminate every automorphism
that fixes the DFS root. The two finite-code facts are provided independently. -/
theorem exists_rooted_coloring {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r p : V}
    (N : NormalPaths G r) (hp : N.Child r p) (hpi : N.Internal p)
    {δ Δ q : ℕ} (hq : 2 ≤ q) (hbound : Δ ≤ q ^ δ)
    (lower : ∀ v, δ ≤ G.degree v) (upper : ∀ v, G.degree v ≤ Δ)
    (subsetCodes : ∀ t, 0 < t → t < q ^ δ →
      ∃ f : Fin (q ^ δ) → Finset (Fin (q ^ δ)),
        Function.Injective f ∧ ∀ x, (f x).card = t)
    (assignSubset : ∀ (Child : Type u) [Fintype Child] (s : Finset (Fin (q ^ δ))),
      s.card = Fintype.card Child → ∃ e : Child ↪ Fin (q ^ δ), Finset.univ.map e = s) :
    ∃ col : V → V → Fin (q + 1),
      (∀ a b, col a b = col b a) ∧
      (∀ a b, col a b = Fin.last q ↔ N.MarkedEdge a b) ∧
      ∀ e : G ≃g G, e r = r →
        (∀ a b, G.Adj a b → col (e a) (e b) = col a b) → ∀ v, e v = v := by
  classical
  let K := q ^ δ
  let parent : V → V := rootedParent N
  let depth : V → ℕ := fun v => (N.path v).length
  let kind : V → Bool := fun v => decide (N.Internal v)
  let picked : V → Bool := fun v =>
    decide (Nonempty (TypedChild r parent kind v true))
  have child_ok (v : V) (hv : v ≠ r) : N.Child (parent v) v := rootedParent_child N hv
  have depth_step (v : V) (hv : v ≠ r) : depth (parent v) < depth v := by
    change (N.path (parent v)).length < (N.path v).length
    rw [N.child_length (child_ok v hv)]
    exact Nat.lt_succ_self _
  let child_map (v : V) (b : Bool) : TypedChild r parent kind v b → ↥(G.neighborFinset v) :=
    fun w => ⟨w.val, (G.mem_neighborFinset v w.val).mpr
      (Eq.mp (congrArg (fun a => G.Adj a w.val) w.property.2.1)
        (N.child_adj (child_ok w.val w.property.1)))⟩
  have child_map_inj (v : V) (b : Bool) : Function.Injective (child_map v b) := by
    intro a b h
    exact Subtype.ext (congrArg (fun w : ↥(G.neighborFinset v) => w.val) h)
  have card_neighbors (v : V) : Fintype.card ↥(G.neighborFinset v) = G.degree v := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree]
  have child_bound (v : V) (b : Bool) :
      Fintype.card (TypedChild r parent kind v b) ≤ K := by
    have h := Fintype.card_le_of_injective (child_map v b) (child_map_inj v b)
    rw [card_neighbors] at h
    exact h.trans ((upper v).trans hbound)
  have nonroot_bound (v : V) (hv : v ≠ r) (b : Bool) :
      Fintype.card (TypedChild r parent kind v b) < K := by
    let old : ↥(G.neighborFinset v) := ⟨parent v, (G.mem_neighborFinset v (parent v)).mpr
      (N.child_adj (child_ok v hv)).symm⟩
    have hout : old ∉ Set.range (child_map v b) := by
      rintro ⟨w, hw⟩
      have hval : w.val = parent v := congrArg Subtype.val hw
      have hlt := depth_step w.val w.property.1
      rw [w.property.2.1, hval] at hlt
      exact (not_lt_of_ge (depth_step v hv).le) hlt
    have h := Fintype.card_lt_of_injective_of_notMem (child_map v b) (child_map_inj v b) hout
    rw [card_neighbors] at h
    exact h.trans_le ((upper v).trans hbound)
  have picked_nonempty (v : V) (_ : v ≠ r) (hb : ∃ w, w ≠ r ∧ parent w = v) :
      0 < Fintype.card (TypedChild r parent kind v (picked v)) := by
    by_cases hm : Nonempty (TypedChild r parent kind v true)
    · have htrue : picked v = true := decide_eq_true hm
      rw [htrue]
      exact Fintype.card_pos_iff.mpr hm
    · have hfalse : picked v = false := decide_eq_false hm
      rw [hfalse]
      obtain ⟨w, hw, hwv⟩ := hb
      have hwk : kind w = false := by
        cases h : kind w with
        | false => rfl
        | true => exact (hm ⟨⟨w, hw, hwv, h⟩⟩).elim
      exact Fintype.card_pos_iff.mpr ⟨⟨w, hw, hwv, hwk⟩⟩
  have hK : 0 < K := Nat.pow_pos_iff.mpr (Or.inl (by omega))
  obtain ⟨code, _, rigid⟩ := exists_reconstructible_tree_codes hK r parent depth kind picked
    depth_step child_bound nonroot_bound picked_nonempty subsetCodes assignSubset
  let wordEquiv : (Fin δ → Fin q) ≃ Fin K := Fintype.equivFinOfCardEq (by
    simp [K])
  let word (v : V) := wordEquiv.symm (code v)
  let fallback : Fin q := ⟨0, by omega⟩
  have enough (v : V) : δ ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact lower v
  let coordinate (v : V) (hv : ¬ N.Internal v) : Fin δ ↪ ↥(G.neighborFinset v) :=
    LeafWords.select _ depth (leaf_depth_inj N hp hv) (enough v)
  let paint (v : V) (hv : ¬ N.Internal v) : ↥(G.neighborFinset v) → Fin q :=
    LeafWords.extendWord _ depth (leaf_depth_inj N hp hv) (enough v) (word v) fallback
  let eligible (a b : V) := (¬ N.Internal a ∧ G.Adj a b) ∧ N.Internal b
  let col (a b : V) : Fin (q + 1) :=
    if N.MarkedEdge a b then Fin.last q
    else if h : eligible a b then
      (paint a h.1.1 ⟨b, (G.mem_neighborFinset a b).mpr h.1.2⟩).castSucc
    else if h : eligible b a then
      (paint b h.1.1 ⟨a, (G.mem_neighborFinset b a).mpr h.1.2⟩).castSucc
    else fallback.castSucc
  have col_symm (a b : V) : col a b = col b a := by
    by_cases hm : N.MarkedEdge a b
    · have hm' := (marked_symm N).mp hm
      simp only [col, if_pos hm, if_pos hm']
    · have hm' : ¬ N.MarkedEdge b a := fun h => hm ((marked_symm N).mpr h)
      by_cases ha : eligible a b
      · have hb : ¬ eligible b a := fun h => ha.1.1 h.2
        simp only [col, if_neg hm, if_neg hm', dif_pos ha, dif_neg hb]
      · by_cases hb : eligible b a
        · simp only [col, if_neg hm, if_neg hm', dif_neg ha, dif_pos hb]
        · simp only [col, if_neg hm, if_neg hm', dif_neg ha, dif_neg hb]
  have col_mark (a b : V) : col a b = Fin.last q ↔ N.MarkedEdge a b := by
    by_cases hm : N.MarkedEdge a b
    · rw [show col a b = Fin.last q from if_pos hm]
      exact iff_of_true rfl hm
    · have hc : col a b ≠ Fin.last q := by
        by_cases ha : eligible a b
        · simp only [col, if_neg hm, dif_pos ha]
          exact Fin.castSucc_ne_last _
        · by_cases hb : eligible b a
          · simp only [col, if_neg hm, dif_neg ha, dif_pos hb]
            exact Fin.castSucc_ne_last _
          · simp only [col, if_neg hm, dif_neg ha, dif_neg hb]
            exact Fin.castSucc_ne_last _
      exact iff_of_false hc hm
  have at_coordinate (v : V) (hv : ¬ N.Internal v) (i : Fin δ) :
      col v (coordinate v hv i).val = (word v i).castSucc := by
    let w := coordinate v hv i
    have ha : G.Adj v w.val := (G.mem_neighborFinset v w.val).mp w.property
    have hi : N.Internal w.val := leaf_neighbor_internal N hp hv ha
    have hm : ¬ N.MarkedEdge v w.val := fun h => hv h.1
    have heligible : eligible v w.val := ⟨⟨hv, ha⟩, hi⟩
    change col v w.val = _
    rw [show col v w.val = (paint v hv w).castSucc from by
      simp only [col, if_neg hm, dif_pos heligible]]
    exact congrArg Fin.castSucc (LeafWords.extendWord_select _
      depth (leaf_depth_inj N hp hv) (enough v) (word v) fallback i)
  refine ⟨col, col_symm, col_mark, ?_⟩
  intro e hr hcolor
  have hmark (a b : V) : N.MarkedEdge (e a) (e b) ↔ N.MarkedEdge a b := by
    constructor
    · intro h
      have ha : G.Adj a b := e.map_adj_iff.mp (marked_adj N h)
      exact (col_mark a b).mp ((hcolor a b ha).symm.trans ((col_mark (e a) (e b)).mpr h))
    · intro h
      exact (col_mark (e a) (e b)).mp
        ((hcolor a b (marked_adj N h)).trans ((col_mark a b).mpr h))
  have hint (a : V) : N.Internal (e a) ↔ N.Internal a :=
    internal_preserved N hp hpi e.toEquiv hmark a
  have hpath (a : V) (ha : N.Internal a) : (N.path a).map e.toEquiv = N.path (e a) :=
    N.map_path_of_fixed_root e.toEquiv hr (fun {a b} h => (hmark a b).mpr h) ha
  have hpar (v : V) : parent (e v) = e (parent v) :=
    parent_preserved N e hr hint hpath v
  have hkind (v : V) : kind (e v) = kind v := by
    change decide (N.Internal (e v)) = decide (N.Internal v)
    exact decide_of_iff (hint v)
  have hpicked (v : V) : picked (e v) = picked v := by
    let eqv := typedChildEquiv (r := r) (parent := parent) (kind := kind)
      e.toEquiv hr hpar hkind v true
    have hn : Nonempty (TypedChild r parent kind (e v) true) ↔
        Nonempty (TypedChild r parent kind v true) :=
      ⟨fun ⟨a⟩ => ⟨eqv.symm a⟩, fun ⟨a⟩ => ⟨eqv a⟩⟩
    change decide (Nonempty (TypedChild r parent kind (e v) true)) =
      decide (Nonempty (TypedChild r parent kind v true))
    exact decide_of_iff hn
  apply rigid e.toEquiv hr hpar hkind hpicked
  intro v hleaf
  have hv : ¬ N.Internal v := by
    rintro ⟨w, hw⟩
    exact hleaf ⟨w, child_target_ne_root N hw, rootedParent_eq_of_child N hw⟩
  have hσv : ¬ N.Internal (e v) := fun h => hv ((hint v).mp h)
  have hneighbor : (G.neighborFinset v).map e.toEquiv.toEmbedding = G.neighborFinset (e v) := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset (e v) (e a)).mpr
        (e.map_adj_iff.mpr ((G.mem_neighborFinset v a).mp ha))
    · intro hw
      have hwa : G.Adj (e v) w := (G.mem_neighborFinset (e v) w).mp hw
      have hi : G.Adj v (e.symm w) := e.map_adj_iff.mp (by simpa using hwa)
      exact Finset.mem_map.mpr ⟨e.symm w, (G.mem_neighborFinset v (e.symm w)).mpr hi,
        e.apply_symm_apply w⟩
  have hdepth (a : V) (ha : a ∈ G.neighborFinset v) : depth (e a) = depth a := by
    have hI := leaf_neighbor_internal N hp hv ((G.mem_neighborFinset v a).mp ha)
    change (N.path (e a)).length = (N.path a).length
    rw [← hpath a hI, List.length_map]
  apply wordEquiv.symm.injective
  funext i
  have hcoord := LeafWords.select_natural (G.neighborFinset v) (G.neighborFinset (e v))
    depth depth (leaf_depth_inj N hp hv) (leaf_depth_inj N hp hσv)
    (enough v) (enough (e v)) e.toEquiv hneighbor hdepth i
  change e (coordinate v hv i).val = (coordinate (e v) hσv i).val at hcoord
  have ha : G.Adj v (coordinate v hv i).val :=
    (G.mem_neighborFinset v (coordinate v hv i).val).mp (coordinate v hv i).property
  have hcolors := hcolor v (coordinate v hv i).val ha
  rw [hcoord, at_coordinate (e v) hσv, at_coordinate v hv] at hcolors
  exact Fin.castSucc_injective q hcolors

end Mo313558

namespace Mo313558

/-- A marked path can be made rigid by coloring all edges to its independent nonmarked set. -/
theorem pathDistinguishingColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Set V) (M : V → V → Prop) {n δ q : ℕ}
    (k : Fin n ≃ ↥I)
    (horder : ∀ a b, M (k a).val (k b).val ↔ StepAdj a b)
    (hMsymm : ∀ {a b}, M a b → M b a)
    (hMends : ∀ {a b}, M a b → a ∈ I ∧ b ∈ I)
    (hMadj : ∀ {a b}, M a b → G.Adj a b)
    (hincident : ∀ a ∈ I, ∃ b, M a b)
    (hleaf : ∃ a, a ∉ I)
    (hneighbors : ∀ {a b}, a ∉ I → G.Adj a b → b ∈ I)
    (hdegree : ∀ a ∉ I, δ ≤ G.degree a)
    (hδ : 2 ≤ δ) (hq : 1 < q) (hmax : G.maxDegree ≤ q ^ δ) :
    ∃ col : V → V → Fin (q + 1),
      (∀ a b, col a b = col b a) ∧
      (∀ a b, col a b = Fin.last q ↔ M a b) ∧
      ∀ e : G ≃g G, (∀ a b, G.Adj a b → col (e a) (e b) = col a b) →
        ∀ a, e a = a := by
  classical
  let : Fintype ↥I := Fintype.ofFinite _
  let N (a : V) : Finset ↥I := Finset.univ.filter (fun b => G.Adj a b.val)
  have memN (a : V) (b : ↥I) : b ∈ N a ↔ G.Adj a b.val := by
    simp [N]
  let Leaves (s : Finset ↥I) := {a : V // a ∉ I ∧ N a = s}
  let instLeaves (s : Finset ↥I) : Fintype (Leaves s) := Fintype.ofFinite _
  have neighbor_card {a : V} (ha : a ∉ I) : (N a).card = G.degree a := by
    have hmap : (N a).map (Function.Embedding.subtype fun b => b ∈ I) =
        G.neighborFinset a := by
      apply Finset.ext
      intro b
      constructor
      · intro hb
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
        exact (G.mem_neighborFinset (v := a) (w := u.val)).mpr ((memN a u).mp hu)
      · intro hb
        have hab := (G.mem_neighborFinset (v := a) (w := b)).mp hb
        exact Finset.mem_map.mpr ⟨⟨b, hneighbors ha hab⟩, (memN a _).mpr hab, rfl⟩
    rw [← G.card_neighborFinset_eq_degree, ← hmap, Finset.card_map]
  have hsmall (s : Finset ↥I) : Fintype.card (Leaves s) < Fintype.card (Fin q) ^ s.card := by
    rw [Fintype.card_fin]
    by_cases hs : Nonempty (Leaves s)
    · obtain ⟨leaf⟩ := hs
      have hsdeg : δ ≤ s.card := by
        rw [← leaf.property.2, neighbor_card leaf.property.1]
        exact hdegree leaf.val leaf.property.1
      have hspos : s.Nonempty :=
        Finset.card_pos.mp ((Nat.zero_lt_of_lt (show 1 < δ from hδ)).trans_le hsdeg)
      obtain ⟨u, hu⟩ := hspos
      obtain ⟨v, hv⟩ := hincident u.val u.property
      let into (leaf : Leaves s) : ↥(G.neighborFinset u.val) :=
        ⟨leaf.val, (G.mem_neighborFinset (v := u.val) (w := leaf.val)).mpr
          ((memN leaf.val u).mp (leaf.property.2.symm ▸ hu)).symm⟩
      let excluded : ↥(G.neighborFinset u.val) :=
        ⟨v, (G.mem_neighborFinset (v := u.val) (w := v)).mpr (hMadj hv)⟩
      have hinj : Function.Injective into := by
        intro a b hab
        exact Subtype.ext (congrArg (fun x : ↥(G.neighborFinset u.val) => x.val) hab)
      have hout : excluded ∉ Set.range into := by
        rintro ⟨leaf, he⟩
        exact leaf.property.1 ((congrArg Subtype.val he).symm ▸ (hMends hv).2)
      have hcount := Fintype.card_lt_of_injective_of_notMem into hinj hout
      rw [Fintype.card_coe, G.card_neighborFinset_eq_degree] at hcount
      exact hcount.trans_le ((G.degree_le_maxDegree _).trans
        (hmax.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) hsdeg)))
    · let : IsEmpty (Leaves s) := not_nonempty_iff.mp hs
      rw [Fintype.card_eq_zero]
      exact Nat.pow_pos (Nat.zero_lt_of_lt hq)
  obtain ⟨a, ha⟩ := hleaf
  let base : Fin q := ⟨0, Nat.zero_lt_of_lt hq⟩
  let other : Fin q := ⟨1, hq⟩
  have hother : other ≠ base := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let reflection : ↥I ≃ ↥I := k.symm.trans (Fin.revPerm.trans k)
  have reflection_k (i : Fin n) : reflection (k i) = k i.rev := by
    exact congrArg (fun j : Fin n => k j.rev) (k.symm_apply_apply i)
  have reflection_fixes_one (x y : ↥I) (hx : reflection x = x) (hy : reflection y = y) :
      x = y := by
    obtain ⟨i, rfl⟩ := k.surjective x
    obtain ⟨j, rfl⟩ := k.surjective y
    rw [reflection_k] at hx hy
    exact congrArg k (rev_fixed_unique (k.injective hx) (k.injective hy))
  have haCard : 1 < (N a).card := by
    rw [neighbor_card ha]
    exact (show 1 < δ from hδ).trans_le (hdegree a ha)
  have haPos : 0 < Fintype.card (Leaves (N a)) :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha, rfl⟩⟩
  obtain ⟨words, hdefault, hbreak⟩ :=
    ReflectionWords.breakPathReflection (Leaves := Leaves) base other hother reflection
      reflection_fixes_one hsmall (N a) haCard haPos
  let word (v : V) (hv : v ∉ I) := words (N v) ⟨v, hv, rfl⟩
  have word_from_group (s : Finset ↥I) (leaf : Leaves s) :
      words s leaf = word leaf.val leaf.property.1 := by
    rcases leaf with ⟨v, hv, he⟩
    subst s
    rfl
  let col (x y : V) : Fin (q + 1) :=
    if M x y then Fin.last q
    else if hx : x ∈ I then
      if hy : y ∈ I then base.castSucc else (word y hy ⟨x, hx⟩).castSucc
    else if hy : y ∈ I then (word x hx ⟨y, hy⟩).castSucc else base.castSucc
  have col_mark (x y : V) : col x y = Fin.last q ↔ M x y := by
    by_cases hm : M x y
    · simp [col, hm]
    · by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;>
        simp [col, hm, hx, hy, Fin.castSucc_ne_last]
  have col_cross (x : V) (hx : x ∉ I) (u : ↥I) :
      col x u.val = (word x hx u).castSucc := by
    have hm : ¬ M x u.val := fun h => hx (hMends h).1
    simp [col, hm, hx, u.property]
  refine ⟨col, ?_, col_mark, ?_⟩
  · intro x y
    by_cases hm : M x y
    · simp [col, hm, hMsymm hm]
    · have hm' : ¬ M y x := fun h => hm (hMsymm h)
      by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [col, hm, hm', hx, hy]
  · intro e hpres
    have hmove (x y : V) : M (e x) (e y) ↔ M x y := by
      constructor
      · intro hm
        have ha := e.map_adj_iff.mp (hMadj hm)
        exact (col_mark x y).mp ((hpres x y ha).symm.trans ((col_mark _ _).mpr hm))
      · intro hm
        exact (col_mark _ _).mp ((hpres x y (hMadj hm)).trans ((col_mark x y).mpr hm))
    have hI (x : V) : e x ∈ I ↔ x ∈ I := by
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hincident (e x) hx
        obtain ⟨z, rfl⟩ := e.toEquiv.surjective y
        exact (hMends ((hmove x z).mp hy)).1
      · intro hx
        obtain ⟨y, hy⟩ := hincident x hx
        exact (hMends ((hmove x y).mpr hy)).1
    have hOut (x : V) (hx : x ∉ I) : e x ∉ I := fun h => hx ((hI x).mp h)
    let E : ↥I ≃ ↥I := e.toEquiv.subtypeEquiv (fun x => (hI x).symm)
    let idx : Equiv.Perm (Fin n) := k.trans (E.trans k.symm)
    have k_idx (i : Fin n) : k (idx i) = E (k i) := by
      change k (k.symm (E (k i))) = E (k i)
      rw [Equiv.apply_symm_apply]
    have hsteps (i j : Fin n) : StepAdj (idx i) (idx j) ↔ StepAdj i j := by
      calc
        _ ↔ M (k (idx i)).val (k (idx j)).val := (horder _ _).symm
        _ ↔ M (k i).val (k j).val := by
          rw [k_idx, k_idx]
          exact hmove _ _
        _ ↔ _ := horder i j
    have neighbor_map (P : ↥I ≃ ↥I) (hP : ∀ u : ↥I, (P u).val = e u.val) (v : V) :
        (N v).map P.toEmbedding = N (e v) := by
      apply Finset.ext
      intro u
      constructor
      · intro hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
        apply (memN (e v) _).mpr
        change G.Adj (e v) (P w).val
        rw [hP]
        exact e.map_adj_iff.mpr ((memN v w).mp hw)
      · intro hu
        refine Finset.mem_map.mpr ⟨P.symm u, (memN v _).mpr ?_, P.apply_symm_apply u⟩
        apply e.map_adj_iff.mp
        rw [← hP, Equiv.apply_symm_apply]
        exact (memN (e v) u).mp hu
    have word_at (P : ↥I ≃ ↥I) (hP : ∀ u : ↥I, (P u).val = e u.val)
        (v : V) (hv : v ∉ I) (u : ↥I) :
        word (e v) (hOut v hv) (P u) = word v hv u := by
      by_cases ha : G.Adj v u.val
      · have hp := hpres v u.val ha
        rw [← hP u, col_cross _ (hOut v hv), col_cross _ hv] at hp
        exact Fin.castSucc_injective q hp
      · have hu : u ∉ N v := fun h => ha ((memN v u).mp h)
        have hu' : P u ∉ N (e v) := by
          intro h
          have hadj := (memN (e v) (P u)).mp h
          rw [hP] at hadj
          exact ha (e.map_adj_iff.mp hadj)
        exact (hdefault (N (e v)) ⟨e v, hOut v hv, rfl⟩ (P u) hu').trans
          (hdefault (N v) ⟨v, hv, rfl⟩ u hu).symm
    rcases pathEquiv_eq_id_or_rev idx hsteps with hid | hrev
    · have hId (u : ↥I) : E u = u := by
        obtain ⟨i, rfl⟩ := k.surjective u
        rw [← k_idx, hid]
      intro v
      by_cases hv : v ∈ I
      · exact congrArg Subtype.val (hId ⟨v, hv⟩)
      · have hNsame : N (e v) = N v := by
          have hm := neighbor_map E (fun _ => rfl) v
          rw [← hm]
          apply Finset.ext
          intro u
          simp only [Finset.mem_map]
          constructor
          · rintro ⟨w, hw, hwu⟩
            have heq : w = u := (hId w).symm.trans hwu
            exact heq ▸ hw
          · intro hu
            exact ⟨u, hu, hId u⟩
        let x : Leaves (N v) := ⟨v, hv, rfl⟩
        let y : Leaves (N v) := ⟨e v, hOut v hv, hNsame⟩
        have hxy : words (N v) y = words (N v) x := by
          rw [word_from_group, word_from_group]
          funext u
          simpa only [hId] using word_at E (fun _ => rfl) v hv u
        exact congrArg Subtype.val ((words (N v)).injective hxy)
    · have hReflection (u : ↥I) : (reflection u).val = e u.val := by
        obtain ⟨i, rfl⟩ := k.surjective u
        have heq : reflection (k i) = E (k i) := by
          rw [reflection_k, ← k_idx, hrev]
        exact congrArg Subtype.val heq
      have hGroup (s : Finset ↥I) (v : V) :
          (v ∉ I ∧ N v = s) ↔
            (e v ∉ I ∧ N (e v) = s.map reflection.toEmbedding) := by
        constructor
        · rintro ⟨hv, hN⟩
          refine ⟨hOut v hv, ?_⟩
          rw [← neighbor_map reflection hReflection, hN]
        · rintro ⟨hv, hN⟩
          refine ⟨fun h => hv ((hI v).mpr h), ?_⟩
          exact Finset.map_injective reflection.toEmbedding
            ((neighbor_map reflection hReflection v).trans hN)
      let transfer (s : Finset ↥I) : Leaves s ≃ Leaves (s.map reflection.toEmbedding) :=
        e.toEquiv.subtypeEquiv (hGroup s)
      exfalso
      apply hbreak
      refine ⟨transfer, ?_⟩
      intro s leaf
      rw [word_from_group, word_from_group]
      funext u
      rw [ReflectionWords.reflectWord_apply]
      change word leaf.val leaf.property.1 (reflection.symm u) =
        word (e leaf.val) (hOut leaf.val leaf.property.1) u
      simpa only [Equiv.apply_symm_apply] using
        (word_at reflection hReflection leaf.val leaf.property.1 (reflection.symm u)).symm

end Mo313558

namespace Mo313558

open SimpleGraph

/-- The combinatorial form of the distinguishing bound. Any number q of
ordinary colors satisfying the degree budget suffices with one special color. -/
theorem exists_distinguishing_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hG : G.Connected)
    (hdel : ∀ a : V, (G.induce {x : V | x ≠ a}).Connected)
    {q : ℕ} (hq : 2 ≤ q) (hmax : G.maxDegree ≤ q ^ G.minDegree) :
    ∃ col : V → V → Fin (q + 1),
      (∀ a b, col a b = col b a) ∧
      ∀ e : G ≃g G, (∀ a b, G.Adj a b → col (e a) (e b) = col a b) →
        ∀ a, e a = a := by
  classical
  let _ : Nonempty V := hG.nonempty
  let r : V := Classical.choice inferInstance
  have hδ : 2 ≤ G.minDegree := by
    obtain ⟨a, ha⟩ := G.exists_minimal_degree_vertex
    rw [ha]
    exact OMA.MO313558Private.two_le_degree_of_delete_connected hcard hdel a
  obtain ⟨N⟩ := exists_normalPaths hG r
  obtain ⟨p, hp, hpi⟩ := N.root_marked_child_exists hcard (hdel r)
  by_cases branch : ∃ x y, N.Internal x ∧ N.Internal y ∧
      ¬ N.Ancestor x y ∧ ¬ N.Ancestor y x
  · obtain ⟨col, hs, ht, hrigid⟩ := exists_rooted_coloring N hp hpi hq hmax
      G.minDegree_le_degree G.degree_le_maxDegree
      (fun _ => subsetCodes) (fun _ _ s h => assignSubset s h)
    refine ⟨col, hs, ?_⟩
    intro e he
    have hmark (a b : V) : N.MarkedEdge (e a) (e b) ↔ N.MarkedEdge a b := by
      constructor
      · intro h
        have hadj := e.map_rel_iff.mp (N.marked_adj h)
        exact (ht a b).mp ((he a b hadj).symm.trans ((ht (e a) (e b)).mpr h))
      · intro h
        exact (ht (e a) (e b)).mp ((he a b (N.marked_adj h)).trans ((ht a b).mpr h))
    exact hrigid e (N.root_fixed_of_branching hcard hdel e hmark branch) he
  · have hchain (a b : V) (ha : N.Internal a) (hb : N.Internal b) :
        N.Ancestor a b ∨ N.Ancestor b a := by
      by_contra! h
      exact branch ⟨a, b, ha, hb, h.1, h.2⟩
    obtain ⟨n, k, hk⟩ := N.exists_marked_order ⟨p, hp⟩ hchain
    obtain ⟨col, hs, _, hrigid⟩ :=
      pathDistinguishingColor G {v | N.Internal v} N.MarkedEdge k hk
        (fun {_ _} h => N.marked_symm h)
        (fun h => ⟨h.1, h.2.1⟩)
        (fun h => N.marked_adj h)
        (fun _ ha => (N.internal_iff_incident hp hpi).mp ha)
        N.exists_leaf
        (fun ha hab => N.neighbor_of_leaf_is_marked ha hab)
        (fun v _ => G.minDegree_le_degree v) hδ hq hmax
    exact ⟨col, hs, hrigid⟩

/-- An edge-set version of the combinatorial result with the registered palette
written as `1 + q`. -/
theorem exists_distinguishing_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hG : G.Connected)
    (hdel : ∀ a : V, (G.induce {x : V | x ≠ a}).Connected)
    {q : ℕ} (hq : 2 ≤ q) (hmax : G.maxDegree ≤ q ^ G.minDegree) :
    ∃ c : Sym2 V → Fin (1 + q),
      ∀ e : G ≃g G, (∀ w ∈ G.edgeSet, c (w.map e) = c w) → ∀ a, e a = a := by
  obtain ⟨col, hs, hrigid⟩ := exists_distinguishing_coloring G hcard hG hdel hq hmax
  let f : Fin (q + 1) ≃ Fin (1 + q) := finCongr (Nat.add_comm q 1)
  let c : Sym2 V → Fin (1 + q) := Sym2.lift ⟨fun a b => f (col a b),
    fun a b => congrArg f (hs a b)⟩
  refine ⟨c, fun e he => hrigid e ?_⟩
  intro a b hab
  apply f.injective
  exact he s(a, b) hab

end Mo313558

/-- The exact registered bound for finite biconnected graphs. -/
theorem OMA.solution : type_of% @OMA.S_mo_313558.main := by
  intro V _ _ G _ h
  obtain ⟨hcard, hconn, hdel⟩ := h
  have hdel' : ∀ v : V, (G.induce {x : V | x ≠ v}).Connected := hdel
  let _ : Nonempty V := hconn.nonempty
  have hδ : 2 ≤ G.minDegree := by
    obtain ⟨a, ha⟩ := G.exists_minimal_degree_vertex
    rw [ha]
    exact OMA.MO313558Private.two_le_degree_of_delete_connected hcard hdel' a
  obtain ⟨hq, hbound⟩ :=
    OMA.MO313558Private.palette_count hδ G.minDegree_le_maxDegree
  obtain ⟨c, hc⟩ :=
    Mo313558.exists_distinguishing_sym2 G hcard hconn hdel' hq hbound
  refine ⟨c, fun e he => ?_⟩
  ext a
  exact hc e he a
