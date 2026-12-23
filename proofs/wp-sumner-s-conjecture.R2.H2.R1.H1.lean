import OMAReductions.R_wp_sumner_s_conjecture_R2_H2_R1

/-!
# Oriented paths in `(2n - 2)`-vertex tournaments (`wp-sumner-s-conjecture.R2.H2.R1.H1`)

Proves that every `(2n - 2)`-vertex tournament (`3 ≤ n`) contains every `n`-vertex oriented path.

The proof has three self-contained parts:
1. **Path enumeration (`tree_deg_le_two_to_path`)**: Any tree on `Fin n` (`3 ≤ n`) with maximum
   undirected degree `≤ 2` has a vertex of degree `≤ 1` (by `∑ deg = 2(n - 1) < 2n`) and enumerates
   into a linear order `e : Fin n ≃ Fin n` where edges occur exclusively between consecutive indices.
2. **Rédei's theorem (`redei_path`)**: Every subset `A` of a finite tournament admits a directed
   Hamiltonian path through `A`, proved by simple list insertion.
3. **Start-in-`A` path embedding (`embed_path_from`)**: By strong induction on `k ≥ 1`, every
   tournament on `|V| ≥ 2k - 1` vertices and every subset `A ⊆ V` with `|A| ≥ k` contains a copy
   of every `k`-vertex oriented path starting in `A`:
   - WLOG the first arc goes forward (`v₀ → v₁`).
   - If some `u ∈ A` has out-degree `≥ k - 1`, map `v₀ ↦ u` and recurse on `V \ {u}` with
     `A' = N⁺(u)`.
   - Otherwise every `u ∈ A` has in-degree `≥ k`; embed the entire first forward block
     `v₀ → ⋯ → vᵣ` along a Rédei path in `A`. Either the whole path is embedded, or `vᵣ ← vᵣ₊₁`
     and `N⁻(vᵣ) \ {v₀, ..., vᵣ}` has size `≥ k - r > k - (r + 1)` inside the remaining
     `|V| - (r + 1) ≥ 2(k - r - 1) - 1` vertices, so induction embeds the suffix.

Finally, on `|V| = 2n - 2` vertices, double-counting arcs gives a vertex `u` of out-degree `≥ n - 1`
(assuming WLOG `v₀ → v₁`), leaving `2n - 3 = 2(n - 1) - 1` vertices and `|N⁺(u)| ≥ n - 1`, where
`embed_path_from` embeds the remaining `(n - 1)`-vertex path.
-/

namespace WPSumnerPath

open OMA.S_wp_sumner_s_conjecture

/- ### Part 1: Tournament helpers and Rédei's Hamiltonian directed path -/

private lemma isTournament_rev {V : Type} {T : V → V → Prop} (hT : IsTournament T) :
    IsTournament (fun x y => T y x) :=
  ⟨fun x => hT.1 x,
   fun x y hxy => (hT.2.1 y x hxy.symm),
   fun x y h => hT.2.2 y x h⟩

private lemma isTournament_subtype {V : Type} {T : V → V → Prop} (hT : IsTournament T)
    (P : V → Prop) : IsTournament (fun x y : {v : V // P v} => T x.1 y.1) :=
  ⟨fun x => hT.1 x.1,
   fun x y hxy => hT.2.1 x.1 y.1 (fun h => hxy (Subtype.ext h)),
   fun x y h => hT.2.2 x.1 y.1 h⟩

private lemma tournament_out_add_in {V : Type} [Fintype V] [DecidableEq V]
    {T : V → V → Prop} [DecidableRel T] (hT : IsTournament T) (u : V) :
    (Finset.univ.filter fun w => T u w).card +
      (Finset.univ.filter fun w => T w u).card = Fintype.card V - 1 := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ w : V, ((if T u w then 1 else 0) + (if T w u then 1 else 0) : ℕ) =
      if w = u then 0 else 1 := by
    intro w
    by_cases hw : w = u
    · subst hw; simp [hT.1]
    · rcases hT.2.1 u w (Ne.symm hw) with h | h
      · simp [h, hT.2.2 _ _ h, hw]
      · simp [h, hT.2.2 _ _ h, hw]
  rw [Finset.sum_congr rfl fun w _ => h1 w]
  simp [Finset.sum_ite, Finset.filter_ne']

private lemma insert_chain_path {V : Type} {T : V → V → Prop} (hT : IsTournament T)
    (x : V) : ∀ L : List V, L.Nodup → x ∉ L →
    (∀ (i : ℕ) (hi : i + 1 < L.length), T L[i] L[i + 1]) →
    ∃ L' : List V, L'.Nodup ∧ L'.length = L.length + 1 ∧
      (∀ z, z ∈ L' ↔ z = x ∨ z ∈ L) ∧
      (∀ (i : ℕ) (hi : i + 1 < L'.length), T L'[i] L'[i + 1]) ∧
      (∀ y : V, T y x → (∀ h : 0 < L.length, T y L[0]) →
        ∀ h' : 0 < L'.length, T y L'[0]) := by
  intro L
  induction L with
  | nil =>
    intro _ _ _
    refine ⟨[x], List.nodup_singleton x, rfl, fun z => by simp,
      fun i hi => by simp at hi, fun y hyx _ _ => hyx⟩
  | cons y t ih =>
    intro hnodup hxnot hchain
    have hxney : x ≠ y := fun h => hxnot (h ▸ List.mem_cons_self)
    have hxt : x ∉ t := fun h => hxnot (List.mem_cons_of_mem y h)
    have htnodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    have hynott : y ∉ t := (List.nodup_cons.mp hnodup).1
    have htchain : ∀ (i : ℕ) (hi : i + 1 < t.length), T t[i] t[i + 1] := fun i hi =>
      hchain (i + 1) (by simp; omega)
    rcases hT.2.1 x y hxney with hxy | hyx
    · refine ⟨x :: y :: t, List.nodup_cons.mpr ⟨hxnot, hnodup⟩, rfl,
        fun z => by simp, ?_, fun w hwx _ _ => hwx⟩
      intro i hi
      cases i with
      | zero => exact hxy
      | succ i => exact hchain i (by simp only [List.length_cons] at hi ⊢; omega)
    · obtain ⟨t', ht'nodup, ht'len, ht'mem, ht'chain, ht'head⟩ := ih htnodup hxt htchain
      have hynott' : y ∉ t' := by
        intro hmem
        rcases (ht'mem y).mp hmem with rfl | hyt
        · exact hxney rfl
        · exact hynott hyt
      have hychain : ∀ (i : ℕ) (hi : i + 1 < (y :: t').length), T (y :: t')[i] (y :: t')[i + 1] := by
        intro i hi
        cases i with
        | zero =>
          refine ht'head y hyx (fun htpos => ?_) (by simp at hi; omega)
          exact hchain 0 (by simp; omega)
        | succ i => exact ht'chain i (by simp at hi; exact hi)
      refine ⟨y :: t', List.nodup_cons.mpr ⟨hynott', ht'nodup⟩, by simp [ht'len],
        fun z => by simp only [List.mem_cons, ht'mem]; tauto, hychain, fun w _ hwy _ => hwy (by simp)⟩

private lemma redei_path {V : Type} [DecidableEq V] {T : V → V → Prop} (hT : IsTournament T)
    (A : Finset V) :
    ∃ L : List V, L.Nodup ∧ L.length = A.card ∧ (∀ z, z ∈ L ↔ z ∈ A) ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), T L[i] L[i + 1] := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨[], List.nodup_nil, rfl, fun z => by simp, fun i hi => by simp at hi⟩
  | @insert x s hxs ih =>
    obtain ⟨L, hLnodup, hLlen, hLmem, hLchain⟩ := ih
    have hxnot : x ∉ L := fun h => hxs ((hLmem x).mp h)
    obtain ⟨L', hL'nodup, hL'len, hL'mem, hL'chain, -⟩ :=
      insert_chain_path hT x L hLnodup hxnot hLchain
    refine ⟨L', hL'nodup, ?_, fun z => ?_, hL'chain⟩
    · rw [hL'len, hLlen, Finset.card_insert_of_notMem hxs]
    · rw [hL'mem, hLmem, Finset.mem_insert]

/- ### Part 2: Strong induction embedding any `k`-vertex path starting in `A` (`|V| ≥ 2k - 1`, `|A| ≥ k`) -/

private lemma embed_path_from :
    ∀ k : ℕ, ∀ (hk : 1 ≤ k),
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop),
      IsTournament T → 2 * k - 1 ≤ Fintype.card V →
    ∀ (A : Finset V), k ≤ A.card →
    ∀ (d : Fin (k - 1) → Bool),
      ∃ f : Fin k → V, Function.Injective f ∧ f ⟨0, by omega⟩ ∈ A ∧
        ∀ i : Fin (k - 1),
          if d i then T (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
          else T (f ⟨i.1 + 1, by omega⟩) (f ⟨i.1, by omega⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk V _ _ T hT hV A hA d
    classical
    by_cases hk1 : k = 1
    · subst hk1
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hAne
      refine ⟨fun _ => a, fun x y _ => Subsingleton.elim x y, ha, fun i => Fin.elim0 i⟩
    have hk2 : 2 ≤ k := by omega
    -- First handle the case `d ⟨0, _⟩ = true` for arbitrary tournament `T₀`
    have hforward : ∀ (T₀ : V → V → Prop), IsTournament T₀ →
        ∀ (d₀ : Fin (k - 1) → Bool), d₀ ⟨0, by omega⟩ = true →
        ∃ f : Fin k → V, Function.Injective f ∧ f ⟨0, by omega⟩ ∈ A ∧
          ∀ i : Fin (k - 1),
            if d₀ i then T₀ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
            else T₀ (f ⟨i.1 + 1, by omega⟩) (f ⟨i.1, by omega⟩) := by
      intro T₀ hT₀ d₀ hd₀
      by_cases hhigh : ∃ u ∈ A, k - 1 ≤ (Finset.univ.filter fun w => T₀ u w).card
      · -- Case 1: some `u ∈ A` has out-degree `≥ k - 1`
        obtain ⟨u, huA, huDeg⟩ := hhigh
        let V' := {w : V // w ≠ u}
        let T' : V' → V' → Prop := fun x y => T₀ x.1 y.1
        have hT' : IsTournament T' := isTournament_subtype hT₀ _
        have hV'card : Fintype.card V' = Fintype.card V - 1 := by
          rw [Fintype.card_subtype]
          have hfilt : (Finset.univ.filter fun w : V => w ≠ u) = Finset.univ.erase u := by
            ext w; simp [Finset.mem_erase]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        let A' : Finset V' := Finset.univ.filter fun w => T₀ u w.1
        have hA'card : A'.card = (Finset.univ.filter fun w => T₀ u w).card := by
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
          · intro w hw
            have huw : T₀ u w := (Finset.mem_filter.mp hw).2
            have hne : w ≠ u := fun h => hT₀.1 u (h ▸ huw)
            exact ⟨⟨w, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
        let d' : Fin (k - 1 - 1) → Bool := fun i => d₀ ⟨i.1 + 1, by omega⟩
        obtain ⟨f', hf'inj, hf'0, hf'arc⟩ :=
          ih (k - 1) (by omega) (by omega) T' hT' (by omega) A' (by omega) d'
        let f : Fin k → V := fun i =>
          if h : i.1 = 0 then u else (f' ⟨i.1 - 1, by omega⟩).1
        refine ⟨f, ?_, ?_, ?_⟩
        · intro i j hij
          dsimp only [f] at hij
          split_ifs at hij with hi hj hj
          · exact Fin.ext (by omega)
          · exact absurd hij.symm (f' ⟨j.1 - 1, by omega⟩).2
          · exact absurd hij (f' ⟨i.1 - 1, by omega⟩).2
          · have hsub := hf'inj (Subtype.ext hij)
            have hval := congrArg Fin.val hsub
            dsimp only at hval
            exact Fin.ext (by omega)
        · simp [f, huA]
        · intro i
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi_eq, hd₀, if_pos rfl]
            have hf0 : f ⟨0, by omega⟩ = u := by simp [f]
            have hf1 : f ⟨0 + 1, by omega⟩ = (f' ⟨0, by omega⟩).1 := by simp [f]
            rw [hf0, hf1]
            exact (Finset.mem_filter.mp hf'0).2
          · have hstep := hf'arc ⟨i.1 - 1, by omega⟩
            have hd_eq : d' ⟨i.1 - 1, by omega⟩ = d₀ i :=
              congrArg d₀ (Fin.ext (by dsimp only; omega))
            rw [hd_eq] at hstep
            have hfa : f ⟨i.1, by omega⟩ = (f' ⟨i.1 - 1, by omega⟩).1 := by
              dsimp only [f]; rw [dif_neg hi0]
            have hfb : f ⟨i.1 + 1, by omega⟩ = (f' ⟨i.1 - 1 + 1, by omega⟩).1 := by
              dsimp only [f]
              rw [dif_neg (by omega)]
              exact congrArg (fun x => (f' x).1) (Fin.ext (by dsimp only; omega))
            rw [hfa, hfb]
            exact hstep
      · -- Case 2: every `u ∈ A` has out-degree `≤ k - 2`, hence in-degree `≥ k`
        have hin : ∀ u ∈ A, k ≤ (Finset.univ.filter fun w => T₀ w u).card := by
          intro u hu
          have hout : (Finset.univ.filter fun w => T₀ u w).card ≤ k - 2 := by
            by_contra hlt
            exact hhigh ⟨u, hu, by omega⟩
          have hsum := tournament_out_add_in hT₀ u
          omega
        obtain ⟨L, hLnodup, hLlen, hLmem, hLchain⟩ := redei_path hT₀ A
        let a : Fin k → V := fun i => L[i.1]'(by omega)
        have ha_inj : Function.Injective a := by
          intro i j hij
          have hfin : (⟨i.1, by omega⟩ : Fin L.length) = ⟨j.1, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hLnodup hij
          exact Fin.ext (Fin.mk.inj hfin)
        have ha_mem : ∀ i : Fin k, a i ∈ A := fun i =>
          (hLmem (a i)).mp (List.getElem_mem _)
        have ha_arc : ∀ i : Fin (k - 1), T₀ (a ⟨i.1, by omega⟩) (a ⟨i.1 + 1, by omega⟩) :=
          fun i => hLchain i.1 (by omega)
        by_cases hall : ∀ i : Fin (k - 1), d₀ i = true
        · refine ⟨a, ha_inj, ha_mem ⟨0, by omega⟩, fun i => ?_⟩
          rw [hall i, if_pos rfl]
          exact ha_arc i
        · have hex : ∃ j : ℕ, ∃ hj : j < k - 1, d₀ ⟨j, hj⟩ = false := by
            by_contra hno
            apply hall
            intro i
            cases hdi : d₀ i
            · exact absurd ⟨i.1, i.2, hdi⟩ hno
            · rfl
          let r : ℕ := Nat.find hex
          have hr_spec : ∃ hj : r < k - 1, d₀ ⟨r, hj⟩ = false := Nat.find_spec hex
          obtain ⟨hr_lt, hdr⟩ := hr_spec
          have hr_pos : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            have hfalse : d₀ ⟨0, by omega⟩ = false := by
              convert hdr using 2; exact Fin.ext hr0.symm
            rw [hd₀] at hfalse
            exact Bool.noConfusion hfalse
          have hbefore : ∀ j : ℕ, (hj : j < r) → d₀ ⟨j, by omega⟩ = true := by
            intro j hj
            cases hdj : d₀ ⟨j, by omega⟩
            · exact absurd ⟨by omega, hdj⟩ (Nat.find_min hex hj)
            · rfl
          let S : Finset V := Finset.univ.image fun j : Fin (r + 1) => a ⟨j.1, by omega⟩
          have hScard : S.card = r + 1 := by
            rw [Finset.card_image_of_injective _ (fun x y h => by
              have hxy : (⟨x.1, by omega⟩ : Fin k) = ⟨y.1, by omega⟩ := ha_inj h
              exact Fin.ext (Fin.mk.inj hxy)), Finset.card_univ, Fintype.card_fin]
          let V' := {w : V // w ∉ S}
          let T' : V' → V' → Prop := fun x y => T₀ x.1 y.1
          have hT' : IsTournament T' := isTournament_subtype hT₀ _
          have hV'card : Fintype.card V' = Fintype.card V - (r + 1) := by
            rw [Fintype.card_subtype]
            have hfilt : (Finset.univ.filter fun w : V => w ∉ S) = Finset.univ \ S := by
              ext w; simp
            rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard]
          let A' : Finset V' := Finset.univ.filter fun w => T₀ w.1 (a ⟨r, by omega⟩)
          have hA'card : k - (r + 1) ≤ A'.card := by
            let N : Finset V := Finset.univ.filter fun w => T₀ w (a ⟨r, by omega⟩)
            have hNcard : k ≤ N.card := hin (a ⟨r, by omega⟩) (ha_mem _)
            have har_mem_S : a ⟨r, by omega⟩ ∈ S :=
              Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩
            have har_not_N : a ⟨r, by omega⟩ ∉ N := by
              intro hm
              exact hT₀.1 _ (Finset.mem_filter.mp hm).2
            have hsub_er : N ∩ S ⊆ S.erase (a ⟨r, by omega⟩) := by
              intro w hw
              rw [Finset.mem_inter] at hw
              refine Finset.mem_erase.mpr ⟨fun h => har_not_N (h ▸ hw.1), hw.2⟩
            have hinter_le : (N ∩ S).card ≤ r := by
              have hle := Finset.card_le_card hsub_er
              rw [Finset.card_erase_of_mem har_mem_S, hScard] at hle
              omega
            have hsdiff_eq : (N \ S).card = A'.card := by
              refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_sdiff.mp hw).2⟩) ?_ ?_ ?_
              · intro w hw
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2⟩
              · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
              · intro w hw
                exact ⟨w.1, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, w.2⟩,
                  Subtype.ext rfl⟩
            have hdecomp : (N \ S).card + (N ∩ S).card = N.card :=
              Finset.card_sdiff_add_card_inter N S
            omega
          let k' : ℕ := k - (r + 1)
          let d' : Fin (k' - 1) → Bool := fun i => d₀ ⟨i.1 + (r + 1), by omega⟩
          obtain ⟨f', hf'inj, hf'0, hf'arc⟩ :=
            ih k' (by omega) (by omega) T' hT' (by omega) A' hA'card d'
          let f : Fin k → V := fun i =>
            if h : i.1 ≤ r then a ⟨i.1, by omega⟩ else (f' ⟨i.1 - (r + 1), by omega⟩).1
          refine ⟨f, ?_, ?_, ?_⟩
          · intro i j hij
            dsimp only [f] at hij
            split_ifs at hij with hi hj hj
            · have hxy := ha_inj hij
              exact Fin.ext (congrArg Fin.val hxy)
            · have hinS : a ⟨i.1, by omega⟩ ∈ S :=
                Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩
              exact absurd (hij ▸ hinS) (f' ⟨j.1 - (r + 1), by omega⟩).2
            · have hinS : a ⟨j.1, by omega⟩ ∈ S :=
                Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
              exact absurd (hij.symm ▸ hinS) (f' ⟨i.1 - (r + 1), by omega⟩).2
            · have hxy := hf'inj (Subtype.ext hij)
              have hval := congrArg Fin.val hxy
              dsimp only at hval
              exact Fin.ext (by omega)
          · have h0 : f ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
              dsimp only [f]; rw [dif_pos (by omega)]
            rw [h0]
            exact ha_mem ⟨0, by omega⟩
          · intro i
            by_cases hir : i.1 < r
            · have hdi : d₀ i = true := by
                convert hbefore i.1 hir using 2
              rw [hdi, if_pos rfl]
              have hfa : f ⟨i.1, by omega⟩ = a ⟨i.1, by omega⟩ := by
                dsimp only [f]; rw [dif_pos (by omega)]
              have hfb : f ⟨i.1 + 1, by omega⟩ = a ⟨i.1 + 1, by omega⟩ := by
                dsimp only [f]; rw [dif_pos (by omega)]
              rw [hfa, hfb]
              exact ha_arc i
            · by_cases hieq : i.1 = r
              · have hi_eq : i = ⟨r, hr_lt⟩ := Fin.ext hieq
                rw [hi_eq, hdr, if_neg Bool.false_ne_true]
                have hfa : f ⟨r, by omega⟩ = a ⟨r, by omega⟩ := by
                  dsimp only [f]; rw [dif_pos le_rfl]
                have hfb : f ⟨r + 1, by omega⟩ = (f' ⟨0, by omega⟩).1 := by
                  dsimp only [f]
                  rw [dif_neg (by omega)]
                  exact congrArg (fun x => (f' x).1) (Fin.ext (by dsimp only; omega))
                rw [hfa, hfb]
                exact (Finset.mem_filter.mp hf'0).2
              · have hstep := hf'arc ⟨i.1 - (r + 1), by omega⟩
                have hd_eq : d' ⟨i.1 - (r + 1), by omega⟩ = d₀ i :=
                  congrArg d₀ (Fin.ext (by dsimp only; omega))
                rw [hd_eq] at hstep
                have hfa : f ⟨i.1, by omega⟩ = (f' ⟨i.1 - (r + 1), by omega⟩).1 := by
                  dsimp only [f]; rw [dif_neg (by omega)]
                have hfb : f ⟨i.1 + 1, by omega⟩ = (f' ⟨i.1 - (r + 1) + 1, by omega⟩).1 := by
                  dsimp only [f]
                  rw [dif_neg (by omega)]
                  exact congrArg (fun x => (f' x).1) (Fin.ext (by dsimp only; omega))
                rw [hfa, hfb]
                exact hstep
    cases hd0 : d ⟨0, by omega⟩
    · -- Reverse tournament and flip all directions
      let Trev : V → V → Prop := fun x y => T y x
      let drev : Fin (k - 1) → Bool := fun i => !(d i)
      have hdrev0 : drev ⟨0, by omega⟩ = true := by simp [drev, hd0]
      obtain ⟨f, hfinj, hf0, hfarc⟩ := hforward Trev (isTournament_rev hT) drev hdrev0
      refine ⟨f, hfinj, hf0, fun i => ?_⟩
      have hi := hfarc i
      cases hdi : d i
      · simp [drev, hdi, Trev] at hi ⊢
        exact hi
      · simp [drev, hdi, Trev] at hi ⊢
        exact hi
    · exact hforward T hT d hd0

/- ### Part 3: Enumerating a tree of maximum degree `≤ 2` as a linear path -/

private lemma tree_deg_le_two_to_path {n : ℕ} (hn : 3 ≤ n)
    (O : Fin n → Fin n → Prop) (hO : IsOrientedTree O)
    (hdeg2 : ∀ x y₁ y₂ y₃ : Fin n,
      (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃) :
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n,
      (O (e i) (e j) ∨ O (e j) (e i)) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel O
  have hTree : G.IsTree := hO.2.2
  have hadj_iff : ∀ x y : Fin n, G.Adj x y ↔ O x y ∨ O y x := by
    intro x y
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      intro hxy; subst hxy
      rcases h with h | h <;> exact hO.1 x h
  have hdeg_le : ∀ x : Fin n, (G.neighborFinset x).card ≤ 2 := by
    intro x
    by_contra hgt
    have h3 : 3 ≤ (G.neighborFinset x).card := by omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
    have h2 : 2 ≤ ((G.neighborFinset x).erase y₁).card := by
      rw [Finset.card_erase_of_mem hy₁]; omega
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y₁).card)
    have h1 : 1 ≤ (((G.neighborFinset x).erase y₁).erase y₂).card := by
      rw [Finset.card_erase_of_mem hy₂]; omega
    obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset x).erase y₁).erase y₂).card)
    have hy₃_ne₂ : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃).1
    have hy₃_er1 : y₃ ∈ (G.neighborFinset x).erase y₁ := (Finset.mem_erase.mp hy₃).2
    have hy₃_ne₁ : y₃ ≠ y₁ := (Finset.mem_erase.mp hy₃_er1).1
    have hy₂_ne₁ : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    have ha₁ : O x y₁ ∨ O y₁ x := (hadj_iff x y₁).mp ((G.mem_neighborFinset x y₁).mp hy₁)
    have ha₂ : O x y₂ ∨ O y₂ x :=
      (hadj_iff x y₂).mp ((G.mem_neighborFinset x y₂).mp (Finset.mem_erase.mp hy₂).2)
    have ha₃ : O x y₃ ∨ O y₃ x :=
      (hadj_iff x y₃).mp ((G.mem_neighborFinset x y₃).mp (Finset.mem_erase.mp hy₃_er1).2)
    rcases hdeg2 x y₁ y₂ y₃ ha₁ ha₂ ha₃ with h | h | h
    · exact hy₂_ne₁ h.symm
    · exact hy₃_ne₁ h.symm
    · exact hy₃_ne₂ h.symm
  -- Sum of degrees is 2 * (n - 1) < 2 * n, so some vertex `v₀` has degree `≤ 1`
  have hleaf : ∃ v₀ : Fin n, (G.neighborFinset v₀).card ≤ 1 := by
    have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hedge : G.edgeFinset.card + 1 = Fintype.card (Fin n) := hTree.card_edgeFinset
    rw [Fintype.card_fin] at hedge
    by_contra hno
    have hge2 : ∀ v : Fin n, 2 ≤ G.degree v := fun v => by
      by_contra hlt
      exact hno ⟨v, by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega⟩
    have hsum_ge : ∑ _v : Fin n, (2 : ℕ) ≤ ∑ v : Fin n, G.degree v :=
      Finset.sum_le_sum fun v _ => hge2 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hsum_ge
    omega
  obtain ⟨v₀, hv₀⟩ := hleaf
  -- Build a simple path starting at `v₀` of length `m` for every `1 ≤ m ≤ n`
  have hbuild : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ L : List (Fin n), L.Nodup ∧ L.length = m ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) ∧
        (∀ h : 0 < L.length, L[0] = v₀) ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) → ∀ w : Fin n, G.Adj L[i] w → w ∈ L) := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨[v₀], List.nodup_singleton v₀, rfl, fun i hi => by simp at hi, fun _ => rfl, ?_⟩
        intro i hi; simp at hi
      obtain ⟨L, hLnodup, hLlen, hLchain, hL0, hLclosed⟩ := ih (by omega) (by omega)
      -- There exists a vertex `z ∉ L` since `L.length = m < n`
      have hex_out : ∃ z : Fin n, z ∉ L := by
        by_contra hall
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ L.toFinset := fun z _ => by
          rw [List.mem_toFinset]
          by_contra hz; exact hall ⟨z, hz⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hle
        have hle2 := List.toFinset_card_le L
        omega
      obtain ⟨z, hznot⟩ := hex_out
      let u : Fin n := L[m - 1]'(by omega)
      have hu_mem : u ∈ L := List.getElem_mem _
      -- Along a walk from `u ∈ L` to `z ∉ L`, find an edge leaving `L`
      have hwalk_exit : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ L → b ∉ L →
          ∃ x y : Fin n, x ∈ L ∧ y ∉ L ∧ G.Adj x y := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a c b hac p' ihp =>
          intro ha hb
          by_cases hc : c ∈ L
          · exact ihp hc hb
          · exact ⟨a, c, ha, hc, hac⟩
      obtain ⟨x, w, hxL, hwnot, hxw⟩ := hwalk_exit (hTree.connected u z).some hu_mem hznot
      -- Since all non-last vertices of `L` have all neighbors in `L`, `x` must be `u`!
      have hxu : x = u := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
        by_cases hilast : i + 1 < L.length
        · exact absurd (hLclosed i hilast w hxw) hwnot
        · have hieq : i = m - 1 := by omega
          subst hieq; rfl
      subst hxu
      -- Append `w` to `L`
      let L' : List (Fin n) := L ++ [w]
      have hL'len : L'.length = m + 1 := by simp [L', hLlen]
      have hL'nodup : L'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hLnodup, List.nodup_singleton w, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        intro h; subst h; exact hwnot ha
      have hL'chain : ∀ (i : ℕ) (hi : i + 1 < L'.length), G.Adj L'[i] L'[i + 1] := by
        intro i hi
        rw [hL'len] at hi
        by_cases hil : i + 1 < m
        · have h1 : L'[i]'(by omega) = L[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : L'[i + 1]'(by omega) = L[i + 1]'(by omega) := List.getElem_append_left (by omega)
          rw [h1, h2]
          exact hLchain i (by omega)
        · have hieq : i = m - 1 := by omega
          subst hieq
          have h1 : L'[m - 1]'(by omega) = u := List.getElem_append_left (by omega)
          have h2 : L'[m - 1 + 1]'(by omega) = w := by
            have hidx : m - 1 + 1 = L.length := by omega
            simp only [L', List.getElem_append_right (show L.length ≤ m - 1 + 1 by omega)]
            have : m - 1 + 1 - L.length = 0 := by omega
            simp [this]
          rw [h1, h2]
          exact hxw
      have hL'0 : ∀ h : 0 < L'.length, L'[0] = v₀ := fun _ => by
        have h1 : L'[0]'(by omega) = L[0]'(by omega) := List.getElem_append_left (by omega)
        rw [h1]
        exact hL0 (by omega)
      have hL'closed : ∀ i : ℕ, (hi : i + 1 < L'.length) → ∀ y : Fin n, G.Adj L'[i] y → y ∈ L' := by
        intro i hi y hy
        rw [hL'len] at hi
        by_cases hil : i + 1 < m
        · have h1 : L'[i]'(by omega) = L[i]'(by omega) := List.getElem_append_left (by omega)
          rw [h1] at hy
          exact List.mem_append_left [w] (hLclosed i (by omega) y hy)
        · have hieq : i = m - 1 := by omega
          subst hieq
          have h1 : L'[m - 1]'(by omega) = u := List.getElem_append_left (by omega)
          rw [h1] at hy
          by_cases hm1 : m = 1
          · -- `u = L[0] = v₀` has degree `≤ 1`, so `w` is its unique neighbor!
            have huv : u = v₀ := by
              dsimp only [u]
              have : m - 1 = 0 := by omega
              simp only [this]
              exact hL0 (by omega)
            rw [huv] at hy hxw
            have hw_in : w ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ w).mpr hxw
            have hy_in : y ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ y).mpr hy
            have hyw : y = w := by
              by_contra hne
              have h2 : 2 ≤ (G.neighborFinset v₀).card := by
                have hsub : ({y, w} : Finset (Fin n)) ⊆ G.neighborFinset v₀ := by
                  intro t ht
                  rcases Finset.mem_insert.mp ht with rfl | ht'
                  · exact hy_in
                  · rw [Finset.mem_singleton.mp ht']; exact hw_in
                have hle := Finset.card_le_card hsub
                rwa [Finset.card_pair hne] at hle
              omega
            rw [hyw]
            exact List.mem_append_right L (List.mem_singleton.mpr rfl)
          · -- `m ≥ 2`, so `u = L[m - 1]` already has two distinct neighbors `L[m - 2]` and `w`
            let p : Fin n := L[m - 2]'(by omega)
            have hpu : G.Adj p u := by
              have h := hLchain (m - 2) (by omega)
              convert h using 2
              omega
            have hup : G.Adj u p := hpu.symm
            have hpw : p ≠ w := fun h => hwnot (h ▸ List.getElem_mem _)
            rcases hdeg2 u p w y ((hadj_iff u p).mp hup) ((hadj_iff u w).mp hxw)
                ((hadj_iff u y).mp hy) with h | h | h
            · exact absurd h hpw
            · rw [← h]; exact List.mem_append_left [w] (List.getElem_mem _)
            · rw [← h]; exact List.mem_append_right L (List.mem_singleton.mpr rfl)
      exact ⟨L', hL'nodup, hL'len, hL'chain, hL'0, hL'closed⟩
  obtain ⟨L, hLnodup, hLlen, hLchain, hL0, -⟩ := hbuild n (by omega) le_rfl
  let eFun : Fin n → Fin n := fun i => L[i.1]'(by omega)
  have heInj : Function.Injective eFun := fun i j hij => by
    have hfin : (⟨i.1, by omega⟩ : Fin L.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hLnodup hij
    exact Fin.ext (Fin.mk.inj hfin)
  have heBij : Function.Bijective eFun :=
    (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heInj, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective eFun heBij
  refine ⟨e, fun i j => ?_⟩
  rw [← hadj_iff]
  constructor
  · intro hij
    -- Characterize neighbors of `e i` using degree bounds
    have hstep : ∀ (a b : Fin n), G.Adj (e a) (e b) → a.1 < b.1 → a.1 + 1 = b.1 := by
      intro a b hab hlt
      by_cases ha0 : a.1 = 0
      · have hea : e a = v₀ := by
          change L[a.1]'(by omega) = v₀
          simp only [ha0]
          exact hL0 (by omega)
        have ha1 : G.Adj (e a) (e ⟨1, by omega⟩) := by
          change G.Adj (L[a.1]'(by omega)) (L[1]'(by omega))
          have h := hLchain 0 (by omega)
          simp only [ha0]
          exact h
        rw [hea] at hab ha1
        have h1_in : e ⟨1, by omega⟩ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ _).mpr ha1
        have hb_in : e b ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ _).mpr hab
        have hbeq : e b = e ⟨1, by omega⟩ := by
          by_contra hne
          have h2 : 2 ≤ (G.neighborFinset v₀).card := by
            have hsub : ({e b, e ⟨1, by omega⟩} : Finset (Fin n)) ⊆ G.neighborFinset v₀ := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hb_in
              · rw [Finset.mem_singleton.mp ht']; exact h1_in
            have hle := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at hle
          omega
        have := congrArg Fin.val (e.injective hbeq)
        dsimp only at this
        omega
      · have hprev : G.Adj (e a) (e ⟨a.1 - 1, by omega⟩) := by
          have h := hLchain (a.1 - 1) (by omega)
          exact (show G.Adj (e ⟨a.1 - 1, by omega⟩) (e a) by
            change G.Adj (L[a.1 - 1]'(by omega)) (L[a.1]'(by omega))
            convert h using 2; omega).symm
        have hnext : G.Adj (e a) (e ⟨a.1 + 1, by omega⟩) := by
          change G.Adj (L[a.1]'(by omega)) (L[a.1 + 1]'(by omega))
          exact hLchain a.1 (by omega)
        rcases hdeg2 (e a) (e ⟨a.1 - 1, by omega⟩) (e ⟨a.1 + 1, by omega⟩) (e b)
            ((hadj_iff _ _).mp hprev) ((hadj_iff _ _).mp hnext) ((hadj_iff _ _).mp hab) with
            h | h | h
        · have := congrArg Fin.val (e.injective h); dsimp only at this; omega
        · have := congrArg Fin.val (e.injective h); dsimp only at this; omega
        · have := congrArg Fin.val (e.injective h); dsimp only at this; omega
    have hne : i ≠ j := fun h => G.loopless.irrefl (e i) (h ▸ hij)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Or.inl (hstep i j hij hlt)
    · exact Or.inr (hstep j i hij.symm hgt)
  · rintro (h | h)
    · change G.Adj (L[i.1]'(by omega)) (L[j.1]'(by omega))
      have h' := hLchain i.1 (by omega)
      convert h' using 2
      exact h.symm
    · have h' : G.Adj (e j) (e i) := by
        change G.Adj (L[j.1]'(by omega)) (L[i.1]'(by omega))
        have h'' := hLchain j.1 (by omega)
        convert h'' using 2
        exact h.symm
      exact h'.symm

end WPSumnerPath

theorem OMA.solution : OMA.R_wp_sumner_s_conjecture_R2_H2_R1.H1 := by
  intro n hn T hT O hO _ _ hdeg2
  classical
  obtain ⟨e, he⟩ := WPSumnerPath.tree_deg_le_two_to_path hn O hO hdeg2
  let d : Fin (n - 1) → Bool := fun i => decide (O (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩))
  -- Embed the linear oriented path `(n, d)` into the `(2n - 2)`-vertex tournament `T`
  have hlin : ∀ (T₀ : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop),
      OMA.S_wp_sumner_s_conjecture.IsTournament T₀ →
      ∀ (d₀ : Fin (n - 1) → Bool), d₀ ⟨0, by omega⟩ = true →
      ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧
        ∀ i : Fin (n - 1),
          if d₀ i then T₀ (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
          else T₀ (f ⟨i.1 + 1, by omega⟩) (f ⟨i.1, by omega⟩) := by
    intro T₀ hT₀ d₀ hd₀
    -- Average out-degree in a `(2n - 2)`-tournament is `(2n - 3)/2`, so some vertex has out-degree `≥ n - 1`
    have hex_u : ∃ u : Fin (2 * n - 2),
        n - 1 ≤ (Finset.univ.filter fun w => T₀ u w).card := by
      have hswap : ∑ v : Fin (2 * n - 2), (Finset.univ.filter fun w => T₀ v w).card =
          ∑ v : Fin (2 * n - 2), (Finset.univ.filter fun w => T₀ w v).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have htot : 2 * ∑ v : Fin (2 * n - 2), (Finset.univ.filter fun w => T₀ v w).card =
          (2 * n - 2) * (2 * n - 2 - 1) := by
        have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (2 * n - 2)))) rfl
          (fun v _ => WPSumnerPath.tournament_out_add_in hT₀ v)
        rw [Finset.sum_add_distrib, ← hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hsum
        omega
      by_contra hno
      have hle : ∑ v : Fin (2 * n - 2), (Finset.univ.filter fun w => T₀ v w).card ≤
          ∑ _v : Fin (2 * n - 2), (n - 2) :=
        Finset.sum_le_sum fun v _ => by
          by_contra hlt; exact hno ⟨v, by omega⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have hm : 0 < 2 * n - 2 := by omega
      have h3 : (2 * n - 2) * (2 * n - 2 - 1) ≤ (2 * n - 2) * (2 * (n - 2)) := by
        rw [← htot]; nlinarith
      have hcancel := Nat.le_of_mul_le_mul_left h3 hm
      omega
    obtain ⟨u, huDeg⟩ := hex_u
    let V' := {w : Fin (2 * n - 2) // w ≠ u}
    let T' : V' → V' → Prop := fun x y => T₀ x.1 y.1
    have hT' : OMA.S_wp_sumner_s_conjecture.IsTournament T' :=
      WPSumnerPath.isTournament_subtype hT₀ _
    have hV'card : Fintype.card V' = 2 * n - 3 := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun w : Fin (2 * n - 2) => w ≠ u) = Finset.univ.erase u := by
        ext w; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    let A' : Finset V' := Finset.univ.filter fun w => T₀ u w.1
    have hA'card : A'.card = (Finset.univ.filter fun w => T₀ u w).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        have huw : T₀ u w := (Finset.mem_filter.mp hw).2
        have hne : w ≠ u := fun h => hT₀.1 u (h ▸ huw)
        exact ⟨⟨w, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
    let d' : Fin (n - 1 - 1) → Bool := fun i => d₀ ⟨i.1 + 1, by omega⟩
    obtain ⟨f', hf'inj, hf'0, hf'arc⟩ :=
      WPSumnerPath.embed_path_from (n - 1) (by omega) T' hT' (by omega) A' (by omega) d'
    let f : Fin n → Fin (2 * n - 2) := fun i =>
      if h : i.1 = 0 then u else (f' ⟨i.1 - 1, by omega⟩).1
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact absurd hij.symm (f' ⟨j.1 - 1, by omega⟩).2
      · exact absurd hij (f' ⟨i.1 - 1, by omega⟩).2
      · have hsub := hf'inj (Subtype.ext hij)
        have hval := congrArg Fin.val hsub
        dsimp only at hval
        exact Fin.ext (by omega)
    · intro i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, hd₀, if_pos rfl]
        have hf0 : f ⟨0, by omega⟩ = u := by simp [f]
        have hf1 : f ⟨0 + 1, by omega⟩ = (f' ⟨0, by omega⟩).1 := by simp [f]
        rw [hf0, hf1]
        exact (Finset.mem_filter.mp hf'0).2
      · have hstep := hf'arc ⟨i.1 - 1, by omega⟩
        have hd_eq : d' ⟨i.1 - 1, by omega⟩ = d₀ i :=
          congrArg d₀ (Fin.ext (by dsimp only; omega))
        rw [hd_eq] at hstep
        have hfa : f ⟨i.1, by omega⟩ = (f' ⟨i.1 - 1, by omega⟩).1 := by
          dsimp only [f]; rw [dif_neg hi0]
        have hfb : f ⟨i.1 + 1, by omega⟩ = (f' ⟨i.1 - 1 + 1, by omega⟩).1 := by
          dsimp only [f]
          rw [dif_neg (by omega)]
          exact congrArg (fun x => (f' x).1) (Fin.ext (by dsimp only; omega))
        rw [hfa, hfb]
        exact hstep
  obtain ⟨f, hfinj, hfarc⟩ : ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧
      ∀ i : Fin (n - 1),
        if d i then T (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
        else T (f ⟨i.1 + 1, by omega⟩) (f ⟨i.1, by omega⟩) := by
    cases hd0 : d ⟨0, by omega⟩
    · let Trev : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop := fun x y => T y x
      let drev : Fin (n - 1) → Bool := fun i => !(d i)
      have hdrev0 : drev ⟨0, by omega⟩ = true := by simp [drev, hd0]
      obtain ⟨f, hfinj, hfarc⟩ := hlin Trev (WPSumnerPath.isTournament_rev hT) drev hdrev0
      refine ⟨f, hfinj, fun i => ?_⟩
      have hi := hfarc i
      cases hdi : d i
      · simp [drev, hdi, Trev] at hi ⊢; exact hi
      · simp [drev, hdi, Trev] at hi ⊢; exact hi
    · exact hlin T hT d hd0
  refine ⟨fun x => f (e.symm x), hfinj.comp e.symm.injective, fun x y hxy => ?_⟩
  let i : Fin n := e.symm x
  let j : Fin n := e.symm y
  have hx : x = e i := (e.apply_symm_apply x).symm
  have hy : y = e j := (e.apply_symm_apply y).symm
  have hxy' : O (e i) (e j) := by rwa [← hx, ← hy]
  rcases (he i j).mp (Or.inl hxy') with hij | hji
  · have hi_lt : i.1 < n - 1 := by omega
    have hdi : d ⟨i.1, hi_lt⟩ = true := by
      dsimp only [d]
      rw [decide_eq_true_iff]
      convert hxy' using 2
      exact Fin.ext hij
    have ha := hfarc ⟨i.1, hi_lt⟩
    rw [hdi, if_pos rfl] at ha
    have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
    change T (f i) (f j)
    rw [hjeq]
    exact ha
  · have hj_lt : j.1 < n - 1 := by omega
    have hdj : d ⟨j.1, hj_lt⟩ = false := by
      dsimp only [d]
      rw [decide_eq_false_iff_not]
      intro hrev
      have hrev' : O (e j) (e i) := by
        convert hrev using 2
        exact Fin.ext hji.symm
      exact hO.2.1 (e i) (e j) hxy' hrev'
    have ha := hfarc ⟨j.1, hj_lt⟩
    rw [hdj, if_neg Bool.false_ne_true] at ha
    have hieq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hji.symm
    change T (f i) (f j)
    rw [hieq]
    exact ha
