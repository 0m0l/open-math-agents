import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R2

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (a b : V),
    let d (x : V) := G.degree x + (if x = a ∨ x = b then 1 else 0)
    a ≠ b → ¬ G.Adj a b →
    (∀ x, ¬ (G.Adj a x ∧ G.Adj b x)) →
    d a = 3 → d b = 3 → (∀ x, 3 ≤ d x) →
    (∀ (w : V) (S : Set V), w ∈ S → (∃ x ∈ S, x ≠ w) →
      (∃ y, y ∉ S) →
      (a ∈ S → a ≠ w → b ∈ S) → (b ∈ S → b ≠ w → a ∈ S) →
      ∃ x ∈ S, x ≠ w ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ x y, G.Adj x y → d x ≤ 3 ∨ d y ≤ 3) →
    (∀ x, x ≠ a → x ≠ b → ∃ y, G.Adj x y ∧ d y = 3) →
    (∀ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k → c.IsCycle →
      c.length ≠ 2 ^ k) →
    ∃ (k : ℕ) (p : G.Walk b a), 2 ≤ k ∧ p.IsPath ∧ p.length + 2 = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (a b : V),
    let d (x : V) := G.degree x + (if x = a ∨ x = b then 1 else 0)
    a ≠ b → ¬ G.Adj a b → (∀ x, 3 ≤ d x) →
    (∀ (w : V) (S : Set V), w ∈ S → (∃ x ∈ S, x ≠ w) →
      (∃ y, y ∉ S) →
      (a ∈ S → a ≠ w → b ∈ S) → (b ∈ S → b ≠ w → a ∈ S) →
      ∃ x ∈ S, x ≠ w ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ x y, G.Adj x y → d x ≤ 3 ∨ d y ≤ 3) →
    (∀ x, x ≠ a → x ≠ b → ∃ y, G.Adj x y ∧ d y = 3) →
    (∀ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k → c.IsCycle →
      c.length ≠ 2 ^ k) →
    ∃ (k : ℕ) (p : G.Walk b a), 2 ≤ k ∧ p.IsPath ∧
      (p.length + 3 = 2 ^ k ∨ p.length + 4 = 2 ^ k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2.H2 := by
  intro h1 h2 V G finite dec r dr high cut light rootCubic covered
  classical
  by_contra noCycle

  have close (k : ℕ) {s t : V} (e : G.Adj s t) (p : G.Walk t s)
      (hk : 2 ≤ k) (hp : p.IsPath) (hl : p.length + 1 = 2 ^ k) : False := by
    have power : 4 ≤ (2 : ℕ) ^ k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
      rw [hm, pow_add]
      change 4 ≤ 4 * (2 : ℕ) ^ m
      have positive : 0 < (2 : ℕ) ^ m := pow_pos (by decide) _
      omega
    have hc : (Walk.cons e p).IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · rw [Walk.tail_cons]
        first
        | exact hp
        | exact hp.copy _ _
        | simpa only [Walk.isPath_def, Walk.support_copy] using hp
        | have copied {t' s' : V} (ht : t = t') (hs : s = s') :
              (p.copy ht hs).IsPath := by
            subst t'
            subst s'
            simpa [Walk.copy] using hp
          exact copied _ _
      · rw [Walk.length_cons]
        omega
    exact noCycle ⟨k, s, .cons e p, hk, hc, by simpa only [Walk.length_cons] using hl⟩

  have four (a b c d : V) (ab : G.Adj a b) (bc : G.Adj b c)
      (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
    let p : G.Walk b a := .cons bc (.cons cd (.cons da .nil))
    refine close 2 ab p le_rfl ?_ rfl
    rw [Walk.isPath_def]
    change ([b, c, d, a] : List V).Nodup
    simp [bc.ne, bd, ab.ne.symm, cd.ne, ac.symm, da.ne]

  have reduce (D : Set V) [eqD : DecidableEq D] (a b : D) (ab : a ≠ b)
      (nonadj : ¬ G.Adj a.val b.val)
      (i j : V) (hi : i ∉ D) (hj : j ∉ D)
      (hai : G.Adj a.val i) (hbj : G.Adj b.val j) (hr : r ∉ D)
      (exits : ∀ (x : D) (y : V), y ∉ D → G.Adj x.val y →
        (x = a ∧ y = i) ∨ (x = b ∧ y = j))
      (P : ℕ → ℕ → Prop)
      (offset :
        ((∀ x : D, ¬ (G.Adj a.val x.val ∧ G.Adj b.val x.val)) ∧
          G.degree a.val = 3 ∧ G.degree b.val = 3 ∧
          (∀ n k, n + 2 = 2 ^ k → P n k)) ∨
        (∀ n k, (n + 3 = 2 ^ k ∨ n + 4 = 2 ^ k) → P n k)) :
      ∃ (k : ℕ) (p : G.Walk b.val a.val), 2 ≤ k ∧ p.IsPath ∧
        (∀ x ∈ p.support, x ∈ D) ∧ P p.length k := by
    let F := G.induce D
    letI finiteD : Fintype D := inferInstance
    letI adjD : DecidableRel F.Adj := inferInstance
    let d (x : D) := F.degree x + (if x = a ∨ x = b then 1 else 0)

    have lostOne (x : D) (y : V) (hy : y ∉ D) (hxy : G.Adj x.val y)
        (unique : ∀ z, z ∉ D → G.Adj x.val z → z = y) :
        F.degree x + 1 = G.degree x.val := by
      have erased :
          ((G.induce D).neighborFinset x).map (Function.Embedding.subtype (· ∈ D)) =
            (G.neighborFinset x.val).erase y := by
        rw [SimpleGraph.map_neighborFinset_induce]
        ext z
        simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hxz, hz⟩
          exact ⟨fun eq => hy (eq ▸ hz), hxz⟩
        · rintro ⟨hne, hxz⟩
          exact ⟨hxz, Classical.byContradiction (fun hz => hne (unique z hz hxz))⟩
      have cards := congrArg Finset.card erased
      rw [Finset.card_map, card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x.val y).mpr hxy),
        card_neighborFinset_eq_degree] at cards
      change (G.induce D).degree x + 1 = G.degree x.val
      have positive := (G.degree_pos_iff_exists_adj x.val).mpr ⟨y, hxy⟩
      omega

    have restore (x : D) : d x = G.degree x.val := by
      by_cases xa : x = a
      · subst x
        have eq := lostOne a i hi hai (by
          intro y hy h
          rcases exits a y hy h with h | h
          · exact h.2
          · exact (ab h.1).elim)
        simpa [d] using eq
      · by_cases xb : x = b
        · subst x
          have eq := lostOne b j hj hbj (by
            intro y hy h
            rcases exits b y hy h with h | h
            · exact (ab h.1.symm).elim
            · exact h.2)
          simpa [d] using eq
        · have keep : G.neighborSet x.val ⊆ D := by
            intro y h
            by_contra hy
            rcases exits x y hy h with e | e
            · exact xa e.1
            · exact xb e.1
          have eq : F.degree x = G.degree x.val :=
            degree_induce_of_neighborSet_subset keep
          simpa [d, xa, xb] using eq

    have cut' (w : D) (S : Set D) (hw : w ∈ S) (more : ∃ x ∈ S, x ≠ w)
        (out : ∃ y, y ∉ S) (lr : a ∈ S → a ≠ w → b ∈ S)
        (rl : b ∈ S → b ≠ w → a ∈ S) :
        ∃ x ∈ S, x ≠ w ∧ ∃ y ∉ S, F.Adj x y := by
      let T : Set V :=
        {x | (∃ z : D, z.val = x ∧ z ∈ S) ∨ (x ∉ D ∧ a ∈ S ∧ b ∈ S)}
      have mem (z : D) : z.val ∈ T ↔ z ∈ S := by
        change ((∃ t : D, t.val = z.val ∧ t ∈ S) ∨
          (z.val ∉ D ∧ a ∈ S ∧ b ∈ S)) ↔ z ∈ S
        refine ⟨?_, fun hz => Or.inl ⟨z, rfl, hz⟩⟩
        rintro (⟨t, ht, htS⟩ | ⟨hn, _, _⟩)
        · exact (Subtype.ext ht : t = z) ▸ htS
        · exact (hn z.property).elim
      have add (z : V) (hz : z ∉ D) (ha : a ∈ S) (hb : b ∈ S) : z ∈ T :=
        Or.inr ⟨hz, ha, hb⟩
      obtain ⟨x, hx, hxw⟩ := more
      obtain ⟨y, hy⟩ := out
      obtain ⟨u, hu, huw, v, hv, huv⟩ := cut w.val T ((mem w).mpr hw)
        ⟨x.val, (mem x).mpr hx, fun eq => hxw (Subtype.ext eq)⟩
        ⟨y.val, fun h => hy ((mem y).mp h)⟩
      change (∃ t : D, t.val = u ∧ t ∈ S) ∨ (u ∉ D ∧ a ∈ S ∧ b ∈ S) at hu
      rcases hu with ⟨t, rfl, ht⟩ | ⟨huD, ha, hb⟩
      · have htw : t ≠ w := fun eq => huw (congrArg Subtype.val eq)
        have vD : v ∈ D := by
          by_contra hn
          rcases exits t v hn huv with ⟨eq, _⟩ | ⟨eq, _⟩
          · subst t
            exact hv (add v hn ht (lr ht htw))
          · subst t
            exact hv (add v hn (rl ht htw) ht)
        exact ⟨t, ht, htw, ⟨v, vD⟩, fun h => hv ((mem ⟨v, vD⟩).mpr h), huv⟩
      · exfalso
        by_cases vD : v ∈ D
        · rcases exits ⟨v, vD⟩ u huD huv.symm with ⟨eq, _⟩ | ⟨eq, _⟩
          · exact hv ((mem ⟨v, vD⟩).mpr (eq.symm ▸ ha))
          · exact hv ((mem ⟨v, vD⟩).mpr (eq.symm ▸ hb))
        · exact hv (add v vD ha hb)

    have high' (x : D) : 3 ≤ d x := by
      rw [restore]
      exact high x.val (fun eq => hr (eq ▸ x.property))
    have light' (x y : D) (h : F.Adj x y) : d x ≤ 3 ∨ d y ≤ 3 := by
      rw [restore x, restore y]
      exact light x.val y.val h
    have covered' (x : D) (xa : x ≠ a) (xb : x ≠ b) :
        ∃ y, F.Adj x y ∧ d y = 3 := by
      obtain ⟨y, hxy, hy⟩ := covered x.val (fun eq => hr (eq ▸ x.property))
      have yD : y ∈ D := by
        by_contra hn
        rcases exits x y hn hxy with h | h
        · exact xa h.1
        · exact xb h.1
      exact ⟨⟨y, yD⟩, hxy, (restore ⟨y, yD⟩).trans hy⟩
    let incl : F →g G := ⟨Subtype.val, fun h => h⟩
    have injective : Function.Injective incl := Subtype.val_injective
    have avoid (k : ℕ) (v : D) (c : F.Walk v v) (hk : 2 ≤ k) (hc : c.IsCycle) :
        c.length ≠ 2 ^ k := by
      intro len
      exact noCycle ⟨k, v.val, c.map incl, hk, hc.map injective,
        by simpa only [Walk.length_map] using len⟩
    have find : ∃ (k : ℕ) (p : F.Walk b a), 2 ≤ k ∧ p.IsPath ∧ P p.length k := by
      rcases offset with ⟨noCommon, da, db, fits⟩ | fits
      · obtain ⟨k, p, hk, hp, len⟩ :=
          @h1 D F finiteD adjD eqD a b ab nonadj noCommon
            ((restore a).trans da) ((restore b).trans db) high' cut' light' covered' avoid
        exact ⟨k, p, hk, hp, fits _ _ len⟩
      · obtain ⟨k, p, hk, hp, len⟩ :=
          @h2 D F finiteD adjD eqD a b ab nonadj high' cut' light' covered' avoid
        exact ⟨k, p, hk, hp, fits _ _ len⟩
    obtain ⟨k, p, hk, hp, len⟩ := find
    refine ⟨k, p.map incl, hk, hp.map injective, ?_, ?_⟩
    · intro x hx
      rw [Walk.support_map] at hx
      obtain ⟨z, _, hz⟩ := List.mem_map.mp hx
      exact hz ▸ z.property
    · simpa only [Walk.length_map] using len

  have rootCard : (G.neighborFinset r).card = 2 := by
    rw [card_neighborFinset_eq_degree, dr]
  obtain ⟨u, v, uv, rootPair⟩ := Finset.card_eq_two.mp rootCard
  have atRoot (x : V) : G.Adj r x ↔ x = u ∨ x = v := by
    rw [← G.mem_neighborFinset r x, rootPair]
    simp
  have ru := (atRoot u).mpr (Or.inl rfl)
  have rv := (atRoot v).mpr (Or.inr rfl)
  have du := rootCubic u ru
  have dv := rootCubic v rv

  by_cases edge : G.Adj u v
  · have third (x y : V) (xr : G.Adj x r) (xy : G.Adj x y)
        (dx : G.degree x = 3) (yr : y ≠ r) :
        ∃ z, G.Adj x z ∧ z ≠ r ∧ z ≠ y ∧
          ∀ w, G.Adj x w → w = r ∨ w = y ∨ w = z := by
      have rm := (G.mem_neighborFinset x r).mpr xr
      have two : 1 < ((G.neighborFinset x).erase r).card := by
        rw [Finset.card_erase_of_mem rm, card_neighborFinset_eq_degree, dx] <;> decide
      obtain ⟨z, hz, zy⟩ := Finset.exists_mem_ne two y
      obtain ⟨zr, zm⟩ := Finset.mem_erase.mp hz
      have nr : r ∉ ({y, z} : Finset V) := by simp [yr.symm, zr.symm]
      have eq : G.neighborFinset x = {r, y, z} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · simp [Finset.insert_subset_iff, rm, (G.mem_neighborFinset x y).mpr xy, zm]
        · rw [card_neighborFinset_eq_degree, dx, Finset.card_insert_of_notMem nr,
            Finset.card_pair zy.symm] <;> decide
      refine ⟨z, (G.mem_neighborFinset x z).mp zm, zr, zy, ?_⟩
      intro w hw
      have hm := (G.mem_neighborFinset x w).mpr hw
      rw [eq] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

    obtain ⟨a₀, ua, ar, av, onlyU⟩ := third u v ru.symm edge du rv.ne.symm
    obtain ⟨b₀, vb, br, bu, onlyV⟩ := third v u rv.symm edge.symm dv ru.ne.symm
    have ab₀ : a₀ ≠ b₀ := by
      intro eq
      exact four r u a₀ v ru ua (eq.symm ▸ vb.symm) rv.symm ar.symm uv
    have nonadj : ¬ G.Adj a₀ b₀ := fun h =>
      four u a₀ b₀ v ua h vb.symm edge.symm bu.symm av
    let D : Set V := {x | x ≠ r ∧ x ≠ u ∧ x ≠ v}
    let a : D := ⟨a₀, ar, ua.ne.symm, av⟩
    let b : D := ⟨b₀, br, bu, vb.ne.symm⟩
    have ab : a ≠ b := fun eq => ab₀ (congrArg Subtype.val eq)
    have rD : r ∉ D := fun h => h.1 rfl
    have uD : u ∉ D := fun h => h.2.1 rfl
    have vD : v ∉ D := fun h => h.2.2 rfl
    have exits (x : D) (y : V) (hy : y ∉ D) (hxy : G.Adj x.val y) :
        (x = a ∧ y = u) ∨ (x = b ∧ y = v) := by
      by_cases yr : y = r
      · subst y
        rcases (atRoot x.val).mp hxy.symm with eq | eq
        · exact (x.property.2.1 eq).elim
        · exact (x.property.2.2 eq).elim
      by_cases yu : y = u
      · subst y
        rcases onlyU x.val hxy.symm with eq | eq | eq
        · exact (x.property.1 eq).elim
        · exact (x.property.2.2 eq).elim
        · exact Or.inl ⟨Subtype.ext eq, rfl⟩
      have yv : y = v := Classical.byContradiction (fun h => hy ⟨yr, yu, h⟩)
      subst y
      rcases onlyV x.val hxy.symm with eq | eq | eq
      · exact (x.property.1 eq).elim
      · exact (x.property.2.1 eq).elim
      · exact Or.inr ⟨Subtype.ext eq, rfl⟩

    obtain ⟨k, p, hk, hp, inside, len⟩ :=
      reduce D a b ab nonadj u v uD vD ua.symm vb.symm rD exits
        (fun n k => n + 3 = 2 ^ k ∨ n + 4 = 2 ^ k) (Or.inr (fun _ _ h => h))
    have uAbsent : u ∉ p.support := fun h => uD (inside u h)
    have vAbsent : v ∉ p.support := fun h => vD (inside v h)
    have rAbsent : r ∉ p.support := fun h => rD (inside r h)
    have tailPath : (Walk.cons vb p).IsPath := hp.cons vAbsent
    rcases len with short | long
    · have fresh : u ∉ (Walk.cons vb p).support := by
        simpa [Walk.support_cons, uv] using uAbsent
      refine close k ua.symm (.cons edge (.cons vb p)) hk (tailPath.cons fresh) ?_
      simp only [Walk.length_cons]
      omega
    · have freshR : r ∉ (Walk.cons vb p).support := by
        simpa [Walk.support_cons, rv.ne] using rAbsent
      have freshU : u ∉ (Walk.cons rv (Walk.cons vb p)).support := by
        simpa [Walk.support_cons, ru.ne.symm, uv] using uAbsent
      have tailPath' : (Walk.cons rv (Walk.cons vb p)).IsPath := tailPath.cons freshR
      refine close k ua.symm (.cons ru.symm (.cons rv (.cons vb p))) hk
        (tailPath'.cons freshU) ?_
      simp only [Walk.length_cons]
      omega

  · let D : Set V := {x | x ≠ r}
    let a : D := ⟨u, ru.ne.symm⟩
    let b : D := ⟨v, rv.ne.symm⟩
    have ab : a ≠ b := fun eq => uv (congrArg Subtype.val eq)
    have rD : r ∉ D := fun h => h rfl
    have exits (x : D) (y : V) (hy : y ∉ D) (hxy : G.Adj x.val y) :
        (x = a ∧ y = r) ∨ (x = b ∧ y = r) := by
      have yr : y = r := Classical.byContradiction (fun h => hy h)
      subst y
      rcases (atRoot x.val).mp hxy.symm with eq | eq
      · exact Or.inl ⟨Subtype.ext eq, rfl⟩
      · exact Or.inr ⟨Subtype.ext eq, rfl⟩
    have noCommon (x : D) : ¬ (G.Adj a.val x.val ∧ G.Adj b.val x.val) := by
      rintro ⟨hx, hy⟩
      exact four r u x.val v ru hx hy.symm rv.symm x.property.symm uv

    obtain ⟨k, p, hk, hp, inside, len⟩ :=
      reduce D a b ab edge r r rD rD ru.symm rv.symm rD exits
        (fun n k => n + 2 = 2 ^ k) (Or.inl ⟨noCommon, du, dv, fun _ _ h => h⟩)
    have fresh : r ∉ p.support := fun h => rD (inside r h)
    refine close k ru.symm (.cons rv p) hk (hp.cons fresh) ?_
    simp only [Walk.length_cons]
    omega

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R2
