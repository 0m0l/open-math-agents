import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3.R1.H1` (`K_7` Fano subsystem)

We are given `K7 ⊆ T = L_3.erase b₁` of `7` pairwise intersecting triples with `Δ_{L_3} ≤ 4`.
Then `K7` forms a Fano plane on `V_F` (`|V_F| = 7`) with zero `L_2`-edges inside `V_F`, and
`Q = univ \ V_F` has size `6`. Every block in `L_3 \ K7` meets `V_F` in at most one point, and
Hall's theorem injects `L_3 \ K7` (`4` to `6` blocks) into `Fin 7` disjoint from `K7`.

We absorb all `L_2`-edges inside `Q` (`E_QQ`) via a constructive `7`-list-edge-coloring avoiding
each block's color, leaving at least `2 + d_in(v) + [v ∈ b₁]` free colors at every `v ∈ Q`.
Selecting `s ∈ Q` minimizing `(d_VF(v), d_3(v))`, an unweighted lex-min schedule assigns
`max(0, 2 - d_VF(v) - [v = s])` cross-edge colors per `v ∈ Q` with load at most `2` per color.
Each color's `≤ 2` vertices match into `V_F \ S_c` (`≥ 3` points, each vertex missing at most `1`),
leaving every tight vertex inside `V_F ∪ {s}`, which induces a star (acyclic) in `G_2'`.
-/

namespace E19H2H3K7

open Finset
open scoped Classical

private lemma deg_eq_12_n4_one (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      (if v ∈ b₁ then 1 else 0) = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := fun a ha b hb hne =>
    Finset.disjoint_left.mpr fun x hxa hxb => by
      have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x; simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun ⟨_, _, hne, _⟩ => hne, fun hne => by
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm; exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc; exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := Finset.disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1; have := (mem_filter.mp (mem_filter.mp h3).1).2; omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    exact ⟨fun ⟨hbL, hvb⟩ => by
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩,
      fun h => by rcases h with ⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩ <;> exact ⟨hbL, hvb⟩⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + (if v ∈ b₁ then 1 else 0) := by
    by_cases hvb₁ : v ∈ b₁
    · rw [if_pos hvb₁]
      have hb₁B3 : b₁ ∈ B3 := mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hvb₁⟩
      rw [← add_sum_erase B3 (fun b => (b.erase v).card) hb₁B3, card_erase_of_mem hvb₁, hb₁4]
      have hrest : ∑ b ∈ B3.erase b₁, (b.erase v).card = 2 * (B3.erase b₁).card := by
        calc _ = ∑ _b ∈ B3.erase b₁, 2 := sum_congr rfl fun b hb => by
              have hne := (mem_erase.mp hb).1
              have hb3m := mem_erase.mp hb |>.2
              have hge := (mem_filter.mp (mem_filter.mp hb3m).1).2
              have hle := hb3 b (mem_filter.mp (mem_filter.mp hb3m).1).1 hne
              rw [card_erase_of_mem (mem_filter.mp hb3m).2]; omega
          _ = 2 * (B3.erase b₁).card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [hrest, card_erase_of_mem hb₁B3]
      have hpos : 1 ≤ B3.card := card_pos.mpr ⟨b₁, hb₁B3⟩
      omega
    · rw [if_neg hvb₁]
      calc _ = ∑ _b ∈ B3, 2 := sum_congr rfl fun b hb => by
            have hne : b ≠ b₁ := fun h => hvb₁ (h ▸ (mem_filter.mp hb).2)
            have hge := (mem_filter.mp (mem_filter.mp hb).1).2
            have hle := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
        _ = 2 * B3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change B2.card + 2 * B3.card + (if v ∈ b₁ then 1 else 0) = 12; omega


/-- Weighted shortest-augmenting-path cut lemma for `(E_1, E_2)` lexicographic minimization. -/
private lemma weighted_shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ) (weight : Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 ≤
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card + weight c
  let HasPath (len : ℕ) : Prop :=
    ∃ (p : Fin (len + 1) → Fin k),
      p 0 = c_hi ∧ load (p ⟨len, Nat.lt_succ_self len⟩) + 2 ≤ load c_hi ∧
      ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
  have hex_path : ∃ len, HasPath len := by
    have hgen : ∀ c, Relation.ReflTransGen step c_hi c →
        ∃ (len : ℕ) (p : Fin (len + 1) → Fin k),
          p 0 = c_hi ∧ p ⟨len, Nat.lt_succ_self len⟩ = c ∧
          ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b d _ hbd ih =>
        obtain ⟨len, p, hp0, hpb, hpstep⟩ := ih
        refine ⟨len + 1, fun j => if h : j.1 ≤ len then p ⟨j.1, Nat.lt_succ_of_le h⟩ else d,
          by simp [hp0], by simp, fun t => ?_⟩
        by_cases ht : t.1 < len
        · have h1 : t.1 ≤ len := Nat.le_of_lt ht
          have h2 : t.1 + 1 ≤ len := ht
          simp only [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          simp only [dif_pos (by omega : t.1 ≤ len), dif_neg (by omega : ¬ (t.1 + 1 ≤ len))]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = b := by rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi := (congrArg p (Fin.ext (by omega))).trans hp0
    rw [hpeq] at hpend; omega
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]; exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']; rw [dif_neg (by have := b.2; dsimp only [len']; omega)]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have h1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hshort_step
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          rw [dif_pos hle]
          have hle_eq : len' = a.1 := by dsimp only [len'] at hle ⊢; omega
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
            (congrArg p (Fin.ext hle_eq)).trans (hab.trans (congrArg p (Fin.ext hbe)))
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hblt : b.1 < len := by have := t.2; have := b.2; omega
            have h1 : p ⟨t.1, by have := a.2; omega⟩ = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ :=
              (congrArg p (Fin.ext hteq)).trans (hab.trans (congrArg p (Fin.ext rfl)))
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hpstep ⟨b.1, hblt⟩
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := fun t => by
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex, hv_inj hex.choose_spec]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      exact disjoint_insert_left.mpr ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  let c_end : Fin k := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun heq => by
    have := hp_inj (hp0.trans heq); have hval := congrArg Fin.val this; change 0 = len at hval; omega
  have hload_a' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
        if c = c_hi then (Finset.univ.filter fun i => c ∈ S i).card - 1
        else if c = c_end then (Finset.univ.filter fun i => c ∈ S i).card + 1
        else (Finset.univ.filter fun i => c ∈ S i).card := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := (congrArg p (Fin.ext hj0)).trans hp0
        rw [if_pos hjeq]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
            (Finset.univ.filter fun i => p j ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval; omega
              · exact ⟨fun heq => h2 (by rw [hv_inj heq]; exact congrArg p (Fin.ext hj0)), h3⟩
            · rintro ⟨hne, hmem⟩
              refine Or.inr ⟨fun heq => hne (congrArg v ?_), hmem⟩
              have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval
              exact Fin.ext (by dsimp only [t0]; omega)
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
      · by_cases hjl : j.1 = len
        · have hjend : p j = c_end := congrArg p (Fin.ext hjl)
          rw [if_neg (hjend ▸ hne_end.symm), if_pos hjend]
          let tL : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v tL) (Finset.univ.filter fun i => p j ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨_, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [tL]; omega))
                · exact Or.inr h3
              · rintro (h1 | h3)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [tL]; omega))
                · right; refine ⟨fun heq => ?_, h3⟩
                  have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; have := t.2; omega
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tL, heq.symm⟩ h) id⟩
          have hnotmem : v tL ∉ Finset.univ.filter fun i => p j ∈ S i := by
            intro hm; have := (mem_filter.mp hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, card_insert_of_notMem hnotmem]
        · have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjl (congrArg Fin.val (hp_inj heq))
          rw [if_neg hne0, if_neg hnel]
          let t_in : Fin len := ⟨j.1 - 1, by have := j.2; omega⟩
          let t_out : Fin len := ⟨j.1, by have := j.2; omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v t_in) ((Finset.univ.filter fun i => p j ∈ S i).erase (v t_out)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨h2, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (by rw [hv_inj heq]), h3⟩
              · rintro (h1 | ⟨h2, h3⟩)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (congrArg v (Fin.ext (by have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; dsimp only [t_out]; omega))), h3⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < (Finset.univ.filter fun i => p j ∈ S i).card := card_pos.mpr ⟨v t_out, hmem_out⟩
          omega
    · push Not at hc
      have hne0 : c ≠ c_hi := fun heq => hc 0 (hp0.trans heq.symm)
      have hnel : c ≠ c_end := fun heq => hc ⟨len, Nat.lt_succ_self len⟩ heq.symm
      rw [if_neg hne0, if_neg hnel]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases h : ∃ t : Fin len, v t = i
      · obtain ⟨t, rfl⟩ := h
        rw [hS'_spec t, mem_insert, mem_erase]
        exact ⟨fun h1 => h1.elim (fun heq => absurd heq.symm (hc _)) fun h2 => h2.2,
          fun h1 => Or.inr ⟨fun heq => hc _ heq.symm, h1⟩⟩
      · dsimp only [S']; rw [dif_neg h]
  have hpos_a_hi : 1 ≤ (Finset.univ.filter fun i => c_hi ∈ S i).card := by
    let t0 : Fin len := ⟨0, hlen_pos⟩
    exact card_pos.mpr ⟨v t0, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload_a' c, if_neg hne1, if_neg hne2]
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_hi, if_pos rfl]; congr 1; omega
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_end, if_neg hne_end.symm, if_pos rfl]; congr 1; omega
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by dsimp only [load]; omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle; omega

/-- Lexicographically minimized weighted schedule: minimizes primary energy `∑ (a(c) + weight c)^2`,
and among primary minimizers minimizes secondary penalty `∑ i, ∑ c ∈ S i, pen i c`. -/
lemma exists_weighted_lex_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ S : Fin m → Finset (Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c_hi c_lo : Fin k,
        ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, ((Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card + weight c) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) ∧
      (∀ S' : Fin m → Finset (Fin k),
        (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
          ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
        ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let E1 := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let E2 := fun S : Fin m → Finset (Fin k) =>
    ∑ i : Fin m, ∑ c ∈ S i, pen i c
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P1 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e
  have hP1 : ∃ e, P1 e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E1 S, S, hS, rfl⟩
  let e1min := Nat.find hP1
  have he1_le : ∀ S', Valid S' → e1min ≤ E1 S' := fun S' hS' => Nat.find_min' hP1 ⟨S', hS', rfl⟩
  let P2 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e1min ∧ E2 S = e
  have hP2 : ∃ e, P2 e := by
    obtain ⟨S, hS, hE1⟩ := Nat.find_spec hP1
    exact ⟨E2 S, S, hS, hE1, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hE1S, hE2S⟩ := Nat.find_spec hP2
  have hmin1 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S ≤ E1 S' := fun S' h1 h2 => by rw [hE1S]; exact he1_le S' ⟨h1, h2⟩
  have hmin2 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S = E1 S' → E2 S ≤ E2 S' := fun S' h1 h2 heq => by
    rw [hE2S]; exact Nat.find_min' hP2 ⟨S', ⟨h1, h2⟩, heq.symm.trans hE1S, rfl⟩
  refine ⟨S, hSc, hSd, fun c_hi c_lo hgap => ?_, hmin2⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)


/-- Generic peeling lemma for proper list-edge-coloring on `Finset (Fin 13)` edges. -/
private lemma peel_list_edge_color
    (E : Finset (Finset (Fin 13))) (L : Finset (Fin 13) → Finset (Fin 7))
    (hpeel : ∀ R ⊆ E, R.Nonempty →
      ∃ e ∈ R, ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card < (L e).card) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ e ∈ E, col e ∈ L e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  suffices h : ∀ n : ℕ, ∀ R : Finset (Finset (Fin 13)), R ⊆ E → R.card = n →
      ∃ col : Finset (Fin 13) → Fin 7,
        (∀ e ∈ R, col e ∈ L e) ∧
        (∀ e₁ ∈ R, ∀ e₂ ∈ R, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) from
    h E.card E (Subset.refl E) rfl
  intro n
  induction n with
  | zero =>
    intro R _ hR0
    have hRe : R = ∅ := card_eq_zero.mp hR0
    exact ⟨fun _ => 0, fun _ h => absurd (hRe ▸ h) (notMem_empty _),
      fun _ h => absurd (hRe ▸ h) (notMem_empty _)⟩
  | succ n ih =>
    intro R hRE hRn
    have hRne : R.Nonempty := card_pos.mp (by omega)
    obtain ⟨e0, he0R, hlt⟩ := hpeel R hRE hRne
    have hR'sub : R.erase e0 ⊆ E := (erase_subset _ _).trans hRE
    have hR'card : (R.erase e0).card = n := by rw [card_erase_of_mem he0R, hRn]; omega
    obtain ⟨col0, hcol0L, hcol0p⟩ := ih (R.erase e0) hR'sub hR'card
    let nbrs := (R.erase e0).filter fun e' => (e0 ∩ e').Nonempty
    let used : Finset (Fin 7) := nbrs.image col0
    have hused_lt : used.card < (L e0).card := card_image_le.trans_lt hlt
    have hex_c : ∃ c ∈ L e0, c ∉ used := by
      by_contra hall; push Not at hall
      have := card_le_card (show L e0 ⊆ used from hall); omega
    obtain ⟨c0, hc0L, hc0u⟩ := hex_c
    refine ⟨fun e => if e = e0 then c0 else col0 e, fun e he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
    · dsimp only
      by_cases heq : e = e0
      · subst heq; rw [if_pos rfl]; exact hc0L
      · rw [if_neg heq]; exact hcol0L e (mem_erase.mpr ⟨heq, he⟩)
    · dsimp only
      by_cases h1e : e₁ = e0
      · subst h1e
        have h2e : e₂ ≠ e₁ := hne.symm
        rw [if_pos rfl, if_neg h2e]
        intro hc; exact hc0u (hc ▸ mem_image_of_mem col0 (mem_filter.mpr ⟨mem_erase.mpr ⟨h2e, h2⟩, hint⟩))
      · by_cases h2e : e₂ = e0
        · subst h2e
          rw [if_neg h1e, if_pos rfl]
          intro hc
          have hint' : (e₂ ∩ e₁).Nonempty := by rwa [inter_comm]
          exact hc0u (hc.symm ▸ mem_image_of_mem col0 (mem_filter.mpr ⟨mem_erase.mpr ⟨h1e, h1⟩, hint'⟩))
        · rw [if_neg h1e, if_neg h2e]
          exact hcol0p e₁ (mem_erase.mpr ⟨h1e, h1⟩) e₂ (mem_erase.mpr ⟨h2e, h2⟩) hne hint

/-- Fano-plane structure of a `7`-clique `K7 ⊆ T` of pairwise intersecting triples with `Δ_{L_3} ≤ 4`. -/
private lemma fano_clique7 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (K7 : Finset (Finset (Fin 13)))
    (hK7sub : K7 ⊆ (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hK7card : K7.card = 7)
    (hK7int : ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let VF := K7.biUnion id
    let Q := univ \ VF
    VF.card = 7 ∧ Q.card = 6 ∧
    (∀ v ∈ VF, (K7.filter fun t => v ∈ t).card = 3) ∧
    (∀ u ∈ VF, ∀ v ∈ VF, u ≠ v → ∃ t ∈ K7, u ∈ t ∧ v ∈ t) ∧
    (∀ e ∈ L, e.card = 2 → ¬ e ⊆ VF) ∧
    (∀ b ∈ L3 \ K7, (b ∩ VF).card ≤ 1) ∧
    (∀ v ∈ VF, ((L3 \ K7).filter fun b => v ∈ b).card ≤ 1) ∧
    (∀ v ∈ VF, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6) := by
  intro L3 VF Q
  have hK7L3 : K7 ⊆ L3 := hK7sub.trans (erase_subset _ _)
  have hK7L : K7 ⊆ L := hK7L3.trans (filter_subset _ _)
  have hK7c3 : ∀ t ∈ K7, t.card = 3 := fun t ht => by
    have hne := (mem_erase.mp (hK7sub ht)).1
    have htL := (mem_filter.mp (hK7L3 ht)).1
    have hge := (mem_filter.mp (hK7L3 ht)).2
    have hle := hb3 t htL hne; omega
  -- First prove every vertex has K7-degree <= 3.
  have hdK7_le3 : ∀ v : Fin 13, (K7.filter fun t => v ∈ t).card ≤ 3 := fun v => by
    have hle4 : (K7.filter fun t => v ∈ t).card ≤ 4 :=
      (card_le_card (filter_subset_filter _ hK7L3)).trans (hd4 v)
    by_contra hgt
    have h4 : (K7.filter fun t => v ∈ t).card = 4 := by omega
    let Kv := K7.filter fun t => v ∈ t
    have hrem : (K7 \ Kv).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset (filter_subset _ _), hK7card, h4]; omega)
    obtain ⟨t0, ht0⟩ := hrem
    have ht0K := (mem_sdiff.mp ht0).1
    have hvnot : v ∉ t0 := fun hv => (mem_sdiff.mp ht0).2 (mem_filter.mpr ⟨ht0K, hv⟩)
    -- Every t ∈ Kv shares a point in t0 (which is ≠ v), and pairwise disjoint across Kv!
    have hdisj : ∀ t₁ ∈ Kv, ∀ t₂ ∈ Kv, t₁ ≠ t₂ → Disjoint (t₁ ∩ t0) (t₂ ∩ t0) := fun t₁ h1 t₂ h2 hne =>
      disjoint_left.mpr fun w hw1 hw2 => by
        have hwne : w ≠ v := fun h => hvnot (h ▸ (mem_inter.mp hw1).2)
        have hsub : ({v, w} : Finset (Fin 13)) ⊆ t₁ ∩ t₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
        have hle := (card_le_card hsub).trans
          (hlin t₁ (hK7L (mem_filter.mp h1).1) t₂ (hK7L (mem_filter.mp h2).1) hne)
        rw [card_pair hwne.symm] at hle; omega
    have hsum : 4 ≤ (Kv.biUnion fun t => t ∩ t0).card := by
      rw [card_biUnion (fun a ha b hb hne => hdisj a ha b hb hne)]
      calc 4 = ∑ _t ∈ Kv, 1 := by rw [sum_const, smul_eq_mul, mul_one, h4]
        _ ≤ ∑ t ∈ Kv, (t ∩ t0).card := sum_le_sum fun t ht =>
            card_pos.mpr (hK7int t (mem_filter.mp ht).1 t0 ht0K)
    have hsub_t0 : (Kv.biUnion fun t => t ∩ t0) ⊆ t0 := biUnion_subset.mpr fun _ _ => inter_subset_right
    have hle3 : (Kv.biUnion fun t => t ∩ t0).card ≤ 3 := (card_le_card hsub_t0).trans (by rw [hK7c3 t0 ht0K])
    omega
  -- Every v ∈ VF has K7-degree = 3!
  have hdK7_eq3 : ∀ v ∈ VF, (K7.filter fun t => v ∈ t).card = 3 := fun v hv => by
    obtain ⟨t0, ht0K, hvt0⟩ := mem_biUnion.mp hv
    have hcov_other : K7.erase t0 ⊆ t0.biUnion fun u => (K7.erase t0).filter fun t => u ∈ t := fun t ht => by
      obtain ⟨w, hw⟩ := hK7int t0 ht0K t (mem_of_mem_erase ht)
      exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).1, mem_filter.mpr ⟨ht, (mem_inter.mp hw).2⟩⟩
    have h6 : 6 ≤ ∑ u ∈ t0, ((K7.erase t0).filter fun t => u ∈ t).card := by
      calc 6 = (K7.erase t0).card := by rw [card_erase_of_mem ht0K, hK7card]
        _ ≤ (t0.biUnion fun u => (K7.erase t0).filter fun t => u ∈ t).card := card_le_card hcov_other
        _ ≤ _ := card_biUnion_le
    have hle2 : ∀ u ∈ t0, ((K7.erase t0).filter fun t => u ∈ t).card ≤ 2 := fun u hu => by
      have heq : ((K7.erase t0).filter fun t => u ∈ t) = (K7.filter fun t => u ∈ t).erase t0 := by
        ext t; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht0K, hu⟩)]
      have := hdK7_le3 u; omega
    have hsum_le6 : ∑ u ∈ t0, ((K7.erase t0).filter fun t => u ∈ t).card ≤ 6 := by
      calc _ ≤ ∑ _u ∈ t0, 2 := sum_le_sum hle2
        _ = 6 := by rw [sum_const, smul_eq_mul, hK7c3 t0 ht0K]
    have hv2 : ((K7.erase t0).filter fun t => v ∈ t).card = 2 := by
      have hsp := add_sum_erase t0 (fun u => ((K7.erase t0).filter fun t => u ∈ t).card) hvt0
      have hrest : ∑ u ∈ t0.erase v, ((K7.erase t0).filter fun t => u ∈ t).card ≤ 4 := by
        calc _ ≤ ∑ _u ∈ t0.erase v, 2 := sum_le_sum fun u hu => hle2 u (mem_of_mem_erase hu)
          _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (show v ∈ t0 from hvt0), hK7c3 t0 ht0K]
      have := hle2 v hvt0; omega
    have heq : ((K7.erase t0).filter fun t => v ∈ t) = (K7.filter fun t => v ∈ t).erase t0 := by
      ext t; simp only [mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht0K, hvt0⟩)] at hv2
    have hpos : 1 ≤ (K7.filter fun t => v ∈ t).card := card_pos.mpr ⟨t0, mem_filter.mpr ⟨ht0K, hvt0⟩⟩
    omega
  -- |VF| = 7 by double-counting (v, t).
  have hVF7 : VF.card = 7 := by
    have hdc : ∑ v ∈ VF, (K7.filter fun t => v ∈ t).card = ∑ t ∈ K7, t.card := by
      calc ∑ v ∈ VF, (K7.filter fun t => v ∈ t).card
          = ∑ t ∈ K7, (VF.filter fun v => v ∈ t).card := by simp_rw [card_filter]; exact sum_comm
        _ = ∑ t ∈ K7, t.card := sum_congr rfl fun t ht => by
            congr 1; ext v; simp only [mem_filter, VF, mem_biUnion]
            exact ⟨And.right, fun hv => ⟨⟨t, ht, hv⟩, hv⟩⟩
    have hlhs : ∑ v ∈ VF, (K7.filter fun t => v ∈ t).card = 3 * VF.card := by
      rw [sum_congr rfl hdK7_eq3, sum_const, smul_eq_mul, mul_comm]
    have hrhs : ∑ t ∈ K7, t.card = 21 := by
      rw [sum_congr rfl hK7c3, sum_const, smul_eq_mul, hK7card]
    omega
  have hQ6 : Q.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ VF), card_univ, Fintype.card_fin, hVF7]
  -- Every pair inside VF is covered by a triple of K7!
  have hpair_VF : ∀ u ∈ VF, ∀ v ∈ VF, u ≠ v → ∃ t ∈ K7, u ∈ t ∧ v ∈ t := fun u hu v hv huv => by
    let Ku := K7.filter fun t => u ∈ t
    have hpw : (Ku : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase u) := fun a ha b hb hne =>
      disjoint_left.mpr fun w hwa hwb => by
        have hsub : ({u, w} : Finset (Fin 13)) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩))
        have hle := (card_le_card hsub).trans
          (hlin a (hK7L (mem_filter.mp ha).1) b (hK7L (mem_filter.mp hb).1) hne)
        rw [card_pair (mem_erase.mp hwa).1.symm] at hle; omega
    have hsub_VF : (Ku.biUnion fun t => t.erase u) ⊆ VF.erase u := biUnion_subset.mpr fun t ht =>
      fun w hw => mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_erase.mp hw).2⟩⟩
    have hcard_u : (Ku.biUnion fun t => t.erase u).card = 6 := by
      rw [card_biUnion hpw]
      calc ∑ t ∈ Ku, (t.erase u).card
          = ∑ _t ∈ Ku, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, hK7c3 t (mem_filter.mp ht).1]
        _ = 6 := by rw [sum_const, smul_eq_mul, hdK7_eq3 u hu]
    have heq_u : (Ku.biUnion fun t => t.erase u) = VF.erase u :=
      eq_of_subset_of_card_le hsub_VF (by rw [card_erase_of_mem hu, hVF7, hcard_u])
    have hv_in : v ∈ Ku.biUnion fun t => t.erase u := heq_u.symm ▸ mem_erase.mpr ⟨huv.symm, hv⟩
    obtain ⟨t, htKu, hvt⟩ := mem_biUnion.mp hv_in
    exact ⟨t, (mem_filter.mp htKu).1, (mem_filter.mp htKu).2, (mem_erase.mp hvt).2⟩
  -- Corollaries:
  have hno_L2_VF : ∀ e ∈ L, e.card = 2 → ¬ e ⊆ VF := fun e heL he2 hsub => by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    obtain ⟨t, htK, hut, hvt⟩ := hpair_VF u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _))) huv
    have hne : ({u, v} : Finset (Fin 13)) ≠ t := fun h => by
      have := hK7c3 t htK; rw [← h, card_pair huv] at this; omega
    have hle := (card_le_card (show ({u, v} : Finset (Fin 13)) ⊆ {u, v} ∩ t from
      insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hut⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hvt⟩)))).trans
      (hlin _ heL t (hK7L htK) hne)
    rw [card_pair huv] at hle; omega
  have hb_inter_VF : ∀ b ∈ L3 \ K7, (b ∩ VF).card ≤ 1 := fun b hb => by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (b ∩ VF).card)
    obtain ⟨t, htK, hut, hvt⟩ := hpair_VF u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 huv
    have hne : b ≠ t := fun h => (mem_sdiff.mp hb).2 (h ▸ htK)
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ b ∩ t :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu).1, hut⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hv).1, hvt⟩))
    have hle := (card_le_card hsub).trans (hlin b (mem_filter.mp (mem_sdiff.mp hb).1).1 t (hK7L htK) hne)
    rw [card_pair huv] at hle; omega
  have hd_ext_VF : ∀ v ∈ VF, ((L3 \ K7).filter fun b => v ∈ b).card ≤ 1 := fun v hv => by
    have hdj : Disjoint (K7.filter fun t => v ∈ t) ((L3 \ K7).filter fun b => v ∈ b) :=
      disjoint_filter_filter disjoint_sdiff_self_right
    have hun : (K7.filter fun t => v ∈ t) ∪ ((L3 \ K7).filter fun b => v ∈ b) = L3.filter fun b => v ∈ b := by
      ext b; simp only [mem_union, mem_filter, mem_sdiff]
      exact ⟨fun h => h.elim (fun a => ⟨hK7L3 a.1, a.2⟩) (fun a => ⟨a.1.1, a.2⟩),
        fun ⟨hbL3, hvb⟩ => by by_cases h : b ∈ K7; exact Or.inl ⟨h, hvb⟩; exact Or.inr ⟨⟨hbL3, h⟩, hvb⟩⟩
    have h4 := hd4 v; rw [← hun, card_union_of_disjoint hdj, hdK7_eq3 v hv] at h4; omega
  have hd2_VF : ∀ v ∈ VF, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6 := fun v hv => by
    have h12 := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    have h3 : 3 ≤ (L3.filter fun b => v ∈ b).card := by
      rw [← hdK7_eq3 v hv]; exact card_le_card (filter_subset_filter _ hK7L3)
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * (L3.filter fun b => v ∈ b).card +
      (if v ∈ b₁ then 1 else 0) = 12 at h12
    omega
  exact ⟨hVF7, hQ6, hdK7_eq3, hpair_VF, hno_L2_VF, hb_inter_VF, hd_ext_VF, hd2_VF⟩

/-- Hall injective matching of `L3 \ K7` (size `≤ 6`) into `Fin 7` avoiding `K7` triples. -/
private lemma fano_hall7_coloring (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (K7 : Finset (Finset (Fin 13))) (hK7L3 : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hL3hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hK7card : K7.card = 7)
    (hdK7_eq3 : ∀ v ∈ K7.biUnion id, (K7.filter fun t => v ∈ t).card = 3)
    (hb_inter_VF : ∀ b ∈ (L.filter fun b => 3 ≤ b.card) \ K7, (b ∩ K7.biUnion id).card ≤ 1)
    (hd_ext_VF : ∀ v ∈ K7.biUnion id, (((L.filter fun b => 3 ≤ b.card) \ K7).filter fun b => v ∈ b).card ≤ 1) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∃ (t : Fin 7 → Finset (Fin 13)) (f : ↑(L3 \ K7) → Fin 7),
      Function.Injective t ∧ (univ.image t = K7) ∧
      Function.Injective f ∧ ∀ b : ↑(L3 \ K7), Disjoint b.1 (t (f b)) := by
  intro L3
  let VF := K7.biUnion id
  have hb_inter_VF' : ∀ b ∈ L3 \ K7, (b ∩ VF).card ≤ 1 := hb_inter_VF
  have hd_ext_VF' : ∀ v ∈ VF, ((L3 \ K7).filter fun b => v ∈ b).card ≤ 1 := hd_ext_VF
  have hK7L : K7 ⊆ L := hK7L3.trans (filter_subset _ _)
  have heq_f : Fintype.card ↑K7 = 7 := by rw [Fintype.card_coe, hK7card]
  let eK : Fin 7 ≃ ↑K7 := (Fintype.equivFinOfCardEq heq_f).symm
  let t : Fin 7 → Finset (Fin 13) := fun c => (eK c).1
  have ht_inj : Function.Injective t := fun a b h => eK.injective (Subtype.ext h)
  have ht_im : univ.image t = K7 := by
    ext x; simp only [mem_image, mem_univ, true_and, t]
    exact ⟨fun ⟨c, hc⟩ => hc ▸ (eK c).2, fun hx => ⟨eK.symm ⟨x, hx⟩, by simp⟩⟩
  have hExt_le6 : (L3 \ K7).card ≤ 6 := by
    rw [card_sdiff_of_subset hK7L3, hK7card]; omega
  let avail (b : ↑(L3 \ K7)) : Finset (Fin 7) := univ.filter fun c => Disjoint b.1 (t c)
  have hav_ge4 : ∀ b : ↑(L3 \ K7), 4 ≤ (avail b).card := fun b => by
    let hit := univ.filter fun c : Fin 7 => (b.1 ∩ t c).Nonempty
    have hhit_le3 : hit.card ≤ 3 := by
      by_cases hemp : (b.1 ∩ VF).Nonempty
      · obtain ⟨v, hv⟩ := hemp
        have hv1 : b.1 ∩ VF = {v} := eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => by
          by_contra hne
          have h2 : 2 ≤ (b.1 ∩ VF).card := by
            rw [← card_pair hne]; exact card_le_card (insert_subset hw (singleton_subset_iff.mpr hv))
          have := hb_inter_VF' b.1 b.2; omega⟩
        have hsub : hit.image t ⊆ K7.filter fun x => v ∈ x := fun x hx => by
          obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
          obtain ⟨w, hw⟩ := (mem_filter.mp hc).2
          have hwVF : w ∈ VF := mem_biUnion.mpr ⟨t c, (eK c).2, (mem_inter.mp hw).2⟩
          have hwv : w = v := mem_singleton.mp (hv1 ▸ mem_inter.mpr ⟨(mem_inter.mp hw).1, hwVF⟩)
          exact mem_filter.mpr ⟨(eK c).2, hwv ▸ (mem_inter.mp hw).2⟩
        have hle := (card_le_card hsub).trans (le_of_eq (hdK7_eq3 v (mem_inter.mp hv).2))
        rwa [card_image_of_injective _ ht_inj] at hle
      · rw [not_nonempty_iff_eq_empty] at hemp
        have h0 : hit = ∅ := filter_eq_empty_iff.mpr fun c _ ⟨w, hw⟩ =>
          notMem_empty w (hemp ▸ mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_biUnion.mpr ⟨t c, (eK c).2, (mem_inter.mp hw).2⟩⟩)
        rw [h0, card_empty]; omega
    have hsp : (avail b).card + hit.card = 7 := by
      have hdj : Disjoint (avail b) hit := disjoint_filter.mpr fun c _ hd ⟨w, hw⟩ =>
        disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
      have hun : avail b ∪ hit = univ := by
        ext c; simp only [avail, hit, mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases h : (b.1 ∩ t c).Nonempty; exact Or.inr h
        exact Or.inl (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
      rw [← card_union_of_disjoint hdj, hun, card_univ, Fintype.card_fin]
    omega
  have hpair_ge6 : ∀ b₁ b₂ : ↑(L3 \ K7), b₁ ≠ b₂ → 6 ≤ (avail b₁ ∪ avail b₂).card := fun b₁ b₂ hne => by
    let both := univ.filter fun c : Fin 7 => (b₁.1 ∩ t c).Nonempty ∧ (b₂.1 ∩ t c).Nonempty
    have hboth_le1 : both.card ≤ 1 := by
      by_contra hgt
      obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := one_lt_card.mp (by omega : 1 < both.card)
      obtain ⟨u₁, hu₁⟩ := (mem_filter.mp hc₁).2.1
      obtain ⟨v₁, hv₁⟩ := (mem_filter.mp hc₁).2.2
      obtain ⟨u₂, hu₂⟩ := (mem_filter.mp hc₂).2.1
      obtain ⟨v₂, hv₂⟩ := (mem_filter.mp hc₂).2.2
      have hu1VF : u₁ ∈ VF := mem_biUnion.mpr ⟨t c₁, (eK c₁).2, (mem_inter.mp hu₁).2⟩
      have hu2VF : u₂ ∈ VF := mem_biUnion.mpr ⟨t c₂, (eK c₂).2, (mem_inter.mp hu₂).2⟩
      have hv1VF : v₁ ∈ VF := mem_biUnion.mpr ⟨t c₁, (eK c₁).2, (mem_inter.mp hv₁).2⟩
      have hv2VF : v₂ ∈ VF := mem_biUnion.mpr ⟨t c₂, (eK c₂).2, (mem_inter.mp hv₂).2⟩
      have hu_eq : u₁ = u₂ := by
        by_contra hu_ne
        have h2 : 2 ≤ (b₁.1 ∩ VF).card := by
          rw [← card_pair hu_ne]
          exact card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu₁).1, hu1VF⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu₂).1, hu2VF⟩)))
        have := hb_inter_VF' b₁.1 b₁.2; omega
      have hv_eq : v₁ = v₂ := by
        by_contra hv_ne
        have h2 : 2 ≤ (b₂.1 ∩ VF).card := by
          rw [← card_pair hv_ne]
          exact card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hv₁).1, hv1VF⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hv₂).1, hv2VF⟩)))
        have := hb_inter_VF' b₂.1 b₂.2; omega
      have huv_ne : u₁ ≠ v₁ := fun h => by
        have h2 : 2 ≤ ((L3 \ K7).filter fun b => u₁ ∈ b).card := by
          have hne1 : b₁.1 ≠ b₂.1 := fun heq => hne (Subtype.ext heq)
          rw [← card_pair hne1]
          exact card_le_card (insert_subset (mem_filter.mpr ⟨b₁.2, (mem_inter.mp hu₁).1⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨b₂.2, h ▸ (mem_inter.mp hv₁).1⟩)))
        have := hd_ext_VF' u₁ hu1VF; omega
      have hsub : ({u₁, v₁} : Finset (Fin 13)) ⊆ t c₁ ∩ t c₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu₁).2, hu_eq ▸ (mem_inter.mp hu₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hv₁).2, hv_eq ▸ (mem_inter.mp hv₂).2⟩))
      have hle := (card_le_card hsub).trans (hlin (t c₁) (hK7L (eK c₁).2) (t c₂) (hK7L (eK c₂).2) (fun h => hc12 (ht_inj h)))
      rw [card_pair huv_ne] at hle; omega
    have hsp : (avail b₁ ∪ avail b₂).card + both.card = 7 := by
      have hdj : Disjoint (avail b₁ ∪ avail b₂) both := disjoint_left.mpr fun c h1 h2 => by
        have hb := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h1a | h1b
        · obtain ⟨w, hw⟩ := hb.1; exact disjoint_left.mp (mem_filter.mp h1a).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
        · obtain ⟨w, hw⟩ := hb.2; exact disjoint_left.mp (mem_filter.mp h1b).2 (mem_inter.mp hw).1 (mem_inter.mp hw).2
      have hun : (avail b₁ ∪ avail b₂) ∪ both = univ := by
        ext c; simp only [avail, both, mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases h1 : (b₁.1 ∩ t c).Nonempty
        · by_cases h2 : (b₂.1 ∩ t c).Nonempty
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl (Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h2)))
        · exact Or.inl (Or.inl (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h1)))
      rw [← card_union_of_disjoint hdj, hun, card_univ, Fintype.card_fin]
    omega
  have hhall : ∀ s : Finset ↑(L3 \ K7), s.card ≤ (s.biUnion avail).card := fun s => by
    by_cases h0 : s.card = 0
    · omega
    · by_cases h1 : s.card = 1
      · obtain ⟨b, rfl⟩ := card_eq_one.mp h1
        rw [singleton_biUnion, card_singleton]; have := hav_ge4 b; omega
      · obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := one_lt_card.mp (by omega : 1 < s.card)
        have hsub : avail b₁ ∪ avail b₂ ⊆ s.biUnion avail :=
          union_subset (subset_biUnion_of_mem avail hb₁) (subset_biUnion_of_mem avail hb₂)
        have h6 := (hpair_ge6 b₁ b₂ hne).trans (card_le_card hsub)
        have hle6 : s.card ≤ 6 := (card_le_univ s).trans (by rw [Fintype.card_coe]; exact hExt_le6)
        omega
  obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  exact ⟨t, f, ht_inj, ht_im, hfinj, fun b => (mem_filter.mp (hfav b)).2⟩
/-- Exact `Q`-degree identity: `d_E(u) + d_3(u) + d_in(u) + [u ∈ b₁] = 5` for every `u ∈ Q`. -/
private lemma q_deg_identity (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (K7 : Finset (Finset (Fin 13))) (_hK7L3 : K7 ⊆ L.filter fun b => 3 ≤ b.card)
    (hQ6 : (univ \ K7.biUnion id).card = 6)
    (hb_inter_VF : ∀ b ∈ (L.filter fun b => 3 ≤ b.card) \ K7, (b ∩ K7.biUnion id).card ≤ 1)
    (u : Fin 13) (huQ : u ∈ univ \ K7.biUnion id) :
    let VF := K7.biUnion id
    let Q := univ \ VF
    let Ext := (L.filter fun b => 3 ≤ b.card) \ K7
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    (EQQ.filter fun e => u ∈ e).card +
      (Ext.filter fun b => u ∈ b).card +
      (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
      (if u ∈ b₁ then 1 else 0) = 5 := by
  intro VF Q Ext EQQ
  have hb_inter_VF' : ∀ b ∈ Ext, (b ∩ VF).card ≤ 1 := hb_inter_VF
  let Bu := L.filter fun b => u ∈ b
  have hpw : (Bu : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => (b ∩ Q).erase u) := fun a ha b hb hne =>
    disjoint_left.mpr fun x hxa hxb => by
      have hsub : ({u, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hxa).2).1, (mem_inter.mp (mem_erase.mp hxb).2).1⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcovQ : Bu.biUnion (fun b => (b ∩ Q).erase u) = Q.erase u := by
    ext x; simp only [mem_biUnion, Bu, mem_filter, mem_erase, mem_inter]
    constructor
    · rintro ⟨_, _, hne, _, hxQ⟩; exact ⟨hne, hxQ⟩
    · rintro ⟨hne, hxQ⟩
      obtain ⟨e, heL, hue, hxe⟩ := hcov u x hne.symm
      exact ⟨e, ⟨heL, hue⟩, hne, hxe, hxQ⟩
  have h5 : ∑ b ∈ Bu, ((b ∩ Q).erase u).card = 5 := by
    have hc := congrArg Finset.card hcovQ
    rw [card_biUnion hpw, card_erase_of_mem huQ, hQ6] at hc; exact hc
  have hu_notK7 : ∀ b ∈ K7, u ∉ b := fun b hb hub =>
    (mem_sdiff.mp huQ).2 (mem_biUnion.mpr ⟨b, hb, hub⟩)
  let B2Q := EQQ.filter fun e => u ∈ e
  let B2X := (L.filter fun e => e.card = 2 ∧ ¬ e ⊆ Q).filter fun e => u ∈ e
  let B3 := Ext.filter fun b => u ∈ b
  have hdj12 : Disjoint B2Q B2X := disjoint_left.mpr fun e h1 h2 =>
    (mem_filter.mp (mem_filter.mp h2).1).2.2 (mem_filter.mp (mem_filter.mp h1).1).2.2
  have hdj13 : Disjoint B2Q B3 := disjoint_left.mpr fun b h1 h3 => by
    have := (mem_filter.mp (mem_filter.mp h1).1).2.1
    have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h3).1).1).2; omega
  have hdj23 : Disjoint B2X B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp (mem_filter.mp h2).1).2.1
    have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h3).1).1).2; omega
  have hBu_eq : Bu = B2Q ∪ B2X ∪ B3 := by
    ext b; simp only [Bu, B2Q, B2X, B3, EQQ, Ext, mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hbL, hub⟩
      have h2 := hsize b hbL
      by_cases hc2 : b.card = 2
      · by_cases hsubQ : b ⊆ Q
        · exact Or.inl (Or.inl ⟨⟨hbL, hc2, hsubQ⟩, hub⟩)
        · exact Or.inl (Or.inr ⟨⟨hbL, hc2, hsubQ⟩, hub⟩)
      · exact Or.inr ⟨⟨⟨hbL, by omega⟩, fun hK => hu_notK7 b hK hub⟩, hub⟩
    · rintro ((⟨⟨hbL, _, _⟩, hub⟩ | ⟨⟨hbL, _, _⟩, hub⟩) | ⟨⟨⟨hbL, _⟩, _⟩, hub⟩) <;> exact ⟨hbL, hub⟩
  rw [hBu_eq, sum_union (disjoint_union_left.mpr ⟨hdj13, hdj23⟩), sum_union hdj12] at h5
  have hs1 : ∑ b ∈ B2Q, ((b ∩ Q).erase u).card = B2Q.card := by
    calc _ = ∑ _b ∈ B2Q, 1 := sum_congr rfl fun b hb => by
          have hbQ := (mem_filter.mp (mem_filter.mp hb).1).2.2
          have hb2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
          rw [inter_eq_left.mpr hbQ, card_erase_of_mem (mem_filter.mp hb).2, hb2]
      _ = B2Q.card := by simp
  have hs2 : ∑ b ∈ B2X, ((b ∩ Q).erase u).card = 0 := sum_eq_zero fun b hb => by
    have hb2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
    have hnotQ := (mem_filter.mp (mem_filter.mp hb).1).2.2
    have hub := (mem_filter.mp hb).2
    obtain ⟨w, hw, hwQ⟩ := Finset.not_subset.mp hnotQ
    have hwu : w ≠ u := fun h => hwQ (h ▸ huQ)
    have hbeq : b = {u, w} := (eq_of_subset_of_card_le
      (insert_subset hub (singleton_subset_iff.mpr hw)) (by rw [card_pair hwu.symm, hb2])).symm
    have hem : (b ∩ Q).erase u = ∅ := by
      ext x; simp only [hbeq, mem_erase, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hne, (rfl | rfl), hxQ⟩
      · exact hne rfl
      · exact hwQ hxQ
    rw [hem, card_empty]
  have hs3 : ∑ b ∈ B3, ((b ∩ Q).erase u).card =
      B3.card + (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card + (if u ∈ b₁ then 1 else 0) := by
    have hpt : ∀ b ∈ B3, ((b ∩ Q).erase u).card =
        1 + (if b ⊆ Q then 1 else 0) + (if b = b₁ then 1 else 0) := fun b hb => by
      have hbE := (mem_filter.mp hb).1; have hub := (mem_filter.mp hb).2
      have hbL := (mem_filter.mp (mem_sdiff.mp hbE).1).1
      have hge3 := (mem_filter.mp (mem_sdiff.mp hbE).1).2
      have hinter1 := hb_inter_VF' b hbE
      have hpart : (b ∩ Q).card + (b ∩ VF).card = b.card := by
        have hdj : Disjoint (b ∩ Q) (b ∩ VF) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun : (b ∩ Q) ∪ (b ∩ VF) = b := by
          ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          by_cases hx : x ∈ VF <;> simp [hx]
        rw [← card_union_of_disjoint hdj, hun]
      have hsubQ_iff : b ⊆ Q ↔ (b ∩ VF).card = 0 := by
        rw [card_eq_zero]
        constructor
        · intro hsub; ext x; simp only [mem_inter, notMem_empty, iff_false]
          rintro ⟨hxb, hxVF⟩; exact (mem_sdiff.mp (hsub hxb)).2 hxVF
        · intro h0 x hxb; refine mem_sdiff.mpr ⟨mem_univ x, fun hxVF => ?_⟩
          exact notMem_empty x (h0 ▸ mem_inter.mpr ⟨hxb, hxVF⟩)
      rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huQ⟩)]
      change (b ∩ Q).card - 1 = 1 + (if b ⊆ Q then 1 else 0) + (if b = b₁ then 1 else 0)
      by_cases hbb1 : b = b₁
      · subst hbb1; rw [if_pos rfl]
        by_cases hsq : b ⊆ Q
        · rw [if_pos hsq]; have := hsubQ_iff.mp hsq; omega
        · rw [if_neg hsq]; have : (b ∩ VF).card ≠ 0 := mt hsubQ_iff.mpr hsq; omega
      · rw [if_neg hbb1]
        have hle3 := hb3 b hbL hbb1
        by_cases hsq : b ⊆ Q
        · rw [if_pos hsq]; have := hsubQ_iff.mp hsq; omega
        · rw [if_neg hsq]; have : (b ∩ VF).card ≠ 0 := mt hsubQ_iff.mpr hsq; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hA : ∑ b ∈ B3, (if b ⊆ Q then 1 else 0) = (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card := by
      rw [← card_filter]; congr 1; ext b; simp only [B3, mem_filter]; tauto
    have hB : ∑ b ∈ B3, (if b = b₁ then 1 else 0) = if u ∈ b₁ then 1 else 0 := by
      rw [← card_filter]
      by_cases hub1 : u ∈ b₁
      · rw [if_pos hub1]
        have hb1E : b₁ ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, fun hK => hu_notK7 b₁ hK hub1⟩
        have heq : B3.filter (fun b => b = b₁) = {b₁} := eq_singleton_iff_unique_mem.mpr
          ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hb1E, hub1⟩, rfl⟩, fun b hb => (mem_filter.mp hb).2⟩
        rw [heq, card_singleton]
      · rw [if_neg hub1]
        exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb heq => hub1 (heq ▸ (mem_filter.mp hb).2))
    rw [hA, hB]
  rw [hs1, hs2, hs3] at h5
  change B2Q.card + B3.card + (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card + (if u ∈ b₁ then 1 else 0) = 5
  omega
set_option maxHeartbeats 800000 in
/-- Constructive `7`-list-edge-coloring of `E_QQ` avoiding each block's color in `Ext = L3 \ K7`. -/
private lemma eqq_list_edge_color (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hL3hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (K7 : Finset (Finset (Fin 13)))
    (hK7sub : K7 ⊆ (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hK7card : K7.card = 7)
    (hQ6 : (univ \ K7.biUnion id).card = 6)
    (Ext : Finset (Finset (Fin 13)))
    (hExt : Ext = (L.filter fun b => 3 ≤ b.card) \ K7)
    (hb_inter_VF : ∀ b ∈ Ext, (b ∩ K7.biUnion id).card ≤ 1)
    (f : ↑Ext → Fin 7)
    (hfinj : Function.Injective f) :
    let VF := K7.biUnion id
    let Q := univ \ VF
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ e ∈ EQQ, ∀ b : ↑Ext, (e ∩ b.1).Nonempty → col e ≠ f b) ∧
      (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  intro VF Q EQQ
  have hQ6' : Q.card = 6 := hQ6
  have hb_inter_VF' : ∀ b ∈ Ext, (b ∩ VF).card ≤ 1 := hb_inter_VF
  have hK7L3 : K7 ⊆ L.filter fun b => 3 ≤ b.card := hK7sub.trans (erase_subset _ _)
  have hb₁L3 : b₁ ∈ L.filter fun b => 3 ≤ b.card := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₁notK7 : b₁ ∉ K7 := fun h => (mem_erase.mp (hK7sub h)).1 rfl
  have hb₁Ext : b₁ ∈ Ext := hExt ▸ mem_sdiff.mpr ⟨hb₁L3, hb₁notK7⟩
  let c0 : Fin 7 := f ⟨b₁, hb₁Ext⟩
  let bOf : Fin 7 → Finset (Fin 13) := fun c =>
    if h : ∃ b : ↑Ext, f b = c then h.choose.1 else ∅
  have hbOf_eq : ∀ b : ↑Ext, bOf (f b) = b.1 := fun b => by
    dsimp only [bOf]; rw [dif_pos ⟨b, rfl⟩]
    exact congrArg Subtype.val (hfinj (⟨b, rfl⟩ : ∃ x : ↑Ext, f x = f b).choose_spec)
  have hbOf_disj_iff : ∀ e ∈ EQQ, ∀ c : Fin 7,
      Disjoint e (bOf c) ↔ ∀ b : ↑Ext, (e ∩ b.1).Nonempty → c ≠ f b := fun e _ c => by
    constructor
    · intro hd b hint hcf; subst hcf; rw [hbOf_eq] at hd
      obtain ⟨w, hw⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
    · intro h
      by_cases hex : ∃ b : ↑Ext, f b = c
      · obtain ⟨b, hbc⟩ := hex; subst hbc; rw [hbOf_eq]
        exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp fun hint => h b hint rfl)
      · dsimp only [bOf]; rw [dif_neg hex]; exact disjoint_empty_right _
  -- Degrees on Q:
  let d3 (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b).card
  let dE (u : Fin 13) : ℕ := (EQQ.filter fun e => u ∈ e).card
  let din (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card
  have hqid : ∀ u ∈ Q, dE u + d3 u + din u + (if u ∈ b₁ then 1 else 0) = 5 := fun u huQ => by
    have h := q_deg_identity L hsize hlin hcov b₁ hb₁L hb₁4 hb3 K7 hK7L3 hQ6 (hExt ▸ hb_inter_VF) u huQ
    dsimp only [dE, d3, din]; rw [hExt]; exact h
  have hT_card_le5 : (Ext.erase b₁).card ≤ 5 := by
    rw [card_erase_of_mem hb₁Ext, hExt, card_sdiff_of_subset hK7L3, hK7card]; omega
  -- Size of b₁ ∩ Q is 3 or 4, so |Q \ b₁| ≤ 3.
  have hb1Q_part : (b₁ ∩ Q).card + (b₁ ∩ VF).card = 4 := by
    have hdj : Disjoint (b₁ ∩ Q) (b₁ ∩ VF) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b₁ ∩ Q) ∪ (b₁ ∩ VF) = b₁ := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ VF <;> simp [hx]
    rw [← card_union_of_disjoint hdj, hun, hb₁4]
  have hb1Q_ge3 : 3 ≤ (b₁ ∩ Q).card := by have := hb_inter_VF' b₁ hb₁Ext; omega
  have hQnb1_le3 : (Q \ b₁).card ≤ 3 := by
    have hsd := card_sdiff_add_card_inter Q b₁
    rw [inter_comm, hQ6'] at hsd; omega
  -- No edge in EQQ can have both endpoints in b₁!
  have hno_in_b1 : ∀ e ∈ EQQ, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ (u ∈ b₁ ∧ v ∈ b₁) := fun e he u hu v hv huv ⟨hub, hvb⟩ => by
    have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2.1
    have hne : e ≠ b₁ := fun h => by rw [h, hb₁4] at he2; omega
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ e ∩ b₁ :=
      insert_subset (mem_inter.mpr ⟨hu, hub⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, hvb⟩))
    have hle := (card_le_card hsub).trans (hlin e heL b₁ hb₁L hne)
    rw [card_pair huv] at hle; omega
  -- For any e = {u, v} ∈ EQQ, no block in Ext contains both u and v!
  have hno_shared_Ext : ∀ e ∈ EQQ, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      Disjoint (Ext.filter fun b => u ∈ b) (Ext.filter fun b => v ∈ b) := fun e he u hu v hv huv =>
    disjoint_filter.mpr fun b hbE hub hvb => by
      have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2.1
      have hbL := (mem_filter.mp (mem_sdiff.mp (hExt ▸ hbE)).1).1; have hb3ge := (mem_filter.mp (mem_sdiff.mp (hExt ▸ hbE)).1).2
      have hne : e ≠ b := fun h => by rw [h] at he2; omega
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ e ∩ b :=
        insert_subset (mem_inter.mpr ⟨hu, hub⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, hvb⟩))
      have hle := (card_le_card hsub).trans (hlin e heL b hbL hne)
      rw [card_pair huv] at hle; omega
  -- List7 e = {c : Fin 7 | Disjoint e (bOf c)}, and |List7 {u, v}| = 7 - d3 u - d3 v!
  let List7 (e : Finset (Fin 13)) : Finset (Fin 7) := univ.filter fun c => Disjoint e (bOf c)
  have hList7_card : ∀ e ∈ EQQ, ∀ u v, e = {u, v} → u ≠ v →
      (List7 e).card = 7 - d3 u - d3 v := fun e he u v heuv huv => by
    let hit := univ.filter fun c : Fin 7 => (e ∩ bOf c).Nonempty
    have hsp : (List7 e).card + hit.card = 7 := by
      have hdj : Disjoint (List7 e) hit := disjoint_filter.mpr fun c _ hd ⟨w, hw⟩ =>
        disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
      have hun : List7 e ∪ hit = univ := by
        ext c; simp only [List7, hit, mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases h : (e ∩ bOf c).Nonempty; exact Or.inr h
        exact Or.inl (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
      rw [← card_union_of_disjoint hdj, hun, card_univ, Fintype.card_fin]
    have hhit_eq : hit.card = d3 u + d3 v := by
      have hdj := hno_shared_Ext e he u (heuv ▸ mem_insert_self _ _) v (heuv ▸ mem_insert_of_mem (mem_singleton_self _)) huv
      rw [← card_union_of_disjoint hdj]
      refine card_bij (fun c _ => bOf c)
        (fun c hc => by
          obtain ⟨w, hw⟩ := (mem_filter.mp hc).2
          have hex : ∃ b : ↑Ext, f b = c := by
            by_contra hno; have hwb := (mem_inter.mp hw).2; dsimp only [bOf] at hwb; rw [dif_neg hno] at hwb; exact notMem_empty _ hwb
          obtain ⟨b, rfl⟩ := hex; rw [hbOf_eq] at hw ⊢
          have hwe : w = u ∨ w = v := by simpa [heuv] using (mem_inter.mp hw).1
          rcases hwe with rfl | rfl
          · exact mem_union_left _ (mem_filter.mpr ⟨b.2, (mem_inter.mp hw).2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨b.2, (mem_inter.mp hw).2⟩))
        (fun c₁ h1 c₂ h2 heq => by
          have hex1 : ∃ b : ↑Ext, f b = c₁ := by
            obtain ⟨w, hw⟩ := (mem_filter.mp h1).2; by_contra hno
            have hwb := (mem_inter.mp hw).2; dsimp only [bOf] at hwb; rw [dif_neg hno] at hwb; exact notMem_empty _ hwb
          have hex2 : ∃ b : ↑Ext, f b = c₂ := by
            obtain ⟨w, hw⟩ := (mem_filter.mp h2).2; by_contra hno
            have hwb := (mem_inter.mp hw).2; dsimp only [bOf] at hwb; rw [dif_neg hno] at hwb; exact notMem_empty _ hwb
          obtain ⟨b₁', rfl⟩ := hex1; obtain ⟨b₂', rfl⟩ := hex2
          rw [hbOf_eq, hbOf_eq] at heq; exact congrArg f (Subtype.ext heq))
        (fun b hb => by
          have hbE : b ∈ Ext := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).1
          refine ⟨f ⟨b, hbE⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hbOf_eq ⟨b, hbE⟩⟩
          rw [hbOf_eq]; rcases mem_union.mp hb with h | h
          · exact ⟨u, mem_inter.mpr ⟨heuv ▸ mem_insert_self _ _, (mem_filter.mp h).2⟩⟩
          · exact ⟨v, mem_inter.mpr ⟨heuv ▸ mem_insert_of_mem (mem_singleton_self _), (mem_filter.mp h).2⟩⟩)
    omega
  -- Helper: degree of edge e = {u, v} inside R ⊆ EQQ is (R.erase e).filter (u ∈ ·) + (R.erase e).filter (v ∈ ·)
  have hdeg_split : ∀ (R : Finset (Finset (Fin 13))), R ⊆ EQQ →
      ∀ e ∈ R, ∀ u v, e = {u, v} → u ≠ v →
      ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card =
        ((R.erase e).filter fun e' => u ∈ e').card + ((R.erase e).filter fun e' => v ∈ e').card := fun R hR e he u v heuv huv => by
    have hdj : Disjoint ((R.erase e).filter fun e' => u ∈ e') ((R.erase e).filter fun e' => v ∈ e') :=
      disjoint_filter.mpr fun e' he' hu' hv' => by
        have hne := (mem_erase.mp he').1
        have he'2 := (mem_filter.mp (hR (mem_of_mem_erase he'))).2.1
        have heq : e' = {u, v} := (eq_of_subset_of_card_le
          (insert_subset hu' (singleton_subset_iff.mpr hv')) (by rw [card_pair huv, he'2])).symm
        exact hne (heq.trans heuv.symm)
    rw [← card_union_of_disjoint hdj]
    congr 1; ext e'; simp only [mem_filter, mem_union, heuv]
    constructor
    · rintro ⟨he', w, hw⟩
      have hw1 : w = u ∨ w = v := by simpa using (mem_inter.mp hw).1
      rcases hw1 with rfl | rfl
      · exact Or.inl ⟨he', (mem_inter.mp hw).2⟩
      · exact Or.inr ⟨he', (mem_inter.mp hw).2⟩
    · rintro (⟨he', hu'⟩ | ⟨he', hv'⟩)
      · exact ⟨he', u, mem_inter.mpr ⟨mem_insert_self _ _, hu'⟩⟩
      · exact ⟨he', v, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hv'⟩⟩
  let Ein := EQQ.filter fun e => Disjoint e b₁
  let Ecross := EQQ.filter fun e => (e ∩ b₁).Nonempty
  have hEQQ_part : ∀ e ∈ EQQ, e ∈ Ein ∨ e ∈ Ecross := fun e he => by
    by_cases h : (e ∩ b₁).Nonempty
    · exact Or.inr (mem_filter.mpr ⟨he, h⟩)
    · exact Or.inl (mem_filter.mpr ⟨he, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩)
  -- Split into Case A (Ein nonempty) vs Case B (Ein empty)!
  by_cases hEin : Ein.Nonempty
  · -- CASE A: Pick e0 ∈ Ein maximizing dE u + dE v, assign e0 ↦ c0, peel EQQ.erase e0!
    let escore (e : Finset (Fin 13)) : ℕ := ∑ w ∈ e, dE w
    obtain ⟨e0, he0in, he0max⟩ := exists_max_image Ein escore hEin
    have he0E : e0 ∈ EQQ := (mem_filter.mp he0in).1
    have he0dj : Disjoint e0 b₁ := (mem_filter.mp he0in).2
    have he02 : e0.card = 2 := (mem_filter.mp he0E).2.1
    have he0Q : e0 ⊆ Q := (mem_filter.mp he0E).2.2
    obtain ⟨x0, y0, hxy0, he0eq⟩ := card_eq_two.mp he02
    have hx0Q : x0 ∈ Q := he0Q (he0eq ▸ mem_insert_self _ _)
    have hy0Q : y0 ∈ Q := he0Q (he0eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hx0nb1 : x0 ∉ b₁ := disjoint_left.mp he0dj (he0eq ▸ mem_insert_self _ _)
    have hy0nb1 : y0 ∉ b₁ := disjoint_left.mp he0dj (he0eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hc0_in_L0 : c0 ∈ List7 e0 := mem_filter.mpr ⟨mem_univ _, by rw [hbOf_eq ⟨b₁, hb₁Ext⟩]; exact he0dj⟩
    let L' (e : Finset (Fin 13)) : Finset (Fin 7) :=
      if (e ∩ e0).Nonempty then (List7 e).erase c0 else List7 e
    have hpeelA : ∀ R ⊆ EQQ.erase e0, R.Nonempty →
        ∃ e ∈ R, ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card < (L' e).card := by
      intro R hR hRne; by_contra hstuck; push Not at hstuck
      have hRE : R ⊆ EQQ := hR.trans (erase_subset _ _)
      have he0_notR : e0 ∉ R := fun h => (mem_erase.mp (hR h)).1 rfl
      -- Step 1: Every e ∈ R ∩ Ecross is disjoint from e0!
      have hcross_disj_e0 : ∀ e ∈ R, e ∈ Ecross → Disjoint e e0 := fun e heR hecr => by
        obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have heQ := (mem_filter.mp (hRE heR)).2.2
        have huQ : u ∈ Q := heQ (heuv ▸ mem_insert_self _ _)
        have hvQ : v ∈ Q := heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _))
        have hno := hno_in_b1 e (hRE heR) u (heuv ▸ mem_insert_self _ _) v (heuv ▸ mem_insert_of_mem (mem_singleton_self _)) huv
        -- Orient so a ∈ b₁ and b ∉ b₁
        have hor : ∃ a b, e = {a, b} ∧ a ≠ b ∧ a ∈ b₁ ∧ b ∉ b₁ ∧ a ∈ Q ∧ b ∈ Q := by
          obtain ⟨w, hw⟩ := (mem_filter.mp hecr).2
          have hwe : w = u ∨ w = v := by simpa [heuv] using (mem_inter.mp hw).1
          rcases hwe with hwu | hwv
          · exact ⟨u, v, heuv, huv, hwu ▸ (mem_inter.mp hw).2, fun hv => hno ⟨hwu ▸ (mem_inter.mp hw).2, hv⟩, huQ, hvQ⟩
          · exact ⟨v, u, heuv.trans (pair_comm u v), huv.symm, hwv ▸ (mem_inter.mp hw).2, fun hu => hno ⟨hu, hwv ▸ (mem_inter.mp hw).2⟩, hvQ, huQ⟩
        obtain ⟨a, b, hab_eq, hab_ne, hab1, hbnb1, haQ, hbQ⟩ := hor
        have hc0_notL : c0 ∉ List7 e := fun h => by
          have hd := (mem_filter.mp h).2; rw [hbOf_eq ⟨b₁, hb₁Ext⟩] at hd
          exact disjoint_left.mp hd (hab_eq ▸ mem_insert_self _ _) hab1
        have hL'_eq : (L' e).card = 7 - d3 a - d3 b := by
          dsimp only [L']
          split_ifs
          · rw [erase_eq_of_notMem hc0_notL]; exact hList7_card e (hRE heR) a b hab_eq hab_ne
          · exact hList7_card e (hRE heR) a b hab_eq hab_ne
        have hda := hqid a haQ; rw [if_pos hab1] at hda
        have hdb := hqid b hbQ; rw [if_neg hbnb1] at hdb
        by_contra hndj
        rw [not_disjoint_iff] at hndj
        obtain ⟨w, hwe, hwe0⟩ := hndj
        have hwb : w = b := by
          have : w = a ∨ w = b := by simpa [hab_eq] using hwe
          rcases this with rfl | rfl
          · exact absurd hab1 (disjoint_left.mp he0dj hwe0)
          · rfl
        have hbe0 : b ∈ e0 := hwb ▸ hwe0
        have hdeg_a : ((R.erase e).filter fun e' => a ∈ e').card ≤ dE a - 1 := by
          have hsub : (R.erase e).filter (fun e' => a ∈ e') ⊆ (EQQ.filter fun e' => a ∈ e').erase e := fun e' he' =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he').1).1,
              mem_filter.mpr ⟨hRE (mem_of_mem_erase (mem_filter.mp he').1), (mem_filter.mp he').2⟩⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, hab_eq ▸ mem_insert_self _ _⟩)])
        have hdeg_b : ((R.erase e).filter fun e' => b ∈ e').card ≤ dE b - 2 := by
          have hsub : (R.erase e).filter (fun e' => b ∈ e') ⊆ ((EQQ.filter fun e' => b ∈ e').erase e).erase e0 := fun e' he' =>
            mem_erase.mpr ⟨fun h => he0_notR (h ▸ mem_of_mem_erase (mem_filter.mp he').1),
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he').1).1,
                mem_filter.mpr ⟨hRE (mem_of_mem_erase (mem_filter.mp he').1), (mem_filter.mp he').2⟩⟩⟩
          have he0_ne_e : e0 ≠ e := fun h => he0_notR (h ▸ heR)
          have he_in : e ∈ EQQ.filter fun e' => b ∈ e' := mem_filter.mpr ⟨hRE heR, hab_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
          have he0_in : e0 ∈ (EQQ.filter fun e' => b ∈ e').erase e :=
            mem_erase.mpr ⟨he0_ne_e, mem_filter.mpr ⟨he0E, hbe0⟩⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem he0_in, card_erase_of_mem he_in] at hle
          change ((R.erase e).filter fun e' => b ∈ e').card ≤ dE b - 1 - 1 at hle; omega
        have hda_pos : 1 ≤ dE a := card_pos.mpr ⟨e, mem_filter.mpr ⟨hRE heR, hab_eq ▸ mem_insert_self _ _⟩⟩
        have hdb_ge2 : 2 ≤ dE b := by
          have he0_ne_e : e0 ≠ e := fun h => he0_notR (h ▸ heR)
          rw [← card_pair he0_ne_e]
          exact card_le_card (insert_subset (mem_filter.mpr ⟨he0E, hbe0⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hRE heR, hab_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)))
        have hst := hstuck e heR
        rw [hdeg_split R hRE e heR a b hab_eq hab_ne, hL'_eq] at hst
        omega
      -- Step 2: Every e ∈ R must contain a vertex outside e0 ∪ b₁, i.e., in (Q \ b₁) \ e0 (size ≤ 1)!
      have hrem1 : ((Q \ b₁) \ e0).card ≤ 1 := by
        have he0_sub : e0 ⊆ Q \ b₁ := fun w hw => mem_sdiff.mpr ⟨he0Q hw, disjoint_left.mp he0dj hw⟩
        rw [card_sdiff_of_subset he0_sub, he02]; omega
      have hR_hits_rem : ∀ e ∈ R, ∃ z ∈ (Q \ b₁) \ e0, z ∈ e := fun e heR => by
        obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have heQ := (mem_filter.mp (hRE heR)).2.2
        rcases hEQQ_part e (hRE heR) with hein | hecr
        · have hne0 : e ≠ e0 := fun h => he0_notR (h ▸ heR)
          have hndj : ¬ e ⊆ e0 := fun hsub => hne0 (eq_of_subset_of_card_le hsub (by rw [he02, heuv, card_pair huv]))
          obtain ⟨z, hze, hze0⟩ := Finset.not_subset.mp hndj
          exact ⟨z, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heQ hze, disjoint_left.mp (mem_filter.mp hein).2 hze⟩, hze0⟩, hze⟩
        · obtain ⟨w, hw⟩ := (mem_filter.mp hecr).2
          have hdj0 := hcross_disj_e0 e heR hecr
          have hno := hno_in_b1 e (hRE heR) u (heuv ▸ mem_insert_self _ _) v (heuv ▸ mem_insert_of_mem (mem_singleton_self _)) huv
          have hwe : w = u ∨ w = v := by simpa [heuv] using (mem_inter.mp hw).1
          rcases hwe with rfl | rfl
          · exact ⟨v, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _)),
              fun hv => hno ⟨(mem_inter.mp hw).2, hv⟩⟩,
              disjoint_left.mp hdj0 (heuv ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
              heuv ▸ mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨u, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heQ (heuv ▸ mem_insert_self _ _),
              fun hu => hno ⟨hu, (mem_inter.mp hw).2⟩⟩,
              disjoint_left.mp hdj0 (heuv ▸ mem_insert_self _ _)⟩,
              heuv ▸ mem_insert_self _ _⟩
      obtain ⟨e_any, he_anyR⟩ := hRne
      obtain ⟨z, hz_rem, _⟩ := hR_hits_rem e_any he_anyR
      have hrem_eq : (Q \ b₁) \ e0 = {z} := eq_singleton_iff_unique_mem.mpr ⟨hz_rem, fun w hw => by
        by_contra hne
        have h2 : 2 ≤ ((Q \ b₁) \ e0).card := by
          rw [← card_pair hne]; exact card_le_card (insert_subset hw (singleton_subset_iff.mpr hz_rem))
        omega⟩
      have hzQ : z ∈ Q := (mem_sdiff.mp (mem_sdiff.mp hz_rem).1).1
      have hznb1 : z ∉ b₁ := (mem_sdiff.mp (mem_sdiff.mp hz_rem).1).2
      have hzne0 : z ∉ e0 := (mem_sdiff.mp hz_rem).2
      have hR_star_z : ∀ e ∈ R, z ∈ e := fun e heR => by
        obtain ⟨w, hw, hwe⟩ := hR_hits_rem e heR
        have : w = z := mem_singleton.mp (hrem_eq ▸ hw)
        exact this ▸ hwe
      -- Every edge in R shares z with every other edge in R, so deg_R(e) = R.card - 1!
      have hdeg_R_star : ∀ e ∈ R, ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card = R.card - 1 := fun e heR => by
        have heq : (R.erase e).filter (fun e' => (e ∩ e').Nonempty) = R.erase e :=
          filter_true_of_mem fun e' he' => ⟨z, mem_inter.mpr ⟨hR_star_z e heR, hR_star_z e' (mem_of_mem_erase he')⟩⟩
        rw [heq, card_erase_of_mem heR]
      have hR_le_dEz : R.card ≤ dE z := card_le_card fun e heR => mem_filter.mpr ⟨hRE heR, hR_star_z e heR⟩
      have hdz := hqid z hzQ; rw [if_neg hznb1] at hdz
      -- Partition R into R_in = R ∩ Ein and R_cr = R ∩ Ecross!
      let Rin := R.filter fun e => Disjoint e b₁
      let Rcr := R.filter fun e => (e ∩ b₁).Nonempty
      have hR_card_sp : R.card = Rin.card + Rcr.card := by
        have hdj : Disjoint Rin Rcr := disjoint_filter.mpr fun _ _ hd ⟨w, hw⟩ =>
          disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
        have hun : Rin ∪ Rcr = R := by
          ext e; simp only [Rin, Rcr, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro he; by_cases h : (e ∩ b₁).Nonempty
            · exact Or.inr ⟨he, h⟩
            · exact Or.inl ⟨he, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩
        rw [← hun, card_union_of_disjoint hdj]
      -- Every e ∈ Rin is {w, z} with w ∈ e0, d3 w ≥ 2, 2 ≤ R.card, d3 w + d3 z ≤ 5, and d3 w' + din w' ≤ d3 z + din z!
      have hRin_prop : ∀ e ∈ Rin, ∃ w ∈ e0, e = {w, z} ∧ w ≠ z ∧ 2 ≤ d3 w ∧ 2 ≤ R.card ∧ d3 w + d3 z ≤ 5 ∧
          ∀ w' ∈ e0, w' ≠ w → d3 w' + din w' ≤ d3 z + din z := fun e he => by
        have heR := (mem_filter.mp he).1; have hedj := (mem_filter.mp he).2
        have hze := hR_star_z e heR
        have he2 := (mem_filter.mp (hRE heR)).2.1; have heQ := (mem_filter.mp (hRE heR)).2.2
        have her : (e.erase z).card = 1 := by rw [card_erase_of_mem hze, he2]
        obtain ⟨w, hwe_eq⟩ := card_eq_one.mp her
        have hwm : w ∈ e.erase z := hwe_eq.symm ▸ mem_singleton_self w
        have hwne : w ≠ z := (mem_erase.mp hwm).1; have hwe : w ∈ e := (mem_erase.mp hwm).2
        have hewz : e = {w, z} := (eq_of_subset_of_card_le
          (insert_subset hwe (singleton_subset_iff.mpr hze)) (by rw [card_pair hwne, he2])).symm
        have hw_e0 : w ∈ e0 := by
          by_contra hn
          have hw_rem : w ∈ (Q \ b₁) \ e0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heQ hwe, disjoint_left.mp hedj hwe⟩, hn⟩
          exact hwne (mem_singleton.mp (hrem_eq ▸ hw_rem))
        have hL'_le : (L' e).card = 6 - d3 w - d3 z := by
          dsimp only [L']; rw [if_pos ⟨w, mem_inter.mpr ⟨hwe, hw_e0⟩⟩]
          have hc0_in : c0 ∈ List7 e := mem_filter.mpr ⟨mem_univ _, by rw [hbOf_eq ⟨b₁, hb₁Ext⟩]; exact hedj⟩
          rw [card_erase_of_mem hc0_in, hList7_card e (hRE heR) w z hewz hwne]; omega
        have hst := hstuck e heR
        rw [hdeg_R_star e heR, hL'_le] at hst
        have hRpos : 1 ≤ R.card := card_pos.mpr ⟨e_any, he_anyR⟩
        have hwnb1 : w ∉ b₁ := disjoint_left.mp he0dj hw_e0
        have hdw_eq := hqid w (he0Q hw_e0); rw [if_neg hwnb1] at hdw_eq
        have hTz_disj_Tw : Disjoint ((Ext.erase b₁).filter fun t => z ∈ t) ((Ext.erase b₁).filter fun t => w ∈ t) :=
          disjoint_filter.mpr fun t ht hzt hwt =>
            disjoint_left.mp (hno_shared_Ext e (hRE heR) w (hewz ▸ mem_insert_self _ _) z (hewz ▸ mem_insert_of_mem (mem_singleton_self _)) hwne)
              (mem_filter.mpr ⟨(mem_erase.mp ht).2, hwt⟩) (mem_filter.mpr ⟨(mem_erase.mp ht).2, hzt⟩)
        have hTz_eq' : ((Ext.erase b₁).filter fun t => z ∈ t).card = d3 z := by
          congr 1; ext t; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨_, h⟩, hz⟩ => ⟨h, hz⟩, fun ⟨h, hz⟩ => ⟨⟨fun heq => hznb1 (heq ▸ hz), h⟩, hz⟩⟩
        have hTw_eq' : ((Ext.erase b₁).filter fun t => w ∈ t).card = d3 w := by
          congr 1; ext t; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨_, h⟩, hw⟩ => ⟨h, hw⟩, fun ⟨h, hw⟩ => ⟨⟨fun heq => hwnb1 (heq ▸ hw), h⟩, hw⟩⟩
        have hsum_wz : d3 w + d3 z ≤ 5 := by
          have hle := (card_le_card (union_subset (filter_subset (fun t => z ∈ t) _) (filter_subset (fun t => w ∈ t) _))).trans hT_card_le5
          rw [card_union_of_disjoint hTz_disj_Tw, hTz_eq', hTw_eq'] at hle; omega
        have hd3w_ge2 : 2 ≤ d3 w := by omega
        have hRge2 : 2 ≤ R.card := by omega
        refine ⟨w, hw_e0, hewz, hwne, hd3w_ge2, hRge2, hsum_wz, fun w' hw'e0 hw'ne => ?_⟩
        have he0_ww' : e0 = {w, w'} := (eq_of_subset_of_card_le
          (insert_subset hw_e0 (singleton_subset_iff.mpr hw'e0)) (by rw [card_pair hw'ne.symm, he02])).symm
        have hmax := he0max e (mem_filter.mpr ⟨hRE heR, hedj⟩)
        dsimp only [escore] at hmax
        rw [he0_ww', hewz, sum_pair hw'ne.symm, sum_pair hwne] at hmax
        have hw'Q : w' ∈ Q := he0Q hw'e0
        have hw'nb1 : w' ∉ b₁ := disjoint_left.mp he0dj hw'e0
        have hdw' := hqid w' hw'Q; rw [if_neg hw'nb1] at hdw'
        omega
      -- Every e ∈ Rcr is {u, z} with u ∈ b₁ ∩ Q, d3 u = 3, and uses 2 triples of Ext.erase b₁ not containing z!
      have hRcr_prop : ∀ e ∈ Rcr, ∃ u ∈ b₁ ∩ Q, e = {u, z} ∧ u ≠ z ∧ d3 u = 3 ∧
          d3 z + dE z = 5 ∧ R.card = dE z := fun e he => by
        have heR := (mem_filter.mp he).1; have hehit := (mem_filter.mp he).2
        have hze := hR_star_z e heR
        have he2 := (mem_filter.mp (hRE heR)).2.1; have heQ := (mem_filter.mp (hRE heR)).2.2
        have her : (e.erase z).card = 1 := by rw [card_erase_of_mem hze, he2]
        obtain ⟨u, hue_eq⟩ := card_eq_one.mp her
        have hum : u ∈ e.erase z := hue_eq.symm ▸ mem_singleton_self u
        have hune : u ≠ z := (mem_erase.mp hum).1; have hue : u ∈ e := (mem_erase.mp hum).2
        have heuz : e = {u, z} := (eq_of_subset_of_card_le
          (insert_subset hue (singleton_subset_iff.mpr hze)) (by rw [card_pair hune, he2])).symm
        have hub1 : u ∈ b₁ := by
          obtain ⟨w, hw⟩ := hehit
          have : w = u ∨ w = z := by simpa [heuz] using (mem_inter.mp hw).1
          rcases this with rfl | rfl
          · exact (mem_inter.mp hw).2
          · exact absurd (mem_inter.mp hw).2 hznb1
        have huQ : u ∈ Q := heQ hue
        have hc0_notL : c0 ∉ List7 e := fun h => by
          have hd := (mem_filter.mp h).2; rw [hbOf_eq ⟨b₁, hb₁Ext⟩] at hd
          exact disjoint_left.mp hd hue hub1
        have hL'_eq : (L' e).card = 7 - d3 u - d3 z := by
          dsimp only [L']; split_ifs
          · rw [erase_eq_of_notMem hc0_notL]; exact hList7_card e (hRE heR) u z heuz hune
          · exact hList7_card e (hRE heR) u z heuz hune
        have hdu := hqid u huQ; rw [if_pos hub1] at hdu
        have hdEu_pos : 1 ≤ dE u := card_pos.mpr ⟨e, mem_filter.mpr ⟨hRE heR, hue⟩⟩
        have hst := hstuck e heR
        rw [hdeg_R_star e heR, hL'_eq] at hst
        have hRpos : 1 ≤ R.card := card_pos.mpr ⟨e_any, he_anyR⟩
        exact ⟨u, mem_inter.mpr ⟨hub1, huQ⟩, heuz, hune, by omega, by omega, by omega⟩
      -- Count triples in Ext.erase b₁: 2 * Rcr.card + d3 z ≤ 5!
      let Ucr : Finset (Fin 13) := (b₁ ∩ Q).filter fun u => {u, z} ∈ Rcr
      have hUcr_card : Ucr.card = Rcr.card := by
        refine card_bij (fun u _ => ({u, z} : Finset (Fin 13)))
          (fun u hu => (mem_filter.mp hu).2)
          (fun u₁ h1 u₂ h2 heq => by
            have hu1z : u₁ ≠ z := fun h => hznb1 (h ▸ (mem_inter.mp (mem_filter.mp h1).1).1)
            have h1in : u₁ ∈ ({u₂, z} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp h1in with rfl | h1z
            · rfl
            · exact absurd (mem_singleton.mp h1z) hu1z)
          (fun e he => by
            obtain ⟨u, hu, heuz, _, _, _, _⟩ := hRcr_prop e he
            exact ⟨u, mem_filter.mpr ⟨hu, heuz ▸ he⟩, heuz.symm⟩)
      have h2Rcr_d3z : 2 * Rcr.card + d3 z ≤ 5 := by
        let Tz := (Ext.erase b₁).filter fun t => z ∈ t
        have hTz_card : Tz.card = d3 z := by
          congr 1; ext t; simp only [Tz, mem_filter, mem_erase]
          exact ⟨fun ⟨⟨_, h⟩, hz⟩ => ⟨h, hz⟩, fun ⟨h, hz⟩ => ⟨⟨fun e => hznb1 (e ▸ hz), h⟩, hz⟩⟩
        let Tu (u : Fin 13) := (Ext.erase b₁).filter fun t => u ∈ t
        have hTu_card : ∀ u ∈ Ucr, (Tu u).card = 2 := fun u hu => by
          obtain ⟨u', _, heq, hu'z, hd3u', _, _⟩ := hRcr_prop {u, z} (mem_filter.mp hu).2
          have hu'eq : u' = u := by
            have hu'm : u' ∈ ({u, z} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hu'm with rfl | h
            · rfl
            · exact absurd (mem_singleton.mp h) hu'z
          have hd3u : d3 u = 3 := hu'eq ▸ hd3u'
          have heq_er : Tu u = (Ext.filter fun b => u ∈ b).erase b₁ := by
            ext t; simp only [Tu, mem_filter, mem_erase]; tauto
          rw [heq_er, card_erase_of_mem (mem_filter.mpr ⟨hb₁Ext, (mem_inter.mp (mem_filter.mp hu).1).1⟩)]
          change d3 u - 1 = 2; omega
        have hTu_pw : (Ucr : Set (Fin 13)).PairwiseDisjoint Tu := fun u₁ h1 u₂ h2 hne =>
          disjoint_filter.mpr fun t ht hu1 hu2 => by
            have htne := (mem_erase.mp ht).1
            have htL := (mem_filter.mp (mem_sdiff.mp (hExt ▸ (mem_erase.mp ht).2)).1).1
            have hsub : ({u₁, u₂} : Finset (Fin 13)) ⊆ t ∩ b₁ :=
              insert_subset (mem_inter.mpr ⟨hu1, (mem_inter.mp (mem_filter.mp h1).1).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2, (mem_inter.mp (mem_filter.mp h2).1).1⟩))
            have hle := (card_le_card hsub).trans (hlin t htL b₁ hb₁L htne)
            rw [card_pair hne] at hle; omega
        have hTz_disj : Disjoint Tz (Ucr.biUnion Tu) := disjoint_left.mpr fun t ht1 ht2 => by
          obtain ⟨u, hu, htu⟩ := mem_biUnion.mp ht2
          have hune : u ≠ z := fun h => hznb1 (h ▸ (mem_inter.mp (mem_filter.mp hu).1).1)
          have heR : ({u, z} : Finset (Fin 13)) ∈ EQQ := hRE (mem_filter.mp (mem_filter.mp hu).2).1
          exact disjoint_left.mp (hno_shared_Ext {u, z} heR u (mem_insert_self _ _) z (mem_insert_of_mem (mem_singleton_self _)) hune)
            (mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp htu).1).2, (mem_filter.mp htu).2⟩)
            (mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp ht1).1).2, (mem_filter.mp ht1).2⟩)
        have hsub5 : Tz ∪ Ucr.biUnion Tu ⊆ Ext.erase b₁ :=
          union_subset (filter_subset _ _) (biUnion_subset.mpr fun _ _ => filter_subset _ _)
        have hle5 := (card_le_card hsub5).trans hT_card_le5
        rw [card_union_of_disjoint hTz_disj, hTz_card, card_biUnion hTu_pw, sum_congr rfl hTu_card,
          sum_const, smul_eq_mul, hUcr_card] at hle5; omega
      -- Now split on Rin.card ∈ {0, 1, 2}!
      have hRin_le2 : Rin.card ≤ 2 := by
        have hsub : Rin ⊆ e0.image fun w => ({w, z} : Finset (Fin 13)) := fun e he => by
          obtain ⟨w, hwe0, hewz, _, _, _, _, _⟩ := hRin_prop e he
          exact mem_image.mpr ⟨w, hwe0, hewz.symm⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [he02]))
      by_cases hRin0 : Rin.card = 0
      · -- k_i = 0: Rcr = R is nonempty, so Rcr.card = dE z = 5 - d3 z, giving 10 - d3 z ≤ 5 => d3 z ≥ 5 > 4!
        have hecr : e_any ∈ Rcr := by
          by_contra hncr
          have hein : e_any ∈ Rin := mem_filter.mpr ⟨he_anyR, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp fun h => hncr (mem_filter.mpr ⟨he_anyR, h⟩))⟩
          have : 0 < Rin.card := card_pos.mpr ⟨e_any, hein⟩; omega
        obtain ⟨_, _, _, _, _, hd5, hRdE⟩ := hRcr_prop e_any hecr
        have hd3z_le4 : d3 z ≤ 4 := by
          dsimp only [d3]; rw [hExt]; exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hd4 z)
        omega
      · by_cases hRin1 : Rin.card = 1
        · -- k_i = 1: single edge {w, z} ∈ Rin with d3 w ≥ 2, 2 ≤ R.card => Rcr.card ≥ 1 => d3 z + dE z = 5, R.card = dE z!
          obtain ⟨ew, hew_eq⟩ := card_eq_one.mp hRin1
          have hew : ew ∈ Rin := hew_eq.symm ▸ mem_singleton_self ew
          obtain ⟨w, hwe0, hewz, hwne, hd3w2, hRge2, hsum_wz, _⟩ := hRin_prop ew hew
          obtain ⟨ecr, hecr⟩ := card_pos.mp (by omega : 0 < Rcr.card)
          obtain ⟨_, _, _, _, _, hd5, hRdE⟩ := hRcr_prop ecr hecr
          have hd3z_le4 : d3 z ≤ 4 := by
            dsimp only [d3]; rw [hExt]; exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hd4 z)
          have hTz_disj_Tw : Disjoint ((Ext.erase b₁).filter fun t => z ∈ t) ((Ext.erase b₁).filter fun t => w ∈ t) :=
            disjoint_filter.mpr fun t ht hzt hwt =>
              disjoint_left.mp (hno_shared_Ext ew (hRE (mem_filter.mp hew).1) w (hewz ▸ mem_insert_self _ _) z (hewz ▸ mem_insert_of_mem (mem_singleton_self _)) hwne)
                (mem_filter.mpr ⟨(mem_erase.mp ht).2, hwt⟩) (mem_filter.mpr ⟨(mem_erase.mp ht).2, hzt⟩)
          have hTz_eq : ((Ext.erase b₁).filter fun t => z ∈ t).card = d3 z := by
            congr 1; ext t; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h⟩, hz⟩ => ⟨h, hz⟩, fun ⟨h, hz⟩ => ⟨⟨fun e => hznb1 (e ▸ hz), h⟩, hz⟩⟩
          have hTw_eq : ((Ext.erase b₁).filter fun t => w ∈ t).card = d3 w := by
            have hwnb1 : w ∉ b₁ := disjoint_left.mp he0dj hwe0
            congr 1; ext t; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h⟩, hw⟩ => ⟨h, hw⟩, fun ⟨h, hw⟩ => ⟨⟨fun e => hwnb1 (e ▸ hw), h⟩, hw⟩⟩
          have hsum_zw : d3 z + d3 w ≤ 5 := by omega
          -- Since 2*(4 - d3 z) + d3 z ≤ 5 => d3 z ≥ 3! If d3 z = 4 then d3 w ≤ 1 (contradiction).
          -- If d3 z = 3 then Rcr.card = 1 (one u1 ∈ Ucr with 2 triples avoiding z); all 5 triples are Tz (3) ∪ Tu(u1) (2),
          -- so w's ≥ 2 triples must BOTH lie in Tu(u1), meaning w and u1 share 2 triples — contradicting hlin!
          have hd3z3 : d3 z = 3 := by omega
          have hRcr1 : Rcr.card = 1 := by omega
          obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp (hUcr_card.trans hRcr1)
          have hu1 : u1 ∈ Ucr := hu1_eq.symm ▸ mem_singleton_self u1
          let Tz := (Ext.erase b₁).filter fun t => z ∈ t
          let Tw := (Ext.erase b₁).filter fun t => w ∈ t
          let Tu1 := (Ext.erase b₁).filter fun t => u1 ∈ t
          have hTu1_2 : Tu1.card = 2 := by
            obtain ⟨u', hu'b1, heq, hu'z, hd3u', _, _⟩ := hRcr_prop {u1, z} (mem_filter.mp hu1).2
            have hu'eq : u' = u1 := by
              have hu'm : u' ∈ ({u1, z} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp hu'm with rfl | h
              · rfl
              · exact absurd (mem_singleton.mp h) hu'z
            have heq_er : Tu1 = (Ext.filter fun b => u1 ∈ b).erase b₁ := by
              ext t; simp only [Tu1, mem_filter, mem_erase]; tauto
            rw [heq_er, card_erase_of_mem (mem_filter.mpr ⟨hb₁Ext, (mem_inter.mp (mem_filter.mp hu1).1).1⟩)]
            change d3 u1 - 1 = 2; rw [← hu'eq]; omega
          have hTz_Tu1_dj : Disjoint Tz Tu1 := disjoint_filter.mpr fun t ht hzt hu1t => by
            have hune : u1 ≠ z := fun h => hznb1 (h ▸ (mem_inter.mp (mem_filter.mp hu1).1).1)
            exact disjoint_left.mp (hno_shared_Ext {u1, z} (hRE (mem_filter.mp (mem_filter.mp hu1).2).1)
              u1 (mem_insert_self _ _) z (mem_insert_of_mem (mem_singleton_self _)) hune)
              (mem_filter.mpr ⟨(mem_erase.mp ht).2, hu1t⟩) (mem_filter.mpr ⟨(mem_erase.mp ht).2, hzt⟩)
          have hT5_eq : Tz ∪ Tu1 = Ext.erase b₁ := eq_of_subset_of_card_le
            (union_subset (filter_subset _ _) (filter_subset _ _))
            (by rw [card_union_of_disjoint hTz_Tu1_dj, hTz_eq, hTu1_2, hd3z3]; exact hT_card_le5)
          have hTw_sub : Tw ⊆ Tu1 := fun t ht => by
            have hm : t ∈ Tz ∪ Tu1 := hT5_eq.symm ▸ (mem_filter.mp ht).1
            rcases mem_union.mp hm with htz | htu1
            · exact absurd htz (disjoint_right.mp hTz_disj_Tw ht)
            · exact htu1
          -- So Tw has card ≥ 2 and Tw ⊆ Tu1: pick two distinct triples t1 ≠ t2 in Tw ⊆ Tu1, both contain {u1, w}!
          obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by rw [hTw_eq]; omega : 1 < Tw.card)
          have hu1w : u1 ≠ w := fun h => disjoint_left.mp he0dj hwe0 (h ▸ (mem_inter.mp (mem_filter.mp hu1).1).1)
          have hsub : ({u1, w} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp (hTw_sub ht1)).2, (mem_filter.mp (hTw_sub ht2)).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩))
          have hle := (card_le_card hsub).trans
            (hlin t1 (mem_filter.mp (mem_sdiff.mp (hExt ▸ (mem_erase.mp (mem_filter.mp ht1).1).2)).1).1
                  t2 (mem_filter.mp (mem_sdiff.mp (hExt ▸ (mem_erase.mp (mem_filter.mp ht2).1).2)).1).1 ht12)
          rw [card_pair hu1w] at hle; omega
        · -- k_i = 2: BOTH {x0, z} and {y0, z} are in Rin!
          -- Then d3 x0 ≥ 2, d3 y0 ≥ 2, d3 z ≥ d3 y0 ≥ 2, and x0, y0, z are pairwise non-adjacent in Ext.erase b₁!
          have hRin2 : Rin.card = 2 := by omega
          have hRin_eq : Rin = {{x0, z}, {y0, z}} := eq_of_subset_of_card_le
            (fun e he => by
              obtain ⟨w, hwe0, hewz, _, _, _, _, _⟩ := hRin_prop e he
              have : w = x0 ∨ w = y0 := by simpa [he0eq] using hwe0
              rcases this with rfl | rfl
              · exact hewz ▸ mem_insert_self _ _
              · exact hewz ▸ mem_insert_of_mem (mem_singleton_self _))
            (by
              have hne : ({x0, z} : Finset (Fin 13)) ≠ {y0, z} := fun h => by
                have hx : x0 ∈ ({y0, z} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
                rcases mem_insert.mp hx with rfl | hxz
                · exact hxy0 rfl
                · exact hzne0 (mem_singleton.mp hxz ▸ he0eq ▸ mem_insert_self _ _)
              rw [card_pair hne, hRin2])
          have hxR : ({x0, z} : Finset (Fin 13)) ∈ Rin := hRin_eq.symm ▸ mem_insert_self _ _
          have hyR : ({y0, z} : Finset (Fin 13)) ∈ Rin := hRin_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have hdin_z0 : din z = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht ⟨hzt, htQ⟩ => by
            have htne : t ≠ b₁ := fun h => hznb1 (h ▸ hzt)
            have htL := (mem_filter.mp (mem_sdiff.mp (hExt ▸ ht)).1).1
            have ht3 : t.card = 3 := by have := hb3 t htL htne; have := (mem_filter.mp (mem_sdiff.mp (hExt ▸ ht)).1).2; omega
            have h1 : (t ∩ b₁).card ≤ 1 := hlin t htL b₁ hb₁L htne
            have hsd := card_sdiff_add_card_inter t b₁
            have h2 : 2 ≤ (t \ b₁).card := by omega
            have hsub_rem : (t \ b₁).erase z ⊆ e0 := fun u hu => by
              have huQ : u ∈ Q := htQ (mem_sdiff.mp (mem_of_mem_erase hu)).1
              have hunb1 : u ∉ b₁ := (mem_sdiff.mp (mem_of_mem_erase hu)).2
              by_contra hne0
              have : u ∈ (Q \ b₁) \ e0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨huQ, hunb1⟩, hne0⟩
              exact (mem_erase.mp hu).1 (mem_singleton.mp (hrem_eq ▸ this))
            obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨hzt, hznb1⟩)]; omega : 0 < ((t \ b₁).erase z).card)
            have hut : u ∈ t := (mem_sdiff.mp (mem_of_mem_erase hu)).1
            have hue0 : u ∈ e0 := hsub_rem hu
            have huz : u ≠ z := (mem_erase.mp hu).1
            have : u = x0 ∨ u = y0 := by simpa [he0eq] using hue0
            rcases this with hux | huy
            · exact disjoint_left.mp (hno_shared_Ext {x0, z} (hRE (mem_filter.mp hxR).1) x0 (mem_insert_self _ _) z (mem_insert_of_mem (mem_singleton_self _)) (hux ▸ huz))
                (mem_filter.mpr ⟨ht, hux ▸ hut⟩) (mem_filter.mpr ⟨ht, hzt⟩)
            · exact disjoint_left.mp (hno_shared_Ext {y0, z} (hRE (mem_filter.mp hyR).1) y0 (mem_insert_self _ _) z (mem_insert_of_mem (mem_singleton_self _)) (huy ▸ huz))
                (mem_filter.mpr ⟨ht, huy ▸ hut⟩) (mem_filter.mpr ⟨ht, hzt⟩))
          obtain ⟨w1, hw1e0, hw1eq, _, hd3w1, _, _, hmax1⟩ := hRin_prop {x0, z} hxR
          have hw1x : w1 = x0 := by
            have h1 : w1 ∈ ({x0, z} : Finset (Fin 13)) := hw1eq ▸ mem_insert_self _ _
            rcases mem_insert.mp h1 with rfl | h1z
            · rfl
            · exact absurd (mem_singleton.mp h1z ▸ hw1e0) hzne0
          obtain ⟨w2, hw2e0, hw2eq, _, hd3w2, _, _, _⟩ := hRin_prop {y0, z} hyR
          have hw2y : w2 = y0 := by
            have h2 : w2 ∈ ({y0, z} : Finset (Fin 13)) := hw2eq ▸ mem_insert_self _ _
            rcases mem_insert.mp h2 with rfl | h2z
            · rfl
            · exact absurd (mem_singleton.mp h2z ▸ hw2e0) hzne0
          have hd3x2 : 2 ≤ d3 x0 := hw1x ▸ hd3w1
          have hd3y2 : 2 ≤ d3 y0 := hw2y ▸ hd3w2
          have hd3z2 : 2 ≤ d3 z := by
            have := hmax1 y0 (he0eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hw1x ▸ hxy0.symm)
            omega
          -- Tx, Ty, Tz are pairwise disjoint in Ext.erase b₁!
          let Tx := (Ext.erase b₁).filter fun t => x0 ∈ t
          let Ty := (Ext.erase b₁).filter fun t => y0 ∈ t
          let Tz := (Ext.erase b₁).filter fun t => z ∈ t
          have hTx_eq : Tx.card = d3 x0 := by
            congr 1; ext t; simp only [Tx, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h⟩, hx⟩ => ⟨h, hx⟩, fun ⟨h, hx⟩ => ⟨⟨fun e => hx0nb1 (e ▸ hx), h⟩, hx⟩⟩
          have hTy_eq : Ty.card = d3 y0 := by
            congr 1; ext t; simp only [Ty, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h⟩, hy⟩ => ⟨h, hy⟩, fun ⟨h, hy⟩ => ⟨⟨fun e => hy0nb1 (e ▸ hy), h⟩, hy⟩⟩
          have hTz_eq : Tz.card = d3 z := by
            congr 1; ext t; simp only [Tz, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h⟩, hz⟩ => ⟨h, hz⟩, fun ⟨h, hz⟩ => ⟨⟨fun e => hznb1 (e ▸ hz), h⟩, hz⟩⟩
          have hdj_xy : Disjoint Tx Ty := disjoint_filter.mpr fun t ht hx hy =>
            disjoint_left.mp (hno_shared_Ext e0 he0E x0 (he0eq ▸ mem_insert_self _ _) y0 (he0eq ▸ mem_insert_of_mem (mem_singleton_self _)) hxy0)
              (mem_filter.mpr ⟨(mem_erase.mp ht).2, hx⟩) (mem_filter.mpr ⟨(mem_erase.mp ht).2, hy⟩)
          have hxzn : x0 ≠ z := fun h => hzne0 (h ▸ he0eq ▸ mem_insert_self _ _)
          have hyzn : y0 ≠ z := fun h => hzne0 (h ▸ he0eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hdj_xz : Disjoint Tx Tz := disjoint_filter.mpr fun t ht hx hz =>
            disjoint_left.mp (hno_shared_Ext {x0, z} (hRE (mem_filter.mp hxR).1) x0 (mem_insert_self _ _) z (mem_insert_of_mem (mem_singleton_self _)) hxzn)
              (mem_filter.mpr ⟨(mem_erase.mp ht).2, hx⟩) (mem_filter.mpr ⟨(mem_erase.mp ht).2, hz⟩)
          have hdj_yz : Disjoint Ty Tz := disjoint_filter.mpr fun t ht hy hz =>
            disjoint_left.mp (hno_shared_Ext {y0, z} (hRE (mem_filter.mp hyR).1) y0 (mem_insert_self _ _) z (mem_insert_of_mem (mem_singleton_self _)) hyzn)
              (mem_filter.mpr ⟨(mem_erase.mp ht).2, hy⟩) (mem_filter.mpr ⟨(mem_erase.mp ht).2, hz⟩)
          have hle5 := (card_le_card (union_subset (union_subset (filter_subset (fun t => x0 ∈ t) _) (filter_subset (fun t => y0 ∈ t) _)) (filter_subset (fun t => z ∈ t) _))).trans hT_card_le5
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_xz, hdj_yz⟩), card_union_of_disjoint hdj_xy,
            hTx_eq, hTy_eq, hTz_eq] at hle5; omega
    obtain ⟨col', hcol'L, hcol'p⟩ := peel_list_edge_color (EQQ.erase e0) L' hpeelA
    refine ⟨fun e => if e = e0 then c0 else col' e, fun e he b hint => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
    · dsimp only
      by_cases he0 : e = e0
      · subst he0; rw [if_pos rfl]
        exact (hbOf_disj_iff e he c0).mp (mem_filter.mp hc0_in_L0).2 b hint
      · rw [if_neg he0]
        have hm := hcol'L e (mem_erase.mpr ⟨he0, he⟩)
        have hL7 : col' e ∈ List7 e := by
          dsimp only [L'] at hm; split_ifs at hm
          · exact mem_of_mem_erase hm
          · exact hm
        exact (hbOf_disj_iff e he (col' e)).mp (mem_filter.mp hL7).2 b hint
    · dsimp only
      by_cases h10 : e₁ = e0
      · subst h10; have h20 : e₂ ≠ e₁ := hne.symm
        rw [if_pos rfl, if_neg h20]
        have hm := hcol'L e₂ (mem_erase.mpr ⟨h20, h2⟩)
        dsimp only [L'] at hm; rw [if_pos (by rwa [inter_comm])] at hm
        exact (mem_erase.mp hm).1.symm
      · by_cases h20 : e₂ = e0
        · subst h20; rw [if_neg h10, if_pos rfl]
          have hm := hcol'L e₁ (mem_erase.mpr ⟨h10, h1⟩)
          dsimp only [L'] at hm; rw [if_pos hint] at hm
          exact (mem_erase.mp hm).1
        · rw [if_neg h10, if_neg h20]
          exact hcol'p e₁ (mem_erase.mpr ⟨h10, h1⟩) e₂ (mem_erase.mpr ⟨h20, h2⟩) hne hint
  · -- CASE B: Ein = ∅ (all edges of EQQ are cross-edges between b₁ ∩ Q and Q \ b₁)!
    have hEin_emp : Ein = ∅ := not_nonempty_iff_eq_empty.mp hEin
    have hEQQ_cross : ∀ e ∈ EQQ, e ∈ Ecross := fun e he => by
      rcases hEQQ_part e he with h | h
      · exact absurd (hEin_emp ▸ h) (notMem_empty _)
      · exact h
    by_cases hpeelB : ∀ R ⊆ EQQ, R.Nonempty →
        ∃ e ∈ R, ((R.erase e).filter fun e' => (e ∩ e').Nonempty).card < (List7 e).card
    · obtain ⟨col, hcolL, hcolp⟩ := peel_list_edge_color EQQ List7 hpeelB
      exact ⟨col, fun e he b hint => (hbOf_disj_iff e he (col e)).mp (mem_filter.mp (hcolL e he)).2 b hint, hcolp⟩
    · -- Peeling failed on some nonempty R ⊆ EQQ!
      push Not at hpeelB
      obtain ⟨R, hRE, hRne, hstuck⟩ := hpeelB
      -- Every vertex in V(R) has din = 0 and all its EQQ-edges lie in R!
      let A := b₁ ∩ Q
      let B := Q \ b₁
      let VR := R.biUnion id
      have hVR_prop : ∀ e ∈ R, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
          din u = 0 ∧ din v = 0 ∧ (∀ e' ∈ EQQ, (u ∈ e' ∨ v ∈ e') → e' ∈ R) := fun e heR u hu v hv huv => by
        have he2 := (mem_filter.mp (hRE heR)).2.1; have heQ := (mem_filter.mp (hRE heR)).2.2
        have heuv : e = {u, v} := (eq_of_subset_of_card_le
          (insert_subset hu (singleton_subset_iff.mpr hv)) (by rw [card_pair huv, he2])).symm
        have huQ : u ∈ Q := heQ hu; have hvQ : v ∈ Q := heQ hv
        have hno := hno_in_b1 e (hRE heR) u hu v hv huv
        obtain ⟨w, hw⟩ := (mem_filter.mp (hEQQ_cross e (hRE heR))).2
        have hwe : w = u ∨ w = v := by simpa [heuv] using (mem_inter.mp hw).1
        have hsum_b1 : (if u ∈ b₁ then 1 else 0) + (if v ∈ b₁ then 1 else 0) = 1 := by
          rcases hwe with rfl | rfl
          · rw [if_pos (mem_inter.mp hw).2, if_neg fun hv' => hno ⟨(mem_inter.mp hw).2, hv'⟩]
          · rw [if_pos (mem_inter.mp hw).2, if_neg fun hu' => hno ⟨hu', (mem_inter.mp hw).2⟩]
        have hdu := hqid u huQ; have hdv := hqid v hvQ
        have hsu : (R.erase e).filter (fun e' => u ∈ e') ⊆ (EQQ.filter fun e' => u ∈ e').erase e := fun e' he' =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he').1).1,
            mem_filter.mpr ⟨hRE (mem_of_mem_erase (mem_filter.mp he').1), (mem_filter.mp he').2⟩⟩
        have hsv : (R.erase e).filter (fun e' => v ∈ e') ⊆ (EQQ.filter fun e' => v ∈ e').erase e := fun e' he' =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he').1).1,
            mem_filter.mpr ⟨hRE (mem_of_mem_erase (mem_filter.mp he').1), (mem_filter.mp he').2⟩⟩
        have hcu : ((R.erase e).filter fun e' => u ∈ e').card ≤ dE u - 1 := by
          have h := card_le_card hsu; rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, hu⟩)] at h; exact h
        have hcv : ((R.erase e).filter fun e' => v ∈ e').card ≤ dE v - 1 := by
          have h := card_le_card hsv; rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, hv⟩)] at h; exact h
        have hst := hstuck e heR
        rw [hList7_card e (hRE heR) u v heuv huv, hdeg_split R hRE e heR u v heuv huv] at hst
        have hdu_pos : 1 ≤ dE u := card_pos.mpr ⟨e, mem_filter.mpr ⟨hRE heR, hu⟩⟩
        have hdv_pos : 1 ≤ dE v := card_pos.mpr ⟨e, mem_filter.mpr ⟨hRE heR, hv⟩⟩
        have heq_u : (R.erase e).filter (fun e' => u ∈ e') = (EQQ.filter fun e' => u ∈ e').erase e :=
          eq_of_subset_of_card_le hsu (by rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, hu⟩)]; change dE u - 1 ≤ _; omega)
        have heq_v : (R.erase e).filter (fun e' => v ∈ e') = (EQQ.filter fun e' => v ∈ e').erase e :=
          eq_of_subset_of_card_le hsv (by rw [card_erase_of_mem (mem_filter.mpr ⟨hRE heR, hv⟩)]; change dE v - 1 ≤ _; omega)
        refine ⟨by omega, by omega, fun e' he'E hor => ?_⟩
        by_cases he'e : e' = e
        · exact he'e ▸ heR
        · rcases hor with hu' | hv'
          · exact mem_of_mem_erase (mem_filter.mp (heq_u.symm ▸ mem_erase.mpr ⟨he'e, mem_filter.mpr ⟨he'E, hu'⟩⟩)).1
          · exact mem_of_mem_erase (mem_filter.mp (heq_v.symm ▸ mem_erase.mpr ⟨he'e, mem_filter.mpr ⟨he'E, hv'⟩⟩)).1
      -- First prove |A| = 3 and |B| = 3 (since din u = 0 for some u ∈ A forces b₁ ⊈ Q!).
      obtain ⟨e_st, he_stR⟩ := hRne
      obtain ⟨u_st, v_st, huv_st, heuv_st⟩ := card_eq_two.mp (mem_filter.mp (hRE he_stR)).2.1
      have hst_p := hVR_prop e_st he_stR u_st (heuv_st ▸ mem_insert_self _ _) v_st (heuv_st ▸ mem_insert_of_mem (mem_singleton_self _)) huv_st
      have hb1_notQ : ¬ b₁ ⊆ Q := fun hsub => by
        obtain ⟨w, hw⟩ := (mem_filter.mp (hEQQ_cross e_st (hRE he_stR))).2
        have hwe : w = u_st ∨ w = v_st := by simpa [heuv_st] using (mem_inter.mp hw).1
        have hpos : 1 ≤ din w := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁Ext, (mem_inter.mp hw).2, hsub⟩⟩
        rcases hwe with rfl | rfl <;> omega
      have hA3 : A.card = 3 := by
        have hne0 : (b₁ ∩ VF).card ≠ 0 := fun h0 => hb1_notQ fun x hx =>
          mem_sdiff.mpr ⟨mem_univ x, fun hxVF => notMem_empty x ((card_eq_zero.mp h0) ▸ mem_inter.mpr ⟨hx, hxVF⟩)⟩
        have := hb_inter_VF' b₁ hb₁Ext
        change (b₁ ∩ Q).card = 3; omega
      have hB3 : B.card = 3 := by
        have hsd := card_sdiff_add_card_inter Q b₁
        rw [inter_comm, hQ6'] at hsd; change B.card + A.card = 6 at hsd; omega
      -- Now prove VR = Q (so EVERY vertex of Q has din = 0)!
      have hVR_din0 : ∀ w ∈ VR, din w = 0 := fun w hw => by
        obtain ⟨e, heR, hwe⟩ := mem_biUnion.mp hw
        obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have hp := hVR_prop e heR u (heuv ▸ mem_insert_self _ _) v (heuv ▸ mem_insert_of_mem (mem_singleton_self _)) huv
        have : w = u ∨ w = v := by simpa [heuv] using hwe
        rcases this with rfl | rfl; exact hp.1; exact hp.2.1
      have hVR_closed : ∀ w ∈ VR, ∀ e' ∈ EQQ, w ∈ e' → e' ∈ R := fun w hw e' he' hwe' => by
        obtain ⟨e, heR, hwe⟩ := mem_biUnion.mp hw
        obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have hp := hVR_prop e heR u (heuv ▸ mem_insert_self _ _) v (heuv ▸ mem_insert_of_mem (mem_singleton_self _)) huv
        have : w = u ∨ w = v := by simpa [heuv] using hwe
        rcases this with rfl | rfl
        · exact hp.2.2 e' he' (Or.inl hwe')
        · exact hp.2.2 e' he' (Or.inr hwe')
      let AR := A ∩ VR
      let BR := B ∩ VR
      have hAR_pos : 1 ≤ AR.card := card_pos.mpr (by
        obtain ⟨w, hw⟩ := (mem_filter.mp (hEQQ_cross e_st (hRE he_stR))).2
        exact ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_filter.mp (hRE he_stR)).2.2 (mem_inter.mp hw).1⟩,
          mem_biUnion.mpr ⟨e_st, he_stR, (mem_inter.mp hw).1⟩⟩⟩)
      have hBR_pos : 1 ≤ BR.card := card_pos.mpr (by
        have hno := hno_in_b1 e_st (hRE he_stR) u_st (heuv_st ▸ mem_insert_self _ _) v_st (heuv_st ▸ mem_insert_of_mem (mem_singleton_self _)) huv_st
        obtain ⟨w, hw⟩ := (mem_filter.mp (hEQQ_cross e_st (hRE he_stR))).2
        have hwe : w = u_st ∨ w = v_st := by simpa [heuv_st] using (mem_inter.mp hw).1
        rcases hwe with rfl | rfl
        · exact ⟨v_st, mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (hRE he_stR)).2.2 (heuv_st ▸ mem_insert_of_mem (mem_singleton_self _)),
            fun hv => hno ⟨(mem_inter.mp hw).2, hv⟩⟩, mem_biUnion.mpr ⟨e_st, he_stR, heuv_st ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩
        · exact ⟨u_st, mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (hRE he_stR)).2.2 (heuv_st ▸ mem_insert_self _ _),
            fun hu => hno ⟨hu, (mem_inter.mp hw).2⟩⟩, mem_biUnion.mpr ⟨e_st, he_stR, heuv_st ▸ mem_insert_self _ _⟩⟩⟩)
      -- Every unordered pair {p, q} ⊆ Q not in EQQ, not inside A, and touching VR is covered by a UNIQUE triple t ∈ Ext.erase b₁ with t ∩ Q = {p, q}!
      have hpair_to_tri : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ (p ∈ b₁ ∧ q ∈ b₁) → (p ∈ VR ∨ q ∈ VR) → {p, q} ∉ EQQ →
          ∃ t ∈ Ext.erase b₁, t ∩ Q = {p, q} := fun p hpQ q hqQ hpq hnb1 hVR hnotE => by
        obtain ⟨t, htL, hpt, hqt⟩ := hcov p q hpq
        have ht2 : t.card ≠ 2 := fun h2 => hnotE (by
          have heq : t = {p, q} := (eq_of_subset_of_card_le
            (insert_subset hpt (singleton_subset_iff.mpr hqt)) (by rw [card_pair hpq, h2])).symm
          exact mem_filter.mpr ⟨heq ▸ htL, heq ▸ h2, insert_subset hpQ (singleton_subset_iff.mpr hqQ)⟩)
        have htL3 : t ∈ L.filter fun b => 3 ≤ b.card := mem_filter.mpr ⟨htL, by have := hsize t htL; omega⟩
        have htnotK7 : t ∉ K7 := fun hK => (mem_sdiff.mp hpQ).2 (mem_biUnion.mpr ⟨t, hK, hpt⟩)
        have htExt : t ∈ Ext := hExt ▸ mem_sdiff.mpr ⟨htL3, htnotK7⟩
        have htneb1 : t ≠ b₁ := fun h => hnb1 ⟨h ▸ hpt, h ▸ hqt⟩
        have htnotQ : ¬ t ⊆ Q := fun hsub => by
          rcases hVR with hpV | hqV
          · have hpos : 1 ≤ din p := card_pos.mpr ⟨t, mem_filter.mpr ⟨htExt, hpt, hsub⟩⟩
            have := hVR_din0 p hpV; omega
          · have hpos : 1 ≤ din q := card_pos.mpr ⟨t, mem_filter.mpr ⟨htExt, hqt, hsub⟩⟩
            have := hVR_din0 q hqV; omega
        have ht3 : t.card = 3 := by have := hb3 t htL htneb1; have := (mem_filter.mp htL3).2; omega
        have hpart : (t ∩ Q).card + (t ∩ VF).card = 3 := by
          have hdj : Disjoint (t ∩ Q) (t ∩ VF) := disjoint_left.mpr fun x h1 h2 =>
            (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
          have hun : (t ∩ Q) ∪ (t ∩ VF) = t := by
            ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
            by_cases hx : x ∈ VF <;> simp [hx]
          rw [← card_union_of_disjoint hdj, hun, ht3]
        have hVF1 : (t ∩ VF).card = 1 := by
          have hne0 : (t ∩ VF).card ≠ 0 := fun h0 => htnotQ fun x hx =>
            mem_sdiff.mpr ⟨mem_univ x, fun hxVF => notMem_empty x ((card_eq_zero.mp h0) ▸ mem_inter.mpr ⟨hx, hxVF⟩)⟩
          have := hb_inter_VF' t htExt; omega
        refine ⟨t, mem_erase.mpr ⟨htneb1, htExt⟩, (eq_of_subset_of_card_le
          (insert_subset (mem_inter.mpr ⟨hpt, hpQ⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqt, hqQ⟩)))
          (by rw [card_pair hpq]; omega)).symm⟩
      -- Collect the set Pmiss of pairs in Q that MUST each get a distinct triple in Ext.erase b₁:
      let PBB := (B.powersetCard 2).filter fun s => (s ∩ BR).Nonempty
      let PAB1 := (AR ×ˢ (B \ BR)).image fun xy => ({xy.1, xy.2} : Finset (Fin 13))
      let PAB2 := ((A \ AR) ×ˢ BR).image fun xy => ({xy.1, xy.2} : Finset (Fin 13))
      have hP_to_tri : ∀ s ∈ PBB ∪ PAB1 ∪ PAB2, ∃ t ∈ Ext.erase b₁, t ∩ Q = s := fun s hs => by
        rcases mem_union.mp hs with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · obtain ⟨hsB, hs2⟩ := mem_powersetCard.mp (mem_filter.mp h1).1
            obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hs2
            have hpB : p ∈ B := hsB (mem_insert_self _ _)
            have hqB : q ∈ B := hsB (mem_insert_of_mem (mem_singleton_self _))
            have hVR : p ∈ VR ∨ q ∈ VR := by
              obtain ⟨w, hw⟩ := (mem_filter.mp h1).2
              have : w = p ∨ w = q := by simpa using (mem_inter.mp hw).1
              rcases this with rfl | rfl
              · exact Or.inl (mem_inter.mp (mem_inter.mp hw).2).2
              · exact Or.inr (mem_inter.mp (mem_inter.mp hw).2).2
            have hnotE : ({p, q} : Finset (Fin 13)) ∉ EQQ := fun hE => by
              have hdj : Disjoint ({p, q} : Finset (Fin 13)) b₁ := disjoint_left.mpr fun w hw => by
                rcases mem_insert.mp hw with rfl | h
                · exact (mem_sdiff.mp hpB).2
                · exact (mem_singleton.mp h) ▸ (mem_sdiff.mp hqB).2
              have hmem_in : ({p, q} : Finset (Fin 13)) ∈ Ein := mem_filter.mpr ⟨hE, hdj⟩
              rw [hEin_emp] at hmem_in; exact notMem_empty _ hmem_in
            exact hpair_to_tri p (mem_sdiff.mp hpB).1 q (mem_sdiff.mp hqB).1 hpq (fun h => (mem_sdiff.mp hpB).2 h.1) hVR hnotE
          · obtain ⟨⟨p, q⟩, hpq_m, rfl⟩ := mem_image.mp h2
            have hpAR := (mem_product.mp hpq_m).1; have hqB := (mem_product.mp hpq_m).2
            have hpA := (mem_inter.mp hpAR).1; have hpV := (mem_inter.mp hpAR).2
            have hqB0 := (mem_sdiff.mp hqB).1; have hqnotBR := (mem_sdiff.mp hqB).2
            have hpq : p ≠ q := fun h => (mem_sdiff.mp hqB0).2 (h ▸ (mem_inter.mp hpA).1)
            have hnotE : ({p, q} : Finset (Fin 13)) ∉ EQQ := fun hE => by
              have hR := hVR_closed p hpV {p, q} hE (mem_insert_self _ _)
              exact hqnotBR (mem_inter.mpr ⟨hqB0, mem_biUnion.mpr ⟨{p, q}, hR, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
            exact hpair_to_tri p (mem_inter.mp hpA).2 q (mem_sdiff.mp hqB0).1 hpq (fun h => (mem_sdiff.mp hqB0).2 h.2) (Or.inl hpV) hnotE
        · obtain ⟨⟨p, q⟩, hpq_m, rfl⟩ := mem_image.mp h3
          have hpA := (mem_product.mp hpq_m).1; have hqBR := (mem_product.mp hpq_m).2
          have hpA0 := (mem_sdiff.mp hpA).1; have hpnotAR := (mem_sdiff.mp hpA).2
          have hqB := (mem_inter.mp hqBR).1; have hqV := (mem_inter.mp hqBR).2
          have hpq : p ≠ q := fun h => (mem_sdiff.mp hqB).2 (h ▸ (mem_inter.mp hpA0).1)
          have hnotE : ({p, q} : Finset (Fin 13)) ∉ EQQ := fun hE => by
            have hR := hVR_closed q hqV {p, q} hE (mem_insert_of_mem (mem_singleton_self _))
            exact hpnotAR (mem_inter.mpr ⟨hpA0, mem_biUnion.mpr ⟨{p, q}, hR, mem_insert_self _ _⟩⟩)
          exact hpair_to_tri p (mem_inter.mp hpA0).2 q (mem_sdiff.mp hqB).1 hpq (fun h => (mem_sdiff.mp hqB).2 h.2) (Or.inr hqV) hnotE
      have hP_le5 : (PBB ∪ PAB1 ∪ PAB2).card ≤ 5 := by
        calc (PBB ∪ PAB1 ∪ PAB2).card
            ≤ (Ext.erase b₁).card := by
              refine card_le_card_of_injOn (fun s => if h : s ∈ PBB ∪ PAB1 ∪ PAB2 then (hP_to_tri s h).choose else ∅)
                (fun s hs => by
                  have h' := mem_coe.mp hs; dsimp only; rw [dif_pos h']; exact mem_coe.mpr (hP_to_tri s h').choose_spec.1)
                (fun s₁ h1 s₂ h2 heq => by
                  have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
                  dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
                  have e1 := (hP_to_tri s₁ h1').choose_spec.2
                  have e2 := (hP_to_tri s₂ h2').choose_spec.2
                  rw [← e1, heq, e2])
          _ ≤ 5 := hT_card_le5
      -- Disjointness & sizes of PBB, PAB1, PAB2:
      have hdj_P12 : Disjoint PBB PAB1 := disjoint_left.mpr fun s h1 h2 => by
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp h2
        have hpA := (mem_inter.mp (mem_product.mp hpq).1).1
        have hpB := (mem_powersetCard.mp (mem_filter.mp h1).1).1 (mem_insert_self _ _)
        exact (mem_sdiff.mp hpB).2 (mem_inter.mp hpA).1
      have hdj_P13 : Disjoint PBB PAB2 := disjoint_left.mpr fun s h1 h3 => by
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp h3
        have hpA := (mem_sdiff.mp (mem_product.mp hpq).1).1
        have hpB := (mem_powersetCard.mp (mem_filter.mp h1).1).1 (mem_insert_self _ _)
        exact (mem_sdiff.mp hpB).2 (mem_inter.mp hpA).1
      have hdj_P23 : Disjoint PAB1 PAB2 := disjoint_left.mpr fun s h2 h3 => by
        obtain ⟨⟨p1, q1⟩, hpq1, rfl⟩ := mem_image.mp h2
        obtain ⟨⟨p2, q2⟩, hpq2, heq⟩ := mem_image.mp h3
        have hp2in : p2 ∈ ({p1, q1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hp2in with rfl | h
        · exact (mem_sdiff.mp (mem_product.mp hpq2).1).2 (mem_product.mp hpq1).1
        · have hq1eq := mem_singleton.mp h
          exact (mem_sdiff.mp (mem_sdiff.mp (mem_product.mp hpq1).2).1).2 (hq1eq ▸ (mem_inter.mp (mem_sdiff.mp (mem_product.mp hpq2).1).1).1)
      have hPAB1_card : PAB1.card = AR.card * (3 - BR.card) := by
        rw [card_image_of_injOn (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq => by
          have ha1 := (mem_inter.mp (mem_inter.mp (mem_product.mp (mem_coe.mp h1)).1).1).1
          have hb1 := (mem_sdiff.mp (mem_sdiff.mp (mem_product.mp (mem_coe.mp h1)).2).1).2
          have ha2 := (mem_inter.mp (mem_inter.mp (mem_product.mp (mem_coe.mp h2)).1).1).1
          have hb2 := (mem_sdiff.mp (mem_sdiff.mp (mem_product.mp (mem_coe.mp h2)).2).1).2
          have h1m : a1 ∈ ({a2, b2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          have h2m : b1 ∈ ({a2, b2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          have haeq : a1 = a2 := by rcases mem_insert.mp h1m with rfl | h; rfl; exact absurd (mem_singleton.mp h ▸ ha1) hb2
          have hbeq : b1 = b2 := by rcases mem_insert.mp h2m with h | h; exact absurd (h ▸ ha2) hb1; exact mem_singleton.mp h
          exact Prod.ext haeq hbeq), card_product, card_sdiff_of_subset inter_subset_left, hB3]
      have hPAB2_card : PAB2.card = (3 - AR.card) * BR.card := by
        rw [card_image_of_injOn (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq => by
          have ha1 := (mem_inter.mp (mem_sdiff.mp (mem_product.mp (mem_coe.mp h1)).1).1).1
          have hb1 := (mem_sdiff.mp (mem_inter.mp (mem_product.mp (mem_coe.mp h1)).2).1).2
          have ha2 := (mem_inter.mp (mem_sdiff.mp (mem_product.mp (mem_coe.mp h2)).1).1).1
          have hb2 := (mem_sdiff.mp (mem_inter.mp (mem_product.mp (mem_coe.mp h2)).2).1).2
          have h1m : a1 ∈ ({a2, b2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          have h2m : b1 ∈ ({a2, b2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          have haeq : a1 = a2 := by rcases mem_insert.mp h1m with rfl | h; rfl; exact absurd (mem_singleton.mp h ▸ ha1) hb2
          have hbeq : b1 = b2 := by rcases mem_insert.mp h2m with h | h; exact absurd (h ▸ ha2) hb1; exact mem_singleton.mp h
          exact Prod.ext haeq hbeq), card_product, card_sdiff_of_subset inter_subset_left, hA3]
      have hPBB_ge : (if BR.card = 1 then 2 else 3) ≤ PBB.card := by
        have htot : (B.powersetCard 2).card = 3 := by rw [card_powersetCard, hB3]; decide
        have hcomp : ((B.powersetCard 2).filter fun s => Disjoint s BR).card = ((B \ BR).powersetCard 2).card := by
          congr 1; ext s; simp only [mem_filter, mem_powersetCard, subset_sdiff]
          exact ⟨fun ⟨⟨hsB, hs2⟩, hdj⟩ => ⟨⟨hsB, hdj⟩, hs2⟩, fun ⟨⟨hsB, hdj⟩, hs2⟩ => ⟨⟨hsB, hs2⟩, hdj⟩⟩
        have hsp : PBB.card + ((B.powersetCard 2).filter fun s => Disjoint s BR).card = 3 := by
          have hdj : Disjoint PBB ((B.powersetCard 2).filter fun s => Disjoint s BR) :=
            disjoint_filter.mpr fun _ _ ⟨w, hw⟩ hd => disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
          have hun : PBB ∪ (B.powersetCard 2).filter (fun s => Disjoint s BR) = B.powersetCard 2 := by
            ext s; simp only [PBB, mem_union, mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hs; by_cases h : (s ∩ BR).Nonempty
              · exact Or.inl ⟨hs, h⟩
              · exact Or.inr ⟨hs, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩
          rw [← card_union_of_disjoint hdj, hun, htot]
        rw [hcomp, card_powersetCard, card_sdiff_of_subset inter_subset_left, hB3] at hsp
        have hBR_le3 : BR.card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hB3)
        by_cases h1 : BR.card = 1
        · rw [if_pos h1]; rw [h1] at hsp; norm_num at hsp; omega
        · rw [if_neg h1]
          have hge2 : 2 ≤ BR.card := by omega
          have hsub_le1 : 3 - BR.card ≤ 1 := by omega
          have hc0 : Nat.choose (3 - BR.card) 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hc0] at hsp; omega
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_P13, hdj_P23⟩), card_union_of_disjoint hdj_P12,
        hPAB1_card, hPAB2_card] at hP_le5
      have hAR_le3 : AR.card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hA3)
      have hBR_le3 : BR.card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hB3)
      have hAR3 : AR.card = 3 := by
        clear * - hAR_pos hBR_pos hAR_le3 hBR_le3 hPBB_ge hP_le5
        interval_cases har : AR.card <;> interval_cases hbr : BR.card <;> simp_all <;> omega
      have hBR3 : BR.card = 3 := by
        clear * - hAR3 hBR_pos hBR_le3 hPBB_ge hP_le5
        interval_cases hbr : BR.card <;> simp_all <;> omega
      have hA_sub_VR : A ⊆ VR := by
        have heq : AR = A := eq_of_subset_of_card_le inter_subset_left (by rw [hAR3, hA3])
        exact heq ▸ inter_subset_right
      have hB_sub_VR : B ⊆ VR := by
        have heq : BR = B := eq_of_subset_of_card_le inter_subset_left (by rw [hBR3, hB3])
        exact heq ▸ inter_subset_right
      have hQ_din0 : ∀ w ∈ Q, din w = 0 := fun w hwQ => by
        by_cases hw : w ∈ b₁
        · exact hVR_din0 w (hA_sub_VR (mem_inter.mpr ⟨hw, hwQ⟩))
        · exact hVR_din0 w (hB_sub_VR (mem_sdiff.mpr ⟨hwQ, hw⟩))
      -- Enumerate A = {a0, a1, a2} and B = {x0, x1, x2} via Fin 3!
      have heA : Fintype.card ↑A = 3 := by rw [Fintype.card_coe, hA3]
      have heB : Fintype.card ↑B = 3 := by rw [Fintype.card_coe, hB3]
      let eA : Fin 3 ≃ ↑A := (Fintype.equivFinOfCardEq heA).symm
      let eB : Fin 3 ≃ ↑B := (Fintype.equivFinOfCardEq heB).symm
      let aV (i : Fin 3) : Fin 13 := (eA i).1
      let bV (i : Fin 3) : Fin 13 := (eB i).1
      have haV_inj : Function.Injective aV := fun i j h => eA.injective (Subtype.ext h)
      have hbV_inj : Function.Injective bV := fun i j h => eB.injective (Subtype.ext h)
      -- For each i : Fin 3, the pair B.erase (bV i) is covered by a triple tB i ∈ Ext.erase b₁ with tB i ∩ Q = B.erase (bV i)!
      have htB_ex : ∀ i : Fin 3, ∃ t ∈ Ext.erase b₁, t ∩ Q = B.erase (bV i) := fun i => by
        have her : (B.erase (bV i)).card = 2 := by rw [card_erase_of_mem (eB i).2, hB3]
        obtain ⟨p, q, hpq, hpq_eq⟩ := card_eq_two.mp her
        have hpB : p ∈ B := mem_of_mem_erase (hpq_eq ▸ mem_insert_self _ _)
        have hqB : q ∈ B := mem_of_mem_erase (hpq_eq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hnotE : ({p, q} : Finset (Fin 13)) ∉ EQQ := fun hE => by
          have hdj : Disjoint ({p, q} : Finset (Fin 13)) b₁ := disjoint_left.mpr fun w hw => by
            rcases mem_insert.mp hw with rfl | h
            · exact (mem_sdiff.mp hpB).2
            · exact (mem_singleton.mp h) ▸ (mem_sdiff.mp hqB).2
          exact notMem_empty _ (by rw [← hEin_emp]; exact mem_filter.mpr ⟨hE, hdj⟩)
        obtain ⟨t, ht, htQ⟩ := hpair_to_tri p (mem_sdiff.mp hpB).1 q (mem_sdiff.mp hqB).1 hpq
          (fun h => (mem_sdiff.mp hpB).2 h.1) (Or.inl (hB_sub_VR hpB)) hnotE
        exact ⟨t, ht, htQ.trans hpq_eq.symm⟩
      choose tB htB_mem htB_Q using htB_ex
      have htB_inj : Function.Injective tB := fun i j hij => by
        have heq : B.erase (bV i) = B.erase (bV j) := (htB_Q i).symm.trans (hij ▸ htB_Q j)
        by_contra hne
        have : bV i ∈ B.erase (bV j) := mem_erase.mpr ⟨fun h => hne (hbV_inj h), (eB i).2⟩
        exact (mem_erase.mp (heq ▸ this)).1 rfl
      let cB (i : Fin 3) : Fin 7 := f ⟨tB i, (mem_erase.mp (htB_mem i)).2⟩
      have hcB_inj : Function.Injective cB := fun i j h => htB_inj (congrArg Subtype.val (hfinj h))
      -- Note: for every i, cB i ∈ List7 {aV k, bV i} for ALL k : Fin 3 (since tB i ∩ Q = B.erase (bV i), disjoint from {aV k, bV i}!)
      have hcB_disj_self : ∀ k i : Fin 3, Disjoint ({aV k, bV i} : Finset (Fin 13)) (bOf (cB i)) := fun k i => by
        rw [hbOf_eq ⟨tB i, (mem_erase.mp (htB_mem i)).2⟩]
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hwQ : w ∈ Q := by
          rcases mem_insert.mp hw1 with rfl | h
          · exact (mem_inter.mp (eA k).2).2
          · exact (mem_singleton.mp h) ▸ (mem_sdiff.mp (eB i).2).1
        have hwm : w ∈ B.erase (bV i) := htB_Q i ▸ mem_inter.mpr ⟨hw2, hwQ⟩
        rcases mem_insert.mp hw1 with rfl | h
        · exact (mem_sdiff.mp (mem_of_mem_erase hwm)).2 (mem_inter.mp (eA k).2).1
        · exact (mem_erase.mp hwm).1 (mem_singleton.mp h)
      -- And for i ≠ j: cB i is NOT in List7 {aV k, bV j} (since bV j ∈ B.erase (bV i) = tB i ∩ Q)!
      have hcB_not_other : ∀ i j : Fin 3, i ≠ j → ∀ e : Finset (Fin 13), bV j ∈ e → cB i ∉ List7 e := fun i j hij e hbj hL => by
        have hd := (mem_filter.mp hL).2; rw [hbOf_eq ⟨tB i, (mem_erase.mp (htB_mem i)).2⟩] at hd
        have hbj_t : bV j ∈ tB i := (mem_inter.mp (htB_Q i ▸ mem_erase.mpr ⟨fun h => hij (hbV_inj h).symm, (eB j).2⟩)).1
        exact disjoint_left.mp hd hbj hbj_t
      -- Fixed diagonal edges D = { {aV i, bV i} | i : Fin 3 } ∩ EQQ, colored with cB i!
      have haV_ne_bV : ∀ p q : Fin 3, aV p ≠ bV q := fun p q h =>
        (mem_sdiff.mp (eB q).2).2 (by change bV q ∈ b₁; rw [← h]; exact (mem_inter.mp (eA p).2).1)
      let diagE (i : Fin 3) : Finset (Fin 13) := {aV i, bV i}
      let D : Finset (Finset (Fin 13)) := (univ.image diagE).filter fun e => e ∈ EQQ
      have hdiag_inj : Function.Injective diagE := fun i j heq => by
        have hm : aV i ∈ ({aV j, bV j} : Finset (Fin 13)) := by
          change aV i ∈ diagE j; rw [← heq]; exact mem_insert_self _ _
        rcases mem_insert.mp hm with h | h
        · exact haV_inj h
        · exact absurd (mem_singleton.mp h) (haV_ne_bV i j)
      have hdiag_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (diagE i) (diagE j) := fun i j hij =>
        disjoint_left.mpr fun w h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · rcases mem_insert.mp h2 with h | h
            · exact hij (haV_inj h)
            · exact haV_ne_bV i j (mem_singleton.mp h)
          · have hw : w = bV i := mem_singleton.mp h1'; subst hw
            rcases mem_insert.mp h2 with h | h
            · exact haV_ne_bV j i h.symm
            · exact hij (hbV_inj (mem_singleton.mp h))
      -- Assign remaining list L2 e for e ∈ EQQ \ D:
      -- For e = {aV k, bV j} ∈ EQQ \ D (so k ≠ j!):
      --   if diagE k ∈ D, its color cB k is ALREADY ∉ List7 e (by hcB_not_other k j)!
      --   if diagE j ∈ D, its color cB j is removed from List7 e!
      let L2 (e : Finset (Fin 13)) : Finset (Fin 7) :=
        (List7 e).filter fun c => ∀ i : Fin 3, diagE i ∈ D → (e ∩ diagE i).Nonempty → c ≠ cB i
      have hpeelB2 : ∀ S ⊆ EQQ \ D, S.Nonempty →
          ∃ e ∈ S, ((S.erase e).filter fun e' => (e ∩ e').Nonempty).card < (L2 e).card := by
        intro S hS hSne; by_contra hstS; push Not at hstS
        have hSE : S ⊆ EQQ := hS.trans sdiff_subset
        -- Helper: decompose any e ∈ EQQ \ D as {aV k, bV j} with k ≠ j!
        have hdecomp : ∀ e ∈ EQQ \ D, ∃ k j : Fin 3, k ≠ j ∧ e = {aV k, bV j} := fun e he => by
          have heE := (mem_sdiff.mp he).1; have henotD := (mem_sdiff.mp he).2
          obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp heE).2.1
          have heQ := (mem_filter.mp heE).2.2
          have hno := hno_in_b1 e heE u (heuv ▸ mem_insert_self _ _) v (heuv ▸ mem_insert_of_mem (mem_singleton_self _)) huv
          obtain ⟨w, hw⟩ := (mem_filter.mp (hEQQ_cross e heE)).2
          have hwe : w = u ∨ w = v := by simpa [heuv] using (mem_inter.mp hw).1
          have hor : ∃ a b, a ∈ A ∧ b ∈ B ∧ e = {a, b} := by
            rcases hwe with hwu | hwv
            · exact ⟨u, v, mem_inter.mpr ⟨hwu ▸ (mem_inter.mp hw).2, heQ (heuv ▸ mem_insert_self _ _)⟩,
                mem_sdiff.mpr ⟨heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _)), fun hv => hno ⟨hwu ▸ (mem_inter.mp hw).2, hv⟩⟩, heuv⟩
            · exact ⟨v, u, mem_inter.mpr ⟨hwv ▸ (mem_inter.mp hw).2, heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _))⟩,
                mem_sdiff.mpr ⟨heQ (heuv ▸ mem_insert_self _ _), fun hu => hno ⟨hu, hwv ▸ (mem_inter.mp hw).2⟩⟩, heuv.trans (pair_comm u v)⟩
          obtain ⟨a, b, haA, hbB, hab⟩ := hor
          let k := eA.symm ⟨a, haA⟩; let j := eB.symm ⟨b, hbB⟩
          have hak : aV k = a := by simp [aV, k]
          have hbj : bV j = b := by simp [bV, j]
          refine ⟨k, j, fun hkj => henotD (mem_filter.mpr ⟨mem_image.mpr ⟨k, mem_univ k, ?_⟩, heE⟩), by rw [hak, hbj]; exact hab⟩
          dsimp only [diagE]; rw [hak, hkj, hbj, ← hab]
        -- For every e = {aV k, bV j} ∈ S:
        --   |L2 e| ≥ |List7 e| - (if diagE j ∈ D then 1 else 0),
        --   deg_S(e) ≤ (dE (aV k) - 1 - (if diagE k ∈ D then 1 else 0)) + (dE (bV j) - 1 - (if diagE j ∈ D then 1 else 0)),
        --   and |List7 e| = dE (aV k) + dE (bV j) - 2!
        --   So stuck forces: diagE k ∉ D, AND EVERY EQQ \ D edge incident to aV k or bV j is in S!
        have hS_prop : ∀ k j : Fin 3, k ≠ j → ({aV k, bV j} : Finset (Fin 13)) ∈ S →
            diagE k ∉ D ∧ ∀ e' ∈ EQQ \ D, (aV k ∈ e' ∨ bV j ∈ e') → e' ∈ S := fun k j hkj heS => by
          have heE := hSE heS
          have hne : aV k ≠ bV j := haV_ne_bV k j
          have hda := hqid (aV k) (mem_inter.mp (eA k).2).2
          rw [if_pos (mem_inter.mp (eA k).2).1, hQ_din0 (aV k) (mem_inter.mp (eA k).2).2] at hda
          have hdb := hqid (bV j) (mem_sdiff.mp (eB j).2).1
          rw [if_neg (mem_sdiff.mp (eB j).2).2, hQ_din0 (bV j) (mem_sdiff.mp (eB j).2).1] at hdb
          have hL7 : (List7 {aV k, bV j}).card = 7 - d3 (aV k) - d3 (bV j) :=
            hList7_card {aV k, bV j} heE (aV k) (bV j) rfl hne
          -- L2 {aV k, bV j} = List7 {aV k, bV j} (if diagE j ∉ D) or (List7 _).erase (cB j) (if diagE j ∈ D)!
          have hL2_ge : (List7 {aV k, bV j}).card - (if diagE j ∈ D then 1 else 0) ≤ (L2 {aV k, bV j}).card := by
            have hsub : (if diagE j ∈ D then (List7 {aV k, bV j}).erase (cB j) else List7 {aV k, bV j}) ⊆ L2 {aV k, bV j} := by
              intro c hc
              have hcL : c ∈ List7 {aV k, bV j} := by split_ifs at hc; exact mem_of_mem_erase hc; exact hc
              refine mem_filter.mpr ⟨hcL, fun i hiD hint hcc => ?_⟩
              subst hcc
              by_cases hij : i = j
              · subst hij; rw [if_pos hiD] at hc; exact (mem_erase.mp hc).1 rfl
              · exact hcB_not_other i j hij {aV k, bV j} (mem_insert_of_mem (mem_singleton_self _)) hcL
            have hle := card_le_card hsub
            split_ifs at hle ⊢
            · exact (Nat.sub_le_sub_right (le_refl _) 1).trans (by
                by_cases hm : cB j ∈ List7 {aV k, bV j}
                · rw [card_erase_of_mem hm] at hle; exact hle
                · rw [erase_eq_of_notMem hm] at hle; omega)
            · omega
          -- Edges in S.erase e at aV k are a subset of ((EQQ \ D).filter (aV k ∈ ·)).erase e:
          let Ea := ((EQQ \ D).filter fun e' => aV k ∈ e').erase {aV k, bV j}
          let Eb := ((EQQ \ D).filter fun e' => bV j ∈ e').erase {aV k, bV j}
          have hsub_a : (S.erase {aV k, bV j}).filter (fun e' => aV k ∈ e') ⊆ Ea := fun e' he' =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he').1).1,
              mem_filter.mpr ⟨hS (mem_of_mem_erase (mem_filter.mp he').1), (mem_filter.mp he').2⟩⟩
          have hsub_b : (S.erase {aV k, bV j}).filter (fun e' => bV j ∈ e') ⊆ Eb := fun e' he' =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he').1).1,
              mem_filter.mpr ⟨hS (mem_of_mem_erase (mem_filter.mp he').1), (mem_filter.mp he').2⟩⟩
          have hEa_card : Ea.card = dE (aV k) - 1 - (if diagE k ∈ D then 1 else 0) := by
            have hmem : ({aV k, bV j} : Finset (Fin 13)) ∈ (EQQ \ D).filter fun e' => aV k ∈ e' :=
              mem_filter.mpr ⟨hS heS, mem_insert_self _ _⟩
            rw [card_erase_of_mem hmem]
            have hsp : ((EQQ \ D).filter fun e' => aV k ∈ e').card + (D.filter fun e' => aV k ∈ e').card = dE (aV k) := by
              have hdj : Disjoint ((EQQ \ D).filter fun e' => aV k ∈ e') (D.filter fun e' => aV k ∈ e') :=
                disjoint_filter_filter disjoint_sdiff_self_left
              have hun : ((EQQ \ D).filter fun e' => aV k ∈ e') ∪ (D.filter fun e' => aV k ∈ e') = EQQ.filter fun e' => aV k ∈ e' := by
                ext e'; simp only [mem_union, mem_filter, mem_sdiff]
                exact ⟨fun h => h.elim (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨(mem_filter.mp x.1).2, x.2⟩),
                  fun ⟨hE, ha⟩ => by by_cases hD : e' ∈ D; exact Or.inr ⟨hD, ha⟩; exact Or.inl ⟨⟨hE, hD⟩, ha⟩⟩
              rw [← card_union_of_disjoint hdj, hun]
            have hDa : (D.filter fun e' => aV k ∈ e').card = if diagE k ∈ D then 1 else 0 := by
              by_cases hkD : diagE k ∈ D
              · rw [if_pos hkD]
                have heq : D.filter (fun e' => aV k ∈ e') = {diagE k} := eq_singleton_iff_unique_mem.mpr
                  ⟨mem_filter.mpr ⟨hkD, mem_insert_self _ _⟩, fun e' he' => by
                    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp he').1).1
                    have hm := (mem_filter.mp he').2
                    rcases mem_insert.mp hm with h | h
                    · rw [haV_inj h]
                    · exact absurd (mem_singleton.mp h) (haV_ne_bV k i)⟩
                rw [heq, card_singleton]
              · rw [if_neg hkD]
                exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e' he' ha => by
                  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp he').1
                  rcases mem_insert.mp ha with h | h
                  · exact hkD (haV_inj h ▸ he')
                  · exact haV_ne_bV k i (mem_singleton.mp h))
            omega
          have hEb_card : Eb.card = dE (bV j) - 1 - (if diagE j ∈ D then 1 else 0) := by
            have hmem : ({aV k, bV j} : Finset (Fin 13)) ∈ (EQQ \ D).filter fun e' => bV j ∈ e' :=
              mem_filter.mpr ⟨hS heS, mem_insert_of_mem (mem_singleton_self _)⟩
            rw [card_erase_of_mem hmem]
            have hsp : ((EQQ \ D).filter fun e' => bV j ∈ e').card + (D.filter fun e' => bV j ∈ e').card = dE (bV j) := by
              have hdj : Disjoint ((EQQ \ D).filter fun e' => bV j ∈ e') (D.filter fun e' => bV j ∈ e') :=
                disjoint_filter_filter disjoint_sdiff_self_left
              have hun : ((EQQ \ D).filter fun e' => bV j ∈ e') ∪ (D.filter fun e' => bV j ∈ e') = EQQ.filter fun e' => bV j ∈ e' := by
                ext e'; simp only [mem_union, mem_filter, mem_sdiff]
                exact ⟨fun h => h.elim (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨(mem_filter.mp x.1).2, x.2⟩),
                  fun ⟨hE, hb⟩ => by by_cases hD : e' ∈ D; exact Or.inr ⟨hD, hb⟩; exact Or.inl ⟨⟨hE, hD⟩, hb⟩⟩
              rw [← card_union_of_disjoint hdj, hun]
            have hDb : (D.filter fun e' => bV j ∈ e').card = if diagE j ∈ D then 1 else 0 := by
              by_cases hjD : diagE j ∈ D
              · rw [if_pos hjD]
                have heq : D.filter (fun e' => bV j ∈ e') = {diagE j} := eq_singleton_iff_unique_mem.mpr
                  ⟨mem_filter.mpr ⟨hjD, mem_insert_of_mem (mem_singleton_self _)⟩, fun e' he' => by
                    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp he').1).1
                    have hm := (mem_filter.mp he').2
                    rcases mem_insert.mp hm with h | h
                    · exact absurd h.symm (haV_ne_bV i j)
                    · rw [hbV_inj (mem_singleton.mp h)]⟩
                rw [heq, card_singleton]
              · rw [if_neg hjD]
                exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e' he' hb => by
                  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp he').1
                  rcases mem_insert.mp hb with h | h
                  · exact haV_ne_bV i j h.symm
                  · exact hjD (hbV_inj (mem_singleton.mp h) ▸ he'))
            omega
          have hst := hstS {aV k, bV j} heS
          rw [hdeg_split S hSE {aV k, bV j} heS (aV k) (bV j) rfl hne] at hst
          have hca := card_le_card hsub_a; have hcb := card_le_card hsub_b
          have hda_pos : 1 ≤ dE (aV k) := card_pos.mpr ⟨{aV k, bV j}, mem_filter.mpr ⟨heE, mem_insert_self _ _⟩⟩
          have hdb_pos : 1 ≤ dE (bV j) := card_pos.mpr ⟨{aV k, bV j}, mem_filter.mpr ⟨heE, mem_insert_of_mem (mem_singleton_self _)⟩⟩
          have hda_ge2 : diagE k ∈ D → 2 ≤ dE (aV k) := fun hkD => by
            have hneD : diagE k ≠ {aV k, bV j} := fun h => (mem_sdiff.mp (hS heS)).2 (h ▸ hkD)
            rw [← card_pair hneD]
            exact card_le_card (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hkD).2, mem_insert_self _ _⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨heE, mem_insert_self _ _⟩)))
          have hdb_ge2 : diagE j ∈ D → 2 ≤ dE (bV j) := fun hjD => by
            have hneD : diagE j ≠ {aV k, bV j} := fun h => (mem_sdiff.mp (hS heS)).2 (h ▸ hjD)
            rw [← card_pair hneD]
            exact card_le_card (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hjD).2, mem_insert_of_mem (mem_singleton_self _)⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨heE, mem_insert_of_mem (mem_singleton_self _)⟩)))
          have hnotDk : diagE k ∉ D := fun hkD => by
            have := hda_ge2 hkD
            rw [if_pos hkD] at hEa_card
            by_cases hjD : diagE j ∈ D
            · have := hdb_ge2 hjD; rw [if_pos hjD] at hL2_ge hEb_card; omega
            · rw [if_neg hjD] at hL2_ge hEb_card; omega
          have hEa_eq : (S.erase {aV k, bV j}).filter (fun e' => aV k ∈ e') = Ea := eq_of_subset_of_card_le hsub_a (by
            rw [if_neg hnotDk] at hEa_card
            by_cases hjD : diagE j ∈ D
            · have := hdb_ge2 hjD; rw [if_pos hjD] at hL2_ge hEb_card; omega
            · rw [if_neg hjD] at hL2_ge hEb_card; omega)
          have hEb_eq : (S.erase {aV k, bV j}).filter (fun e' => bV j ∈ e') = Eb := eq_of_subset_of_card_le hsub_b (by
            rw [if_neg hnotDk] at hEa_card
            by_cases hjD : diagE j ∈ D
            · have := hdb_ge2 hjD; rw [if_pos hjD] at hL2_ge hEb_card; omega
            · rw [if_neg hjD] at hL2_ge hEb_card; omega)
          refine ⟨hnotDk, fun e' he' hor => ?_⟩
          by_cases heq : e' = {aV k, bV j}
          · exact heq ▸ heS
          · rcases hor with ha | hb
            · have hm : e' ∈ Ea := mem_erase.mpr ⟨heq, mem_filter.mpr ⟨he', ha⟩⟩
              rw [← hEa_eq] at hm; exact mem_of_mem_erase (mem_filter.mp hm).1
            · have hm : e' ∈ Eb := mem_erase.mpr ⟨heq, mem_filter.mpr ⟨he', hb⟩⟩
              rw [← hEb_eq] at hm; exact mem_of_mem_erase (mem_filter.mp hm).1
        -- Every missing cross-pair {aV p, bV q} ∉ EQQ uses a DISTINCT extra triple in (Ext.erase b₁) \ {tB 0, tB 1, tB 2}!
        -- There are AT MOST 5 - 3 = 2 such missing cross-pairs!
        let T3 : Finset (Finset (Fin 13)) := univ.image tB
        have hT3_card : T3.card = 3 := by rw [card_image_of_injective _ htB_inj, card_univ, Fintype.card_fin]
        have hT3_sub : T3 ⊆ Ext.erase b₁ := image_subset_iff.mpr fun i _ => htB_mem i
        let Miss : Finset (Fin 3 × Fin 3) := univ.filter fun pq => ({aV pq.1, bV pq.2} : Finset (Fin 13)) ∉ EQQ
        have hMiss_le2 : Miss.card ≤ 2 := by
          have htri : ∀ pq ∈ Miss, ∃ t ∈ (Ext.erase b₁) \ T3, t ∩ Q = {aV pq.1, bV pq.2} := fun pq hpq => by
            have hne : aV pq.1 ≠ bV pq.2 := haV_ne_bV pq.1 pq.2
            obtain ⟨t, ht, htQ⟩ := hpair_to_tri (aV pq.1) (mem_inter.mp (eA pq.1).2).2 (bV pq.2) (mem_sdiff.mp (eB pq.2).2).1
              hne (fun h => (mem_sdiff.mp (eB pq.2).2).2 h.2) (Or.inl (hA_sub_VR (eA pq.1).2)) (mem_filter.mp hpq).2
            have htnotT3 : t ∉ T3 := fun hm => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hm
              have ha_in : aV pq.1 ∈ B.erase (bV i) := htB_Q i ▸ htQ ▸ mem_insert_self _ _
              exact (mem_sdiff.mp (mem_of_mem_erase ha_in)).2 (mem_inter.mp (eA pq.1).2).1
            exact ⟨t, mem_sdiff.mpr ⟨ht, htnotT3⟩, htQ⟩
          have hle := card_le_card_of_injOn (fun pq => if h : pq ∈ Miss then (htri pq h).choose else ∅)
            (fun pq hpq => by have h' := mem_coe.mp hpq; dsimp only; rw [dif_pos h']; exact mem_coe.mpr (htri pq h').choose_spec.1)
            (fun p1 h1 p2 h2 heq => by
              have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
              dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
              have e1 := (htri p1 h1').choose_spec.2; have e2 := (htri p2 h2').choose_spec.2
              have hseq : ({aV p1.1, bV p1.2} : Finset (Fin 13)) = {aV p2.1, bV p2.2} := by rw [← e1, heq, e2]
              have ha1m : aV p1.1 ∈ ({aV p2.1, bV p2.2} : Finset (Fin 13)) := hseq ▸ mem_insert_self _ _
              have hb1m : bV p1.2 ∈ ({aV p2.1, bV p2.2} : Finset (Fin 13)) := hseq ▸ mem_insert_of_mem (mem_singleton_self _)
              have h1eq : p1.1 = p2.1 := by
                rcases mem_insert.mp ha1m with h | h; exact haV_inj h
                exact absurd (mem_singleton.mp h) (haV_ne_bV p1.1 p2.2)
              have h2eq : p1.2 = p2.2 := by
                rcases mem_insert.mp hb1m with h | h
                · exact absurd h.symm (haV_ne_bV p2.1 p1.2)
                · exact hbV_inj (mem_singleton.mp h)
              exact Prod.ext h1eq h2eq)
          rw [card_sdiff_of_subset hT3_sub, hT3_card] at hle; omega
        -- Now take any e = {aV k, bV j} ∈ S (k ≠ j):
        obtain ⟨eS, heS⟩ := hSne
        obtain ⟨k, j, hkj, rfl⟩ := hdecomp eS (hS heS)
        obtain ⟨hk_notD, hS_cl⟩ := hS_prop k j hkj heS
        have hkk_miss : (k, k) ∈ Miss := mem_filter.mpr ⟨mem_univ _, fun hE =>
          hk_notD (mem_filter.mpr ⟨mem_image_of_mem diagE (mem_univ k), hE⟩)⟩
        -- Let m be the third index in Fin 3 \ {k, j}:
        have hex_m : ∃ m : Fin 3, m ≠ k ∧ m ≠ j := by
          clear * - hkj
          fin_cases k <;> fin_cases j <;> simp_all
          all_goals first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
        obtain ⟨m, hmk, hmj⟩ := hex_m
        -- Case 1: diagE m ∈ D! Then {aV m, bV j} CANNOT be in EQQ \ D (else in S by hS_cl, contradicting diagE m ∉ D!),
        --   so (m, j) ∈ Miss (distinct from (k, k)!).
        --   Now Miss already has {(k, k), (m, j)} (size 2 = max!), so (j, j) ∉ Miss (diagE j ∈ D!) AND (k, m) ∉ Miss!
        --   Wait: if diagE j ∈ D and {aV k, bV m} ∈ EQQ \ D, then {aV k, bV m} ∈ S (by hS_cl at aV k),
        --   and then {aV j, bV m} ∈ EQQ \ D (since (j, m) ∉ Miss!) => {aV j, bV m} ∈ S => diagE j ∉ D, CONTRADICTION!
        -- Case 2: diagE m ∉ D! Then (m, m) ∈ Miss (distinct from (k, k)!).
        --   Now Miss = {(k, k), (m, m)} (size 2 = max!), so (j, j) ∉ Miss (diagE j ∈ D!), AND (k, m), (j, m) ∉ Miss!
        --   Same contradiction: {aV k, bV m} ∈ S (from aV k) => {aV j, bV m} ∈ S (from bV m) => diagE j ∉ D!
        have hkm_in : (k, m) ∈ Miss → False := fun hkm => by
          -- If (k, m) ∈ Miss, then Miss = {(k, k), (k, m)}, so (m, m) ∉ Miss (diagE m ∈ D) AND (m, j) ∉ Miss ({aV m, bV j} ∈ EQQ \ D)!
          have hne_km : (k, k) ≠ (k, m) := fun h => hmk (congrArg Prod.snd h).symm
          have hM_eq : Miss = {(k, k), (k, m)} := (eq_of_subset_of_card_le
            (insert_subset hkk_miss (singleton_subset_iff.mpr hkm))
            (by rw [card_pair hne_km]; exact hMiss_le2)).symm
          have hmm : (m, m) ∉ Miss := fun h => by
            have : (m, m) = (k, k) ∨ (m, m) = (k, m) := by simpa [hM_eq] using h
            rcases this with h1 | h1 <;> exact hmk (congrArg Prod.fst h1)
          have hmj_not : (m, j) ∉ Miss := fun h => by
            have : (m, j) = (k, k) ∨ (m, j) = (k, m) := by simpa [hM_eq] using h
            rcases this with h1 | h1 <;> exact hmk (congrArg Prod.fst h1)
          have hmD : diagE m ∈ D := mem_filter.mpr ⟨mem_image_of_mem diagE (mem_univ m),
            by_contra fun h => hmm (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
          have hnotD_off : ∀ p q : Fin 3, p ≠ q → ({aV p, bV q} : Finset (Fin 13)) ∉ D := fun p q hpq hD => by
            obtain ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp hD).1
            have ha : aV i ∈ ({aV p, bV q} : Finset (Fin 13)) := hi ▸ mem_insert_self _ _
            have hb : bV i ∈ ({aV p, bV q} : Finset (Fin 13)) := hi ▸ mem_insert_of_mem (mem_singleton_self _)
            have hip : i = p := by
              rcases mem_insert.mp ha with h | h; exact haV_inj h
              exact absurd (mem_singleton.mp h) (haV_ne_bV i q)
            have hiq : i = q := by
              rcases mem_insert.mp hb with h | h
              · exact absurd h.symm (haV_ne_bV p i)
              · exact hbV_inj (mem_singleton.mp h)
            exact hpq (hip.symm.trans hiq)
          have hmj_E : ({aV m, bV j} : Finset (Fin 13)) ∈ EQQ \ D :=
            mem_sdiff.mpr ⟨by_contra fun h => hmj_not (mem_filter.mpr ⟨mem_univ _, h⟩), hnotD_off m j hmj⟩
          have hmj_S : ({aV m, bV j} : Finset (Fin 13)) ∈ S := hS_cl _ hmj_E (Or.inr (mem_insert_of_mem (mem_singleton_self _)))
          exact (hS_prop m j hmj hmj_S).1 hmD
        have hnotD_off : ∀ p q : Fin 3, p ≠ q → ({aV p, bV q} : Finset (Fin 13)) ∉ D := fun p q hpq hD => by
          obtain ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp hD).1
          have ha : aV i ∈ ({aV p, bV q} : Finset (Fin 13)) := hi ▸ mem_insert_self _ _
          have hb : bV i ∈ ({aV p, bV q} : Finset (Fin 13)) := hi ▸ mem_insert_of_mem (mem_singleton_self _)
          have hip : i = p := by
            rcases mem_insert.mp ha with h | h; exact haV_inj h
            exact absurd (mem_singleton.mp h) (haV_ne_bV i q)
          have hiq : i = q := by
            rcases mem_insert.mp hb with h | h
            · exact absurd h.symm (haV_ne_bV p i)
            · exact hbV_inj (mem_singleton.mp h)
          exact hpq (hip.symm.trans hiq)
        have hkm_E : ({aV k, bV m} : Finset (Fin 13)) ∈ EQQ \ D :=
          mem_sdiff.mpr ⟨by_contra fun h => hkm_in (mem_filter.mpr ⟨mem_univ _, h⟩), hnotD_off k m hmk.symm⟩
        have hkm_S : ({aV k, bV m} : Finset (Fin 13)) ∈ S := hS_cl _ hkm_E (Or.inl (mem_insert_self _ _))
        have hS_cl2 := (hS_prop k m hmk.symm hkm_S).2
        have hex_j : ∃ q : Fin 3, (j, q) ∈ Miss := by
          by_cases hjj : (j, j) ∈ Miss
          · exact ⟨j, hjj⟩
          · refine ⟨m, mem_filter.mpr ⟨mem_univ _, fun hE => ?_⟩⟩
            have hjD : diagE j ∈ D := mem_filter.mpr ⟨mem_image_of_mem diagE (mem_univ j),
              by_contra fun h => hjj (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
            have hjm_S : ({aV j, bV m} : Finset (Fin 13)) ∈ S := hS_cl2 _ (mem_sdiff.mpr ⟨hE, hnotD_off j m hmj.symm⟩) (Or.inr (mem_insert_of_mem (mem_singleton_self _)))
            exact (hS_prop j m hmj.symm hjm_S).1 hjD
        have hex_m2 : ∃ q : Fin 3, (m, q) ∈ Miss := by
          by_cases hmm : (m, m) ∈ Miss
          · exact ⟨m, hmm⟩
          · refine ⟨j, mem_filter.mpr ⟨mem_univ _, fun hE => ?_⟩⟩
            have hmD : diagE m ∈ D := mem_filter.mpr ⟨mem_image_of_mem diagE (mem_univ m),
              by_contra fun h => hmm (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
            have hmj_S : ({aV m, bV j} : Finset (Fin 13)) ∈ S := hS_cl _ (mem_sdiff.mpr ⟨hE, hnotD_off m j hmj⟩) (Or.inr (mem_insert_of_mem (mem_singleton_self _)))
            exact (hS_prop m j hmj hmj_S).1 hmD
        obtain ⟨qj, hqj⟩ := hex_j; obtain ⟨qm, hqm⟩ := hex_m2
        have h3_le : 3 ≤ Miss.card := by
          have hsub : ({(k, k), (j, qj), (m, qm)} : Finset (Fin 3 × Fin 3)) ⊆ Miss :=
            insert_subset hkk_miss (insert_subset hqj (singleton_subset_iff.mpr hqm))
          have hc := card_le_card hsub
          have h1 : (k, k) ∉ ({(j, qj), (m, qm)} : Finset (Fin 3 × Fin 3)) := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact hkj (congrArg Prod.fst h1)
            · exact hmk (congrArg Prod.fst (mem_singleton.mp h2)).symm
          have h2 : (j, qj) ≠ (m, qm) := fun h => hmj (congrArg Prod.fst h).symm
          rw [card_insert_of_notMem h1, card_pair h2] at hc; exact hc
        omega
      -- Combine fixed diagonal D (col = cB i) with peeled coloring col2 on EQQ \ D!
      obtain ⟨col2, hcol2L, hcol2p⟩ := peel_list_edge_color (EQQ \ D) L2 hpeelB2
      let colB (e : Finset (Fin 13)) : Fin 7 :=
        if h : ∃ i : Fin 3, e = diagE i then cB h.choose else col2 e
      have hcolB_diag : ∀ i : Fin 3, colB (diagE i) = cB i := fun i => by
        dsimp only [colB]; rw [dif_pos ⟨i, rfl⟩]
        exact congrArg cB (hdiag_inj (⟨i, rfl⟩ : ∃ j : Fin 3, diagE i = diagE j).choose_spec.symm)
      refine ⟨colB, fun e he b hint => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
      · by_cases hD : e ∈ D
        · obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hD).1
          rw [hcolB_diag i]
          exact (hbOf_disj_iff (diagE i) he (cB i)).mp (hcB_disj_self i i) b hint
        · have hnotex : ¬ ∃ i : Fin 3, e = diagE i := fun ⟨i, hi⟩ =>
            hD (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, hi.symm⟩, he⟩)
          dsimp only [colB]; rw [dif_neg hnotex]
          exact (hbOf_disj_iff e he (col2 e)).mp (mem_filter.mp (mem_filter.mp (hcol2L e (mem_sdiff.mpr ⟨he, hD⟩))).1).2 b hint
      · by_cases h1D : e₁ ∈ D
        · obtain ⟨i1, _, rfl⟩ := mem_image.mp (mem_filter.mp h1D).1
          by_cases h2D : e₂ ∈ D
          · obtain ⟨i2, _, rfl⟩ := mem_image.mp (mem_filter.mp h2D).1
            rw [hcolB_diag i1, hcolB_diag i2]
            exact fun h => hne (congrArg diagE (hcB_inj h))
          · have hnotex2 : ¬ ∃ i : Fin 3, e₂ = diagE i := fun ⟨i, hi⟩ =>
              h2D (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, hi.symm⟩, h2⟩)
            rw [hcolB_diag i1]; dsimp only [colB]; rw [dif_neg hnotex2]
            have hm := (mem_filter.mp (hcol2L e₂ (mem_sdiff.mpr ⟨h2, h2D⟩))).2 i1 h1D (by rwa [inter_comm])
            exact hm.symm
        · by_cases h2D : e₂ ∈ D
          · obtain ⟨i2, _, rfl⟩ := mem_image.mp (mem_filter.mp h2D).1
            have hnotex1 : ¬ ∃ i : Fin 3, e₁ = diagE i := fun ⟨i, hi⟩ =>
              h1D (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, hi.symm⟩, h1⟩)
            rw [hcolB_diag i2]; dsimp only [colB]; rw [dif_neg hnotex1]
            exact (mem_filter.mp (hcol2L e₁ (mem_sdiff.mpr ⟨h1, h1D⟩))).2 i2 h2D hint
          · have hnotex1 : ¬ ∃ i : Fin 3, e₁ = diagE i := fun ⟨i, hi⟩ =>
              h1D (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, hi.symm⟩, h1⟩)
            have hnotex2 : ¬ ∃ i : Fin 3, e₂ = diagE i := fun ⟨i, hi⟩ =>
              h2D (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, hi.symm⟩, h2⟩)
            dsimp only [colB]; rw [dif_neg hnotex1, dif_neg hnotex2]
            exact hcol2p e₁ (mem_sdiff.mpr ⟨h1, h1D⟩) e₂ (mem_sdiff.mpr ⟨h2, h2D⟩) hne hint
/-- Unweighted lex-min cross-edge schedule on `Q` with load at most `2` per color `c : Fin 7`. -/
private lemma cross_schedule_cap2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3lo : 11 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (K7 : Finset (Finset (Fin 13)))
    (hK7sub : K7 ⊆ (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hK7card : K7.card = 7)
    (_hVF7 : (K7.biUnion id).card = 7)
    (hQ6 : (univ \ K7.biUnion id).card = 6)
    (hb_inter_VF : ∀ b ∈ (L.filter fun b => 3 ≤ b.card) \ K7, (b ∩ K7.biUnion id).card ≤ 1)
    (forbid : Fin 13 → Finset (Fin 7))
    (hforb_card : ∀ u ∈ univ \ K7.biUnion id,
      (forbid u).card =
        ((L.filter fun e => e.card = 2 ∧ e ⊆ univ \ K7.biUnion id).filter fun e => u ∈ e).card +
        (((L.filter fun b => 3 ≤ b.card) \ K7).filter fun b => u ∈ b).card) :
    let VF := K7.biUnion id
    let Q := univ \ VF
    let Ext := (L.filter fun b => 3 ≤ b.card) \ K7
    let dVF (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b ∧ (b ∩ VF).Nonempty).card
    ∃ (s : Fin 13) (Sch : Fin 13 → Finset (Fin 7)),
      s ∈ Q ∧
      (∀ u ∈ Q, (Sch u).card = 2 - dVF u - (if u = s then 1 else 0)) ∧
      (∀ u ∉ Q, Sch u = ∅) ∧
      (∀ u ∈ Q, Disjoint (Sch u) (forbid u)) ∧
      (∀ c : Fin 7, (Q.filter fun u => c ∈ Sch u).card ≤ 2) := by
  intro VF Q Ext dVF
  have hQ6' : Q.card = 6 := hQ6
  have hb_inter_VF' : ∀ b ∈ Ext, (b ∩ VF).card ≤ 1 := hb_inter_VF
  have hK7L3 : K7 ⊆ L.filter fun b => 3 ≤ b.card := hK7sub.trans (erase_subset _ _)
  have hb₁L3 : b₁ ∈ L.filter fun b => 3 ≤ b.card := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₁notK7 : b₁ ∉ K7 := fun h => (mem_erase.mp (hK7sub h)).1 rfl
  have hb₁Ext : b₁ ∈ Ext := mem_sdiff.mpr ⟨hb₁L3, hb₁notK7⟩
  have hT_ge3 : 3 ≤ (Ext.erase b₁).card := by
    rw [card_erase_of_mem hb₁Ext, card_sdiff_of_subset hK7L3, hK7card]; omega
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
  let d3 (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b).card
  let dE (u : Fin 13) : ℕ := (EQQ.filter fun e => u ∈ e).card
  let din (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card
  have hforb_card' : ∀ u ∈ Q, (forbid u).card = dE u + d3 u := hforb_card
  have hqid : ∀ u ∈ Q, dE u + d3 u + din u + (if u ∈ b₁ then 1 else 0) = 5 := fun u huQ =>
    q_deg_identity L hsize hlin hcov b₁ hb₁L hb₁4 hb3 K7 hK7L3 hQ6 hb_inter_VF u huQ
  have hd3_split : ∀ u ∈ Q, d3 u = dVF u + din u := fun u _ => by
    dsimp only [d3, dVF, din]
    have hdj : Disjoint (Ext.filter fun b => u ∈ b ∧ (b ∩ VF).Nonempty) (Ext.filter fun b => u ∈ b ∧ b ⊆ Q) :=
      disjoint_filter.mpr fun b _ ⟨_, ⟨w, hw⟩⟩ ⟨_, hsub⟩ => (mem_sdiff.mp (hsub (mem_inter.mp hw).1)).2 (mem_inter.mp hw).2
    have hun : (Ext.filter fun b => u ∈ b ∧ (b ∩ VF).Nonempty) ∪ (Ext.filter fun b => u ∈ b ∧ b ⊆ Q) =
        Ext.filter fun b => u ∈ b := by
      ext b; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨hbE, hub⟩
        by_cases h : (b ∩ VF).Nonempty
        · exact Or.inl ⟨hbE, hub, h⟩
        · refine Or.inr ⟨hbE, hub, fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxVF => ?_⟩⟩
          exact h ⟨x, mem_inter.mpr ⟨hx, hxVF⟩⟩
    rw [← hun, card_union_of_disjoint hdj]
  have hd3_le4 : ∀ u : Fin 13, d3 u ≤ 4 := fun u =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hd4 u)
  -- At most one vertex in Q has d3 u = 0 (since 12 ≤ |W| and |VF| = 7).
  have hd0_le1 : (Q.filter fun u => d3 u = 0).card ≤ 1 := by
    have hsub : Q.filter (fun u => d3 u = 0) ⊆ univ \ (L.filter fun b => 3 ≤ b.card).biUnion id := fun u hu => by
      have huQ := (mem_filter.mp hu).1; have hd0 := (mem_filter.mp hu).2
      refine mem_sdiff.mpr ⟨mem_univ u, fun hW => ?_⟩
      obtain ⟨b, hbL3, hub⟩ := mem_biUnion.mp hW
      by_cases hbK : b ∈ K7
      · exact (mem_sdiff.mp huQ).2 (mem_biUnion.mpr ⟨b, hbK, hub⟩)
      · have hpos : 1 ≤ d3 u := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hbK⟩, hub⟩⟩
        omega
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; omega
  -- Pick s ∈ Q minimizing 5 * dVF u + d3 u:
  have hQne : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨s, hsQ, hs_min⟩ := exists_min_image Q (fun u => 5 * dVF u + d3 u) hQne
  -- Every u ∈ Q \ {s} has d3 u ≥ 1!
  have hd3_pos_ne_s : ∀ u ∈ Q, u ≠ s → 1 ≤ d3 u := fun u huQ hne => by
    by_contra h0; have hu0 : d3 u = 0 := by omega
    have huVF0 : dVF u = 0 := by have := hd3_split u huQ; omega
    have hs0 := hs_min u huQ
    have hsd0 : d3 s = 0 := by omega
    have h2 : 2 ≤ (Q.filter fun w => d3 w = 0).card := by
      rw [← card_pair hne]
      exact card_le_card (insert_subset (mem_filter.mpr ⟨huQ, hu0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hsQ, hsd0⟩)))
    omega
  -- Define need u = if u ∈ Q then 2 - dVF u - (if u = s then 1 else 0) else 0:
  let need (u : Fin 13) : ℕ := if u ∈ Q then 2 - dVF u - (if u = s then 1 else 0) else 0
  let freeSz (u : Fin 13) : ℕ := 7 - (forbid u).card
  have hfree_eq : ∀ u ∈ Q, freeSz u = 2 + din u + (if u ∈ b₁ then 1 else 0) := fun u huQ => by
    dsimp only [freeSz]; rw [hforb_card' u huQ]; have := hqid u huQ; omega
  -- Slack: freeSz u ≥ need u + 1 (for all u ∈ Q with need u ≥ 1), and freeSz u ≥ need u + 2 for u ∈ b₁ ∩ Q!
  have hslack : ∀ u ∈ Q, need u ≤ freeSz u ∧
      (1 ≤ need u → need u + 1 ≤ freeSz u) ∧
      (u ∈ b₁ → need u + 2 ≤ freeSz u) := fun u huQ => by
    have hfr := hfree_eq u huQ; have hsp := hd3_split u huQ
    dsimp only [need]; rw [if_pos huQ]
    refine ⟨by omega, fun hpos => ?_, fun hub1 => ?_⟩
    · by_cases hus : u = s
      · rw [if_pos hus] at hpos ⊢; omega
      · rw [if_neg hus] at hpos ⊢
        have hd1 := hd3_pos_ne_s u huQ hus
        by_cases hvf0 : dVF u = 0
        · have : 1 ≤ din u := by omega
          omega
        · omega
    · rw [if_pos hub1] at hfr
      by_cases hus : u = s
      · rw [if_pos hus]; omega
      · rw [if_neg hus]
        have hd1 := hd3_pos_ne_s u huQ hus
        by_cases hvf0 : dVF u = 0
        · have : 1 ≤ din u := by omega
          omega
        · omega
  -- Run unweighted exists_weighted_lex_schedule on Fin 13 → Finset (Fin 7)!
  let forb' (u : Fin 13) : Finset (Fin 7) := if u ∈ Q then forbid u else ∅
  have hfeas : ∀ u : Fin 13, need u + (forb' u).card ≤ 7 := fun u => by
    dsimp only [forb']
    by_cases huQ : u ∈ Q
    · rw [if_pos huQ]; have h1 := (hslack u huQ).1; dsimp only [freeSz] at h1
      have hle5 : (forbid u).card ≤ 5 := by rw [hforb_card' u huQ]; have := hqid u huQ; omega
      omega
    · rw [if_neg huQ, card_empty]; dsimp only [need]; rw [if_neg huQ]; omega
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, _⟩ :=
    exists_weighted_lex_schedule forb' need (fun _ => 0) (fun _ _ => 0) hfeas
  have hSch_out : ∀ u ∉ Q, Sch u = ∅ := fun u hu => by
    have hc := hSch_card u; dsimp only [need] at hc; rw [if_neg hu] at hc; exact card_eq_zero.mp hc
  -- Prove at least 3 vertices of Q have dVF u ≥ 1 (so |Q0| ≤ 3 and ∑_{u ∈ Q} need u ≤ 8)!
  have hb1Q_part : (b₁ ∩ Q).card + (b₁ ∩ VF).card = 4 := by
    have hdj : Disjoint (b₁ ∩ Q) (b₁ ∩ VF) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b₁ ∩ Q) ∪ (b₁ ∩ VF) = b₁ := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ VF <;> simp [hx]
    rw [← card_union_of_disjoint hdj, hun, hb₁4]
  have hdVF_ge3 : 3 ≤ (Q.filter fun u => 1 ≤ dVF u).card := by
    by_cases hb1hit : (b₁ ∩ VF).Nonempty
    · have hsub : b₁ ∩ Q ⊆ Q.filter fun u => 1 ≤ dVF u := fun u hu =>
        mem_filter.mpr ⟨(mem_inter.mp hu).2, card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁Ext, (mem_inter.mp hu).1, hb1hit⟩⟩⟩
      have hb1VF1 := hb_inter_VF' b₁ hb₁Ext
      exact (by omega : 3 ≤ (b₁ ∩ Q).card).trans (card_le_card hsub)
    · -- b₁ ⊆ Q (card 4), so |Q \ b₁| = 2. At most ONE triple in Ext.erase b₁ lies inside Q!
      rw [not_nonempty_iff_eq_empty] at hb1hit
      have hb1subQ : b₁ ⊆ Q := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxVF =>
        notMem_empty x (hb1hit ▸ mem_inter.mpr ⟨hx, hxVF⟩)⟩
      have hQnb1_2 : (Q \ b₁).card = 2 := by rw [card_sdiff_of_subset hb1subQ, hQ6, hb₁4]
      have hin_le1 : ((Ext.erase b₁).filter fun t => t ⊆ Q).card ≤ 1 := by
        by_contra hgt
        obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < ((Ext.erase b₁).filter fun t => t ⊆ Q).card)
        have hsub_t : ∀ t ∈ (Ext.erase b₁).filter fun t => t ⊆ Q, Q \ b₁ ⊆ t := fun t ht => by
          have htne := (mem_erase.mp (mem_filter.mp ht).1).1
          have htE := (mem_erase.mp (mem_filter.mp ht).1).2
          have htL := (mem_filter.mp (mem_sdiff.mp htE).1).1
          have ht3 : t.card = 3 := by have := hb3 t htL htne; have := (mem_filter.mp (mem_sdiff.mp htE).1).2; omega
          have htQ := (mem_filter.mp ht).2
          have h1 : (t ∩ b₁).card ≤ 1 := hlin t htL b₁ hb₁L htne
          have hsd := card_sdiff_add_card_inter t b₁
          have hsub' : t \ b₁ ⊆ Q \ b₁ := fun x hx => mem_sdiff.mpr ⟨htQ (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
          exact (eq_of_subset_of_card_le hsub' (by omega)).symm ▸ sdiff_subset
        have hsub12 : Q \ b₁ ⊆ t1 ∩ t2 := subset_inter (hsub_t t1 ht1) (hsub_t t2 ht2)
        have hle := (card_le_card hsub12).trans
          (hlin t1 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht1).1).2).1).1
                t2 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht2).1).2).1).1 ht12)
        omega
      -- So at least 3 - 1 = 2 triples t1 ≠ t2 ∈ Ext.erase b₁ hit VF!
      have hhit_ge2 : 2 ≤ ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty).card := by
        have hsp : ((Ext.erase b₁).filter fun t => t ⊆ Q).card +
            ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty).card = (Ext.erase b₁).card := by
          have hdj : Disjoint ((Ext.erase b₁).filter fun t => t ⊆ Q) ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty) :=
            disjoint_filter.mpr fun _ _ hsub ⟨w, hw⟩ => (mem_sdiff.mp (hsub (mem_inter.mp hw).1)).2 (mem_inter.mp hw).2
          have hun : ((Ext.erase b₁).filter fun t => t ⊆ Q) ∪ ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty) = Ext.erase b₁ := by
            ext t; simp only [mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun ht => by
              by_cases h : (t ∩ VF).Nonempty; exact Or.inr ⟨ht, h⟩
              exact Or.inl ⟨ht, fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxVF => h ⟨x, mem_inter.mpr ⟨hx, hxVF⟩⟩⟩⟩⟩
          rw [← card_union_of_disjoint hdj, hun]
        omega
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty).card)
      have htQ_card : ∀ t ∈ (Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty, (t ∩ Q).card = 2 := fun t ht => by
        have htne := (mem_erase.mp (mem_filter.mp ht).1).1
        have htE := (mem_erase.mp (mem_filter.mp ht).1).2
        have htL := (mem_filter.mp (mem_sdiff.mp htE).1).1
        have ht3 : t.card = 3 := by have := hb3 t htL htne; have := (mem_filter.mp (mem_sdiff.mp htE).1).2; omega
        have hVF1 : (t ∩ VF).card = 1 := by
          have hpos : 1 ≤ (t ∩ VF).card := card_pos.mpr (mem_filter.mp ht).2
          have := hb_inter_VF' t htE; omega
        have hdj : Disjoint (t ∩ Q) (t ∩ VF) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun : (t ∩ Q) ∪ (t ∩ VF) = t := by
          ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          by_cases hx : x ∈ VF <;> simp [hx]
        have := card_union_of_disjoint hdj; rw [hun, ht3] at this; omega
      have h12_inter : ((t1 ∩ Q) ∩ (t2 ∩ Q)).card ≤ 1 :=
        (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans
          (hlin t1 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht1).1).2).1).1
                t2 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht2).1).2).1).1 ht12)
      have hun_ge3 : 3 ≤ ((t1 ∩ Q) ∪ (t2 ∩ Q)).card := by
        have hu := card_union_add_card_inter (t1 ∩ Q) (t2 ∩ Q)
        rw [htQ_card t1 ht1, htQ_card t2 ht2] at hu; omega
      have hsub : (t1 ∩ Q) ∪ (t2 ∩ Q) ⊆ Q.filter fun u => 1 ≤ dVF u := fun u hu => by
        rcases mem_union.mp hu with h1 | h2
        · exact mem_filter.mpr ⟨(mem_inter.mp h1).2, card_pos.mpr ⟨t1, mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp ht1).1).2, (mem_inter.mp h1).1, (mem_filter.mp ht1).2⟩⟩⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp h2).2, card_pos.mpr ⟨t2, mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp ht2).1).2, (mem_inter.mp h2).1, (mem_filter.mp ht2).2⟩⟩⟩
      exact hun_ge3.trans (card_le_card hsub)
  -- Sum of need over Q is ≤ 8!
  have hsum_need_le8 : ∑ u ∈ Q, need u ≤ 8 := by
    let Q0 := Q.filter fun u => dVF u = 0
    let Q1 := Q.filter fun u => 1 ≤ dVF u
    have hdj : Disjoint Q0 Q1 := disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hun : Q0 ∪ Q1 = Q := by
      ext u; simp only [Q0, Q1, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hu => by by_cases h : dVF u = 0; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, by omega⟩⟩
    have hQ0_le3 : Q0.card ≤ 3 := by
      have hc := card_union_of_disjoint hdj; rw [hun, hQ6'] at hc
      change 3 ≤ Q1.card at hdVF_ge3; omega
    rw [← hun, sum_union hdj]
    have hsQ1 : ∑ u ∈ Q1, need u ≤ Q1.card := by
      calc _ ≤ ∑ _u ∈ Q1, 1 := sum_le_sum fun u hu => by
            dsimp only [need]; rw [if_pos (mem_filter.mp hu).1]; have := (mem_filter.mp hu).2; omega
        _ = Q1.card := by simp
    by_cases hQ0e : Q0 = ∅
    · rw [hQ0e, sum_empty, zero_add]; have : Q1.card ≤ 6 := (card_le_card (filter_subset _ _)).trans (le_of_eq hQ6); omega
    · have hQ0ne : Q0.Nonempty := nonempty_iff_ne_empty.mpr hQ0e
      have hsQ0 : s ∈ Q0 := by
        obtain ⟨u0, hu0⟩ := hQ0ne
        have hmin := hs_min u0 (mem_filter.mp hu0).1
        have h0 := (mem_filter.mp hu0).2
        have hd3u := hd3_le4 u0
        refine mem_filter.mpr ⟨hsQ, by omega⟩
      have hsQ0_le : ∑ u ∈ Q0, need u ≤ 2 * Q0.card - 1 := by
        rw [← add_sum_erase Q0 need hsQ0]
        have hns : need s ≤ 1 := by dsimp only [need]; rw [if_pos hsQ, if_pos rfl]; omega
        have hrest : ∑ u ∈ Q0.erase s, need u ≤ 2 * (Q0.erase s).card := by
          calc _ ≤ ∑ _u ∈ Q0.erase s, 2 := sum_le_sum fun u hu => by
                dsimp only [need]; rw [if_pos (mem_filter.mp (mem_of_mem_erase hu)).1]; omega
            _ = 2 * (Q0.erase s).card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [card_erase_of_mem hsQ0] at hrest
        have hpos : 1 ≤ Q0.card := card_pos.mpr hQ0ne; omega
      have htot : Q0.card + Q1.card = 6 := by rw [← card_union_of_disjoint hdj, hun, hQ6]
      omega
  -- Now prove load c ≤ 2 for ALL c : Fin 7!
  let load (c : Fin 7) : ℕ := (Q.filter fun u => c ∈ Sch u).card
  have hload_eq_univ : ∀ c : Fin 7, load c = (univ.filter fun u : Fin 13 => c ∈ Sch u).card := fun c => by
    dsimp only [load]; congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hc => ⟨by_contra fun hu => notMem_empty c (hSch_out u hu ▸ hc), hc⟩⟩
  have hload_le2 : ∀ c : Fin 7, load c ≤ 2 := by
    by_contra hnot; push Not at hnot; obtain ⟨c_hi, hhi⟩ := hnot
    have hsum_load : ∑ c : Fin 7, load c = ∑ u ∈ Q, need u := by
      calc ∑ c : Fin 7, load c
          = ∑ u ∈ Q, (univ.filter fun c : Fin 7 => c ∈ Sch u).card := by dsimp only [load]; simp_rw [card_filter]; exact sum_comm
        _ = ∑ u ∈ Q, need u := sum_congr rfl fun u hu => by
            have : (univ.filter fun c : Fin 7 => c ∈ Sch u) = Sch u := by ext c; simp
            rw [this, hSch_card u]
    have hex_lo : ∃ c_lo : Fin 7, load c_lo ≤ 1 := by
      by_contra hall; push Not at hall
      have h14 : 14 ≤ ∑ c : Fin 7, load c := by
        calc 14 = ∑ _c : Fin 7, 2 := by rw [sum_const, card_univ, Fintype.card_fin]; decide
          _ ≤ ∑ c : Fin 7, load c := sum_le_sum fun c _ => hall c
      omega
    obtain ⟨c_lo, hlo⟩ := hex_lo
    obtain ⟨R, hhiR, hlo_notR, hR_lb, hR_cl⟩ := hcut c_hi c_lo (by rw [← hload_eq_univ c_lo, ← hload_eq_univ c_hi]; omega)
    set r := R.card with hr_def
    have hr_pos : 1 ≤ r := card_pos.mpr ⟨c_hi, hhiR⟩
    have hr_le6 : r ≤ 6 := by
      have hsub : R ⊆ univ.erase c_lo := fun c hc => mem_erase.mpr ⟨fun h => hlo_notR (h ▸ hc), mem_univ c⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hsum_R_ge : 2 * r + 1 ≤ ∑ c ∈ R, load c := by
      rw [← add_sum_erase R load hhiR]
      have hrest : ∑ c ∈ R.erase c_hi, 2 ≤ ∑ c ∈ R.erase c_hi, load c := sum_le_sum fun c hc => by
        have hlb := hR_lb c (mem_of_mem_erase hc)
        rw [← hload_eq_univ c_hi, ← hload_eq_univ c] at hlb; omega
      rw [sum_const, smul_eq_mul, card_erase_of_mem hhiR] at hrest; omega
    let Wa (u : Fin 13) : ℕ := (R.filter fun c => c ∈ Sch u).card
    have hsum_R_eq : ∑ c ∈ R, load c = ∑ u ∈ Q, Wa u := by
      dsimp only [load, Wa]; simp_rw [card_filter]; exact sum_comm
    have hsum_R_le8 : ∑ c ∈ R, load c ≤ 8 :=
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (hsum_load.symm ▸ hsum_need_le8)
    -- Pointwise cut bound on Wa u:
    have hWa_le : ∀ u ∈ Q, Wa u ≤ need u ∧ (Wa u = 0 ∨ Wa u + (freeSz u - need u) ≤ r) := fun u huQ => by
      refine ⟨by rw [← hSch_card u]; exact card_le_card fun c hc => (mem_filter.mp hc).2, ?_⟩
      by_cases hhit : (R.filter fun c => c ∈ Sch u).Nonempty
      · right
        obtain ⟨c₀, hc₀⟩ := hhit
        have hRc_sub : univ \ R ⊆ Sch u ∪ forbid u := fun c hc => by
          rcases hR_cl c₀ (mem_filter.mp hc₀).1 u (mem_filter.mp hc₀).2 c (mem_sdiff.mp hc).2 with h1 | h2
          · exact mem_union_left _ h1
          · dsimp only [forb'] at h2; rw [if_pos huQ] at h2; exact mem_union_right _ h2
        -- Therefore (univ \ (Sch u ∪ forbid u)) ⊆ R, and disjoint from Sch u ∩ R!
        let F_un := (univ \ forbid u) \ Sch u
        have hFun_sub : F_un ⊆ R := fun c hc => by
          by_contra hnotR
          have hm := hRc_sub (mem_sdiff.mpr ⟨mem_univ c, hnotR⟩)
          rcases mem_union.mp hm with hS | hF
          · exact (mem_sdiff.mp hc).2 hS
          · exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2 hF
        have hdj_FR : Disjoint (R.filter fun c => c ∈ Sch u) F_un :=
          disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp h2).2 (mem_filter.mp h1).2
        have hFun_card : F_un.card = freeSz u - need u := by
          have hsub : Sch u ⊆ univ \ forbid u := fun c hc =>
            mem_sdiff.mpr ⟨mem_univ c, fun hF => by
              have hd := hSch_disj u; dsimp only [forb'] at hd; rw [if_pos huQ] at hd
              exact disjoint_left.mp hd hc hF⟩
          rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSch_card u]
        have hle := card_le_card (union_subset (filter_subset (fun c => c ∈ Sch u) R) hFun_sub)
        rw [card_union_of_disjoint hdj_FR, hFun_card] at hle; exact hle
      · left; rw [not_nonempty_iff_eq_empty] at hhit
        dsimp only [Wa]; rw [hhit, card_empty]
    -- Immediate contradiction for r ≥ 4 (2*r + 1 ≥ 9 > 8)!
    have hr_le3 : r ≤ 3 := by omega
    -- Split on r = 1, 2, 3:
    interval_cases hr : r
    · -- r = 1: Wa u = 0 for every u ∈ Q!
      have h0 : ∑ u ∈ Q, Wa u = 0 := sum_eq_zero fun u huQ => by
        have ⟨hw1, hw2⟩ := hWa_le u huQ; have ⟨_, hs1, _⟩ := hslack u huQ
        rcases hw2 with h0 | hw2
        · exact h0
        · by_cases hn0 : need u = 0; omega; have := hs1 (by omega); omega
      omega
    · -- r = 2: Wa u = 0 on b₁ ∩ Q (card ≥ 3), Wa u ≤ 1 on Q \ b₁ (card ≤ 3) => sum ≤ 3 < 5!
      have hWa_b1 : ∀ u ∈ b₁ ∩ Q, Wa u = 0 := fun u hu => by
        have ⟨_, hw2⟩ := hWa_le u (mem_inter.mp hu).2
        have hs2 := (hslack u (mem_inter.mp hu).2).2.2 (mem_inter.mp hu).1
        rcases hw2 with h0 | hw2 <;> omega
      have hWa_nb1 : ∀ u ∈ Q \ b₁, Wa u ≤ 1 := fun u hu => by
        have ⟨hw1, hw2⟩ := hWa_le u (mem_sdiff.mp hu).1
        have ⟨_, hs1, _⟩ := hslack u (mem_sdiff.mp hu).1
        rcases hw2 with h0 | hw2
        · omega
        · by_cases hn0 : need u = 0; omega; have := hs1 (by omega); omega
      have hsp := sum_sdiff (inter_subset_right : b₁ ∩ Q ⊆ Q) (f := Wa)
      have hQ_sdiff_eq : Q \ (b₁ ∩ Q) = Q \ b₁ := by ext u; simp only [mem_sdiff, mem_inter]; tauto
      rw [hQ_sdiff_eq] at hsp
      have h1 : ∑ u ∈ b₁ ∩ Q, Wa u = 0 := sum_eq_zero hWa_b1
      have h2 : ∑ u ∈ Q \ b₁, Wa u ≤ (Q \ b₁).card := by
        calc _ ≤ ∑ _u ∈ Q \ b₁, 1 := sum_le_sum hWa_nb1
          _ = (Q \ b₁).card := by simp
      have hQnb1_le3 : (Q \ b₁).card ≤ 3 := by
        have hsd := card_sdiff_add_card_inter Q b₁
        have hb1VF1 := hb_inter_VF' b₁ hb₁Ext
        rw [inter_comm, hQ6'] at hsd; omega
      omega
    · -- r = 3: need ∑ Wa ≤ 6 < 7!
      -- Split on whether b₁ ⊆ Q or (b₁ ∩ VF).Nonempty!
      by_cases hb1hit : (b₁ ∩ VF).Nonempty
      · -- |b₁ ∩ Q| = 3, |Q \ b₁| = 3, and every u ∈ b₁ ∩ Q has dVF u ≥ 1!
        have hb1Q3 : (b₁ ∩ Q).card = 3 := by
          have hpos : 1 ≤ (b₁ ∩ VF).card := card_pos.mpr hb1hit
          have := hb_inter_VF' b₁ hb₁Ext; omega
        have hQnb1_3 : (Q \ b₁).card = 3 := by
          have hsd := card_sdiff_add_card_inter Q b₁
          rw [inter_comm, hQ6', hb1Q3] at hsd; omega
        -- If s ∈ b₁ ∩ Q, then dVF u ≥ 1 for ALL u ∈ Q => need u ≤ 1 on Q and need s = 0 => ∑ Wa ≤ 5!
        by_cases hsb1 : s ∈ b₁
        · have hdVF_all : ∀ u ∈ Q, 1 ≤ dVF u := fun u huQ => by
            have hdVF_s : 1 ≤ dVF s := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁Ext, hsb1, hb1hit⟩⟩
            have hmin := hs_min u huQ
            have hd3u := hd3_le4 u; omega
          have hsum5 : ∑ u ∈ Q, Wa u ≤ 5 := by
            rw [← add_sum_erase Q Wa hsQ]
            have hWs0 : Wa s = 0 := by
              have h1 := (hWa_le s hsQ).1; have hds := hdVF_all s hsQ
              dsimp only [need] at h1; rw [if_pos hsQ, if_pos rfl] at h1; omega
            have hrest : ∑ u ∈ Q.erase s, Wa u ≤ 5 := by
              calc _ ≤ ∑ _u ∈ Q.erase s, 1 := sum_le_sum fun u hu => by
                    have h1 := (hWa_le u (mem_of_mem_erase hu)).1
                    have hdu := hdVF_all u (mem_of_mem_erase hu)
                    dsimp only [need] at h1; rw [if_pos (mem_of_mem_erase hu)] at h1; omega
                _ = 5 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hsQ, hQ6']
            omega
          omega
        · -- s ∈ Q \ b₁! Use 3 * Wa u + d3 u:
          --   on b₁ ∩ Q (3 pts): 3*Wa + d3 ≤ 4
          --   on s (1 pt):       3*Wa + d3 ≤ 4
          --   on (Q \ b₁).erase s (2 pts): 3*Wa + d3 ≤ 7
          -- Total: 3 * ∑ Wa + ∑ d3 ≤ 30!
          -- And if ∑ Wa ≥ 7, some u ∈ (Q \ b₁).erase s has Wa u = 2 => din u ≥ 1 => some triple t ⊆ Q => ∑ d3 ≥ 10 => 3*∑ Wa ≤ 20!
          have hpt_b1 : ∀ u ∈ b₁ ∩ Q, 3 * Wa u + d3 u ≤ 4 := fun u hu => by
            have huQ := (mem_inter.mp hu).2; have hub1 := (mem_inter.mp hu).1
            have ⟨hw1, hw2⟩ := hWa_le u huQ; have hfr := hfree_eq u huQ; have hsp := hd3_split u huQ
            have hdvf1 : 1 ≤ dVF u := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁Ext, hub1, hb1hit⟩⟩
            have hd4u := hd3_le4 u
            dsimp only [need] at hw1 hw2; rw [if_pos huQ] at hw1 hw2; rw [if_pos hub1] at hfr
            rcases hw2 with h0 | hw2 <;> omega
          have hpt_s : 3 * Wa s + d3 s ≤ 4 := by
            have ⟨hw1, hw2⟩ := hWa_le s hsQ; have hfr := hfree_eq s hsQ; have hsp := hd3_split s hsQ
            have hd4s := hd3_le4 s
            dsimp only [need] at hw1 hw2; rw [if_pos hsQ, if_pos rfl] at hw1 hw2; rw [if_neg hsb1] at hfr
            rcases hw2 with h0 | hw2 <;> omega
          have hpt_o : ∀ u ∈ (Q \ b₁).erase s, 3 * Wa u + d3 u ≤ 7 := fun u hu => by
            have huQ := (mem_sdiff.mp (mem_of_mem_erase hu)).1
            have hunb1 := (mem_sdiff.mp (mem_of_mem_erase hu)).2
            have hune := (mem_erase.mp hu).1
            have ⟨hw1, hw2⟩ := hWa_le u huQ; have hfr := hfree_eq u huQ; have hsp := hd3_split u huQ
            have hd1 := hd3_pos_ne_s u huQ hune; have hd4u := hd3_le4 u
            dsimp only [need] at hw1 hw2; rw [if_pos huQ, if_neg hune] at hw1 hw2; rw [if_neg hunb1] at hfr
            rcases hw2 with h0 | hw2 <;> omega
          have hsum30 : 3 * ∑ u ∈ Q, Wa u + ∑ u ∈ Q, d3 u ≤ 30 := by
            have hsp1 := sum_sdiff (inter_subset_right : b₁ ∩ Q ⊆ Q) (f := fun u => 3 * Wa u + d3 u)
            have hQ_sd : Q \ (b₁ ∩ Q) = Q \ b₁ := by ext u; simp only [mem_sdiff, mem_inter]; tauto
            rw [hQ_sd] at hsp1
            have hs_in : s ∈ Q \ b₁ := mem_sdiff.mpr ⟨hsQ, hsb1⟩
            have hsp2 := add_sum_erase (Q \ b₁) (fun u => 3 * Wa u + d3 u) hs_in
            have h1 : ∑ u ∈ b₁ ∩ Q, (3 * Wa u + d3 u) ≤ 12 := by
              calc _ ≤ ∑ _u ∈ b₁ ∩ Q, 4 := sum_le_sum hpt_b1
                _ = 12 := by rw [sum_const, smul_eq_mul, hb1Q3]
            have h2 : ∑ u ∈ (Q \ b₁).erase s, (3 * Wa u + d3 u) ≤ 14 := by
              calc _ ≤ ∑ _u ∈ (Q \ b₁).erase s, 7 := sum_le_sum hpt_o
                _ = 14 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hs_in, hQnb1_3]
            have htot_eq : ∑ u ∈ Q, (3 * Wa u + d3 u) = 3 * ∑ u ∈ Q, Wa u + ∑ u ∈ Q, d3 u := by
              rw [sum_add_distrib, ← mul_sum]
            omega
          -- Some u ∈ (Q \ b₁).erase s MUST have Wa u ≥ 2 (else ∑ Wa ≤ 3*1 + 1 + 2*1 = 6 < 7)!
          have hex_u2 : ∃ u ∈ (Q \ b₁).erase s, 2 ≤ Wa u := by
            by_contra hall; push Not at hall
            have hsp1 := sum_sdiff (inter_subset_right : b₁ ∩ Q ⊆ Q) (f := Wa)
            have hQ_sd : Q \ (b₁ ∩ Q) = Q \ b₁ := by ext u; simp only [mem_sdiff, mem_inter]; tauto
            rw [hQ_sd] at hsp1
            have hs_in : s ∈ Q \ b₁ := mem_sdiff.mpr ⟨hsQ, hsb1⟩
            have hsp2 := add_sum_erase (Q \ b₁) Wa hs_in
            have h1 : ∑ u ∈ b₁ ∩ Q, Wa u ≤ 3 := by
              calc _ ≤ ∑ _u ∈ b₁ ∩ Q, 1 := sum_le_sum fun u hu => by have := hpt_b1 u hu; omega
                _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hb1Q3]
            have h2 : ∑ u ∈ (Q \ b₁).erase s, Wa u ≤ 2 := by
              calc _ ≤ ∑ _u ∈ (Q \ b₁).erase s, 1 := sum_le_sum fun u hu => by have := hall u hu; omega
                _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hs_in, hQnb1_3]
            omega
          obtain ⟨u2, hu2, hWa2⟩ := hex_u2
          have hu2Q := (mem_sdiff.mp (mem_of_mem_erase hu2)).1
          have hu2ne := (mem_erase.mp hu2).1
          have hdVF_u2 : dVF u2 = 0 := by
            have h1 := (hWa_le u2 hu2Q).1; dsimp only [need] at h1; rw [if_pos hu2Q, if_neg hu2ne] at h1; omega
          have hdin_u2 : 1 ≤ din u2 := by have := hd3_split u2 hu2Q; have := hd3_pos_ne_s u2 hu2Q hu2ne; omega
          obtain ⟨t0, ht0⟩ := card_pos.mp hdin_u2
          have ht0E := (mem_filter.mp ht0).1; have ht0Q := (mem_filter.mp ht0).2.2
          have ht0ne : t0 ≠ b₁ := fun h => by
            obtain ⟨w, hw⟩ := hb1hit; exact (mem_sdiff.mp (ht0Q (h ▸ (mem_inter.mp hw).1))).2 (mem_inter.mp hw).2
          have ht0_card : (t0 ∩ Q).card = 3 := by
            rw [inter_eq_left.mpr ht0Q]
            have hle := hb3 t0 (mem_filter.mp (mem_sdiff.mp ht0E).1).1 ht0ne
            have hge := (mem_filter.mp (mem_sdiff.mp ht0E).1).2; omega
          -- Now ∑_{u ∈ Q} d3 u = ∑_{b ∈ Ext} (b ∩ Q).card ≥ 3 (b₁) + 3 (t0) + 2*(≥ 2 other triples) = 10!
          have hsum_d3_ge10 : 10 ≤ ∑ u ∈ Q, d3 u := by
            have hdc : ∑ u ∈ Q, d3 u = ∑ b ∈ Ext, (b ∩ Q).card := by
              calc ∑ u ∈ Q, d3 u = ∑ b ∈ Ext, (Q.filter fun u => u ∈ b).card := by dsimp only [d3]; simp_rw [card_filter]; exact sum_comm
                _ = ∑ b ∈ Ext, (b ∩ Q).card := sum_congr rfl fun b _ => by congr 1; ext u; simp only [mem_filter, mem_inter]; tauto
            rw [hdc, ← add_sum_erase Ext (fun b => (b ∩ Q).card) hb₁Ext, hb1Q3]
            have ht0_er : t0 ∈ Ext.erase b₁ := mem_erase.mpr ⟨ht0ne, ht0E⟩
            rw [← add_sum_erase (Ext.erase b₁) (fun b => (b ∩ Q).card) ht0_er, ht0_card]
            have hrest : 2 * ((Ext.erase b₁).erase t0).card ≤ ∑ b ∈ (Ext.erase b₁).erase t0, (b ∩ Q).card := by
              calc 2 * ((Ext.erase b₁).erase t0).card = ∑ _b ∈ (Ext.erase b₁).erase t0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum fun b hb => by
                    have hbE := (mem_erase.mp (mem_of_mem_erase hb)).2
                    have hge3 := (mem_filter.mp (mem_sdiff.mp hbE).1).2
                    have hVF1 := hb_inter_VF' b hbE
                    have hdj : Disjoint (b ∩ Q) (b ∩ VF) := disjoint_left.mpr fun x h1 h2 =>
                      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
                    have hun : (b ∩ Q) ∪ (b ∩ VF) = b := by
                      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
                      by_cases hx : x ∈ VF <;> simp [hx]
                    have := card_union_of_disjoint hdj; rw [hun] at this; omega
            rw [card_erase_of_mem ht0_er] at hrest; omega
          omega
      · -- b₁ ⊆ Q (|b₁ ∩ Q| = 4, |Q \ b₁| = 2)!
        rw [not_nonempty_iff_eq_empty] at hb1hit
        have hb1subQ : b₁ ⊆ Q := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxVF =>
          notMem_empty x (hb1hit ▸ mem_inter.mpr ⟨hx, hxVF⟩)⟩
        have hQnb1_2 : (Q \ b₁).card = 2 := by rw [card_sdiff_of_subset hb1subQ, hQ6, hb₁4]
        -- On b₁: Wa u ≤ 3 - 2 = 1 (4 pts => sum ≤ 4).
        -- On Q \ b₁ (2 pts {x, y}): at least 2 triples in Ext.erase b₁ hit VF!
        -- Each such triple has |t ∩ Q| = 2 and |t ∩ b₁| ≤ 1, so hits Q \ b₁ in ≥ 1 point!
        -- Thus ∑_{v ∈ Q \ b₁} dVF v ≥ 2 => ∑_{v ∈ Q \ b₁} need v ≤ 2 => ∑_{u ∈ Q} Wa u ≤ 4 + 2 = 6!
        have hWa_b1 : ∀ u ∈ b₁, Wa u ≤ 1 := fun u hu => by
          have ⟨_, hw2⟩ := hWa_le u (hb1subQ hu)
          have hs2 := (hslack u (hb1subQ hu)).2.2 hu
          rcases hw2 with h0 | hw2 <;> omega
        have hsum_b1 : ∑ u ∈ b₁, Wa u ≤ 4 := by
          calc _ ≤ ∑ _u ∈ b₁, 1 := sum_le_sum hWa_b1
            _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hb₁4]
        -- Reuse the 2 VF-hitting triples argument:
        have hin_le1 : ((Ext.erase b₁).filter fun t => t ⊆ Q).card ≤ 1 := by
          by_contra hgt
          obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < ((Ext.erase b₁).filter fun t => t ⊆ Q).card)
          have hsub_t : ∀ t ∈ (Ext.erase b₁).filter fun t => t ⊆ Q, Q \ b₁ ⊆ t := fun t ht => by
            have htne := (mem_erase.mp (mem_filter.mp ht).1).1
            have htE := (mem_erase.mp (mem_filter.mp ht).1).2
            have htL := (mem_filter.mp (mem_sdiff.mp htE).1).1
            have ht3 : t.card = 3 := by have := hb3 t htL htne; have := (mem_filter.mp (mem_sdiff.mp htE).1).2; omega
            have h1 : (t ∩ b₁).card ≤ 1 := hlin t htL b₁ hb₁L htne
            have hsd := card_sdiff_add_card_inter t b₁
            have hsub' : t \ b₁ ⊆ Q \ b₁ := fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp ht).2 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
            exact (eq_of_subset_of_card_le hsub' (by omega)).symm ▸ sdiff_subset
          have hle := (card_le_card (subset_inter (hsub_t t1 ht1) (hsub_t t2 ht2))).trans
            (hlin t1 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht1).1).2).1).1
                  t2 (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp ht2).1).2).1).1 ht12)
          omega
        have hhit_ge2 : 2 ≤ ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty).card := by
          have hsp : ((Ext.erase b₁).filter fun t => t ⊆ Q).card +
              ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty).card = (Ext.erase b₁).card := by
            have hdj : Disjoint ((Ext.erase b₁).filter fun t => t ⊆ Q) ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty) :=
              disjoint_filter.mpr fun _ _ hsub ⟨w, hw⟩ => (mem_sdiff.mp (hsub (mem_inter.mp hw).1)).2 (mem_inter.mp hw).2
            have hun : ((Ext.erase b₁).filter fun t => t ⊆ Q) ∪ ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty) = Ext.erase b₁ := by
              ext t; simp only [mem_union, mem_filter]
              exact ⟨fun h => h.elim And.left And.left, fun ht => by
                by_cases h : (t ∩ VF).Nonempty; exact Or.inr ⟨ht, h⟩
                exact Or.inl ⟨ht, fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxVF => h ⟨x, mem_inter.mpr ⟨hx, hxVF⟩⟩⟩⟩⟩
            rw [← card_union_of_disjoint hdj, hun]
          omega
        have hsum_dVF_nb1 : 2 ≤ ∑ u ∈ Q \ b₁, dVF u := by
          have hdc : ∑ u ∈ Q \ b₁, dVF u = ∑ t ∈ Ext.filter (fun b => (b ∩ VF).Nonempty), ((Q \ b₁).filter fun u => u ∈ t).card := by
            dsimp only [dVF]
            calc ∑ u ∈ Q \ b₁, (Ext.filter fun b => u ∈ b ∧ (b ∩ VF).Nonempty).card
                = ∑ u ∈ Q \ b₁, ((Ext.filter fun b => (b ∩ VF).Nonempty).filter fun b => u ∈ b).card :=
                    sum_congr rfl fun _ _ => by congr 1; ext b; simp only [mem_filter]; tauto
              _ = _ := by simp_rw [card_filter]; exact sum_comm
          rw [hdc]
          have hsub_t : (Ext.erase b₁).filter (fun t => (t ∩ VF).Nonempty) ⊆ Ext.filter fun b => (b ∩ VF).Nonempty :=
            filter_subset_filter _ (erase_subset _ _)
          have h1 : ∀ t ∈ (Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty,
              1 ≤ ((Q \ b₁).filter fun u => u ∈ t).card := fun t ht => by
            have htne := (mem_erase.mp (mem_filter.mp ht).1).1
            have htE := (mem_erase.mp (mem_filter.mp ht).1).2
            have htL := (mem_filter.mp (mem_sdiff.mp htE).1).1
            have ht3 : t.card = 3 := by have := hb3 t htL htne; have := (mem_filter.mp (mem_sdiff.mp htE).1).2; omega
            have hVF1 := hb_inter_VF' t htE
            have hb1_1 : (t ∩ b₁).card ≤ 1 := hlin t htL b₁ hb₁L htne
            have hsub' : t ⊆ (t ∩ VF) ∪ (t ∩ b₁) ∪ ((Q \ b₁).filter fun u => u ∈ t) := fun x hx => by
              by_cases hxVF : x ∈ VF
              · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxVF⟩))
              · by_cases hxb1 : x ∈ b₁
                · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxb1⟩))
                · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxVF⟩, hxb1⟩, hx⟩)
            have hc := (card_le_card hsub').trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
            omega
          calc 2 ≤ ((Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty).card := hhit_ge2
            _ = ∑ _t ∈ (Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty, 1 := by simp
            _ ≤ ∑ t ∈ (Ext.erase b₁).filter fun t => (t ∩ VF).Nonempty, ((Q \ b₁).filter fun u => u ∈ t).card := sum_le_sum h1
            _ ≤ _ := sum_le_sum_of_subset hsub_t
        have hsum_nb1 : ∑ u ∈ Q \ b₁, Wa u ≤ 2 := by
          obtain ⟨x, y, hxy, hQxy⟩ := card_eq_two.mp hQnb1_2
          rw [hQxy, sum_pair hxy] at hsum_dVF_nb1 ⊢
          have hxQ := (mem_sdiff.mp (hQxy ▸ mem_insert_self _ _)).1
          have hyQ := (mem_sdiff.mp (hQxy ▸ mem_insert_of_mem (mem_singleton_self _))).1
          have hWx := (hWa_le x hxQ).1; have hWy := (hWa_le y hyQ).1
          dsimp only [need] at hWx hWy; rw [if_pos hxQ] at hWx; rw [if_pos hyQ] at hWy
          omega
        have hsp := sum_sdiff hb1subQ (f := Wa)
        omega
  refine ⟨s, Sch, hsQ, fun u huQ => ?_, hSch_out, fun u huQ => ?_, hload_le2⟩
  · rw [hSch_card u]; dsimp only [need]; rw [if_pos huQ]
  · have hd := hSch_disj u; dsimp only [forb'] at hd; rw [if_pos huQ] at hd; exact hd

/-- Complete proof of `H1` (`K_7` Fano subsystem in `T`). -/
theorem h1_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3lo hL3hi _ _ hW12 b₁ hb₁L hb₁4 hb3 _ hd4 hK7ex
  obtain ⟨K7, hK7sub, hK7card, hK7int⟩ := hK7ex
  obtain ⟨M, hML, hL3M, _, hMno⟩ := hMcore
  have hK7L3 : K7 ⊆ L3 := hK7sub.trans (erase_subset _ _)
  let VF := K7.biUnion id
  let Q := univ \ VF
  let Ext := L3 \ K7
  let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
  obtain ⟨hVF7, hQ6, hdK7_eq3, _, hno_L2_VF, hb_inter_VF, hd_ext_VF, hd2_VF⟩ :=
    fano_clique7 L hsize hlin hcov b₁ hb₁L hb₁4 hb3 hd4 K7 hK7sub hK7card hK7int
  obtain ⟨t, f, ht_inj, ht_im, hfinj, hfav⟩ :=
    fano_hall7_coloring L hlin K7 hK7L3 hL3hi hK7card hdK7_eq3 hb_inter_VF hd_ext_VF
  -- Build proper 7-coloring c3 : ↑L3 → Fin 7 and color-blocks bOf c, Sc c = t c ∪ bOf c:
  have ht_mem : ∀ c : Fin 7, t c ∈ K7 := fun c => ht_im ▸ mem_image_of_mem t (mem_univ c)
  have ht_surj : ∀ b ∈ K7, ∃ c : Fin 7, t c = b := fun b hb => by
    obtain ⟨c, _, hc⟩ := mem_image.mp (ht_im.symm ▸ hb); exact ⟨c, hc⟩
  let c3 : ↑L3 → Fin 7 := fun b =>
    if h : b.1 ∈ K7 then (ht_surj b.1 h).choose else f ⟨b.1, mem_sdiff.mpr ⟨b.2, h⟩⟩
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hint => by
    dsimp only [c3]
    by_cases hA : A.1 ∈ K7
    · by_cases hB : B.1 ∈ K7
      · rw [dif_pos hA, dif_pos hB]; intro hc
        exact hAB (Subtype.ext ((ht_surj A.1 hA).choose_spec.symm.trans (hc ▸ (ht_surj B.1 hB).choose_spec)))
      · rw [dif_pos hA, dif_neg hB]; intro hc
        have hd := hfav ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
        rw [← hc, (ht_surj A.1 hA).choose_spec] at hd
        obtain ⟨w, hw⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hw).2 (mem_inter.mp hw).1
    · by_cases hB : B.1 ∈ K7
      · rw [dif_neg hA, dif_pos hB]; intro hc
        have hd := hfav ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩
        rw [hc, (ht_surj B.1 hB).choose_spec] at hd
        obtain ⟨w, hw⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
      · rw [dif_neg hA, dif_neg hB]; intro hc
        have hEq : (⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ : ↑(L3 \ K7)) = ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩ := hfinj hc
        exact hAB (Subtype.ext (congrArg (fun x : ↑(L3 \ K7) => x.1) hEq))
  let bOf : Fin 7 → Finset (Fin 13) := fun c => if h : ∃ b : ↑Ext, f b = c then h.choose.1 else ∅
  have hbOf_eq : ∀ b : ↑Ext, bOf (f b) = b.1 := fun b => by
    dsimp only [bOf]; rw [dif_pos ⟨b, rfl⟩]
    exact congrArg Subtype.val (hfinj (⟨b, rfl⟩ : ∃ x : ↑Ext, f x = f b).choose_spec)
  let Sc (c : Fin 7) : Finset (Fin 13) := t c ∪ bOf c
  have hA_sub_Sc : ∀ A : ↑L3, A.1 ⊆ Sc (c3 A) := fun A => by
    dsimp only [c3, Sc]
    by_cases hA : A.1 ∈ K7
    · rw [dif_pos hA, (ht_surj A.1 hA).choose_spec]; exact subset_union_left
    · rw [dif_neg hA, hbOf_eq ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩]; exact subset_union_right
  -- Part 3: 7-list-edge-coloring of EQQ!
  obtain ⟨col, hcol_b, hcol_p⟩ := eqq_list_edge_color L hsize hlin hcov b₁ hb₁L hb₁4 hb3 hd4 hL3hi
    K7 hK7sub hK7card hQ6 Ext rfl hb_inter_VF f hfinj
  -- Part 4: Unweighted cross-edge schedule on Q with load ≤ 2 per color!
  let forb (u : Fin 13) : Finset (Fin 7) :=
    (univ.filter fun c : Fin 7 => u ∈ bOf c) ∪ ((EQQ.filter fun e => u ∈ e).image col)
  have hforb_card : ∀ u ∈ Q, (forb u).card =
      (EQQ.filter fun e => u ∈ e).card + (Ext.filter fun b => u ∈ b).card := fun u _ => by
    have hdj : Disjoint (univ.filter fun c : Fin 7 => u ∈ bOf c) ((EQQ.filter fun e => u ∈ e).image col) :=
      disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨e, he, rfl⟩ := mem_image.mp h2
        have hu_b := (mem_filter.mp h1).2
        have hex : ∃ b : ↑Ext, f b = col e := by
          by_contra hno; dsimp only [bOf] at hu_b; rw [dif_neg hno] at hu_b; exact notMem_empty _ hu_b
        obtain ⟨b, hb⟩ := hex; rw [← hb, hbOf_eq] at hu_b
        exact hcol_b e (mem_filter.mp he).1 b ⟨u, mem_inter.mpr ⟨(mem_filter.mp he).2, hu_b⟩⟩ hb.symm
    have h1 : (univ.filter fun c : Fin 7 => u ∈ bOf c).card = (Ext.filter fun b => u ∈ b).card := by
      refine card_bij (fun c _ => bOf c)
        (fun c hc => by
          have hub := (mem_filter.mp hc).2
          have hex : ∃ b : ↑Ext, f b = c := by
            by_contra hno; dsimp only [bOf] at hub; rw [dif_neg hno] at hub; exact notMem_empty _ hub
          obtain ⟨b, rfl⟩ := hex; rw [hbOf_eq] at hub ⊢; exact mem_filter.mpr ⟨b.2, hub⟩)
        (fun c₁ h1 c₂ h2 heq => by
          have hex1 : ∃ b : ↑Ext, f b = c₁ := by
            have hub := (mem_filter.mp h1).2; by_contra hno; dsimp only [bOf] at hub; rw [dif_neg hno] at hub; exact notMem_empty _ hub
          have hex2 : ∃ b : ↑Ext, f b = c₂ := by
            have hub := (mem_filter.mp h2).2; by_contra hno; dsimp only [bOf] at hub; rw [dif_neg hno] at hub; exact notMem_empty _ hub
          obtain ⟨b₁', rfl⟩ := hex1; obtain ⟨b₂', rfl⟩ := hex2
          rw [hbOf_eq, hbOf_eq] at heq; exact congrArg f (Subtype.ext heq))
        (fun b hb => ⟨f ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, by rw [hbOf_eq]; exact (mem_filter.mp hb).2⟩, hbOf_eq _⟩)
    have h2 : ((EQQ.filter fun e => u ∈ e).image col).card = (EQQ.filter fun e => u ∈ e).card :=
      card_image_of_injOn fun e₁ h1 e₂ h2 heq => by
        by_contra hne
        exact hcol_p e₁ (mem_filter.mp (mem_coe.mp h1)).1 e₂ (mem_filter.mp (mem_coe.mp h2)).1 hne
          ⟨u, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp h1)).2, (mem_filter.mp (mem_coe.mp h2)).2⟩⟩ heq
    rw [card_union_of_disjoint hdj, h1, h2, add_comm]
  obtain ⟨s, Sch, hsQ, hSch_card, hSch_out, hSch_disj, hload_le2⟩ :=
    cross_schedule_cap2 L hsize hlin hcov hL3lo hW12 b₁ hb₁L hb₁4 hb3 hd4 K7 hK7sub hK7card hVF7 hQ6 hb_inter_VF forb hforb_card
  -- Part 5: Build sequential cross-matchings Mc : Fin 7 → Finset (Finset (Fin 13)) with ZERO duplicate edges across colors!
  let dVF (u : Fin 13) : ℕ := (Ext.filter fun b => u ∈ b ∧ (b ∩ VF).Nonempty).card
  -- Helper: for any u ∈ Q, the number of w ∈ VF with {u, w} ∉ L is ≤ dVF u!
  have hnon_L2_VF_le : ∀ u ∈ Q, (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∉ L).card ≤ dVF u := fun u huQ => by
    have hcov_bad : ∀ w ∈ VF.filter fun w => ({u, w} : Finset (Fin 13)) ∉ L,
        ∃ b ∈ Ext.filter (fun b => u ∈ b ∧ (b ∩ VF).Nonempty), w ∈ b := fun w hw => by
      have hwVF := (mem_filter.mp hw).1; have hnotL := (mem_filter.mp hw).2
      have huw : u ≠ w := fun h => (mem_sdiff.mp huQ).2 (h ▸ hwVF)
      obtain ⟨b, hbL, hub, hwb⟩ := hcov u w huw
      have hb2 : b.card ≠ 2 := fun h2 => hnotL (by
        have heq : b = {u, w} := (eq_of_subset_of_card_le (insert_subset hub (singleton_subset_iff.mpr hwb)) (by rw [card_pair huw, h2])).symm
        exact heq ▸ hbL)
      have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hbL, by have := hsize b hbL; omega⟩
      have hbnotK : b ∉ K7 := fun hK => (mem_sdiff.mp huQ).2 (mem_biUnion.mpr ⟨b, hK, hub⟩)
      exact ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hbnotK⟩, hub, ⟨w, mem_inter.mpr ⟨hwb, hwVF⟩⟩⟩, hwb⟩
    exact card_le_card_of_injOn (fun w => if h : w ∈ VF.filter fun w => ({u, w} : Finset (Fin 13)) ∉ L then (hcov_bad w h).choose else ∅)
      (fun w hw => by have h' := mem_coe.mp hw; dsimp only; rw [dif_pos h']; exact mem_coe.mpr (hcov_bad w h').choose_spec.1)
      (fun w1 h1 w2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set b := (hcov_bad w1 h1').choose
        have hbE : b ∈ Ext := (mem_filter.mp (hcov_bad w1 h1').choose_spec.1).1
        have hw1b : w1 ∈ b ∩ VF := mem_inter.mpr ⟨(hcov_bad w1 h1').choose_spec.2, (mem_filter.mp h1').1⟩
        have hw2b : w2 ∈ b ∩ VF := mem_inter.mpr ⟨heq ▸ (hcov_bad w2 h2').choose_spec.2, (mem_filter.mp h2').1⟩
        by_contra hne
        have h2 : 2 ≤ (b ∩ VF).card := by rw [← card_pair hne]; exact card_le_card (insert_subset hw1b (singleton_subset_iff.mpr hw2b))
        have h1 : (b ∩ VF).card ≤ 1 := hb_inter_VF b hbE
        omega)
  -- For every c : Fin 7, |(VF \ Sc c)| ≥ 3!
  have hVF_rem_ge3 : ∀ c : Fin 7, 3 ≤ (VF \ Sc c).card := fun c => by
    have htc3 : (t c).card = 3 := by
      have htK := ht_mem c; have htne := (mem_erase.mp (hK7sub htK)).1
      have htL := (mem_filter.mp (hK7L3 htK)).1; have hge := (mem_filter.mp (hK7L3 htK)).2
      have hle := hb3 (t c) htL htne; omega
    have hbVF1 : (bOf c ∩ VF).card ≤ 1 := by
      by_cases hex : ∃ b : ↑Ext, f b = c
      · obtain ⟨b, rfl⟩ := hex; rw [hbOf_eq]; exact hb_inter_VF b.1 b.2
      · dsimp only [bOf]; rw [dif_neg hex, empty_inter, card_empty]; omega
    have hSc_VF_le4 : (Sc c ∩ VF).card ≤ 4 := by
      have hsub : Sc c ∩ VF ⊆ t c ∪ (bOf c ∩ VF) := fun x hx => by
        rcases mem_union.mp (mem_inter.mp hx).1 with h1 | h2
        · exact mem_union_left _ h1
        · exact mem_union_right _ (mem_inter.mpr ⟨h2, (mem_inter.mp hx).2⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hsd := card_sdiff_add_card_inter VF (Sc c)
    rw [inter_comm, hVF7] at hsd; omega
  -- Sequential construction of Mc for k = 0..7!
  have hseq : ∀ k : ℕ, k ≤ 7 →
      ∃ Mc : Fin 7 → Finset (Finset (Fin 13)),
        (∀ c : Fin 7, k ≤ c.1 → Mc c = ∅) ∧
        (∀ c : Fin 7, c.1 < k →
          (∀ e ∈ Mc c, e ∈ L ∧ e.card = 2 ∧ Disjoint e (Sc c) ∧ (e ∩ VF).Nonempty ∧ (e ∩ Q).Nonempty) ∧
          (∀ e₁ ∈ Mc c, ∀ e₂ ∈ Mc c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ u ∈ Q, c ∈ Sch u → ∃ w ∈ VF \ Sc c, {u, w} ∈ Mc c) ∧
          (∀ e ∈ Mc c, ∀ u ∈ Q, u ∈ e → c ∈ Sch u)) ∧
        (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (Mc c₁) (Mc c₂)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun _ _ => rfl, fun c hc => by omega, fun _ _ _ => disjoint_empty_left _⟩
    | succ k ih =>
      intro hk7
      obtain ⟨Mc0, hMc0_hi, hMc0_lo, hMc0_dj⟩ := ih (by omega)
      let ck : Fin 7 := ⟨k, hk7⟩
      let Used : Finset (Finset (Fin 13)) := univ.biUnion Mc0
      let Ak : Finset (Fin 13) := Q.filter fun u => ck ∈ Sch u
      have hAk_le2 : Ak.card ≤ 2 := hload_le2 ck
      -- For every u ∈ Ak, compute available w ∈ VF \ Sc ck with {u, w} ∈ L ∧ {u, w} ∉ Used!
      let Avail (u : Fin 13) : Finset (Fin 13) :=
        (VF \ Sc ck).filter fun w => ({u, w} : Finset (Fin 13)) ∈ L ∧ ({u, w} : Finset (Fin 13)) ∉ Used
      have hAvail_ge2 : ∀ u ∈ Ak, 2 ≤ (Avail u).card := fun u hu => by
        have huQ := (mem_filter.mp hu).1; have hckS := (mem_filter.mp hu).2
        have hpos : 1 ≤ (Sch u).card := card_pos.mpr ⟨ck, hckS⟩
        have hneed_eq : (Sch u).card = 2 - dVF u - (if u = s then 1 else 0) := hSch_card u huQ
        have hdVF_le1 : dVF u ≤ 1 := by omega
        -- Used edges at u come ONLY from colors c ∈ Sch u with c ≠ ck (at most (Sch u).card - 1 = 1 - dVF u)!
        let BadUsed := (VF \ Sc ck).filter fun w => ({u, w} : Finset (Fin 13)) ∈ Used
        have hBadUsed_le : BadUsed.card ≤ 1 - dVF u := by
          have htoC : ∀ w ∈ BadUsed, ∃ c ∈ (Sch u).erase ck, ({u, w} : Finset (Fin 13)) ∈ Mc0 c := fun w hw => by
            obtain ⟨c, _, hMc⟩ := mem_biUnion.mp (mem_filter.mp hw).2
            have hck_lt : c.1 < k := by
              by_contra hge; rw [hMc0_hi c (by omega)] at hMc; exact notMem_empty _ hMc
            have hcne : c ≠ ck := fun h => by have := congrArg Fin.val h; change c.1 = k at this; omega
            have hcS := (hMc0_lo c hck_lt).2.2.2 {u, w} hMc u huQ (mem_insert_self _ _)
            exact ⟨c, mem_erase.mpr ⟨hcne, hcS⟩, hMc⟩
          have hle := card_le_card_of_injOn (fun w => if h : w ∈ BadUsed then (htoC w h).choose else 0)
            (fun w hw => by have h' := mem_coe.mp hw; dsimp only; rw [dif_pos h']; exact mem_coe.mpr (htoC w h').choose_spec.1)
            (fun w1 h1 w2 h2 heq => by
              have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
              dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
              set c := (htoC w1 h1').choose
              have hc_lt : c.1 < k := by
                by_contra hge; have hm := (htoC w1 h1').choose_spec.2
                rw [hMc0_hi c (by omega)] at hm; exact notMem_empty _ hm
              have h1m := (htoC w1 h1').choose_spec.2
              have h2m : ({u, w2} : Finset (Fin 13)) ∈ Mc0 c := heq ▸ (htoC w2 h2').choose_spec.2
              by_contra hne
              have hene : ({u, w1} : Finset (Fin 13)) ≠ {u, w2} := fun h => by
                have hm : w1 ∈ ({u, w2} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp hm with rfl | hw
                · exact (mem_sdiff.mp huQ).2 (mem_sdiff.mp (mem_filter.mp h1').1).1
                · exact hne (mem_singleton.mp hw)
              exact disjoint_left.mp ((hMc0_lo c hc_lt).2.1 _ h1m _ h2m hene) (mem_insert_self _ _) (mem_insert_self _ _))
          rw [card_erase_of_mem hckS, hneed_eq] at hle; omega
        have hBadNotL_le : ((VF \ Sc ck).filter fun w => ({u, w} : Finset (Fin 13)) ∉ L).card ≤ dVF u :=
          (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hnon_L2_VF_le u huQ)
        have hcov_all : VF \ Sc ck ⊆ Avail u ∪ ((VF \ Sc ck).filter fun w => ({u, w} : Finset (Fin 13)) ∉ L) ∪ BadUsed := fun w hw => by
          by_cases hL : ({u, w} : Finset (Fin 13)) ∈ L
          · by_cases hU : ({u, w} : Finset (Fin 13)) ∈ Used
            · exact mem_union_right _ (mem_filter.mpr ⟨hw, hU⟩)
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hL, hU⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hL⟩))
        have hc := (card_le_card hcov_all).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        have h3 := hVF_rem_ge3 ck; omega
      -- Build matching Mk on Ak (card ≤ 2) into Avail u!
      have hex_Mk : ∃ Mk : Finset (Finset (Fin 13)),
          (∀ e ∈ Mk, e ∈ L ∧ e.card = 2 ∧ Disjoint e (Sc ck) ∧ (e ∩ VF).Nonempty ∧ (e ∩ Q).Nonempty ∧ e ∉ Used) ∧
          (∀ e₁ ∈ Mk, ∀ e₂ ∈ Mk, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ u ∈ Ak, ∃ w ∈ VF \ Sc ck, {u, w} ∈ Mk) ∧
          (∀ e ∈ Mk, ∀ u ∈ Q, u ∈ e → ck ∈ Sch u) := by
        have hmk_edge : ∀ u ∈ Ak, ∀ w ∈ Avail u,
            ({u, w} : Finset (Fin 13)) ∈ L ∧ ({u, w} : Finset (Fin 13)).card = 2 ∧
            Disjoint ({u, w} : Finset (Fin 13)) (Sc ck) ∧
            (({u, w} : Finset (Fin 13)) ∩ VF).Nonempty ∧ (({u, w} : Finset (Fin 13)) ∩ Q).Nonempty ∧
            ({u, w} : Finset (Fin 13)) ∉ Used := fun u hu w hw => by
          have huQ := (mem_filter.mp hu).1; have hckS := (mem_filter.mp hu).2
          have hwVF := (mem_sdiff.mp (mem_filter.mp hw).1).1; have hwnotSc := (mem_sdiff.mp (mem_filter.mp hw).1).2
          have huw : u ≠ w := fun h => (mem_sdiff.mp huQ).2 (h ▸ hwVF)
          have hunotSc : u ∉ Sc ck := fun hm => by
            rcases mem_union.mp hm with h1 | h2
            · exact (mem_sdiff.mp huQ).2 (mem_biUnion.mpr ⟨t ck, ht_mem ck, h1⟩)
            · exact disjoint_left.mp (hSch_disj u huQ) hckS (mem_union_left _ (mem_filter.mpr ⟨mem_univ ck, h2⟩))
          refine ⟨(mem_filter.mp hw).2.1, card_pair huw, disjoint_left.mpr fun x hx => ?_,
            ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hwVF⟩⟩,
            ⟨u, mem_inter.mpr ⟨mem_insert_self _ _, huQ⟩⟩, (mem_filter.mp hw).2.2⟩
          rcases mem_insert.mp hx with rfl | hx'
          · exact hunotSc
          · exact (mem_singleton.mp hx') ▸ hwnotSc
        interval_cases hAkc : Ak.card
        · have hAke : Ak = ∅ := card_eq_zero.mp hAkc
          exact ⟨∅, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
            fun u hu => absurd (hAke ▸ hu) (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
        · obtain ⟨u, hAke⟩ := card_eq_one.mp hAkc
          have huA : u ∈ Ak := hAke.symm ▸ mem_singleton_self u
          obtain ⟨w, hw⟩ := card_pos.mp (by have := hAvail_ge2 u huA; omega : 0 < (Avail u).card)
          refine ⟨{{u, w}}, fun e he => (mem_singleton.mp he) ▸ hmk_edge u huA w hw,
            fun e₁ h1 e₂ h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne,
            fun u' hu' => ⟨w, (mem_filter.mp hw).1, (mem_singleton.mp (hAke ▸ hu')).symm ▸ mem_singleton_self _⟩,
            fun e he u' hu'Q hu'e => ?_⟩
          rw [mem_singleton.mp he] at hu'e
          rcases mem_insert.mp hu'e with rfl | h'
          · exact (mem_filter.mp huA).2
          · exact absurd ((mem_singleton.mp h') ▸ (mem_sdiff.mp (mem_filter.mp hw).1).1) (mem_sdiff.mp hu'Q).2
        · obtain ⟨u1, u2, hu12, hAke⟩ := card_eq_two.mp hAkc
          have hu1A : u1 ∈ Ak := hAke.symm ▸ mem_insert_self _ _
          have hu2A : u2 ∈ Ak := hAke.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          obtain ⟨w1, hw1⟩ := card_pos.mp (by have := hAvail_ge2 u1 hu1A; omega : 0 < (Avail u1).card)
          have h2pos : 0 < ((Avail u2).erase w1).card := by
            have := hAvail_ge2 u2 hu2A
            by_cases hm : w1 ∈ Avail u2
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨w2, hw2er⟩ := card_pos.mp h2pos
          have hw21 : w2 ≠ w1 := (mem_erase.mp hw2er).1; have hw2 : w2 ∈ Avail u2 := (mem_erase.mp hw2er).2
          have hdj12 : Disjoint ({u1, w1} : Finset (Fin 13)) {u2, w2} := disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with rfl | h1'
            · rcases mem_insert.mp h2 with rfl | h2'
              · exact hu12 rfl
              · exact (mem_sdiff.mp (mem_filter.mp hu1A).1).2 ((mem_singleton.mp h2') ▸ (mem_sdiff.mp (mem_filter.mp hw2).1).1)
            · have hxw : x = w1 := mem_singleton.mp h1'; subst hxw
              rcases mem_insert.mp h2 with h2' | h2'
              · exact (mem_sdiff.mp (mem_filter.mp hu2A).1).2 (h2' ▸ (mem_sdiff.mp (mem_filter.mp hw1).1).1)
              · exact hw21 (mem_singleton.mp h2').symm
          refine ⟨{{u1, w1}, {u2, w2}}, fun e he => ?_, fun e₁ h1 e₂ h2 hne => ?_, fun u' hu' => ?_, fun e he u' hu'Q hu'e => ?_⟩
          · rcases mem_insert.mp he with rfl | h2; exact hmk_edge u1 hu1A w1 hw1
            exact (mem_singleton.mp h2) ▸ hmk_edge u2 hu2A w2 hw2
          · rcases mem_insert.mp h1 with rfl | h1'
            · rcases mem_insert.mp h2 with rfl | h2'
              · exact absurd rfl hne
              · exact (mem_singleton.mp h2') ▸ hdj12
            · rw [mem_singleton.mp h1'] at hne ⊢
              rcases mem_insert.mp h2 with rfl | h2'
              · exact hdj12.symm
              · exact absurd (mem_singleton.mp h2').symm hne
          · rw [hAke] at hu'
            rcases mem_insert.mp hu' with rfl | h2
            · exact ⟨w1, (mem_filter.mp hw1).1, mem_insert_self _ _⟩
            · exact ⟨w2, (mem_filter.mp hw2).1, (mem_singleton.mp h2).symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
          · rcases mem_insert.mp he with rfl | h2
            · rcases mem_insert.mp hu'e with rfl | h'
              · exact (mem_filter.mp hu1A).2
              · exact absurd ((mem_singleton.mp h') ▸ (mem_sdiff.mp (mem_filter.mp hw1).1).1) (mem_sdiff.mp hu'Q).2
            · rw [mem_singleton.mp h2] at hu'e
              rcases mem_insert.mp hu'e with rfl | h'
              · exact (mem_filter.mp hu2A).2
              · exact absurd ((mem_singleton.mp h') ▸ (mem_sdiff.mp (mem_filter.mp hw2).1).1) (mem_sdiff.mp hu'Q).2
      obtain ⟨Mk, hMk_e, hMk_m, hMk_c, hMk_S⟩ := hex_Mk
      refine ⟨fun c => if c = ck then Mk else Mc0 c, fun c hc => ?_, fun c hc => ?_, fun c₁ c₂ hne => ?_⟩
      · dsimp only; rw [if_neg (fun h => by have := congrArg Fin.val h; change c.1 = k at this; omega)]; exact hMc0_hi c (by omega)
      · dsimp only
        by_cases hcck : c = ck
        · subst hcck; rw [if_pos rfl]
          exact ⟨fun e he => let p := hMk_e e he; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩,
            hMk_m, fun u huQ hckS => hMk_c u (mem_filter.mpr ⟨huQ, hckS⟩), hMk_S⟩
        · rw [if_neg hcck]; exact hMc0_lo c (by have : c.1 ≠ k := fun h => hcck (Fin.ext h); omega)
      · dsimp only
        by_cases h1 : c₁ = ck
        · subst h1; rw [if_pos rfl, if_neg hne.symm]
          exact disjoint_left.mpr fun e he1 he2 => (hMk_e e he1).2.2.2.2.2 (mem_biUnion.mpr ⟨c₂, mem_univ c₂, he2⟩)
        · by_cases h2 : c₂ = ck
          · subst h2; rw [if_neg h1, if_pos rfl]
            exact disjoint_right.mpr fun e he2 he1 => (hMk_e e he2).2.2.2.2.2 (mem_biUnion.mpr ⟨c₁, mem_univ c₁, he1⟩)
          · rw [if_neg h1, if_neg h2]; exact hMc0_dj c₁ c₂ hne
  obtain ⟨Mc, _, hMc_ok, hMc_dj⟩ := hseq 7 (le_refl 7)
  -- Assemble N c = (EQQ.filter (col · = c)) ∪ Mc c!
  let N (c : Fin 7) : Finset (Finset (Fin 13)) := (EQQ.filter fun e => col e = c) ∪ Mc c
  have hN_match : ∀ c : Fin 7, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun c e₁ h1 e₂ h2 hne => by
    rcases mem_union.mp h1 with h1q | h1m
    · rcases mem_union.mp h2 with h2q | h2m
      · by_contra hndj; rw [not_disjoint_iff] at hndj
        exact hcol_p e₁ (mem_filter.mp h1q).1 e₂ (mem_filter.mp h2q).1 hne
          (let ⟨w, h1, h2⟩ := hndj; ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩) ((mem_filter.mp h1q).2.trans (mem_filter.mp h2q).2.symm)
      · refine disjoint_left.mpr fun u hu1 hu2 => ?_
        have huQ : u ∈ Q := (mem_filter.mp (mem_filter.mp h1q).1).2.2 hu1
        have hcS := (hMc_ok c c.2).2.2.2 e₂ h2m u huQ hu2
        exact disjoint_left.mp (hSch_disj u huQ) hcS
          (mem_union_right _ (mem_image.mpr ⟨e₁, mem_filter.mpr ⟨(mem_filter.mp h1q).1, hu1⟩, (mem_filter.mp h1q).2⟩))
    · rcases mem_union.mp h2 with h2q | h2m
      · refine disjoint_right.mpr fun u hu2 hu1 => ?_
        have huQ : u ∈ Q := (mem_filter.mp (mem_filter.mp h2q).1).2.2 hu2
        have hcS := (hMc_ok c c.2).2.2.2 e₁ h1m u huQ hu1
        exact disjoint_left.mp (hSch_disj u huQ) hcS
          (mem_union_right _ (mem_image.mpr ⟨e₂, mem_filter.mpr ⟨(mem_filter.mp h2q).1, hu2⟩, (mem_filter.mp h2q).2⟩))
      · exact (hMc_ok c c.2).2.1 e₁ h1m e₂ h2m hne
  have hN_disj_A : ∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e := fun A e he => by
    rcases mem_union.mp he with heq | hem
    · by_cases hAK : A.1 ∈ K7
      · refine disjoint_left.mpr fun u huA hue => (mem_sdiff.mp ((mem_filter.mp (mem_filter.mp heq).1).2.2 hue)).2
          (mem_biUnion.mpr ⟨A.1, hAK, huA⟩)
      · have hfc : f ⟨A.1, mem_sdiff.mpr ⟨A.2, hAK⟩⟩ = c3 A := by dsimp only [c3]; rw [dif_neg hAK]
        refine disjoint_left.mpr fun u huA hue => hcol_b e (mem_filter.mp heq).1 ⟨A.1, mem_sdiff.mpr ⟨A.2, hAK⟩⟩
          ⟨u, mem_inter.mpr ⟨hue, huA⟩⟩ ((mem_filter.mp heq).2.trans hfc.symm)
    · exact ((hMc_ok (c3 A) (c3 A).2).1 e hem).2.2.1.symm.mono_left (hA_sub_Sc A)
  -- Remaining degree bounds:
  --   v ∈ VF: rem v ≤ 6
  --   v ∈ Q \ {s}: rem v ≤ 5
  --   v = s: rem s ≤ 6
  have hrem_Q : ∀ u ∈ Q, ((M.filter fun e => e.card = 2 ∧ u ∈ e) \ univ.biUnion N).card ≤
      if u = s then 6 else 5 := fun u huQ => by
    let LVF := L.filter fun e => e.card = 2 ∧ u ∈ e ∧ (e ∩ VF).Nonempty
    -- Count LVF \ (univ.biUnion Mc)!
    have hsub_rem : (M.filter fun e => e.card = 2 ∧ u ∈ e) \ univ.biUnion N ⊆ LVF \ (univ.biUnion Mc) := fun e he => by
      have heM := (mem_filter.mp (mem_sdiff.mp he).1).1
      have he2 := (mem_filter.mp (mem_sdiff.mp he).1).2.1
      have hue := (mem_filter.mp (mem_sdiff.mp he).1).2.2
      have hnotN := (mem_sdiff.mp he).2
      have heL := hML heM
      have hhitVF : (e ∩ VF).Nonempty := by
        by_contra hno
        have heQ : e ⊆ Q := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxVF => hno ⟨x, mem_inter.mpr ⟨hx, hxVF⟩⟩⟩
        have heEQQ : e ∈ EQQ := mem_filter.mpr ⟨heL, he2, heQ⟩
        exact hnotN (mem_biUnion.mpr ⟨col e, mem_univ _, mem_union_left _ (mem_filter.mpr ⟨heEQQ, rfl⟩)⟩)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2, hue, hhitVF⟩, fun hMc => ?_⟩
      obtain ⟨c, _, heMc⟩ := mem_biUnion.mp hMc
      exact hnotN (mem_biUnion.mpr ⟨c, mem_univ c, mem_union_right _ heMc⟩)
    -- Every c ∈ Sch u puts a distinct edge {u, w_c} ∈ LVF ∩ Mc c!
    have hcov_ge : (Sch u).card ≤ (LVF ∩ univ.biUnion Mc).card := by
      let g (c : Fin 7) : Finset (Fin 13) :=
        if h : c ∈ Sch u then {u, ((hMc_ok c c.2).2.2.1 u huQ h).choose} else ∅
      have hginj : Set.InjOn g (Sch u : Set (Fin 7)) := fun c1 h1 c2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        have hm1 := ((hMc_ok c1 c1.2).2.2.1 u huQ h1').choose_spec.2
        have hm2 := ((hMc_ok c2 c2.2).2.2.1 u huQ h2').choose_spec.2
        by_contra hne
        exact disjoint_left.mp (hMc_dj c1 c2 hne) hm1 (heq ▸ hm2)
      calc (Sch u).card = ((Sch u).image g).card := (card_image_of_injOn hginj).symm
        _ ≤ (LVF ∩ univ.biUnion Mc).card := card_le_card fun e he => by
            obtain ⟨c, hcS, rfl⟩ := mem_image.mp he
            dsimp only [g]; rw [dif_pos hcS]
            have hspec := ((hMc_ok c c.2).2.2.1 u huQ hcS).choose_spec
            have heInfo := (hMc_ok c c.2).1 _ hspec.2
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨heInfo.1, heInfo.2.1, mem_insert_self _ _, heInfo.2.2.2.1⟩,
              mem_biUnion.mpr ⟨c, mem_univ c, hspec.2⟩⟩
    -- LVF.card ≤ 7 - dVF u (since each edge in LVF is {u, w} with w ∈ VF and {u, w} ∈ L)!
    have hLVF_le : LVF.card + dVF u ≤ 7 := by
      have hLVF_eq : LVF.card = (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∈ L).card := by
        refine card_bij (fun e _ => if h : (e ∩ VF).Nonempty then h.choose else 0)
          (fun e he => by
            have hne := (mem_filter.mp he).2.2.2
            rw [dif_pos hne]
            set w := hne.choose
            have hwVF := (mem_inter.mp hne.choose_spec).2
            have hwe := (mem_inter.mp hne.choose_spec).1
            have huw : u ≠ w := fun h => (mem_sdiff.mp huQ).2 (h ▸ hwVF)
            have heq : e = {u, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp he).2.2.1 (singleton_subset_iff.mpr hwe))
              (by rw [card_pair huw, (mem_filter.mp he).2.1])).symm
            exact mem_filter.mpr ⟨hwVF, heq ▸ (mem_filter.mp he).1⟩)
          (fun e1 h1 e2 h2 heq => by
            have hne1 := (mem_filter.mp h1).2.2.2; have hne2 := (mem_filter.mp h2).2.2.2
            rw [dif_pos hne1, dif_pos hne2] at heq
            have hw1VF := (mem_inter.mp hne1.choose_spec).2
            have huw1 : u ≠ hne1.choose := fun h => (mem_sdiff.mp huQ).2 (h ▸ hw1VF)
            have he1 : e1 = {u, hne1.choose} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2.2.1 (singleton_subset_iff.mpr (mem_inter.mp hne1.choose_spec).1))
              (by rw [card_pair huw1, (mem_filter.mp h1).2.1])).symm
            have he2 : e2 = {u, hne2.choose} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2.2.1 (singleton_subset_iff.mpr (mem_inter.mp hne2.choose_spec).1))
              (by rw [card_pair (heq ▸ huw1), (mem_filter.mp h2).2.1])).symm
            rw [he1, he2, heq])
          (fun w hw => by
            have hwVF := (mem_filter.mp hw).1; have hwL := (mem_filter.mp hw).2
            have huw : u ≠ w := fun h => (mem_sdiff.mp huQ).2 (h ▸ hwVF)
            have heLVF : ({u, w} : Finset (Fin 13)) ∈ LVF := mem_filter.mpr
              ⟨hwL, card_pair huw, mem_insert_self _ _, ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hwVF⟩⟩⟩
            refine ⟨{u, w}, heLVF, ?_⟩
            have hne : (({u, w} : Finset (Fin 13)) ∩ VF).Nonempty := ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hwVF⟩⟩
            rw [dif_pos hne]
            have hm := hne.choose_spec
            rcases mem_insert.mp (mem_inter.mp hm).1 with h | h
            · exact absurd (h ▸ (mem_inter.mp hm).2) (mem_sdiff.mp huQ).2
            · exact mem_singleton.mp h)
      have hsp_VF : (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∈ L).card +
          (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∉ L).card = 7 := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∈ L) ∪
            (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∉ L) = VF := by
          ext w; simp only [mem_union, mem_filter]
          exact ⟨fun h => h.elim And.left And.left, fun hw => by by_cases h : ({u, w} : Finset (Fin 13)) ∈ L; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩⟩
        rw [hun, hVF7]
      have hbad : dVF u ≤ (VF.filter fun w => ({u, w} : Finset (Fin 13)) ∉ L).card := by
        refine card_le_card_of_injOn (fun b => if h : (b ∩ VF).Nonempty then h.choose else 0)
          (fun b hb => by
            have hb' := mem_coe.mp hb
            have hbE := (mem_filter.mp hb').1
            have hub := (mem_filter.mp hb').2.1
            have hne := (mem_filter.mp hb').2.2
            dsimp only; rw [dif_pos hne]
            have hwb := (mem_inter.mp hne.choose_spec).1
            have hwVF := (mem_inter.mp hne.choose_spec).2
            refine mem_coe.mpr (mem_filter.mpr ⟨hwVF, fun hpairL => ?_⟩)
            have huw : u ≠ hne.choose := fun h => (mem_sdiff.mp huQ).2 (h ▸ hwVF)
            have hbL := (mem_filter.mp (mem_sdiff.mp hbE).1).1
            have hb3ge := (mem_filter.mp (mem_sdiff.mp hbE).1).2
            have hbne : b ≠ {u, hne.choose} := fun h => by rw [h, card_pair huw] at hb3ge; omega
            have h2 : 2 ≤ (b ∩ {u, hne.choose}).card := by
              rw [← card_pair huw]
              exact card_le_card (insert_subset (mem_inter.mpr ⟨hub, mem_insert_self _ _⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwb, mem_insert_of_mem (mem_singleton_self _)⟩)))
            have h1 := hlin b hbL {u, hne.choose} hpairL hbne; omega)
          (fun b1 h1 b2 h2 heq => by
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
            have hne1 := (mem_filter.mp h1').2.2; have hne2 := (mem_filter.mp h2').2.2
            dsimp only at heq; rw [dif_pos hne1, dif_pos hne2] at heq
            have hw1b1 := (mem_inter.mp hne1.choose_spec).1
            have hw1VF := (mem_inter.mp hne1.choose_spec).2
            have hw1b2 : hne1.choose ∈ b2 := heq ▸ (mem_inter.mp hne2.choose_spec).1
            have huw : u ≠ hne1.choose := fun h => (mem_sdiff.mp huQ).2 (h ▸ hw1VF)
            by_contra hne
            have h2c : 2 ≤ (b1 ∩ b2).card := by
              rw [← card_pair huw]
              exact card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2.1, (mem_filter.mp h2').2.1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1b1, hw1b2⟩)))
            have h1c := hlin b1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1').1).1).1
                             b2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2').1).1).1 hne
            omega)
      omega
    have hsd := card_sdiff_add_card_inter LVF (univ.biUnion Mc)
    have hle := card_le_card hsub_rem
    have hsc : (Sch u).card = 2 - dVF u - (if u = s then 1 else 0) := hSch_card u huQ
    split_ifs at hsc ⊢ <;> omega
  -- Close hMno directly via star_acyclic (tight set ⊆ insert s VF, and VF has ZERO L2-edges)!
  refine hMno ⟨7, c3, N, hc3_prop, hN_match, hN_disj_A, fun v => ?_, fun B hBsub hBne => ?_⟩
  · by_cases hvVF : v ∈ VF
    · have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
        (card_le_card sdiff_subset).trans (card_le_card (filter_subset_filter _ hML))
      have := hd2_VF v hvVF; omega
    · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvVF⟩
      have := hrem_Q v hvQ; split_ifs at this <;> omega
  · -- Tight set ⊆ insert s VF:
    have hB_sub_star : B ⊆ insert s VF := fun v hvB => by
      have hvT := (mem_filter.mp (hBsub hvB)).2
      by_cases hvVF : v ∈ VF
      · exact mem_insert_of_mem hvVF
      · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvVF⟩
        have hr := hrem_Q v hvQ
        by_cases hvs : v = s
        · exact hvs ▸ mem_insert_self _ _
        · rw [if_neg hvs] at hr; omega
    by_cases hB_only_s : B ⊆ {s}
    · refine ⟨s, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hBne; exact (mem_singleton.mp (hB_only_s hx)) ▸ hx
      · have h0 : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => s ∈ e ∧ e ⊆ B) = ∅ :=
          filter_eq_empty_iff.mpr fun e he ⟨_, hsub⟩ => by
            have he2 := (mem_filter.mp (mem_sdiff.mp he).1).2
            have hle := (card_le_card (hsub.trans hB_only_s)).trans (by rw [card_singleton])
            omega
        rw [h0, card_empty]; omega
    · obtain ⟨x, hxB, hxns⟩ := Finset.not_subset.mp hB_only_s
      have hxs : x ≠ s := fun h => hxns (mem_singleton.mpr h)
      have hxVF : x ∈ VF := by
        rcases mem_insert.mp (hB_sub_star hxB) with rfl | h
        · exact absurd rfl hxs
        · exact h
      refine ⟨x, hxB, ?_⟩
      -- Any remaining L2-edge e containing x and contained in B ⊆ insert s VF must be {x, s} (since no L2-edge lies in VF)!
      have hsub1 : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := fun e he => by
        have heM := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1
        have he2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
        have hxe := (mem_filter.mp he).2.1; have heB := (mem_filter.mp he).2.2
        have hs_in_e : s ∈ e := by
          by_contra hns
          have heVF : e ⊆ VF := fun w hw => by
            rcases mem_insert.mp (hB_sub_star (heB hw)) with rfl | h
            · exact absurd hw hns
            · exact h
          exact hno_L2_VF e (hML heM) he2 heVF
        have heq : e = {x, s} := (eq_of_subset_of_card_le
          (insert_subset hxe (singleton_subset_iff.mpr hs_in_e)) (by rw [card_pair hxs, he2])).symm
        exact mem_singleton.mpr heq
      exact (card_le_card hsub1).trans (by rw [card_singleton])

end E19H2H3K7

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  exact E19H2H3K7.h1_solution
