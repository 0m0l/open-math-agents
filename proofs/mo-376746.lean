import OMAStatements.S_mo_376746

open Finset
open OMA.S_mo_376746
open scoped BigOperators

variable {a : ℕ}

private theorem sample_card (p : Equiv.Perm (Fin a)) (x : ℕ) (L : Finset (Fin a)) :
    (sample p x L).card = min x L.card := by
  simp [sample]

private theorem sample_subset (p : Equiv.Perm (Fin a)) (x : ℕ) (L : Finset (Fin a)) :
    sample p x L ⊆ L := by
  intro z hz
  simp only [sample, mem_map, mem_univ, true_and, Equiv.toEmbedding_apply] at hz
  obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hz
  simpa using orderEmbOfCardLe_mem (L.map p.toEmbedding) (Nat.min_le_right _ _) i

private theorem sample_first (p : Equiv.Perm (Fin a)) (x : ℕ)
    {L : Finset (Fin a)} {u v : Fin a}
    (hu : u ∈ sample p x L) (hv : v ∈ L) (hv' : v ∉ sample p x L) :
    p u < p v := by
  let S := L.map p.toEmbedding
  let e := S.orderIsoOfFin (k := S.card) rfl
  let j := e.symm ⟨p v, by simpa [S] using hv⟩
  have hj : (e j : Fin a) = p v := congrArg Subtype.val (e.apply_symm_apply _)
  have hj' : min x S.card ≤ j.val := by
    by_contra! h
    apply hv'
    simp only [sample, mem_map, mem_univ, true_and, Equiv.toEmbedding_apply]
    refine ⟨p v, ⟨⟨j.val, h⟩, ?_⟩, by simp⟩
    exact hj
  simp only [sample, mem_map, mem_univ, true_and, Equiv.toEmbedding_apply] at hu
  obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hu
  rw [p.apply_symm_apply, ← hj]
  exact e.strictMono (show (⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩ :
    Fin S.card) < j from show i.val < j.val from lt_of_lt_of_le i.isLt hj')

private theorem first_unique (p : Equiv.Perm (Fin a)) {x : ℕ}
    {L T : Finset (Fin a)} (hT : T ⊆ L) (hc : T.card = min x L.card)
    (hfirst : ∀ u ∈ T, ∀ v ∈ L, v ∉ T → p u < p v) :
    T = sample p x L := by
  apply eq_of_subset_of_card_le _ (by rw [hc, sample_card])
  intro u hu
  by_contra h
  obtain ⟨v, hv, hv'⟩ := not_subset.mp (show ¬ sample p x L ⊆ T from fun hsub =>
    h (eq_of_subset_of_card_le hsub (by rw [hc, sample_card]) ▸ hu))
  exact (not_lt_of_ge (sample_first p x hv (hT hu) h).le)
    (hfirst u hu v (sample_subset p x L hv) hv')

private theorem sample_mono_mem (p : Equiv.Perm (Fin a)) {x : ℕ}
    {L K : Finset (Fin a)} (hLK : L ⊆ K) {z : Fin a}
    (hz : z ∈ sample p x K) (hzL : z ∈ L) :
    z ∈ sample p x L := by
  by_contra h
  have hsub : insert z (sample p x L) ⊆ sample p x K := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hz
    by_contra hbK
    have hbL := sample_subset p x L hb
    exact lt_asymm (sample_first p x hb hzL h) (sample_first p x hz (hLK hbL) hbK)
  have hbound := card_le_card hsub
  rw [card_insert_of_notMem h, sample_card, sample_card] at hbound
  have hLt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sample_subset p x L, fun he => h (he.symm ▸ hzL)⟩)
  rw [sample_card] at hLt
  omega

private noncomputable def indicator (z : Fin a) (s : Finset (Fin a)) : ℚ :=
  if z ∈ s then 1 else 0

private theorem avg_comp (g : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a))
    (f : Equiv.Perm (Fin a) → ℚ) : avg (fun p => f (g p)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp g f]

private theorem avg_mono {f g : Equiv.Perm (Fin a) → ℚ} (h : ∀ p, f p ≤ g p) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => h p) (by positivity)

private theorem avg_div (f : Equiv.Perm (Fin a) → ℚ) (c : ℚ) :
    avg (fun p => f p / c) = avg f / c := by
  unfold avg
  rw [← sum_div]
  simp only [div_div, mul_comm]

private theorem avg_swap (L : Finset (Fin a)) (x : ℕ) {u v : Fin a}
    (hu : u ∈ L) (hv : v ∈ L) :
    avg (fun p => indicator u (sample p x L)) =
      avg (fun p => indicator v (sample p x L)) := by
  let s := Equiv.swap u v
  let g : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a) :=
    { toFun := fun p => s.trans p
      invFun := fun p => s.symm.trans p
      left_inv := by intro p; ext z; simp
      right_inv := by intro p; ext z; simp }
  have hs : ∀ z, s z ∈ L ↔ z ∈ L := by
    intro z
    by_cases hzu : z = u
    · subst z; simp [s, hu, hv]
    by_cases hzv : z = v
    · subst z; simp [s, hu, hv]
    rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have hm (p : Equiv.Perm (Fin a)) :
      (sample (g p) x L).map s.toEmbedding = sample p x L := by
    apply first_unique p
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
      exact (hs b).2 (sample_subset (g p) x L hb)
    · rw [card_map, sample_card]
    · intro b hb c hc hc'
      obtain ⟨d, hd, rfl⟩ := mem_map.mp hb
      have hct : s.symm c ∈ L := (hs _).mp (by simpa using hc)
      have hct' : s.symm c ∉ sample (g p) x L := fun hh =>
        hc' (mem_map.mpr ⟨_, hh, by simp⟩)
      simpa [g] using sample_first (g p) x hd hct hct'
  calc
    _ = avg (fun p => indicator u (sample (g p) x L)) :=
      (avg_comp g (fun p => indicator u (sample p x L))).symm
    _ = _ := by
      congr 1
      funext p
      have hmem : u ∈ sample (g p) x L ↔ v ∈ sample p x L := by
        rw [← hm p]
        simp [s]
      simp [indicator, hmem]

private theorem avg_indicator (L : Finset (Fin a)) (x : ℕ) (hx : x ≤ L.card)
    {u : Fin a} (hu : u ∈ L) :
    avg (fun p => indicator u (sample p x L)) = (x : ℚ) / L.card := by
  have hcard : ∀ p : Equiv.Perm (Fin a),
      ∑ z ∈ L, indicator z (sample p x L) = (x : ℚ) := by
    intro p
    simp [indicator, inter_eq_right.mpr (sample_subset p x L), sample_card, min_eq_left hx]
  have hpos : (0 : ℚ) < Fintype.card (Equiv.Perm (Fin a)) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin a))
  have hL : (0 : ℚ) < L.card := by exact_mod_cast card_pos.mpr ⟨u, hu⟩
  have hsum : ∑ z ∈ L, avg (fun p => indicator z (sample p x L)) = (x : ℚ) := by
    unfold avg
    rw [← sum_div, sum_comm]
    simp [hcard, hpos.ne', mul_comm]
  rw [sum_congr rfl (fun z hz => avg_swap L x hz hu), sum_const, nsmul_eq_mul] at hsum
  apply (eq_div_iff hL.ne').2
  linarith only [hsum]

private theorem avg_mul (f : Equiv.Perm (Fin a) → ℚ) (c : ℚ) :
    avg (fun p => c * f p) = c * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

private theorem avg_sum {ι : Type*} (I : Finset ι) (f : ι → Equiv.Perm (Fin a) → ℚ) :
    avg (fun p => ∑ i ∈ I, f i p) = ∑ i ∈ I, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

private theorem avg_fixed (C L : Finset (Fin a)) (x : ℕ) (hx : 0 < x)
    (hxn : x ≤ L.card) :
    avg (fun p => estimated p x C L) = avg (fun _ : Equiv.Perm (Fin a) => actual C L) := by
  classical
  have hsum (p : Equiv.Perm (Fin a)) :
      ((C ∩ sample p x L).card : ℚ) = ∑ u ∈ C ∩ L, indicator u (sample p x L) := by
    simp [indicator, inter_eq_right.mpr (sample_subset p x L)]
  have hr : (fun p => estimated p x C L) =
      (fun p => (∑ u ∈ C ∩ L, indicator u (sample p x L)) / (x : ℚ)) := by
    funext p
    simp [estimated, sample_card, min_eq_left hxn, hsum]
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hcard : (Fintype.card (Equiv.Perm (Fin a)) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin a))).ne'
  have hLq : (L.card : ℚ) ≠ 0 := by
    exact_mod_cast (hx.trans_le hxn).ne'
  rw [hr, avg_div, avg_sum, sum_congr rfl (fun u hu =>
    avg_indicator L x hxn (mem_inter.mp hu).2), sum_const, nsmul_eq_mul]
  unfold avg actual
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]
  field_simp

private theorem current_unconditional (p : Equiv.Perm (Fin a)) (x : ℕ) (r : ℝ)
    (hx : 0 < x) (hr : 0 < r) (hr' : r < 1)
    (first : Finset (Fin a)) (earlier : List (Finset (Fin a))) :
    current p x r first earlier = earlier.foldl (· ∪ ·) first := by
  induction earlier generalizing first with
  | nil => rfl
  | cons K rest ih =>
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hcut : (x : ℝ) < x / r := (lt_div_iff₀ hr).2 (by nlinarith)
    have hs : (first ∩ sample p x K).card ≤ x := by
      exact (card_le_card inter_subset_right).trans (by rw [sample_card]; exact min_le_left _ _)
    have hsR : ((first ∩ sample p x K).card : ℝ) ≤ x := by exact_mod_cast hs
    simpa only [current, List.foldl_cons, update, if_pos (hsR.trans_lt hcut)]
      using ih (first ∪ K)

private noncomputable def selected (t : Fin a) (K S : Finset (Fin a)) : ℚ :=
  if insert t K ⊆ S then 1 else 0

private theorem sum_selected (P S : Finset (Fin a)) (t : Fin a) (j : ℕ)
    (hS : S ⊆ P) :
    ∑ K ∈ (P.erase t).powersetCard j, selected t K S =
      ((S.card - 1).choose j : ℚ) * indicator t S := by
  classical
  by_cases ht : t ∈ S
  · have he : ((P.erase t).powersetCard j).filter (fun K => K ⊆ S.erase t) =
        (S.erase t).powersetCard j := by
      ext K
      simp only [mem_filter, mem_powersetCard]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · intro h
        refine ⟨⟨?_, h.2⟩, h.1⟩
        intro u hu
        obtain ⟨hne, hm⟩ := mem_erase.mp (h.1 hu)
        exact mem_erase.mpr ⟨hne, hS hm⟩
    calc
      _ = ∑ K ∈ ((P.erase t).powersetCard j).filter (fun K => K ⊆ S.erase t),
          (1 : ℚ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro K hK
        have hKT := (mem_powersetCard.mp hK).1
        have hiff : K ⊆ S.erase t ↔ K ⊆ S := by
          exact ⟨fun h => h.trans (erase_subset _ _), fun h u hu =>
            mem_erase.mpr ⟨(mem_erase.mp (hKT hu)).1, h hu⟩⟩
        simp [selected, insert_subset_iff, ht, hiff]
      _ = _ := by rw [he]; simp [indicator, ht, card_erase_of_mem ht]
  · have hz (K : Finset (Fin a)) : selected t K S = 0 := by
      simp [selected, insert_subset_iff, ht]
    simp [hz, indicator, ht]

private theorem lower_bound (n x : ℕ) (r : ℝ) (c₁ c₂ : ℚ)
    (hn : 2 ≤ n) (hx : 0 < x) (hxn : x ≤ n) (hr : 1 ≤ r) (hc₁ : 0 < c₁)
    (hcomp : comparison n x r c₁ c₂) :
    c₁ * (n : ℚ)^2 ≤ x * (2 * (n : ℚ) - 1) := by
  classical
  have hr₀ : 0 < r := by linarith
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hcut₀ : (0 : ℝ) < x / r := div_pos hxR hr₀
  have hcut₁ : (x : ℝ) / r ≤ x := (div_le_iff₀ hr₀).2 (by nlinarith)
  have hceil₀ : 0 < ⌈(x : ℝ) / r⌉₊ :=
    (Nat.lt_ceil).2 (by simpa using hcut₀)
  have hceil₁ : ⌈(x : ℝ) / r⌉₊ ≤ x := (Nat.ceil_le).2 hcut₁
  -- Exactly this many unseen entries must be sampled to trigger an update.
  let d := x + 1 - ⌈(x : ℝ) / r⌉₊
  have hd₀ : 0 < d := by omega
  have hd₁ : d ≤ x := by omega
  let block (b : ℕ) (hb : b < 3) : Fin n ↪ Fin (3 * n) :=
    { toFun := fun i => ⟨b * n + i.val, by have := i.isLt; nlinarith⟩
      inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega }
  let P : Finset (Fin (3 * n)) := univ.map (block 0 (by decide))
  let E : Finset (Fin (3 * n)) := univ.map (block 1 (by decide))
  let t : Fin (3 * n) := ⟨0, by omega⟩
  let s : Fin (3 * n) := ⟨n, by omega⟩
  let L := insert t (E.erase s)
  let reserve : Fin (3 * n) ↪ Fin (3 * n) :=
    { toFun := fun i => ⟨3 * n - 1 - i.val, by omega⟩
      inj' := by
        intro i j h
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        have he := congrArg Fin.val h
        dsimp at he
        omega }
  have hp_lt {i : Fin (3 * n)} (hi : i ∈ P) : i.val < n := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    simpa [block] using j.isLt
  have he_range {i : Fin (3 * n)} (hi : i ∈ E) : n ≤ i.val ∧ i.val < 2 * n := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    have := j.isLt
    simp only [block, Function.Embedding.coeFn_mk, one_mul]
    omega
  have htP : t ∈ P := mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, Fin.ext (by simp [block, t])⟩
  have hsE : s ∈ E := mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, Fin.ext (by simp [block, s])⟩
  have htE : t ∉ E := fun h => by have := (he_range h).1; change n ≤ 0 at this; omega
  have htL : t ∈ L := mem_insert_self _ _
  have hcP : P.card = n := by simp [P]
  have hcE : E.card = n := by simp [E]
  have hcL : L.card = n := by
    change (insert t (E.erase s)).card = n
    rw [card_insert_of_notMem (fun h => htE (mem_of_mem_erase h)),
      card_erase_of_mem hsE, hcE]
    omega
  have hPL : P ∩ L = {t} := by
    ext i
    simp only [mem_inter, L, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, rfl | hj⟩
      · rfl
      · have := hp_lt hi
        have := (he_range (mem_of_mem_erase hj)).1
        omega
    · rintro rfl
      exact ⟨htP, Or.inl rfl⟩
  let U := P ∪ L
  have hcU : U.card = 2 * n - 1 := by
    have h := card_union_add_card_inter P L
    rw [hPL, card_singleton, hcP, hcL] at h
    change (P ∪ L).card = _
    omega
  -- Each choice of companions for the common entry gives one valid input.
  let I := (P.erase t).powersetCard (d - 1)
  let B := ((x - 1).choose (d - 1) : ℚ)
  have hB : 0 < B := by
    dsimp only [B]
    exact_mod_cast Nat.choose_pos (show d - 1 ≤ x - 1 by omega)
  let ev (K : Finset (Fin (3 * n))) (p : Equiv.Perm (Fin (3 * n))) :=
    selected t K (sample p x P)
  let wit (K : Finset (Fin (3 * n))) (p : Equiv.Perm (Fin (3 * n))) :=
    if t ∈ sample p x U then ev K p else 0
  have hsumEv (p : Equiv.Perm (Fin (3 * n))) :
      ∑ K ∈ I, ev K p = B * indicator t (sample p x P) := by
    simpa only [I, B, ev, sample_card, hcP, min_eq_left hxn] using
      sum_selected P (sample p x P) t (d - 1) (sample_subset p x P)
  have hsumWit (p : Equiv.Perm (Fin (3 * n))) :
      ∑ K ∈ I, wit K p = B * indicator t (sample p x U) := by
    by_cases h : t ∈ sample p x U
    · have hp := sample_mono_mem p (show P ⊆ U from subset_union_left) h htP
      simpa only [wit, if_pos h, indicator, if_pos hp] using hsumEv p
    · simp [wit, indicator, h]
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hone (K : Finset (Fin (3 * n))) (hK : K ∈ I) :
      c₁ * (n : ℚ) * avg (wit K) ≤ (x : ℚ) * avg (ev K) := by
    have hK' := mem_powersetCard.mp hK
    let D := insert t K
    have htK : t ∉ K := fun h => notMem_erase t P (hK'.1 h)
    have hDP : D ⊆ P := insert_subset_iff.mpr ⟨htP, hK'.1.trans (erase_subset _ _)⟩
    have hcD : D.card = d := by
      change (insert t K).card = d
      rw [card_insert_of_notMem htK, hK'.2]
      omega
    -- Replace the omitted probe entries with distinct entries outside both lists.
    let R := D.map reserve
    have hRrange {i : Fin (3 * n)} (hi : i ∈ R) : 2 * n ≤ i.val := by
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      have hj' := hp_lt (hDP hj)
      change 2 * n ≤ 3 * n - 1 - j.val
      omega
    have hRP : Disjoint R P := by
      apply disjoint_left.mpr
      intro i hi hj
      have := hRrange hi
      have := hp_lt hj
      omega
    have hRL : Disjoint R L := by
      apply disjoint_left.mpr
      intro i hi hj
      have hb := hRrange hi
      rcases mem_insert.mp hj with rfl | he
      · change 2 * n ≤ 0 at hb
        omega
      · have := (he_range (mem_of_mem_erase he)).2
        omega
    let F := (P \ D) ∪ R
    have hcF : F.card = n := by
      change ((P \ D) ∪ R).card = n
      have hcR : R.card = D.card := card_map _
      rw [card_union_of_disjoint (hRP.symm.mono_left sdiff_subset),
        card_sdiff_of_subset hDP, hcR, hcP, hcD]
      omega
    have htF : t ∉ F := by
      intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).2 (mem_insert_self _ _)
      · exact disjoint_left.mp hRP h htP
    have hFL : F ∩ L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiF, hiL⟩ := mem_inter.mp hi
      rcases mem_union.mp hiF with hi | hi
      · have hh : i ∈ P ∩ L := mem_inter.mpr ⟨(mem_sdiff.mp hi).1, hiL⟩
        rw [hPL, mem_singleton] at hh
        exact htF (hh ▸ hiF)
      · exact disjoint_left.mp hRL hi hiL
    have hC (p : Equiv.Perm (Fin (3 * n))) :
        current p x r F [F, P] ∩ L =
          if D ⊆ sample p x P then {t} else ∅ := by
      let S := sample p x P
      have hsP : S ⊆ P := sample_subset p x P
      have hS : S.card = x := by rw [sample_card, hcP, min_eq_left hxn]
      have hsplit : F ∩ S = S \ D := by
        ext z
        simp only [F, mem_inter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨⟨_, h⟩ | h, hz⟩
          · exact ⟨hz, h⟩
          · exact (disjoint_left.mp hRP h (hsP hz)).elim
        · exact fun h => ⟨Or.inl ⟨hsP h.1, h.2⟩, h.1⟩
      have hpart : (F ∩ S).card + (S ∩ D).card = x := by
        rw [hsplit, card_sdiff_add_card_inter, hS]
      have hcut : ((F ∩ S).card : ℝ) < x / r ↔ D ⊆ S := by
        rw [← Nat.lt_ceil]
        have hle : (S ∩ D).card ≤ d := by rw [← hcD]; exact card_le_card inter_subset_right
        constructor
        · intro h
          have heq : (S ∩ D).card = D.card := by omega
          have he := eq_of_subset_of_card_le inter_subset_right heq.ge
          exact fun z hz => (mem_inter.mp (he.symm ▸ hz)).1
        · intro h
          rw [inter_eq_right.mpr h, hcD] at hpart
          omega
      have hsame : update p x r F F = F := by simp [update]
      change update p x r (update p x r F F) P ∩ L = _
      rw [hsame]
      change (if ((F ∩ S).card : ℝ) < x / r then F ∪ P else F) ∩ L =
        if D ⊆ S then {t} else ∅
      by_cases h : D ⊆ S
      · rw [if_pos (hcut.mpr h), if_pos h, union_inter_distrib_right, hFL, hPL, empty_union]
      · rw [if_neg (fun he => h (hcut.mp he)), if_neg h, hFL]
    have hfun : (fun p => actual (current p x r F [F, P]) L) =
        fun p => ev K p / (n : ℚ) := by
      funext p
      rw [actual, hC, hcL]
      by_cases h : D ⊆ sample p x P <;> simp [ev, selected, ← show D = insert t K from rfl, h]
    have hb (p : Equiv.Perm (Fin (3 * n))) :
        wit K p / (x : ℚ) ≤ estimated p x (current p x r F [F, P]) L := by
      by_cases hu : t ∈ sample p x U
      · have hL := sample_mono_mem p (show L ⊆ U from subset_union_right) hu htL
        by_cases h : D ⊆ sample p x P
        · have he : current p x r F [F, P] ∩ sample p x L = {t} := by
            calc
              _ = (current p x r F [F, P] ∩ L) ∩ sample p x L := by
                rw [inter_assoc, inter_eq_right.mpr (sample_subset p x L)]
              _ = {t} := by
                rw [hC, if_pos h, inter_eq_left.mpr (singleton_subset_iff.mpr hL)]
          simp [wit, ev, selected, ← show D = insert t K from rfl, h, hu,
            estimated, he, sample_card, hcL, min_eq_left hxn]
        · simpa [wit, ev, selected, ← show D = insert t K from rfl, h, hu, estimated] using
            (show 0 ≤ estimated p x (current p x r F [F, P]) L from by
              unfold estimated
              positivity)
      · simpa [wit, hu] using
          (show 0 ≤ estimated p x (current p x r F [F, P]) L from by
            unfold estimated
            positivity)
    have hmean := avg_mono hb
    rw [avg_div] at hmean
    have hlists : ∀ K' ∈ [F, P], (K' : Finset (Fin (3 * n))).card = n := by
      intro K' hK'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK'
      rcases hK' with rfl | rfl
      · exact hcF
      · exact hcP
    have hmain := (hcomp (3 * n) F L [F, P] hcF hlists hcL (Or.inl rfl)).1
    rw [hfun, avg_div] at hmain
    have hh := (mul_le_mul_of_nonneg_left hmean hc₁.le).trans hmain
    have hh' : c₁ * avg (wit K) / (x : ℚ) ≤ avg (ev K) / (n : ℚ) := by
      simpa only [mul_div_assoc] using hh
    have hh'' := (div_le_div_iff₀ hxq hnq).1 hh'
    linarith only [show c₁ * (n : ℚ) * avg (wit K) = c₁ * avg (wit K) * n by ring,
      show (x : ℚ) * avg (ev K) = avg (ev K) * x by ring, hh'']
  have hsums := sum_le_sum (s := I) hone
  rw [← mul_sum, ← mul_sum, ← avg_sum, ← avg_sum] at hsums
  simp only [hsumEv, hsumWit, avg_mul] at hsums
  have hxU : x ≤ U.card := hxn.trans (by rw [hcU]; omega)
  rw [avg_indicator U x hxU (mem_union_left _ htP),
    avg_indicator P x (by rwa [hcP]) htP, hcP] at hsums
  have hUq : (U.card : ℚ) = 2 * (n : ℚ) - 1 := by
    rw [hcU, Nat.cast_sub (by omega)]
    norm_num
  rw [hUq] at hsums
  have huq : (0 : ℚ) < 2 * (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [← mul_div_assoc] at hsums
  have hh := (div_le_div_iff₀ huq hnq).1 hsums
  have hfactor : B * (x : ℚ) * (c₁ * (n : ℚ)^2) ≤
      B * (x : ℚ) * (x * (2 * (n : ℚ) - 1)) := by
    calc
      _ = c₁ * (n : ℚ) * (B * x) * n := by ring
      _ ≤ (x : ℚ) * (B * x) * (2 * (n : ℚ) - 1) := hh
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfactor (mul_pos hB hxq)

theorem OMA.solution : type_of% @OMA.S_mo_376746.main := by
  refine ⟨?_, ?_, lower_bound, ?_, ?_, ?_⟩
  · intro n r a first L earlier _ _ hL _
    have hsample (p : Equiv.Perm (Fin a)) : sample p n L = L :=
      eq_of_subset_of_card_le (sample_subset p n L) (by simp [sample_card, hL])
    simp only [estimated, actual, hsample, one_mul, le_refl, and_self]
  · intro n x r hx hxn hr hr' a first L earlier _ _ hL _
    simp only [current_unconditional _ _ _ hx hr hr', one_mul]
    have := avg_fixed (earlier.foldl (· ∪ ·) first) L x hx (by rwa [hL])
    exact ⟨this.le, this.ge⟩
  · intro a q raw p u v h
    letI := slotOrder raw
    let e := Fintype.orderIsoFinOfCardEq (Slot a) (k := a)
      (by rw [Fintype.card_congr slotEquiv, Fintype.card_fin])
    have h' : e.symm (Slot.mk (p u)) < e.symm (Slot.mk (p v)) := h
    have hlt := e.symm.lt_iff_lt.mp h'
    exact (Prod.Lex.toLex_lt_toLex'.mp hlt).1
  · intro a q p f
    exact Equiv.sum_comp (relabel p) f
  · intro a q raw f
    let p := sortedRank raw
    let g : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a) :=
      { toFun := fun s => s.trans p
        invFun := fun s => s.trans p.symm
        left_inv := by intro s; ext z; simp
        right_inv := by intro s; ext z; simp }
    exact avg_comp g f
