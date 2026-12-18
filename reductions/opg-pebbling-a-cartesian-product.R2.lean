import OMAStatements.S_opg_pebbling_a_cartesian_product

/-!
# Reduction R2 for `opg-pebbling-a-cartesian-product` (Graham's pebbling conjecture)

Unconditionally proves:
1. Single-vertex base cases (`|V| = 1` or `|W| = 1`).
2. `pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V` for every finite nonempty `V`.
3. **Chung's (1989) 2-pebbling product theorem:** whenever `G` is a finite connected graph
   satisfying the 2-pebbling property (`2 * pebblingNumber G < ∑ w, D w + |{w | 0 < D w}|`
   implies two pebbles can be moved to any target vertex), `pebblingNumber (⊤ □ G) ≤
   pebblingNumber ⊤ * pebblingNumber G` (and symmetrically for `G □ ⊤`).

Splits the remaining cases (`2 ≤ |V|`, `2 ≤ |W|`) into:
* `H1`: both factors are non-complete and satisfy the 2-pebbling property;
* `H2`: at least one factor fails the 2-pebbling property (the Lemke-type regime).
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R2

open OMA.S_opg_pebbling_a_cartesian_product

private lemma pebbleStep_map_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {D D' : V → ℕ} (h : PebbleStep G₁ D D') :
    PebbleStep G₂ (fun w => D (e.symm w)) (fun w => D' (e.symm w)) := by
  rcases h with ⟨u, v, huv, h2, rfl⟩
  refine ⟨e u, e v, e.map_rel_iff.mpr huv, ?_, ?_⟩
  · simpa using h2
  · funext w
    by_cases hwv : w = e v
    · subst hwv
      simp [Function.update]
    · by_cases hwu : w = e u
      · subst hwu
        simp [Function.update, hwv, huv.ne]
      · have h1 : e.symm w ≠ v := fun heq => hwv (by simpa [heq] using (e.apply_symm_apply w).symm)
        have h2' : e.symm w ≠ u := fun heq => hwu (by simpa [heq] using (e.apply_symm_apply w).symm)
        simp [Function.update, hwv, hwu, h1, h2']

private lemma pebbleReach_map_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {D D' : V → ℕ} (h : Relation.ReflTransGen (PebbleStep G₁) D D') :
    Relation.ReflTransGen (PebbleStep G₂) (fun w => D (e.symm w)) (fun w => D' (e.symm w)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (pebbleStep_map_iso e hstep)

private lemma solvable_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) {k : ℕ}
    (h : Solvable G₁ k) : Solvable G₂ k := by
  intro D hsum r
  have hsum' : ∑ v : V, D (e v) = k := by
    rw [← hsum]
    exact Fintype.sum_equiv e.toEquiv (fun v => D (e v)) D (fun _ => rfl)
  obtain ⟨D', hreach, hr⟩ := h (fun v => D (e v)) hsum' (e.symm r)
  refine ⟨fun w => D' (e.symm w), ?_, hr⟩
  have hmap := pebbleReach_map_iso e hreach
  have hfun : (fun w => D (e (e.symm w))) = D := by
    funext w
    simp
  rwa [hfun] at hmap

private lemma pebblingNumber_eq_of_iso {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    pebblingNumber G₁ = pebblingNumber G₂ := by
  unfold pebblingNumber
  congr 1
  ext k
  exact ⟨solvable_of_iso e, solvable_of_iso e.symm⟩

private lemma pebbleStep_mono {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₁' D₂ : V → ℕ} (hstep : PebbleStep G D₁ D₁') (hle : ∀ v, D₁ v ≤ D₂ v) :
    ∃ D₂' : V → ℕ, PebbleStep G D₂ D₂' ∧ ∀ v, D₁' v ≤ D₂' v := by
  rcases hstep with ⟨u, v, huv, h2, rfl⟩
  refine ⟨Function.update (Function.update D₂ u (D₂ u - 2)) v (D₂ v + 1),
    ⟨u, v, huv, le_trans h2 (hle u), rfl⟩, ?_⟩
  intro x
  by_cases hxv : x = v
  · subst hxv
    simp only [Function.update_self]
    exact Nat.add_le_add_right (hle x) 1
  · by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_of_ne hxv, Function.update_self]
      exact Nat.sub_le_sub_right (hle x) 2
    · simp only [Function.update_of_ne hxv, Function.update_of_ne hxu]
      exact hle x

private lemma pebbleReach_mono {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₁' D₂ : V → ℕ} (hreach : Relation.ReflTransGen (PebbleStep G) D₁ D₁')
    (hle : ∀ v, D₁ v ≤ D₂ v) :
    ∃ D₂' : V → ℕ, Relation.ReflTransGen (PebbleStep G) D₂ D₂' ∧ ∀ v, D₁' v ≤ D₂' v := by
  induction hreach with
  | refl => exact ⟨D₂, Relation.ReflTransGen.refl, hle⟩
  | tail _ hstep ih =>
    obtain ⟨Dmid, hrmid, hlemid⟩ := ih
    obtain ⟨Dfin, hsfin, hlefin⟩ := pebbleStep_mono hstep hlemid
    exact ⟨Dfin, hrmid.tail hsfin, hlefin⟩

private lemma exists_le_sum_eq {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (D : V → ℕ) (k : ℕ), ∑ v, D v = k + m →
      ∃ D₀ : V → ℕ, (∀ v, D₀ v ≤ D v) ∧ ∑ v, D₀ v = k
  | 0, D, k, hsum => ⟨D, fun _ => le_rfl, by simpa using hsum⟩
  | m + 1, D, k, hsum => by
    have hpos : 0 < ∑ v, D v := by omega
    have hex : ∃ u : V, 0 < D u := by
      by_contra hno
      push Not at hno
      have hzero : ∑ v, D v = 0 := Finset.sum_eq_zero (fun v _ => Nat.le_zero.mp (hno v))
      omega
    obtain ⟨u, hu⟩ := hex
    let D₁ : V → ℕ := Function.update D u (D u - 1)
    have hsum₁ : ∑ v, D₁ v = k + m := by
      have h1 : ∑ v, D₁ v = D₁ u + ∑ v ∈ Finset.univ.erase u, D₁ v :=
        (Finset.add_sum_erase Finset.univ D₁ (Finset.mem_univ u)).symm
      have h2 : ∑ v, D v = D u + ∑ v ∈ Finset.univ.erase u, D v :=
        (Finset.add_sum_erase Finset.univ D (Finset.mem_univ u)).symm
      have heq : ∑ v ∈ Finset.univ.erase u, D₁ v = ∑ v ∈ Finset.univ.erase u, D v := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        exact Function.update_of_ne (Finset.ne_of_mem_erase hv) _ D
      have hdu : D₁ u = D u - 1 := Function.update_self u (D u - 1) D
      omega
    obtain ⟨D₀, hle₀, hsum₀⟩ := exists_le_sum_eq m D₁ k hsum₁
    refine ⟨D₀, fun v => le_trans (hle₀ v) ?_, hsum₀⟩
    by_cases hv : v = u
    · subst hv
      simp [D₁]
    · simp [D₁, hv]

private lemma pebbleReach_of_solvable_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hsolv : Solvable G k)
    {D : V → ℕ} (hge : k ≤ ∑ v, D v) (r : V) :
    ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 1 ≤ D' r := by
  obtain ⟨D₀, hle, hsum⟩ := exists_le_sum_eq (∑ v, D v - k) D k (by omega)
  obtain ⟨D₀', hr₀, h1⟩ := hsolv D₀ hsum r
  obtain ⟨D', hr', hle'⟩ := pebbleReach_mono hr₀ hle
  exact ⟨D', hr', le_trans h1 (hle' r)⟩

private lemma pebbleReach_transfer {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    ∀ (t : ℕ) (D : V → ℕ), 2 * t ≤ D u →
      Relation.ReflTransGen (PebbleStep G) D
        (Function.update (Function.update D u (D u - 2 * t)) v (D v + t))
  | 0, D, _ => by
    simp
    exact Relation.ReflTransGen.refl
  | t + 1, D, h2 => by
    have hih := pebbleReach_transfer huv t D (by omega)
    set D₁ := Function.update (Function.update D u (D u - 2 * t)) v (D v + t)
    have hne : u ≠ v := huv.ne
    have hD1u : D₁ u = D u - 2 * t := by
      simp [D₁, hne]
    have hD1v : D₁ v = D v + t := by
      simp [D₁]
    have hstep : PebbleStep G D₁
        (Function.update (Function.update D u (D u - 2 * (t + 1))) v (D v + (t + 1))) := by
      refine ⟨u, v, huv, by omega, ?_⟩
      funext x
      by_cases hxv : x = v
      · subst hxv
        simp only [Function.update_self, hD1v]
        omega
      · by_cases hxu : x = u
        · subst hxu
          simp only [Function.update_of_ne hxv, Function.update_self, hD1u]
          omega
        · simp [D₁, hxv, hxu]
    exact hih.tail hstep

private lemma pebbleReach_along_walk {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u r : V} (p : G.Walk u r) :
    ∀ (m : ℕ) (D : V → ℕ), m * 2 ^ p.length ≤ D u →
      ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ m ≤ D' r := by
  induction p with
  | nil =>
    intro m D hle
    exact ⟨D, Relation.ReflTransGen.refl, by simpa using hle⟩
  | @cons a b c hab q ih =>
    intro m D hle
    have h2 : 2 * (m * 2 ^ q.length) ≤ D a := by
      have hlen : (SimpleGraph.Walk.cons hab q).length = q.length + 1 := rfl
      rw [hlen, pow_succ] at hle
      have hmul : 2 * (m * 2 ^ q.length) = m * (2 ^ q.length * 2) := by
        rw [mul_comm 2, mul_assoc]
      omega
    have htr := pebbleReach_transfer hab (m * 2 ^ q.length) D h2
    set D₁ := Function.update (Function.update D a (D a - 2 * (m * 2 ^ q.length))) b
      (D b + m * 2 ^ q.length)
    have hD1b : m * 2 ^ q.length ≤ D₁ b := by
      simp [D₁]
    obtain ⟨D', hr', hm'⟩ := ih m D₁ hD1b
    exact ⟨D', htr.trans hr', hm'⟩

private lemma exists_solvable_of_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) :
    ∃ k : ℕ, Solvable G k := by
  refine ⟨Fintype.card V * 2 ^ Fintype.card V, ?_⟩
  intro D hsum r
  have hex : ∃ u : V, 2 ^ Fintype.card V ≤ D u := by
    by_contra hno
    push Not at hno
    have hlt : ∑ u : V, D u < ∑ _u : V, 2 ^ Fintype.card V :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr hc.nonempty)
        (fun u _ => hno u)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  obtain ⟨u, hu⟩ := hex
  let p := (hc u r).some.toPath
  have hplen : p.1.length ≤ Fintype.card V := by
    have hcard : p.1.support.length ≤ Fintype.card V :=
      p.2.support_nodup.length_le_card
    have hsup : p.1.support.length = p.1.length + 1 := SimpleGraph.Walk.length_support p.1
    omega
  have hpow : 1 * 2 ^ p.1.length ≤ D u := by
    rw [one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) hplen) hu
  exact pebbleReach_along_walk p.1 1 D hpow

private lemma solvable_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) :
    Solvable G (pebblingNumber G) :=
  Nat.sInf_mem (exists_solvable_of_connected G hc)

private lemma solvable_top_card {V : Type} [Fintype V] [DecidableEq V] :
    Solvable (⊤ : SimpleGraph V) (Fintype.card V) := by
  intro D hsum r
  by_cases hr : 1 ≤ D r
  · exact ⟨D, Relation.ReflTransGen.refl, hr⟩
  · have hr0 : D r = 0 := by omega
    have herase : ∑ v ∈ Finset.univ.erase r, D v = Fintype.card V := by
      have h1 := Finset.add_sum_erase Finset.univ D (Finset.mem_univ r)
      omega
    have hex : ∃ u ∈ Finset.univ.erase r, 2 ≤ D u := by
      by_contra hno
      push Not at hno
      have hle : ∑ v ∈ Finset.univ.erase r, D v ≤ ∑ _v ∈ Finset.univ.erase r, 1 :=
        Finset.sum_le_sum (fun v hv => Nat.lt_succ_iff.mp (hno v hv))
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hle
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    obtain ⟨u, hu, hu2⟩ := hex
    have hne : u ≠ r := Finset.ne_of_mem_erase hu
    have hadj : (⊤ : SimpleGraph V).Adj u r := hne
    refine ⟨Function.update (Function.update D u (D u - 2)) r (D r + 1),
      Relation.ReflTransGen.single ⟨u, r, hadj, hu2, rfl⟩, ?_⟩
    simp

private lemma pebblingNumber_top_eq_card {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  apply le_antisymm
  · exact Nat.sInf_le solvable_top_card
  · apply le_csInf ⟨Fintype.card V, solvable_top_card⟩
    intro k hk
    by_contra hlt
    push Not at hlt
    obtain ⟨r⟩ := ‹Nonempty V›
    have hcard_er : k ≤ (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_er
    let D : V → ℕ := fun v => if v ∈ S then 1 else 0
    have hsum : ∑ v, D v = k := by
      simp [D, hScard]
    obtain ⟨D', hreach, hr'⟩ := hk D hsum r
    have hD'eq : D' = D := by
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ =>
        rcases hstep with ⟨u, v, _, h2, _⟩
        have hle1 : D u ≤ 1 := by
          dsimp [D]
          split_ifs <;> omega
        omega
    have hrS : r ∉ S := fun hrS => (Finset.mem_erase.mp (hSsub hrS)).1 rfl
    rw [hD'eq] at hr'
    simp [D, hrS] at hr'

private lemma pebblingNumber_eq_one_of_card_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h1 : Fintype.card V = 1) :
    pebblingNumber G = 1 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hGtop : G = ⊤ := by
    ext u v
    simp [Subsingleton.elim u v]
  rw [hGtop, pebblingNumber_top_eq_card, h1]

private lemma pebbleStep_boxProd_right {V W : Type} [DecidableEq V] [DecidableEq W]
    (G₁ : SimpleGraph V) {G₂ : SimpleGraph W} (v : V)
    {D : V × W → ℕ} {d' : W → ℕ}
    (hstep : PebbleStep G₂ (fun w => D (v, w)) d') :
    ∃ D' : V × W → ℕ, PebbleStep (G₁ □ G₂) D D' ∧ (∀ w : W, D' (v, w) = d' w) := by
  rcases hstep with ⟨w₁, w₂, hw, h2, rfl⟩
  refine ⟨Function.update (Function.update D (v, w₁) (D (v, w₁) - 2)) (v, w₂) (D (v, w₂) + 1),
    ⟨(v, w₁), (v, w₂), SimpleGraph.boxProd_adj_right.mpr hw, h2, rfl⟩, ?_⟩
  intro w
  by_cases h2w : w = w₂
  · subst h2w
    simp [Function.update]
  · by_cases h1w : w = w₁
    · subst h1w
      simp [Function.update, h2w]
    · have hp2 : (v, w) ≠ (v, w₂) := fun heq => h2w (Prod.mk.inj heq).2
      have hp1 : (v, w) ≠ (v, w₁) := fun heq => h1w (Prod.mk.inj heq).2
      simp [Function.update, h2w, h1w, hp2, hp1]

private lemma pebbleReach_boxProd_right {V W : Type} [DecidableEq V] [DecidableEq W]
    (G₁ : SimpleGraph V) {G₂ : SimpleGraph W} (v : V)
    {d d' : W → ℕ} (hreach : Relation.ReflTransGen (PebbleStep G₂) d d') :
    ∀ D : V × W → ℕ, (∀ w : W, D (v, w) = d w) →
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (PebbleStep (G₁ □ G₂)) D D' ∧
        (∀ w : W, D' (v, w) = d' w) := by
  induction hreach with
  | refl =>
    intro D hD
    exact ⟨D, Relation.ReflTransGen.refl, hD⟩
  | @tail d₁ d₂ _ hstep ih =>
    intro D hD
    obtain ⟨D₁, hreach₁, hD₁⟩ := ih D hD
    have hstep' : PebbleStep G₂ (fun w => D₁ (v, w)) d₂ := by
      have hfun : (fun w => D₁ (v, w)) = d₁ := funext hD₁
      rwa [hfun]
    obtain ⟨D₂, hstep₂, hD₂⟩ := pebbleStep_boxProd_right G₁ v hstep'
    exact ⟨D₂, hreach₁.tail hstep₂, hD₂⟩

private lemma pebbleReach_transfer_fibers {V W : Type} [DecidableEq V] [DecidableEq W]
    (G₂ : SimpleGraph W) (v₀ : V) (D : V × W → ℕ) :
    ∀ S : Finset (V × W), (∀ p ∈ S, p.1 ≠ v₀) →
      ∃ D' : V × W → ℕ,
        Relation.ReflTransGen (PebbleStep ((⊤ : SimpleGraph V) □ G₂)) D D' ∧
        (∀ p : V × W, p.1 ≠ v₀ → p ∉ S → D' p = D p) ∧
        (∀ w : W, D' (v₀, w) = D (v₀, w) + ∑ p ∈ S.filter (fun p => p.2 = w), D p / 2) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨D, Relation.ReflTransGen.refl, fun _ _ _ => rfl, fun _ => by simp⟩
  | @insert a S ha ih =>
    intro hS
    have ha_ne : a.1 ≠ v₀ := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.1 ≠ v₀ := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨D₁, hreach₁, hkeep₁, hfib₁⟩ := ih hS'
    have hD1a : D₁ a = D a := hkeep₁ a ha_ne ha
    have hadj : ((⊤ : SimpleGraph V) □ G₂).Adj a (v₀, a.2) := by
      have ha_eq : a = (a.1, a.2) := rfl
      rw [ha_eq]
      exact SimpleGraph.boxProd_adj_left.mpr ha_ne
    have h2t : 2 * (D a / 2) ≤ D₁ a := by
      rw [hD1a]
      omega
    have htr := pebbleReach_transfer hadj (D a / 2) D₁ h2t
    set D₂ := Function.update (Function.update D₁ a (D₁ a - 2 * (D a / 2))) (v₀, a.2)
      (D₁ (v₀, a.2) + D a / 2)
    refine ⟨D₂, hreach₁.trans htr, ?_, ?_⟩
    · intro p hp_ne hp_not
      have hpa : p ≠ a := fun heq => hp_not (heq ▸ Finset.mem_insert_self a S)
      have hpS : p ∉ S := fun hpS => hp_not (Finset.mem_insert_of_mem hpS)
      have hp0 : p ≠ (v₀, a.2) := fun heq => hp_ne (congrArg Prod.fst heq)
      simp only [D₂, Function.update_of_ne hp0, Function.update_of_ne hpa]
      exact hkeep₁ p hp_ne hpS
    · intro w
      by_cases hw : w = a.2
      · subst hw
        have hfilt : (insert a S).filter (fun p => p.2 = a.2) =
            insert a (S.filter (fun p => p.2 = a.2)) := by
          rw [Finset.filter_insert, if_pos rfl]
        have ha_not : a ∉ S.filter (fun p => p.2 = a.2) :=
          fun hmem => ha (Finset.mem_filter.mp hmem).1
        rw [hfilt, Finset.sum_insert ha_not]
        simp only [D₂, Function.update_self, hfib₁ a.2]
        omega
      · have hne0 : (v₀, w) ≠ (v₀, a.2) := fun heq => hw (Prod.mk.inj heq).2
        have hnea : (v₀, w) ≠ a := fun heq => ha_ne (congrArg Prod.fst heq).symm
        have hfilt : (insert a S).filter (fun p => p.2 = w) =
            S.filter (fun p => p.2 = w) := by
          rw [Finset.filter_insert, if_neg (Ne.symm hw)]
        rw [hfilt]
        simp only [D₂, Function.update_of_ne hne0, Function.update_of_ne hnea, hfib₁ w]

private lemma pebblingNumber_top_boxProd_le {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V]
    (G₂ : SimpleGraph W) (hc₂ : G₂.Connected)
    (h2p : ∀ (D : W → ℕ) (r : W),
      2 * pebblingNumber G₂ < (∑ w, D w) + (Finset.univ.filter fun w => 0 < D w).card →
      ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G₂) D D' ∧ 2 ≤ D' r) :
    pebblingNumber ((⊤ : SimpleGraph V) □ G₂) ≤
      pebblingNumber (⊤ : SimpleGraph V) * pebblingNumber G₂ := by
  rw [pebblingNumber_top_eq_card]
  apply Nat.sInf_le
  intro D hsum ⟨v₀, w₀⟩
  by_cases hhi : ∃ v : V, v ≠ v₀ ∧
      2 * pebblingNumber G₂ <
        (∑ w : W, D (v, w)) + (Finset.univ.filter fun w : W => 0 < D (v, w)).card
  · obtain ⟨v, hvne, hvgt⟩ := hhi
    obtain ⟨d', hdreach, hd2⟩ := h2p (fun w => D (v, w)) w₀ hvgt
    obtain ⟨D₁, hreach₁, hD₁⟩ := pebbleReach_boxProd_right (⊤ : SimpleGraph V) v hdreach D (fun _ => rfl)
    have h2 : 2 ≤ D₁ (v, w₀) := by rwa [hD₁ w₀]
    have hadj : ((⊤ : SimpleGraph V) □ G₂).Adj (v, w₀) (v₀, w₀) :=
      SimpleGraph.boxProd_adj_left.mpr hvne
    refine ⟨Function.update (Function.update D₁ (v, w₀) (D₁ (v, w₀) - 2)) (v₀, w₀)
      (D₁ (v₀, w₀) + 1), hreach₁.tail ⟨(v, w₀), (v₀, w₀), hadj, h2, rfl⟩, ?_⟩
    simp
  · push Not at hhi
    have hfib_le : ∀ v ∈ Finset.univ.erase v₀,
        ∑ w : W, D (v, w) ≤ (∑ w : W, D (v, w) / 2) + pebblingNumber G₂ := by
      intro v hv
      have hvne : v ≠ v₀ := Finset.ne_of_mem_erase hv
      have hbound := hhi v hvne
      have hpw : ∀ w : W, D (v, w) ≤ 2 * (D (v, w) / 2) + if 0 < D (v, w) then 1 else 0 := by
        intro w
        split_ifs <;> omega
      have hsum_pw : ∑ w : W, D (v, w) ≤
          2 * (∑ w : W, D (v, w) / 2) + (Finset.univ.filter fun w : W => 0 < D (v, w)).card := by
        calc ∑ w : W, D (v, w)
            ≤ ∑ w : W, (2 * (D (v, w) / 2) + if 0 < D (v, w) then 1 else 0) :=
              Finset.sum_le_sum (fun w _ => hpw w)
          _ = (∑ w : W, 2 * (D (v, w) / 2)) + ∑ w : W, (if 0 < D (v, w) then 1 else 0) :=
              Finset.sum_add_distrib
          _ = 2 * (∑ w : W, D (v, w) / 2) +
                (Finset.univ.filter fun w : W => 0 < D (v, w)).card := by
              rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
      omega
    have hsum_er : ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) ≤
        (∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2) +
          (Fintype.card V - 1) * pebblingNumber G₂ := by
      calc ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w)
          ≤ ∑ v ∈ Finset.univ.erase v₀, ((∑ w : W, D (v, w) / 2) + pebblingNumber G₂) :=
            Finset.sum_le_sum hfib_le
        _ = (∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2) +
              ∑ _v ∈ Finset.univ.erase v₀, pebblingNumber G₂ :=
            Finset.sum_add_distrib
        _ = (∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2) +
              (Fintype.card V - 1) * pebblingNumber G₂ := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v₀),
              Finset.card_univ]
    have hsum_split : (∑ w : W, D (v₀, w)) + ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) =
        Fintype.card V * pebblingNumber G₂ := by
      rw [← hsum, Fintype.sum_prod_type]
      exact Finset.add_sum_erase Finset.univ (fun v => ∑ w : W, D (v, w)) (Finset.mem_univ v₀)
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ‹Nonempty V›
    have hcard_mul : Fintype.card V * pebblingNumber G₂ =
        pebblingNumber G₂ + (Fintype.card V - 1) * pebblingNumber G₂ := by
      have h1 : Fintype.card V = 1 + (Fintype.card V - 1) := by omega
      conv_lhs => rw [h1, Nat.add_mul, one_mul]
    have hge : pebblingNumber G₂ ≤
        (∑ w : W, D (v₀, w)) + ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2 := by
      omega
    let S : Finset (V × W) := Finset.univ.erase v₀ ×ˢ Finset.univ
    have hS_ne : ∀ p ∈ S, p.1 ≠ v₀ := fun p hp =>
      Finset.ne_of_mem_erase (Finset.mem_product.mp hp).1
    obtain ⟨D₁, hreach₁, _, hfib₁⟩ := pebbleReach_transfer_fibers G₂ v₀ D S hS_ne
    have hsum_D1 : ∑ w : W, D₁ (v₀, w) =
        (∑ w : W, D (v₀, w)) + ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2 := by
      calc ∑ w : W, D₁ (v₀, w)
          = ∑ w : W, (D (v₀, w) + ∑ p ∈ S.filter (fun p => p.2 = w), D p / 2) :=
            Finset.sum_congr rfl (fun w _ => hfib₁ w)
        _ = (∑ w : W, D (v₀, w)) + ∑ w : W, ∑ p ∈ S.filter (fun p => p.2 = w), D p / 2 :=
            Finset.sum_add_distrib
        _ = (∑ w : W, D (v₀, w)) + ∑ p ∈ S, D p / 2 := by
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
        _ = (∑ w : W, D (v₀, w)) + ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2 := by
            congr 1
            exact Finset.sum_product (Finset.univ.erase v₀) Finset.univ (fun p => D p / 2)
    have hge₁ : pebblingNumber G₂ ≤ ∑ w : W, D₁ (v₀, w) := by
      rw [hsum_D1]
      exact hge
    obtain ⟨d', hdreach, hd1⟩ :=
      pebbleReach_of_solvable_ge (solvable_pebblingNumber G₂ hc₂) hge₁ w₀
    obtain ⟨D₂, hreach₂, hD₂⟩ :=
      pebbleReach_boxProd_right (⊤ : SimpleGraph V) v₀ hdreach D₁ (fun _ => rfl)
    refine ⟨D₂, hreach₁.trans hreach₂, ?_⟩
    rwa [hD₂ w₀]

/-- Both factors have at least two vertices, are non-complete, and satisfy the 2-pebbling
property. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
    G₁.Connected → G₂.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
    G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    (∀ (D : V → ℕ) (r : V),
      2 * pebblingNumber G₁ < (∑ v, D v) + (Finset.univ.filter fun v => 0 < D v).card →
      ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G₁) D D' ∧ 2 ≤ D' r) →
    (∀ (D : W → ℕ) (r : W),
      2 * pebblingNumber G₂ < (∑ w, D w) + (Finset.univ.filter fun w => 0 < D w).card →
      ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G₂) D D' ∧ 2 ≤ D' r) →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

/-- The Lemke-type regime: both factors have at least two vertices and at least one factor
fails the 2-pebbling property. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
    G₁.Connected → G₂.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
    ((¬ ∀ (D : V → ℕ) (r : V),
        2 * pebblingNumber G₁ < (∑ v, D v) + (Finset.univ.filter fun v => 0 < D v).card →
        ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G₁) D D' ∧ 2 ≤ D' r) ∨
     (¬ ∀ (D : W → ℕ) (r : W),
        2 * pebblingNumber G₂ < (∑ w, D w) + (Finset.univ.filter fun w => 0 < D w).card →
        ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G₂) D D' ∧ 2 ≤ D' r)) →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

theorem main : H1 → H2 → type_of% @OMA.S_opg_pebbling_a_cartesian_product.main := by
  intro h1 h2 V W _ _ _ _ G₁ G₂ hc₁ hc₂
  have : Nonempty V := hc₁.nonempty
  have : Nonempty W := hc₂.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hc₁.nonempty
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hc₂.nonempty
  rcases eq_or_lt_of_le hV_pos with hV1 | hV2
  · have hV1' : Fintype.card V = 1 := hV1.symm
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hV1')
    let v₀ : V := Classical.arbitrary V
    let e : G₂ ≃g (G₁ □ G₂) :=
      { toFun := fun w => (v₀, w)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, w⟩ => by simp [Subsingleton.elim v v₀]
        map_rel_iff' := fun {w₁ w₂} => by simp }
    rw [← pebblingNumber_eq_of_iso e, pebblingNumber_eq_one_of_card_one G₁ hV1', one_mul]
  · rcases eq_or_lt_of_le hW_pos with hW1 | hW2
    · have hW1' : Fintype.card W = 1 := hW1.symm
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hW1')
      let w₀ : W := Classical.arbitrary W
      let e : G₁ ≃g (G₁ □ G₂) :=
        { toFun := fun v => (v, w₀)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨v, w⟩ => by simp [Subsingleton.elim w w₀]
          map_rel_iff' := fun {v₁ v₂} => by simp }
      rw [← pebblingNumber_eq_of_iso e, pebblingNumber_eq_one_of_card_one G₂ hW1', mul_one]
    · by_cases h2p₁ : ∀ (D : V → ℕ) (r : V),
          2 * pebblingNumber G₁ < (∑ v, D v) + (Finset.univ.filter fun v => 0 < D v).card →
          ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G₁) D D' ∧ 2 ≤ D' r
      · by_cases h2p₂ : ∀ (D : W → ℕ) (r : W),
            2 * pebblingNumber G₂ < (∑ w, D w) + (Finset.univ.filter fun w => 0 < D w).card →
            ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G₂) D D' ∧ 2 ≤ D' r
        · by_cases htop₁ : G₁ = ⊤
          · subst htop₁
            exact pebblingNumber_top_boxProd_le G₂ hc₂ h2p₂
          · by_cases htop₂ : G₂ = ⊤
            · subst htop₂
              rw [pebblingNumber_eq_of_iso (SimpleGraph.boxProdComm G₁ ⊤), mul_comm]
              exact pebblingNumber_top_boxProd_le G₁ hc₁ h2p₁
            · exact h1 V W G₁ G₂ hc₁ hc₂ hV2 hW2 htop₁ htop₂ h2p₁ h2p₂
        · exact h2 V W G₁ G₂ hc₁ hc₂ hV2 hW2 (Or.inr h2p₂)
      · exact h2 V W G₁ G₂ hc₁ hc₂ hV2 hW2 (Or.inl h2p₁)

end OMA.R_opg_pebbling_a_cartesian_product_R2
