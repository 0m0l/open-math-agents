import OMAReductions.R_arxiv_1807_03879_R1
import Mathlib

namespace OMA.Alt1807H1

section Det

variable {G : Type*} [Group G]

-- Value of a letter at a triple of group elements.
def lv (x : Fin 3 → G) (c : Fin 3 × Bool) : G := bif c.2 then x c.1 else (x c.1)⁻¹

-- The inverse letter.
def linv (c : Fin 3 × Bool) : Fin 3 × Bool := (c.1, !c.2)

lemma lv_linv (x : Fin 3 → G) (c : Fin 3 × Bool) : lv x (linv c) = (lv x c)⁻¹ := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [lv, linv]

lemma linv_linv (c : Fin 3 × Bool) : linv (linv c) = c := by
  rcases c with ⟨i, b⟩
  simp [linv]

lemma linv_ne (c : Fin 3 × Bool) : linv c ≠ c := by
  rcases c with ⟨i, b⟩
  simp [linv]

lemma fst_ne_of {c c' : Fin 3 × Bool} (h1 : c' ≠ c) (h2 : c' ≠ linv c) : c'.1 ≠ c.1 := by
  rcases c with ⟨i, b⟩
  rcases c' with ⟨i', b'⟩
  intro hh
  have hh' : i' = i := hh
  subst hh'
  cases b <;> cases b' <;> simp_all [linv]

lemma eq_linv_of_not {c d : Fin 3 × Bool} (h : ¬ (c.1 = d.1 → c.2 = d.2)) : c = linv d := by
  rcases c with ⟨ci, cb⟩
  rcases d with ⟨di, db⟩
  simp only [Classical.not_imp] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ci = di := h1
  subst h1'
  cases cb <;> cases db <;> simp_all [linv]

-- No short nonempty reduced word is trivial at x.
def Good (x : Fin 3 → G) (r : ℕ) : Prop :=
  ∀ L : List (Fin 3 × Bool), L ≠ [] → FreeGroup.IsReduced L → L.length ≤ 2 * r →
    (L.map (lv x)).prod ≠ 1

lemma good_inj {x : Fin 3 → G} {r : ℕ} (hg : Good x r) {L L' : List (Fin 3 × Bool)}
    (hL : FreeGroup.IsReduced L) (hL' : FreeGroup.IsReduced L')
    (hlen : L.length + L'.length ≤ 2 * r)
    (heq : (L.map (lv x)).prod = (L'.map (lv x)).prod) : L = L' := by
  by_contra hne
  have e1 : ∀ K : List (Fin 3 × Bool),
      FreeGroup.lift x (FreeGroup.mk K) = (K.map (lv x)).prod := fun K => FreeGroup.lift_mk
  have hw1 : (FreeGroup.mk L)⁻¹ * FreeGroup.mk L' ≠ 1 := by
    intro h
    have h1 : FreeGroup.mk L = FreeGroup.mk L' := inv_mul_eq_one.mp h
    have h2 := FreeGroup.reduce.sound h1
    rw [hL.reduce_eq, hL'.reduce_eq] at h2
    exact hne h2
  have hnorm : ((FreeGroup.mk L)⁻¹ * FreeGroup.mk L').toWord.length ≤ 2 * r := by
    have h1 := FreeGroup.norm_mul_le (FreeGroup.mk L)⁻¹ (FreeGroup.mk L')
    rw [FreeGroup.norm_inv_eq] at h1
    have h2 : (FreeGroup.mk L).norm ≤ L.length := FreeGroup.norm_mk_le
    have h3 : (FreeGroup.mk L').norm ≤ L'.length := FreeGroup.norm_mk_le
    have h4 : ((FreeGroup.mk L)⁻¹ * FreeGroup.mk L').toWord.length =
        ((FreeGroup.mk L)⁻¹ * FreeGroup.mk L').norm := rfl
    omega
  have hlift : FreeGroup.lift x ((FreeGroup.mk L)⁻¹ * FreeGroup.mk L') = 1 := by
    rw [map_mul, map_inv, e1, e1, heq, inv_mul_cancel]
  refine hg _ ?_ FreeGroup.isReduced_toWord hnorm ?_
  · rwa [ne_eq, FreeGroup.toWord_eq_nil_iff]
  · rw [← e1, FreeGroup.mk_toWord]
    exact hlift

lemma lv_injective {x : Fin 3 → G} {r : ℕ} (hg : Good x r) (hr : 1 ≤ r) :
    Function.Injective (lv x) := by
  intro c d h
  have h1 : [c] = [d] := by
    refine good_inj hg FreeGroup.IsReduced.singleton FreeGroup.IsReduced.singleton ?_ ?_
    · simp only [List.length_singleton]
      omega
    · simpa using h
  exact List.cons.inj h1 |>.1

lemma walks_exist [DecidableEq G] {x : Fin 3 → G} (Z : Finset G) (z₀ : G) (hz₀ : z₀ ∈ Z)
    (hdeg : ∀ z ∈ Z, 3 ≤ (Finset.univ.filter (fun c : Fin 3 × Bool => lv x c * z ∈ Z)).card) :
    ∀ i : ℕ, ∃ W : Finset (List (Fin 3 × Bool)), 2 ^ i ≤ W.card ∧
      ∀ L ∈ W, L.length = i ∧ FreeGroup.IsReduced L ∧ (L.map (lv x)).prod * z₀ ∈ Z := by
  intro i
  induction i with
  | zero =>
    refine ⟨{[]}, by simp, ?_⟩
    intro L hL
    rw [Finset.mem_singleton] at hL
    subst hL
    simpa using hz₀
  | succ i ih =>
    obtain ⟨W, hW, hWp⟩ := ih
    let ext : List (Fin 3 × Bool) → Finset (Fin 3 × Bool) := fun L =>
      (Finset.univ.filter
        (fun c : Fin 3 × Bool => lv x c * ((L.map (lv x)).prod * z₀) ∈ Z)).filter
        (fun c => ∀ d ∈ L.head?, c.1 = d.1 → c.2 = d.2)
    have hext : ∀ L ∈ W, 2 ≤ (ext L).card := by
      intro L hL
      have h3 := hdeg _ (hWp L hL).2.2
      cases L with
      | nil =>
        have h0 : ext [] = Finset.univ.filter (fun c : Fin 3 × Bool =>
            lv x c * ((([] : List (Fin 3 × Bool)).map (lv x)).prod * z₀) ∈ Z) := by
          apply Finset.filter_true_of_mem
          intro c _ d hd
          simp at hd
        rw [h0]
        omega
      | cons d L' =>
        have hsub : (Finset.univ.filter (fun c : Fin 3 × Bool =>
            lv x c * ((((d :: L').map (lv x)).prod) * z₀) ∈ Z)).erase (linv d) ⊆
            ext (d :: L') := by
          intro c hc
          rw [Finset.mem_erase] at hc
          simp only [ext, Finset.mem_filter]
          refine ⟨Finset.mem_filter.mp hc.2, ?_⟩
          intro d' hd'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd'
          subst hd'
          by_contra h2
          exact hc.1 (eq_linv_of_not h2)
        have h4 := Finset.card_le_card hsub
        have h5 := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun c : Fin 3 × Bool =>
            lv x c * ((((d :: L').map (lv x)).prod) * z₀) ∈ Z)) (a := linv d)
        omega
    refine ⟨W.biUnion (fun L => (ext L).image (fun c => c :: L)), ?_, ?_⟩
    · rw [Finset.card_biUnion]
      · calc 2 ^ (i + 1) = 2 * 2 ^ i := by ring
          _ ≤ 2 * W.card := by omega
          _ = ∑ L ∈ W, 2 := by simp [mul_comm]
          _ ≤ ∑ L ∈ W, ((ext L).image (fun c => c :: L)).card := by
              apply Finset.sum_le_sum
              intro L hL
              rw [Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).1)]
              exact hext L hL
      · intro L _ L' _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu hu'
        simp only [Finset.mem_image] at hu hu'
        obtain ⟨c, _, rfl⟩ := hu
        obtain ⟨c', _, h⟩ := hu'
        exact hne (List.cons.inj h).2.symm
    · intro U hU
      simp only [Finset.mem_biUnion, Finset.mem_image] at hU
      obtain ⟨L, hL, c, hc, rfl⟩ := hU
      simp only [ext, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hlen, hred, hmem⟩ := hWp L hL
      refine ⟨by simp [hlen], ?_, ?_⟩
      · exact List.isChain_cons.mpr ⟨hc.2, hred⟩
      · simpa [mul_assoc] using hc.1

lemma degen [DecidableEq G] {x : Fin 3 → G} {r n : ℕ} (hg : Good x r) (hn : n < 2 ^ r) (Z : Finset G)
    (hZ : Z.card ≤ n) (hne : Z.Nonempty) :
    ∃ z ∈ Z, (Finset.univ.filter (fun c : Fin 3 × Bool => lv x c * z ∈ Z)).card ≤ 2 := by
  by_contra hcon
  have hcon' : ∀ z ∈ Z,
      3 ≤ (Finset.univ.filter (fun c : Fin 3 × Bool => lv x c * z ∈ Z)).card := by
    intro z hz
    by_contra h
    exact hcon ⟨z, hz, by omega⟩
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨W, hW, hWp⟩ := walks_exist Z z₀ hz₀ hcon' r
  have hle : W.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun L => (L.map (lv x)).prod * z₀)
    · intro L hL
      exact (hWp L hL).2.2
    · intro L hL L' hL' h
      have hL1 := hWp L hL
      have hL2 := hWp L' hL'
      refine good_inj hg hL1.2.1 hL2.2.1 ?_ (mul_right_cancel h)
      rw [hL1.1, hL2.1]
      omega
  omega

lemma out_ge [DecidableEq G] {x : Fin 3 → G} : ∀ (k : ℕ) (Y : Finset G), Y.card = k →
    (∀ Z ⊆ Y, Z.Nonempty →
      ∃ z ∈ Z, (Finset.univ.filter (fun c : Fin 3 × Bool => lv x c * z ∈ Z)).card ≤ 2) →
    2 * Y.card ≤ ((Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter
      (fun p => lv x p.2 * p.1 ∉ Y)).card := by
  intro k
  induction k with
  | zero =>
    intro Y hY _
    rw [hY]
    omega
  | succ k ih =>
    intro Y hY hdeg
    have hne : Y.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨z, hz, hzd⟩ := hdeg Y (Finset.Subset.refl Y) hne
    have hcard' : (Y.erase z).card = k := by
      rw [Finset.card_erase_of_mem hz]
      omega
    have ih' := ih (Y.erase z) hcard'
      (fun Z hZ hZne => hdeg Z (hZ.trans (Finset.erase_subset z Y)) hZne)
    set D := Finset.univ.filter (fun c : Fin 3 × Bool => lv x c * z ∈ Y) with hD
    set O := (Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter
      (fun p => lv x p.2 * p.1 ∉ Y) with hO
    set O' := ((Y.erase z) ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter
      (fun p => lv x p.2 * p.1 ∉ Y.erase z) with hO'
    have hsub : O' ⊆ (O.filter (fun p => p.1 ≠ z)) ∪ D.image (fun c => (lv x c * z, linv c)) := by
      intro p hp
      rw [hO', Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
      obtain ⟨⟨⟨hpz, hpY⟩, _⟩, hpn⟩ := hp
      rw [Finset.mem_union]
      by_cases h : lv x p.2 * p.1 ∈ Y
      · right
        have hzz : lv x p.2 * p.1 = z := by
          by_contra hne'
          exact hpn (Finset.mem_erase.mpr ⟨hne', h⟩)
        have hp1 : p.1 = lv x (linv p.2) * z := by
          rw [lv_linv, ← hzz, inv_mul_cancel_left]
        rw [Finset.mem_image]
        refine ⟨linv p.2, ?_, ?_⟩
        · rw [hD, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hp1]
          exact hpY
        · rw [linv_linv, ← hp1]
      · left
        rw [Finset.mem_filter, hO, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hpY, Finset.mem_univ _⟩, h⟩, hpz⟩
    have h1 : O'.card ≤ (O.filter (fun p => p.1 ≠ z)).card + 2 := by
      calc O'.card ≤ ((O.filter (fun p => p.1 ≠ z)) ∪
            D.image (fun c => (lv x c * z, linv c))).card := Finset.card_le_card hsub
        _ ≤ (O.filter (fun p => p.1 ≠ z)).card + (D.image (fun c => (lv x c * z, linv c))).card :=
            Finset.card_union_le _ _
        _ ≤ (O.filter (fun p => p.1 ≠ z)).card + 2 := by
            have := Finset.card_image_le (s := D) (f := fun c => (lv x c * z, linv c))
            omega
    have h2 : 4 ≤ (O.filter (fun p => p.1 = z)).card := by
      have hsub2 : (Finset.univ \ D).image (fun c => (z, c)) ⊆ O.filter (fun p => p.1 = z) := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨c, hc, rfl⟩ := hp
        rw [Finset.mem_sdiff, hD, Finset.mem_filter] at hc
        rw [Finset.mem_filter, hO, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨hz, Finset.mem_univ _⟩, ?_⟩, rfl⟩
        intro hmem
        exact hc.2 ⟨Finset.mem_univ _, hmem⟩
      have h3 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)] at h3
      have h4 : (Finset.univ \ D).card = 6 - D.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        simp
      omega
    have h5 : (O.filter (fun p => p.1 = z)).card + (O.filter (fun p => ¬ p.1 = z)).card = O.card :=
      Finset.card_filter_add_card_filter_not (s := O) (fun p => p.1 = z)
    have h6 : (Y.erase z).card + 1 = Y.card := Finset.card_erase_add_one hz
    have h7 : (O.filter (fun p => p.1 ≠ z)).card = (O.filter (fun p => ¬ p.1 = z)).card := rfl
    omega

lemma edgesOut_ge [DecidableEq G] {x : Fin 3 → G} {r : ℕ} (hg : Good x r) (hr : 1 ≤ r) (Y : Finset G) :
    ((Y ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter
      (fun p => lv x p.2 * p.1 ∉ Y)).card ≤
    OMA.S_arxiv_1807_03879.edgesOut (OMA.S_arxiv_1807_03879.symmGens x) Y := by
  unfold OMA.S_arxiv_1807_03879.edgesOut
  apply Finset.card_le_card_of_injOn (fun p => (p.1, lv x p.2))
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    rcases p with ⟨y, i, b⟩
    simp only [OMA.S_arxiv_1807_03879.symmGens, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    cases b
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
  · intro p _ q _ h
    have h1 := (Prod.mk.inj h).1
    have h2 := lv_injective hg hr (Prod.mk.inj h).2
    exact Prod.ext h1 h2

theorem det [DecidableEq G] {x : Fin 3 → G} {r n : ℕ} (hg : Good x r) (hr : 1 ≤ r) (hn : n < 2 ^ r)
    (Y : Finset G) (hY : Y.card ≤ n) :
    2 * Y.card ≤ OMA.S_arxiv_1807_03879.edgesOut (OMA.S_arxiv_1807_03879.symmGens x) Y := by
  refine le_trans (out_ge Y.card Y rfl ?_) (edgesOut_ge hg hr Y)
  intro Z hZ hZne
  exact degen hg hn Z (le_trans (Finset.card_le_card hZ) hY) hZne

end Det


section Core

variable {n : ℕ}

-- Triples of permutations.
abbrev Tup (n : ℕ) : Type := Fin 3 → Equiv.Perm (Fin n)

-- The trajectory of a point under a list of letters, first letter applied first.
def walk (σ : Fin 3 → Equiv.Perm (Fin n)) : List (Fin 3 × Bool) → Fin n → Fin n
  | [], a => a
  | c :: L, a => walk σ L (lv σ c a)

-- Change one value of the letter c by a transposition of two values.
def modify (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin 3 × Bool) (u v : Fin n) :
    Fin 3 → Equiv.Perm (Fin n) :=
  Function.update σ c.1 (bif c.2 then Equiv.swap u v * σ c.1 else σ c.1 * Equiv.swap u v)

lemma lv_modify_self (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin 3 × Bool) (u v : Fin n) :
    lv (modify σ c u v) c = Equiv.swap u v * lv σ c := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [lv, modify]

lemma lv_modify_linv (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin 3 × Bool) (u v : Fin n) :
    lv (modify σ c u v) (linv c) = lv σ (linv c) * Equiv.swap u v := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [lv, modify, linv]

lemma lv_modify_other (σ : Fin 3 → Equiv.Perm (Fin n)) (c c' : Fin 3 × Bool) (u v : Fin n)
    (h : c'.1 ≠ c.1) : lv (modify σ c u v) c' = lv σ c' := by
  simp [lv, modify, Function.update_of_ne h]

lemma modify_modify (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin 3 × Bool) (u v : Fin n) :
    modify (modify σ c u v) c u v = σ := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [modify]

-- Exposure state: a set of triples that is a union of cylinders over the exposed values.
structure St (C : Finset (Fin 3 → Equiv.Perm (Fin n)))
    (Src : Fin 3 × Bool → Finset (Fin n)) : Prop where
  inv : ∀ σ ∈ C, ∀ (c : Fin 3 × Bool) (u v : Fin n),
    u ∉ Src (linv c) → v ∉ Src (linv c) → modify σ c u v ∈ C
  cons : ∀ σ ∈ C, ∀ (c : Fin 3 × Bool) (a : Fin n), a ∈ Src c ↔ lv σ c a ∈ Src (linv c)

lemma class_card {C : Finset (Fin 3 → Equiv.Perm (Fin n))}
    {Src : Fin 3 × Bool → Finset (Fin n)} (h : St C Src) (c : Fin 3 × Bool) (a v : Fin n)
    (hv : v ∉ Src (linv c)) :
    (n - (Src (linv c)).card) * (C.filter (fun σ : Tup n => lv σ c a = v)).card ≤ C.card := by
  have hcl : ∀ v' ∈ (Finset.univ \ Src (linv c)),
      (C.filter (fun σ : Tup n => lv σ c a = v)).card ≤ (C.filter (fun σ : Tup n => lv σ c a = v')).card := by
    intro v' hv'
    rw [Finset.mem_sdiff] at hv'
    apply Finset.card_le_card_of_injOn (fun σ => modify σ c v v')
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨h.inv σ hσ.1 c v v' hv hv'.2, ?_⟩
      rw [lv_modify_self, Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_left]
    · intro σ _ τ _ hst
      have h1 := congrArg (fun ρ => modify ρ c v v') hst
      simpa [modify_modify] using h1
  calc (n - (Src (linv c)).card) * (C.filter (fun σ : Tup n => lv σ c a = v)).card
      = ∑ _v' ∈ (Finset.univ \ Src (linv c)), (C.filter (fun σ : Tup n => lv σ c a = v)).card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ v' ∈ (Finset.univ \ Src (linv c)), (C.filter (fun σ : Tup n => lv σ c a = v')).card :=
        Finset.sum_le_sum hcl
    _ ≤ ∑ v' ∈ Finset.univ, (C.filter (fun σ : Tup n => lv σ c a = v')).card :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
    _ = C.card := (Finset.card_eq_sum_card_fiberwise (fun σ _ => Finset.mem_univ _)).symm

-- The exposed sets after exposing that the letter c sends a to v.
def nSrc (Src : Fin 3 × Bool → Finset (Fin n)) (c : Fin 3 × Bool) (a v : Fin n) :
    Fin 3 × Bool → Finset (Fin n) :=
  fun c' => if c' = c then insert a (Src c)
    else if c' = linv c then insert v (Src (linv c)) else Src c'

lemma nSrc_self (Src : Fin 3 × Bool → Finset (Fin n)) (c : Fin 3 × Bool) (a v : Fin n) :
    nSrc Src c a v c = insert a (Src c) := by
  simp [nSrc]

lemma nSrc_linv (Src : Fin 3 × Bool → Finset (Fin n)) (c : Fin 3 × Bool) (a v : Fin n) :
    nSrc Src c a v (linv c) = insert v (Src (linv c)) := by
  simp [nSrc, linv_ne c]

lemma nSrc_other (Src : Fin 3 × Bool → Finset (Fin n)) (c : Fin 3 × Bool) (a v : Fin n)
    (c' : Fin 3 × Bool) (h1 : c' ≠ c) (h2 : c' ≠ linv c) : nSrc Src c a v c' = Src c' := by
  simp [nSrc, h1, h2]

lemma subset_nSrc (Src : Fin 3 × Bool → Finset (Fin n)) (c : Fin 3 × Bool) (a v : Fin n)
    (c' : Fin 3 × Bool) : Src c' ⊆ nSrc Src c a v c' := by
  by_cases h1 : c' = c
  · subst h1
    rw [nSrc_self]
    exact Finset.subset_insert _ _
  · by_cases h2 : c' = linv c
    · subst h2
      rw [nSrc_linv]
      exact Finset.subset_insert _ _
    · rw [nSrc_other Src c a v c' h1 h2]

lemma nSrc_subset (Src : Fin 3 × Bool → Finset (Fin n)) (c : Fin 3 × Bool) (a v : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c', Src c' ⊆ T) (ha : a ∈ T) (hv : v ∈ T)
    (c' : Fin 3 × Bool) : nSrc Src c a v c' ⊆ T := by
  by_cases h1 : c' = c
  · subst h1
    rw [nSrc_self]
    exact Finset.insert_subset ha (hT _)
  · by_cases h2 : c' = linv c
    · subst h2
      rw [nSrc_linv]
      exact Finset.insert_subset hv (hT _)
    · rw [nSrc_other Src c a v c' h1 h2]
      exact hT _

lemma St_step {C : Finset (Fin 3 → Equiv.Perm (Fin n))}
    {Src : Fin 3 × Bool → Finset (Fin n)} (h : St C Src) (c : Fin 3 × Bool) (a v : Fin n) :
    St (C.filter (fun σ : Tup n => lv σ c a = v)) (nSrc Src c a v) := by
  constructor
  · intro σ hσ c' u w hu hw
    rw [Finset.mem_filter] at hσ ⊢
    have hu' : u ∉ Src (linv c') := fun hh => hu (subset_nSrc Src c a v _ hh)
    have hw' : w ∉ Src (linv c') := fun hh => hw (subset_nSrc Src c a v _ hh)
    refine ⟨h.inv σ hσ.1 c' u w hu' hw', ?_⟩
    by_cases h1 : c' = c
    · subst h1
      rw [nSrc_linv] at hu hw
      have huv : v ≠ u := fun hh => hu (hh ▸ Finset.mem_insert_self _ _)
      have hwv : v ≠ w := fun hh => hw (hh ▸ Finset.mem_insert_self _ _)
      rw [lv_modify_self, Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_of_ne_of_ne huv hwv]
    · by_cases h2 : c' = linv c
      · subst h2
        rw [linv_linv, nSrc_self] at hu hw
        have hua : a ≠ u := fun hh => hu (hh ▸ Finset.mem_insert_self _ _)
        have hwa : a ≠ w := fun hh => hw (hh ▸ Finset.mem_insert_self _ _)
        have h3 := lv_modify_linv σ (linv c) u w
        rw [linv_linv] at h3
        rw [h3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hua hwa, hσ.2]
      · rw [lv_modify_other σ c' c u w (fst_ne_of h1 h2).symm, hσ.2]
  · intro σ hσ c' p
    rw [Finset.mem_filter] at hσ
    have hc := h.cons σ hσ.1 c' p
    by_cases h1 : c' = c
    · subst h1
      rw [nSrc_self, nSrc_linv, Finset.mem_insert, Finset.mem_insert, hc]
      have h3 : p = a ↔ lv σ c' p = v := by
        rw [← hσ.2]
        exact (lv σ c').injective.eq_iff.symm
      rw [h3]
    · by_cases h2 : c' = linv c
      · subst h2
        rw [linv_linv] at hc ⊢
        rw [nSrc_linv, nSrc_self, Finset.mem_insert, Finset.mem_insert, hc]
        have h3 : p = v ↔ lv σ (linv c) p = a := by
          rw [lv_linv, ← hσ.2, Equiv.Perm.inv_eq_iff_eq]
        rw [h3]
      · have h3 : linv c' ≠ c := by
          intro hh
          apply h2
          rw [← hh, linv_linv]
        have h4 : linv c' ≠ linv c := by
          intro hh
          apply h1
          have h5 := congrArg linv hh
          rwa [linv_linv, linv_linv] at h5
        rw [nSrc_other Src c a v c' h1 h2, nSrc_other Src c a v (linv c') h3 h4]
        exact hc

lemma inner (Ψ : (Fin 3 → Equiv.Perm (Fin n)) → Prop) [DecidablePred Ψ] (s l m K : ℕ)
    (hO : ∀ (C : Finset (Fin 3 → Equiv.Perm (Fin n)))
      (Src : Fin 3 × Bool → Finset (Fin n)) (Sn : Finset (Fin n)),
      St C Src → (∀ c, Src c ⊆ Sn) → Sn.card + m * (l + 1) ≤ s →
      (n - s) ^ m * (C.filter Ψ).card ≤ K * C.card) :
    ∀ (L : List (Fin 3 × Bool)), FreeGroup.IsReduced L →
    ∀ (C : Finset (Fin 3 → Equiv.Perm (Fin n)))
      (Src : Fin 3 × Bool → Finset (Fin n)) (Sn : Finset (Fin n)) (a q : Fin n),
      St C Src → (∀ c, Src c ⊆ Sn) → L.length + Sn.card + m * (l + 1) ≤ s →
      q ∈ Sn → a ∈ Sn → (∀ c ∈ L.head?, a ∉ Src c) → (L = [] → a ≠ q) →
      (n - s) ^ (m + 1) * (C.filter (fun σ => walk σ L a = q ∧ Ψ σ)).card ≤
        L.length * s * K * C.card := by
  intro L
  induction L with
  | nil =>
    intro _ C Src Sn a q _ _ _ _ _ _ haq
    have h0 : C.filter (fun σ => walk σ [] a = q ∧ Ψ σ) = ∅ := by
      apply Finset.filter_false_of_mem
      intro σ _ hh
      exact haq rfl hh.1
    rw [h0]
    simp
  | cons c L' ih =>
    intro hred C Src Sn a q hSt hSrc hlen hq ha hhead _
    have hred' := List.isChain_cons.mp hred
    have hfree : a ∉ Src c := hhead c (by simp)
    have hlen' : L'.length + 1 + Sn.card + m * (l + 1) ≤ s := by
      simpa [List.length_cons] using hlen
    have hdecomp : (C.filter (fun σ => walk σ (c :: L') a = q ∧ Ψ σ)).card =
        ∑ v ∈ (Finset.univ : Finset (Fin n)), ((C.filter (fun σ : Tup n => lv σ c a = v)).filter
          (fun σ => walk σ L' v = q ∧ Ψ σ)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Tup n => lv σ c a)
        (s := C.filter (fun σ => walk σ (c :: L') a = q ∧ Ψ σ)) (t := Finset.univ)
        (fun σ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      ext σ
      have hwk : walk σ (c :: L') a = walk σ L' (lv σ c a) := rfl
      simp only [Finset.mem_filter]
      rw [hwk]
      constructor
      · rintro ⟨⟨hC, hw, hΨ⟩, hv⟩
        exact ⟨⟨hC, hv⟩, by rw [← hv]; exact hw, hΨ⟩
      · rintro ⟨⟨hC, hv⟩, hw, hΨ⟩
        exact ⟨⟨hC, by rw [hv]; exact hw, hΨ⟩, hv⟩
    have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        (n - s) ^ (m + 1) * ((C.filter (fun σ : Tup n => lv σ c a = v)).filter
          (fun σ => walk σ L' v = q ∧ Ψ σ)).card ≤
        (if v ∈ Sn then K * C.card else 0) +
          L'.length * s * K * (C.filter (fun σ : Tup n => lv σ c a = v)).card := by
      intro v _
      have hStv : St (C.filter (fun σ : Tup n => lv σ c a = v)) (nSrc Src c a v) := St_step hSt c a v
      by_cases hvS : v ∈ Sn
      · rw [if_pos hvS]
        by_cases hvT : v ∈ Src (linv c)
        · have hemp : C.filter (fun σ : Tup n => lv σ c a = v) = ∅ := by
            apply Finset.filter_false_of_mem
            intro σ hσ hh
            exact hfree ((hSt.cons σ hσ c a).mpr (hh ▸ hvT))
          rw [hemp]
          simp
        · have h1 := hO (C.filter (fun σ : Tup n => lv σ c a = v)) (nSrc Src c a v) Sn hStv
            (nSrc_subset Src c a v Sn hSrc ha hvS) (by omega)
          have h2 := class_card hSt c a v hvT
          have h3 : ((C.filter (fun σ : Tup n => lv σ c a = v)).filter
              (fun σ => walk σ L' v = q ∧ Ψ σ)).card ≤
              ((C.filter (fun σ : Tup n => lv σ c a = v)).filter Ψ).card := by
            apply Finset.card_le_card
            intro σ hσ
            rw [Finset.mem_filter] at hσ ⊢
            exact ⟨hσ.1, hσ.2.2⟩
          have h4 : n - s ≤ n - (Src (linv c)).card := by
            have h5 := Finset.card_le_card (hSrc (linv c))
            omega
          calc (n - s) ^ (m + 1) * ((C.filter (fun σ : Tup n => lv σ c a = v)).filter
                (fun σ => walk σ L' v = q ∧ Ψ σ)).card
              ≤ (n - s) ^ (m + 1) * ((C.filter (fun σ : Tup n => lv σ c a = v)).filter Ψ).card :=
                Nat.mul_le_mul_left _ h3
            _ = (n - s) * ((n - s) ^ m * ((C.filter (fun σ : Tup n => lv σ c a = v)).filter Ψ).card) := by
                ring
            _ ≤ (n - s) * (K * (C.filter (fun σ : Tup n => lv σ c a = v)).card) :=
                Nat.mul_le_mul_left _ h1
            _ = K * ((n - s) * (C.filter (fun σ : Tup n => lv σ c a = v)).card) := by ring
            _ ≤ K * ((n - (Src (linv c)).card) * (C.filter (fun σ : Tup n => lv σ c a = v)).card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
            _ ≤ K * C.card := Nat.mul_le_mul_left _ h2
            _ ≤ K * C.card + L'.length * s * K * (C.filter (fun σ : Tup n => lv σ c a = v)).card :=
                Nat.le_add_right _ _
      · rw [if_neg hvS, zero_add]
        apply ih hred'.2 (C.filter (fun σ : Tup n => lv σ c a = v)) (nSrc Src c a v) (insert v Sn) v q hStv
        · exact nSrc_subset Src c a v (insert v Sn)
            (fun c' => (hSrc c').trans (Finset.subset_insert _ _))
            (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
        · rw [Finset.card_insert_of_notMem hvS]
          omega
        · exact Finset.mem_insert_of_mem hq
        · exact Finset.mem_insert_self _ _
        · intro c' hc' hmem
          have hR := hred'.1 c' hc'
          have hne : c' ≠ linv c := by
            rintro rfl
            have h6 := hR rfl
            simp [linv] at h6
          by_cases h1 : c' = c
          · subst h1
            rw [nSrc_self, Finset.mem_insert] at hmem
            rcases hmem with h | h
            · exact hvS (h ▸ ha)
            · exact hvS (hSrc _ h)
          · rw [nSrc_other Src c a v c' h1 hne] at hmem
            exact hvS (hSrc _ hmem)
        · intro _ hvq
          exact hvS (hvq ▸ hq)
    have hind : ∑ v ∈ (Finset.univ : Finset (Fin n)), (if v ∈ Sn then K * C.card else 0) =
        Sn.card * (K * C.card) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    have hs : Sn.card ≤ s := by omega
    calc (n - s) ^ (m + 1) * (C.filter (fun σ => walk σ (c :: L') a = q ∧ Ψ σ)).card
        = ∑ v ∈ (Finset.univ : Finset (Fin n)), (n - s) ^ (m + 1) *
            ((C.filter (fun σ : Tup n => lv σ c a = v)).filter (fun σ => walk σ L' v = q ∧ Ψ σ)).card := by
          rw [hdecomp, Finset.mul_sum]
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)), ((if v ∈ Sn then K * C.card else 0) +
            L'.length * s * K * (C.filter (fun σ : Tup n => lv σ c a = v)).card) :=
          Finset.sum_le_sum hterm
      _ = Sn.card * (K * C.card) + L'.length * s * K * C.card := by
          rw [Finset.sum_add_distrib, hind, ← Finset.mul_sum,
            ← Finset.card_eq_sum_card_fiberwise (fun σ _ => Finset.mem_univ _)]
      _ ≤ s * (K * C.card) + L'.length * s * K * C.card :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      _ = (c :: L').length * s * K * C.card := by
          rw [List.length_cons]
          ring

lemma outer (Lw : List (Fin 3 × Bool)) (hred : FreeGroup.IsReduced Lw) (hne : Lw ≠ [])
    (l : ℕ) (hl : Lw.length ≤ l) (s : ℕ) :
    ∀ m : ℕ, ∀ (C : Finset (Fin 3 → Equiv.Perm (Fin n)))
      (Src : Fin 3 × Bool → Finset (Fin n)) (Sn : Finset (Fin n)),
      St C Src → (∀ c, Src c ⊆ Sn) → Sn.card + m * (l + 1) ≤ s →
      (n - s) ^ m * (C.filter (fun σ => ∀ q, walk σ Lw q = q)).card ≤ (l * s) ^ m * C.card := by
  intro m
  induction m with
  | zero =>
    intro C Src Sn _ _ _
    simp only [pow_zero, one_mul]
    exact Finset.card_filter_le _ _
  | succ m ih =>
    intro C Src Sn hSt hSrc hlen
    have hexp : (m + 1) * (l + 1) = m * (l + 1) + (l + 1) := by ring
    by_cases hd : n ≤ s
    · have h0 : n - s = 0 := by omega
      rw [h0]
      simp
    · have hlt : Sn.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hin := inner (fun σ => ∀ q, walk σ Lw q = q) s l m ((l * s) ^ m) ih Lw hred C Src
        (insert q Sn) q q hSt (fun c => (hSrc c).trans (Finset.subset_insert _ _))
        (by rw [Finset.card_insert_of_notMem hq]; omega)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        (fun c _ hh => hq (hSrc c hh)) (fun h => absurd h hne)
      calc (n - s) ^ (m + 1) * (C.filter (fun σ => ∀ q, walk σ Lw q = q)).card
          ≤ (n - s) ^ (m + 1) *
            (C.filter (fun σ => walk σ Lw q = q ∧ ∀ q, walk σ Lw q = q)).card := by
            apply Nat.mul_le_mul_left
            apply Finset.card_le_card
            intro σ hσ
            rw [Finset.mem_filter] at hσ ⊢
            exact ⟨hσ.1, hσ.2 q, hσ.2⟩
        _ ≤ Lw.length * s * (l * s) ^ m * C.card := hin
        _ ≤ l * s * (l * s) ^ m * C.card := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_right _ hl
        _ = (l * s) ^ (m + 1) * C.card := by ring

theorem core (Lw : List (Fin 3 × Bool)) (hred : FreeGroup.IsReduced Lw) (hne : Lw ≠ [])
    (l : ℕ) (hl : Lw.length ≤ l) (M : ℕ) :
    (n - M * (l + 1)) ^ M * (Finset.univ.filter
      (fun σ : Fin 3 → Equiv.Perm (Fin n) => ∀ q, walk σ Lw q = q)).card ≤
    (l * (M * (l + 1))) ^ M * (n.factorial) ^ 3 := by
  have h := outer (n := n) Lw hred hne l hl (M * (l + 1)) M Finset.univ (fun _ => ∅) ∅
    ⟨fun _ _ _ _ _ _ _ => Finset.mem_univ _, fun _ _ _ _ => by simp⟩
    (fun _ => Finset.empty_subset _) (by simp)
  have hc : (Finset.univ : Finset (Fin 3 → Equiv.Perm (Fin n))).card = n.factorial ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin]
  rwa [hc] at h

lemma walk_map_linv (σ : Fin 3 → Equiv.Perm (Fin n)) :
    ∀ (L : List (Fin 3 × Bool)) (q : Fin n),
      walk σ (L.map linv) q = ((L.map (lv σ)).prod)⁻¹ q := by
  intro L
  induction L with
  | nil =>
    intro q
    simp [walk]
  | cons c L ih =>
    intro q
    simp only [List.map_cons, walk, List.prod_cons, mul_inv_rev, Equiv.Perm.mul_apply]
    rw [ih, lv_linv]

lemma isReduced_map_linv {L : List (Fin 3 × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map linv) := by
  unfold FreeGroup.IsReduced at h ⊢
  refine List.isChain_map_of_isChain linv (fun a b hab h1 => ?_) h
  simp only [linv] at h1 ⊢
  rw [hab h1]

end Core


section Union

variable {n : ℕ}

-- All lists of letters of length at most i.
def wordsLE : ℕ → Finset (List (Fin 3 × Bool))
  | 0 => {[]}
  | i + 1 => insert [] ((Finset.univ ×ˢ wordsLE i).image (fun p => p.1 :: p.2))

lemma mem_wordsLE : ∀ (i : ℕ) (L : List (Fin 3 × Bool)), L.length ≤ i → L ∈ wordsLE i := by
  intro i
  induction i with
  | zero =>
    intro L hL
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simp [wordsLE]
  | succ i ih =>
    intro L hL
    cases L with
    | nil => simp [wordsLE]
    | cons c L' =>
      rw [wordsLE, Finset.mem_insert, Finset.mem_image]
      right
      refine ⟨(c, L'), ?_, rfl⟩
      rw [Finset.mem_product]
      exact ⟨Finset.mem_univ _, ih L' (by simpa using hL)⟩

lemma card_wordsLE : ∀ i : ℕ, (wordsLE i).card ≤ 7 ^ i := by
  intro i
  induction i with
  | zero => simp [wordsLE]
  | succ i ih =>
    have h1 : (wordsLE (i + 1)).card ≤
        (((Finset.univ : Finset (Fin 3 × Bool)) ×ˢ wordsLE i).image
          (fun p => p.1 :: p.2)).card + 1 := by
      rw [wordsLE]
      exact Finset.card_insert_le _ _
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3 × Bool)) ×ˢ wordsLE i)
      (f := fun p => p.1 :: p.2)
    have h3 : ((Finset.univ : Finset (Fin 3 × Bool)) ×ˢ wordsLE i).card =
        6 * (wordsLE i).card := by
      rw [Finset.card_product]
      simp
    have h4 : 1 ≤ 7 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have h5 : 7 ^ (i + 1) = 7 * 7 ^ i := by ring
    omega

lemma coe_prod (x : Fin 3 → alternatingGroup (Fin n)) (L : List (Fin 3 × Bool)) :
    (((L.map (lv x)).prod : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
      (L.map (lv (fun i => (x i : Equiv.Perm (Fin n))))).prod := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    congr 1
    rcases c with ⟨i, b⟩
    cases b <;> simp [lv]

lemma word_count (L : List (Fin 3 × Bool)) (hred : FreeGroup.IsReduced L) (hne : L ≠ [])
    (l : ℕ) (hl : L.length ≤ l) (M : ℕ) :
    (n - M * (l + 1)) ^ M * (Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => (L.map (lv x)).prod = 1)).card ≤
    (l * (M * (l + 1))) ^ M * n.factorial ^ 3 := by
  refine le_trans (Nat.mul_le_mul_left _ ?_)
    (core (L.map linv) (isReduced_map_linv hred) (by simpa using hne) l (by simpa using hl) M)
  apply Finset.card_le_card_of_injOn (fun x => fun i => (x i : Equiv.Perm (Fin n)))
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun q => ?_⟩
    rw [walk_map_linv, ← coe_prod, hx.2]
    simp
  · intro x _ y _ h
    funext i
    exact Subtype.ext (congrFun h i)

lemma bad_count (r M : ℕ)
    [DecidablePred (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)] :
    (n - M * (2 * r + 1)) ^ M * (Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card ≤
    7 ^ (2 * r) * ((2 * r * (M * (2 * r + 1))) ^ M * n.factorial ^ 3) := by
  classical
  have hsub : (Finset.univ.filter (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)) ⊆
      ((wordsLE (2 * r)).filter
        (fun L => L ≠ [] ∧ FreeGroup.IsReduced L ∧ L.length ≤ 2 * r)).biUnion
        (fun L => Finset.univ.filter
          (fun x : Fin 3 → alternatingGroup (Fin n) => (L.map (lv x)).prod = 1)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hnot
    apply hx.2
    intro L hne hred hlen hprod
    apply hnot
    rw [Finset.mem_biUnion]
    exact ⟨L, Finset.mem_filter.mpr ⟨mem_wordsLE _ L hlen, hne, hred, hlen⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod⟩⟩
  calc (n - M * (2 * r + 1)) ^ M * (Finset.univ.filter
        (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card
      ≤ (n - M * (2 * r + 1)) ^ M * (((wordsLE (2 * r)).filter
        (fun L => L ≠ [] ∧ FreeGroup.IsReduced L ∧ L.length ≤ 2 * r)).biUnion
        (fun L => Finset.univ.filter
          (fun x : Fin 3 → alternatingGroup (Fin n) => (L.map (lv x)).prod = 1))).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ (n - M * (2 * r + 1)) ^ M * ∑ L ∈ (wordsLE (2 * r)).filter
        (fun L => L ≠ [] ∧ FreeGroup.IsReduced L ∧ L.length ≤ 2 * r),
        (Finset.univ.filter
          (fun x : Fin 3 → alternatingGroup (Fin n) => (L.map (lv x)).prod = 1)).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ L ∈ (wordsLE (2 * r)).filter
        (fun L => L ≠ [] ∧ FreeGroup.IsReduced L ∧ L.length ≤ 2 * r),
        (n - M * (2 * r + 1)) ^ M * (Finset.univ.filter
          (fun x : Fin 3 → alternatingGroup (Fin n) => (L.map (lv x)).prod = 1)).card :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _L ∈ (wordsLE (2 * r)).filter
        (fun L => L ≠ [] ∧ FreeGroup.IsReduced L ∧ L.length ≤ 2 * r),
        (2 * r * (M * (2 * r + 1))) ^ M * n.factorial ^ 3 := by
        apply Finset.sum_le_sum
        intro L hL
        rw [Finset.mem_filter] at hL
        exact word_count L hL.2.2.1 hL.2.1 (2 * r) hL.2.2.2 M
    _ = ((wordsLE (2 * r)).filter
        (fun L => L ≠ [] ∧ FreeGroup.IsReduced L ∧ L.length ≤ 2 * r)).card *
        ((2 * r * (M * (2 * r + 1))) ^ M * n.factorial ^ 3) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 7 ^ (2 * r) * ((2 * r * (M * (2 * r + 1))) ^ M * n.factorial ^ 3) :=
        Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_wordsLE _))

end Union

section Final

lemma poly_exp (C : ℕ) : ∃ A : ℕ, ∀ a : ℕ, A ≤ a → C * (a + 2) ^ 14 ≤ 2 ^ a := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 14 (r := (2 : ℝ)) (by norm_num)
  have hpos : (0 : ℝ) < 1 / (4 * ((C : ℝ) + 1)) := by positivity
  have hev := h.eventually (gt_mem_nhds hpos)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp hev
  refine ⟨A, fun a ha => ?_⟩
  have h1 := hA (a + 2) (by omega)
  have h2 : ((a + 2 : ℕ) : ℝ) ^ 14 * (4 * ((C : ℝ) + 1)) < 2 ^ (a + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    linarith
  have h3 : (C : ℝ) * ((a + 2 : ℕ) : ℝ) ^ 14 ≤ 2 ^ a := by
    have h4 : (2 : ℝ) ^ (a + 2) = 4 * 2 ^ a := by
      rw [pow_add]
      ring
    have h5 : (0 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) ^ 14 := by positivity
    nlinarith
  exact_mod_cast h3

lemma lin1 (n s : ℕ) (h1 : 2 * s ≤ n) (hs : 1 ≤ s) : s < n ∧ n ≤ 2 * (n - s) := by
  omega

lemma two_le_c (j : ℕ) : 2 ≤ 50176 * (j + 1) := by
  omega

lemma arith_gen (j n s B X : ℕ) (hs1 : 1 ≤ s) (hsB : s ≤ B)
    (h1 : 50176 * (j + 1) * B ^ 7 ≤ n) (h4 : X ≤ 49 * n ^ 6) :
    s < n ∧ (j + 1) * (X * (B ^ 7 * 8)) ≤ (n - s) ^ 7 := by
  have hBB : B ≤ B ^ 7 := Nat.le_self_pow (by norm_num) B
  have h2s : 2 * s ≤ n := by
    calc 2 * s ≤ 2 * B ^ 7 := Nat.mul_le_mul_left _ (hsB.trans hBB)
      _ ≤ 50176 * (j + 1) * B ^ 7 := Nat.mul_le_mul_right _ (two_le_c j)
      _ ≤ n := h1
  obtain ⟨hsn, h3⟩ := lin1 n s h2s hs1
  refine ⟨hsn, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ 7 by norm_num)
  calc 2 ^ 7 * ((j + 1) * (X * (B ^ 7 * 8)))
      ≤ 2 ^ 7 * ((j + 1) * (49 * n ^ 6 * (B ^ 7 * 8))) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ h4
    _ = (50176 * (j + 1) * B ^ 7) * n ^ 6 := by ring
    _ ≤ n * n ^ 6 := Nat.mul_le_mul_right _ h1
    _ = n ^ 7 := by ring
    _ ≤ (2 * (n - s)) ^ 7 := Nat.pow_le_pow_left h3 7
    _ = 2 ^ 7 * (n - s) ^ 7 := by ring

lemma aux_B (a : ℕ) : 2 * (a + 1) * (7 * (2 * (a + 1) + 1)) ≤ 28 * (a + 2) ^ 2 := by
  nlinarith [Nat.zero_le a]

lemma aux_s1 (a : ℕ) : 1 ≤ 7 * (2 * (a + 1) + 1) := by
  omega

lemma aux_sB (a : ℕ) : 7 * (2 * (a + 1) + 1) ≤ 2 * (a + 1) * (7 * (2 * (a + 1) + 1)) := by
  calc 7 * (2 * (a + 1) + 1) = 1 * (7 * (2 * (a + 1) + 1)) := (one_mul _).symm
    _ ≤ 2 * (a + 1) * (7 * (2 * (a + 1) + 1)) := Nat.mul_le_mul_right _ (by omega)

lemma aux_7 (a n : ℕ) (h2a : 2 ^ a ≤ n) : 7 ^ (2 * (a + 1)) ≤ 49 * n ^ 6 := by
  have e1 : 7 ^ (2 * (a + 1)) = 49 * 49 ^ a := by
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, pow_add, pow_mul]
    norm_num [mul_comm]
  have e2 : (64 : ℕ) ^ a = (2 ^ a) ^ 6 := by
    rw [← pow_mul, mul_comm a 6, pow_mul]
    norm_num
  calc 7 ^ (2 * (a + 1)) = 49 * 49 ^ a := e1
    _ ≤ 49 * 64 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) a)
    _ = 49 * (2 ^ a) ^ 6 := by rw [e2]
    _ ≤ 49 * n ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2a 6)

lemma arith (j a n : ℕ) (h2a : 2 ^ a ≤ n)
    (hA : 50176 * (j + 1) * 28 ^ 7 * (a + 2) ^ 14 ≤ 2 ^ a) :
    7 * (2 * (a + 1) + 1) < n ∧
    (j + 1) * (7 ^ (2 * (a + 1)) * ((2 * (a + 1) * (7 * (2 * (a + 1) + 1))) ^ 7 * 8)) ≤
      (n - 7 * (2 * (a + 1) + 1)) ^ 7 := by
  have hB7 : (2 * (a + 1) * (7 * (2 * (a + 1) + 1))) ^ 7 ≤ 28 ^ 7 * (a + 2) ^ 14 := by
    calc (2 * (a + 1) * (7 * (2 * (a + 1) + 1))) ^ 7 ≤ (28 * (a + 2) ^ 2) ^ 7 :=
          Nat.pow_le_pow_left (aux_B a) 7
      _ = 28 ^ 7 * (a + 2) ^ 14 := by rw [mul_pow, ← pow_mul]
  have h1 : 50176 * (j + 1) * (2 * (a + 1) * (7 * (2 * (a + 1) + 1))) ^ 7 ≤ n := by
    calc 50176 * (j + 1) * (2 * (a + 1) * (7 * (2 * (a + 1) + 1))) ^ 7
        ≤ 50176 * (j + 1) * (28 ^ 7 * (a + 2) ^ 14) := Nat.mul_le_mul_left _ hB7
      _ = 50176 * (j + 1) * 28 ^ 7 * (a + 2) ^ 14 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ a := hA
      _ ≤ n := h2a
  exact arith_gen j n _ _ _ (aux_s1 a) (aux_sB a) h1 (aux_7 a n h2a)

-- The small set expansion property of the target, with k = 3 and m = 0.
def SmallExp (n : ℕ) (x : Fin 3 → alternatingGroup (Fin n)) : Prop :=
  ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
    (1 / ((0 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
      (OMA.S_arxiv_1807_03879.edgesOut (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)

lemma prob_bound (n j : ℕ) (hn2 : 2 ≤ n) (r : ℕ) (hr : 1 ≤ r) (hnr : n < 2 ^ r)
    (hpos : 7 * (2 * r + 1) < n)
    (harith : (j + 1) * (7 ^ (2 * r) * ((2 * r * (7 * (2 * r + 1))) ^ 7 * 8)) ≤
      (n - 7 * (2 * r + 1)) ^ 7) :
    1 - 1 / ((j + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin 3 → alternatingGroup (Fin n) // SmallExp n x} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 := by
  classical
  have hcardP : Nat.card {x : Fin 3 → alternatingGroup (Fin n) // SmallExp n x} =
      (Finset.univ.filter (fun x : Fin 3 → alternatingGroup (Fin n) => SmallExp n x)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hgoodP : ∀ x : Fin 3 → alternatingGroup (Fin n), Good x r → SmallExp n x := by
    intro x hg Y hY
    have h := det hg hr hnr Y hY
    have h' : (2 : ℝ) * (Y.card : ℝ) ≤
        (OMA.S_arxiv_1807_03879.edgesOut (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ) := by
      exact_mod_cast h
    have h0 : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
    simp only [zero_add, Nat.cast_one, div_one, one_mul]
    linarith
  have htot : (Finset.univ : Finset (Fin 3 → alternatingGroup (Fin n))).card =
      Fintype.card (alternatingGroup (Fin n)) ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsplit : (Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => Good x r)).card +
      (Finset.univ.filter (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card =
      Fintype.card (alternatingGroup (Fin n)) ^ 3 := by
    rw [Finset.card_filter_add_card_filter_not, htot]
  have hmono : (Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => Good x r)).card ≤
      (Finset.univ.filter (fun x : Fin 3 → alternatingGroup (Fin n) => SmallExp n x)).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hgoodP x hx.2⟩
  have hfact : n.factorial ^ 3 = 8 * Fintype.card (alternatingGroup (Fin n)) ^ 3 := by
    have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    have h2 : 2 * Fintype.card (alternatingGroup (Fin n)) = n.factorial := by
      rw [two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
    rw [← h2]
    ring
  have hbad := bad_count (n := n) r 7
  have hD : 0 < (n - 7 * (2 * r + 1)) ^ 7 := Nat.pow_pos (Nat.sub_pos_of_lt hpos)
  have hbad2 : (j + 1) * (Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card ≤
      Fintype.card (alternatingGroup (Fin n)) ^ 3 := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc (n - 7 * (2 * r + 1)) ^ 7 * ((j + 1) * (Finset.univ.filter
          (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card)
        = (j + 1) * ((n - 7 * (2 * r + 1)) ^ 7 * (Finset.univ.filter
          (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card) := by ring
      _ ≤ (j + 1) * (7 ^ (2 * r) * ((2 * r * (7 * (2 * r + 1))) ^ 7 * n.factorial ^ 3)) :=
          Nat.mul_le_mul_left _ hbad
      _ = ((j + 1) * (7 ^ (2 * r) * ((2 * r * (7 * (2 * r + 1))) ^ 7 * 8))) *
          Fintype.card (alternatingGroup (Fin n)) ^ 3 := by
          rw [hfact]
          ring
      _ ≤ (n - 7 * (2 * r + 1)) ^ 7 * Fintype.card (alternatingGroup (Fin n)) ^ 3 :=
          Nat.mul_le_mul_right _ harith
  rw [hcardP]
  have hT0 : 0 < Fintype.card (alternatingGroup (Fin n)) := Fintype.card_pos
  have hTpos : (0 : ℝ) < (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 := by positivity
  rw [le_div_iff₀ hTpos]
  have h1 : (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 ≤
      ((Finset.univ.filter
        (fun x : Fin 3 → alternatingGroup (Fin n) => SmallExp n x)).card : ℝ) +
      ((Finset.univ.filter
        (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card : ℝ) := by
    have h6 : Fintype.card (alternatingGroup (Fin n)) ^ 3 ≤
        (Finset.univ.filter (fun x : Fin 3 → alternatingGroup (Fin n) => SmallExp n x)).card +
        (Finset.univ.filter (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card := by
      rw [← hsplit]
      exact Nat.add_le_add_right hmono _
    exact_mod_cast h6
  have h2 : ((j + 1 : ℕ) : ℝ) * ((Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card : ℝ) ≤
      (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 := by
    exact_mod_cast hbad2
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have h3 : ((Finset.univ.filter
      (fun x : Fin 3 → alternatingGroup (Fin n) => ¬ Good x r)).card : ℝ) ≤
      (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 / ((j + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hj]
    linarith
  calc (1 - 1 / ((j + 1 : ℕ) : ℝ)) * (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3
      = (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 -
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ 3 / ((j + 1 : ℕ) : ℝ) := by ring
    _ ≤ ((Finset.univ.filter
        (fun x : Fin 3 → alternatingGroup (Fin n) => SmallExp n x)).card : ℝ) := by linarith

end Final

end OMA.Alt1807H1

theorem OMA.solution : OMA.R_arxiv_1807_03879_R1.H1 := by
  unfold OMA.R_arxiv_1807_03879_R1.H1
  refine ⟨3, by norm_num, 0, fun j => ?_⟩
  obtain ⟨A, hA⟩ := OMA.Alt1807H1.poly_exp (50176 * (j + 1) * 28 ^ 7)
  refine ⟨2 ^ (A + 1), fun n hn => ?_⟩
  have h21 : 2 ^ 1 ≤ 2 ^ (A + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have ha : A ≤ Nat.log 2 n := by
    have h5 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
    omega
  have h2a : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨hpos, harith⟩ := OMA.Alt1807H1.arith j (Nat.log 2 n) n h2a (hA _ ha)
  exact OMA.Alt1807H1.prob_bound n j hn2 (Nat.log 2 n + 1) (Nat.le_add_left 1 _) hlt hpos harith
