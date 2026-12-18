/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @huddster2000, statement commit a38687cfafc9fdf869b911c5d1cc2e4477cc0d60, based on the MathOverflow question (https://mathoverflow.net/questions/376901).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #183082.
Source: https://github.com/xor2k/open-math-agents/blob/c5d23d4bbf445a12c0dcf06f3e2254db452b956c/proofs/mo-376901.lean
Source commit: c5d23d4bbf445a12c0dcf06f3e2254db452b956c
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_376901

open OMA.S_mo_376901
open Set Order

/-!
For each countable ordinal, we construct a countable filtered group with arbitrarily
many independent elements of order `p` in each layer below that ordinal. A
back-and-forth argument embeds a shorter such group into a taller one while meeting
every order-`p` coset in the layers below the shorter group's length. Unions
of chains of these extensions preserve the earlier layers. A maximal union has
length `ω₁`.
-/

namespace OMA.Mo376901

noncomputable section

private abbrev Circle := AddCircle (1 : ℚ)

private def supported : AddSubgroup (ℝ → Circle) where
  carrier := {x | (Function.support x).Countable}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).mono (by
    intro i hi
    change x i ≠ 0 ∨ y i ≠ 0
    by_contra! h
    exact hi (by change x i + y i = 0; simp [h.1, h.2]))
  neg_mem' {x} hx := hx.mono (by simp [Function.support])

private abbrev U := ↥supported

private instance : DivisibleBy U ℤ where
  div x n := by
    classical
    refine ⟨fun i => if x.1 i = 0 then 0 else DivisibleBy.div (x.1 i) n, ?_⟩
    exact x.2.mono (by intro i hi h; exact hi (if_pos h))
  div_zero x := by
    classical
    ext i
    change (if x.1 i = 0 then 0 else DivisibleBy.div (x.1 i) (0 : ℤ)) = 0
    simp [DivisibleBy.div_zero]
  div_cancel {n} x hn := by
    ext i
    change n • (if x.1 i = 0 then 0 else DivisibleBy.div (x.1 i) n) = _
    split_ifs with h
    · simp [h]
    · exact DivisibleBy.div_cancel _ hn

private def coord (i : ℝ) : U →+ Circle where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

private def active (S : AddSubgroup U) : Set ℝ := ⋃ x : S, Function.support x.1.1

private theorem active_countable (S : AddSubgroup U) [Countable S] :
    (active S).Countable := countable_iUnion fun x => x.1.2

private theorem coord_eq_zero {S : AddSubgroup U} {i : ℝ} (hi : i ∉ active S)
    {x : U} (hx : x ∈ S) : coord i x = 0 := by
  by_contra h
  exact hi (mem_iUnion.mpr ⟨⟨x, hx⟩, h⟩)

private def point (i : ℝ) : Circle →+ U where
  toFun x := by
    classical
    refine ⟨fun j => if j = i then x else 0, (countable_singleton i).mono ?_⟩
    intro j h
    by_contra! hj
    exact h (if_neg hj)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext j; change (if j = i then x + y else 0) = _; split_ifs <;> simp [*]

private theorem coord_point (i : ℝ) (x : Circle) : coord i (point i x) = x := by
  classical
  change (if i = i then x else 0) = x
  simp

private theorem root_with_coord {p : ℕ} (hp : p.Prime) {S : AddSubgroup U} [Countable S]
    {x : U} (hx : x ∈ S) :
    ∃ (y : U) (i : ℝ), p • y = x ∧ i ∉ active S ∧ addOrderOf (coord i y) = p := by
  classical
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcount := active_countable S
  have hfree : ∃ i, i ∉ active S := by
    by_contra! h
    exact Set.not_countable_univ (Set.eq_univ_of_forall h ▸ hcount)
  obtain ⟨i, hi⟩ := hfree
  let c : Circle := ↑((1 : ℚ) / (p : ℚ))
  have hc : addOrderOf c = p := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) hp.pos
  have hpc : p • c = 0 := hc ▸ addOrderOf_nsmul_eq_zero c
  let v : U := DivisibleBy.div x (p : ℤ)
  have hv : p • v = x := by
    rw [← natCast_zsmul]
    exact DivisibleBy.div_cancel _ hn
  refine ⟨v + point i (c - coord i v), i, ?_, hi, ?_⟩
  · have hm : p • coord i v = 0 := by
      rw [← map_nsmul, hv, coord_eq_zero hi hx]
    simp [hv, ← map_nsmul, nsmul_sub, hpc, hm]
  · simpa only [map_add, coord_point, add_sub_cancel] using hc

private structure Fil (p : ℕ) (cut : Ordinal.{0}) where
  F : Ordinal.{0} → AddSubgroup U
  anti : Antitone F
  vanish : F cut = ⊥
  cont : ∀ l, IsSuccLimit l → ∀ x, x ∈ F l ↔ ∀ β < l, x ∈ F β
  rise : ∀ {α x}, x ∈ F α → p • x ∈ F (succ α)
  torsion : ∀ x ∈ F 0, ∃ k : ℕ, p ^ k • x = 0

private def Fil.Ext {p : ℕ} {a b : Ordinal} (G : Fil p a) (H : Fil p b) : Prop :=
  ∀ α x, x ∈ G.F α ↔ x ∈ G.F 0 ∧ x ∈ H.F α

private theorem Fil.Ext.le {p : ℕ} {a b : Ordinal} {G : Fil p a} {H : Fil p b}
    (h : G.Ext H) (α : Ordinal) : G.F α ≤ H.F α := fun x hx => ((h α x).mp hx).2

private theorem Fil.Ext.refl {p : ℕ} {a : Ordinal} (G : Fil p a) : G.Ext G :=
  fun _ _ => ⟨fun hx => ⟨G.anti zero_le hx, hx⟩, And.right⟩

private theorem Fil.Ext.trans {p : ℕ} {a b c : Ordinal} {G : Fil p a} {H : Fil p b}
    {J : Fil p c} (h : G.Ext H) (k : H.Ext J) : G.Ext J := by
  intro α x
  rw [h α x, k α x]
  exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, h.le 0 hx.1, hx.2⟩⟩

private theorem Fil.eq_zero {p : ℕ} {a : Ordinal} (G : Fil p a) {β : Ordinal}
    (h : a ≤ β) {x : U} (hx : x ∈ G.F β) : x = 0 := by
  simpa [G.vanish] using G.anti h hx

private def trivialFil (p : ℕ) (a : Ordinal) : Fil p a where
  F _ := ⊥
  anti := fun _ _ _ => le_rfl
  vanish := rfl
  cont l hl x := by
    simpa using show x = 0 ↔ ∀ β < l, x = 0 from
      ⟨fun h _ _ => h, fun h => h 0 (bot_lt_iff_ne_bot.mpr hl.ne_bot)⟩
  rise := by simp
  torsion := by simp

private abbrev CountFil (p : ℕ) (a : Ordinal) := {G : Fil p a // Countable (G.F 0)}

private theorem nsmul_zsmul_swap {B : Type*} [AddCommGroup B] (n : ℕ) (r : ℤ) (x : B) :
    n • (r • x) = r • (n • x) := calc
  n • (r • x) = (n : ℤ) • (r • x) := (natCast_zsmul _ _).symm
  _ = r • ((n : ℤ) • x) := smul_comm _ _ _
  _ = r • (n • x) := by rw [natCast_zsmul]

/-- Adjoin a root at the prescribed height, with a fresh coordinate to preserve
the heights of the old elements. -/
private theorem adjoin {p : ℕ} (hp : p.Prime) {a γ : Ordinal} (hγ : γ < a)
    (G : CountFil p a) (x : U) (hx : x ∈ G.1.F (succ γ)) :
    ∃ (H : CountFil p a) (y : U), G.1.Ext H.1 ∧ y ∈ H.1.F γ ∧ p • y = x ∧
      ∀ z ∈ G.1.F 0, y - z ∉ H.1.F (succ γ) := by
  classical
  have : Countable (G.1.F 0) := G.2
  obtain ⟨y, i, hy, hi, ho⟩ := root_with_coord hp (G.1.anti zero_le hx)
  let F' : Ordinal → AddSubgroup U := fun β =>
    if β ≤ γ then G.1.F β ⊔ AddSubgroup.zmultiples y else G.1.F β
  have mem' (β : Ordinal) (hβ : β ≤ γ) (z : U) :
      z ∈ F' β ↔ ∃ w ∈ G.1.F β, ∃ n : ℤ, w + n • y = z := by
    simp only [F', if_pos hβ, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨w, hw, _, ⟨n, rfl⟩, rfl⟩
      exact ⟨w, hw, n, rfl⟩
    · rintro ⟨w, hw, n, rfl⟩
      exact ⟨w, hw, _, ⟨n, rfl⟩, rfl⟩
  have old (β : Ordinal) : G.1.F β ≤ F' β := by
    dsimp [F']
    split_ifs <;> simp
  have reflect (β : Ordinal) {z : U} (hz : z ∈ G.1.F 0) (h : z ∈ F' β) :
      z ∈ G.1.F β := by
    by_cases hβ : β ≤ γ
    · obtain ⟨w, hw, n, hn⟩ := (mem' β hβ z).1 h
      have he : n • coord i y = 0 := by
        simpa [coord_eq_zero hi hz, coord_eq_zero hi (G.1.anti zero_le hw)] using
          congrArg (coord i) hn
      obtain ⟨r, hr⟩ := (addOrderOf_dvd_iff_zsmul_eq_zero.2 he)
      rw [ho] at hr
      have hxy : n • y = r • x := by
        rw [hr, mul_comm, mul_zsmul, natCast_zsmul, hy]
      rw [← hn, hxy]
      exact (G.1.F β).add_mem hw ((G.1.F β).zsmul_mem (G.1.anti (hβ.trans (le_succ _)) hx) _)
    · simpa [F', hβ] using h
  have hanti : Antitone F' := by
    intro β δ h
    by_cases hδ : δ ≤ γ
    · simpa [F', hδ, h.trans hδ] using
        sup_le_sup_right (G.1.anti h) (AddSubgroup.zmultiples y)
    · simpa [F', hδ] using (G.1.anti h).trans (old β)
  have hy' : y ∈ F' γ := (mem' γ le_rfl y).2 ⟨0, zero_mem _, 1, by simp⟩
  have hcount : Countable (F' 0) := by
    apply Set.countable_coe_iff.mpr
    apply ((Set.countable_range (fun w : G.1.F 0 × ℤ => w.1.1 + w.2 • y))).mono
    intro z hz
    obtain ⟨w, hw, n, rfl⟩ := (mem' 0 zero_le z).mp hz
    exact ⟨(⟨w, hw⟩, n), rfl⟩
  let H : Fil p a :=
    { F := F'
      anti := hanti
      vanish := by simpa [F', hγ.not_ge] using G.1.vanish
      cont := by
        intro l hl z
        refine ⟨fun hz β hβ => hanti hβ.le hz, fun hz => ?_⟩
        by_cases hlγ : l ≤ γ
        · obtain ⟨w, hw, n, rfl⟩ :=
            (mem' 0 zero_le z).mp (hz 0 (bot_lt_iff_ne_bot.mpr hl.ne_bot))
          refine (mem' l hlγ _).mpr ⟨w, (G.1.cont l hl w).mpr ?_, n, rfl⟩
          intro β hβ
          apply reflect β hw
          simpa using (F' β).sub_mem (hz β hβ)
            ((F' β).zsmul_mem (hanti (hβ.le.trans hlγ) hy') n)
        · have hz₀ : z ∈ G.1.F 0 := by
            have := hz (succ γ) (hl.succ_lt (lt_of_not_ge hlγ))
            exact G.1.anti zero_le (by simpa [F', (lt_succ γ).not_ge] using this)
          apply old l
          exact (G.1.cont l hl z).2 fun β hβ => reflect β hz₀ (hz β hβ)
      rise := by
        intro β z hz
        by_cases hβ : β ≤ γ
        · obtain ⟨w, hw, n, rfl⟩ := (mem' β hβ z).1 hz
          rw [nsmul_add, nsmul_zsmul_swap, hy]
          exact old _ ((G.1.F _).add_mem (G.1.rise hw)
            ((G.1.F _).zsmul_mem (G.1.anti (succ_le_succ hβ) hx) _))
        · exact old _ (G.1.rise (by simpa [F', hβ] using hz))
      torsion := by
        intro z hz
        obtain ⟨w, hw, n, rfl⟩ := (mem' 0 zero_le z).1 hz
        have hmem : p • (w + n • y) ∈ G.1.F 0 := by
          rw [nsmul_add, nsmul_zsmul_swap, hy]
          exact (G.1.F 0).add_mem ((G.1.F 0).nsmul_mem hw _)
            ((G.1.F 0).zsmul_mem (G.1.anti zero_le hx) _)
        obtain ⟨k, hk⟩ := G.1.torsion _ hmem
        exact ⟨k + 1, by rwa [pow_succ, mul_nsmul, smul_comm p (p ^ k)]⟩ }
  refine ⟨⟨H, hcount⟩, y, fun β z => ⟨fun h => ⟨G.1.anti zero_le h, old β h⟩,
    fun h => reflect β h.1 h.2⟩, hy', hy, ?_⟩
  intro z hz h
  have h' : y - z ∈ G.1.F (succ γ) := by
    simpa [H, F', (lt_succ γ).not_ge] using h
  have he : coord i (y - z) = 0 := coord_eq_zero hi (G.1.anti zero_le h')
  rw [show coord i y = 0 from
    by simpa [map_sub, coord_eq_zero hi hz] using he, addOrderOf_zero] at ho
  exact hp.ne_one ho.symm

private theorem unionFil {p : ℕ} {ι : Type*} [Nonempty ι] {a : ι → Ordinal} {b : Ordinal}
    (G : ∀ i, Fil p (a i)) (hab : ∀ i, a i ≤ b)
    (cmp : ∀ i j, (G i).Ext (G j) ∨ (G j).Ext (G i)) :
    ∃ H : Fil p b, (∀ α, H.F α = ⨆ i, (G i).F α) ∧ ∀ i, (G i).Ext H := by
  let F : Ordinal → AddSubgroup U := fun α => ⨆ i, (G i).F α
  have d (α : Ordinal) : Directed (· ≤ ·) fun i => (G i).F α := by
    intro i j
    rcases cmp i j with h | h
    · exact ⟨j, h.le α, le_rfl⟩
    · exact ⟨i, le_rfl, h.le α⟩
  have mem (α : Ordinal) (x : U) : x ∈ F α ↔ ∃ i, x ∈ (G i).F α :=
    AddSubgroup.mem_iSup_of_directed (d α)
  have he (i : ι) (α : Ordinal) (x : U) :
      x ∈ (G i).F α ↔ x ∈ (G i).F 0 ∧ x ∈ F α := by
    refine ⟨fun h => ⟨(G i).anti zero_le h, (mem α x).2 ⟨i, h⟩⟩, ?_⟩
    rintro ⟨h0, hx⟩
    obtain ⟨j, hj⟩ := (mem α x).1 hx
    rcases cmp i j with h | h
    · exact (h α x).2 ⟨h0, hj⟩
    · exact h.le α hj
  have ha : Antitone F := by
    intro α β h x hx
    obtain ⟨i, hi⟩ := (mem β x).1 hx
    exact (mem α x).2 ⟨i, (G i).anti h hi⟩
  refine ⟨⟨F, ha, ?_, ?_, ?_, ?_⟩, fun _ => rfl, he⟩
  · apply bot_unique
    intro x hx
    obtain ⟨i, hi⟩ := (mem b x).1 hx
    simpa using (G i).eq_zero (hab i) hi
  · intro l hl x
    refine ⟨fun hx β hb => ha hb.le hx, fun hx => ?_⟩
    obtain ⟨i, hi⟩ := (mem 0 x).1 (hx 0 (bot_lt_iff_ne_bot.mpr hl.ne_bot))
    exact (mem l x).2 ⟨i, ((G i).cont l hl x).2 fun β hβ => (he i β x).2 ⟨hi, hx β hβ⟩⟩
  · intro α x hx
    obtain ⟨i, hi⟩ := (mem α x).1 hx
    exact (mem (succ α) _).2 ⟨i, (G i).rise hi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := (mem 0 x).1 hx
    exact (G i).torsion x hi

private theorem countable_Limit {ι : Type*} [Countable ι] [Nonempty ι]
    (F : ι → AddSubgroup U) (h : Directed (· ≤ ·) F)
    (hc : ∀ i, Countable (F i)) : Countable (⨆ i, F i : AddSubgroup U) := by
  apply Set.countable_coe_iff.mpr
  rw [AddSubgroup.coe_iSup_of_directed h]
  exact countable_iUnion fun i => Set.countable_coe_iff.mp (hc i)

private theorem countFilSeq {p : ℕ} {a : Ordinal} (G : ℕ → CountFil p a)
    (hG : ∀ n, (G n).1.Ext (G (n+1)).1) :
    ∃ H : CountFil p a, (∀ α, H.1.F α = ⨆ n, (G n).1.F α) ∧
      ∀ n, (G n).1.Ext H.1 := by
  have mono {n m : ℕ} (h : n ≤ m) : (G n).1.Ext (G m).1 := by
    induction m, h using Nat.le_induction with
    | base => exact Fil.Ext.refl _
    | succ m _ ih => exact ih.trans (hG m)
  have comp (n m : ℕ) : (G n).1.Ext (G m).1 ∨ (G m).1.Ext (G n).1 :=
    (le_total n m).imp mono mono
  obtain ⟨H, hH, he⟩ := unionFil (fun n => (G n).1) (fun _ => le_rfl) comp
  refine ⟨⟨H, ?_⟩, hH, he⟩
  rw [hH]
  exact countable_Limit _ (fun n m => ⟨max n m, (mono (le_max_left ..)).le _,
    (mono (le_max_right ..)).le _⟩) (fun n => (G n).2)

private def Roots {p : ℕ} {a : Ordinal} (G : Fil p a) : Prop :=
  ∀ α x, x ∈ G.F (succ α) → ∃ y ∈ G.F α, p • y = x

private def Plenty {p : ℕ} {a : Ordinal} (G : Fil p a) : Prop :=
  ∀ γ < a, ∀ T : Finset U, (∀ z ∈ T, z ∈ G.F 0) →
    ∃ y ∈ G.F γ, p • y = 0 ∧ ∀ z ∈ T, y - z ∉ G.F (succ γ)

private theorem round {p : ℕ} (hp : p.Prime) {a : Ordinal} [Countable (Iio a)]
    (G : CountFil p a) : ∃ H : CountFil p a, G.1.Ext H.1 ∧
      (∀ α x, x ∈ G.1.F (succ α) → ∃ y ∈ H.1.F α, p • y = x) ∧
      ∀ γ < a, ∃ y ∈ H.1.F γ, p • y = 0 ∧ ∀ z ∈ G.1.F 0, y - z ∉ H.1.F (succ γ) := by
  classical
  have : Countable (G.1.F 0) := G.2
  let : Encodable (Iio a × Option (G.1.F 0)) := Encodable.ofCountable _
  let job (n : ℕ) : Option (Iio a × Option (G.1.F 0)) := Encodable.decode n
  let J := {H : CountFil p a // G.1.Ext H.1}
  have step (n : ℕ) (H : J) : ∃ K : J, H.1.1.Ext K.1.1 ∧
      ∀ (γ : Iio a) (v : Option (G.1.F 0)), job n = some (γ, v) →
        let x : U := (v.map Subtype.val).getD 0
        x ∈ G.1.F (succ γ.1) →
          ∃ y ∈ K.1.1.F γ.1, p • y = x ∧
            ∀ z ∈ G.1.F 0, y - z ∉ K.1.1.F (succ γ.1) := by
    cases hj : job n with
    | none => exact ⟨H, Fil.Ext.refl _, by simp⟩
    | some j =>
      let x : U := (j.2.map Subtype.val).getD 0
      by_cases hx : x ∈ G.1.F (succ j.1.1)
      · obtain ⟨K, y, he, hy, hpy, hnew⟩ :=
          adjoin hp j.1.2 H.1 x (H.2.le _ hx)
        refine ⟨⟨K, H.2.trans he⟩, he, ?_⟩
        rintro γ v e
        have eq : j = (γ,v) := Option.some.inj e
        subst j
        exact fun _ => ⟨y, hy, hpy, fun z hz => hnew z (H.2.le 0 hz)⟩
      · refine ⟨H, Fil.Ext.refl _, ?_⟩
        rintro γ v e
        have eq : j = (γ,v) := Option.some.inj e
        subst j
        exact fun hv => (hx hv).elim
  let seq : ℕ → J := Nat.rec ⟨G, Fil.Ext.refl _⟩ (fun n H => (step n H).choose)
  have hseq (n : ℕ) := (step n (seq n)).choose_spec
  obtain ⟨H, -, he⟩ := countFilSeq (fun n => (seq n).1) (fun n => (hseq n).1)
  have accomplish (γ : Iio a) (v : Option (G.1.F 0))
      (hx : (v.map Subtype.val).getD 0 ∈ G.1.F (succ γ.1)) :
      ∃ (y : U), y ∈ H.1.F γ.1 ∧ p • y = (v.map Subtype.val).getD 0 ∧
        ∀ z ∈ G.1.F 0, y - z ∉ H.1.F (succ γ.1) := by
    let n := Encodable.encode (γ, v)
    obtain ⟨y, hy, hpy, hsep⟩ :=
      (hseq n).2 γ v (Encodable.encodek _) hx
    have memy := (seq (n+1)).1.1.anti zero_le hy
    refine ⟨y, (he (n+1)).le _ hy, hpy, fun z hz h => hsep z hz ?_⟩
    exact (he (n+1) _ _).2 ⟨sub_mem memy ((seq (n+1)).2.le 0 hz), h⟩
  refine ⟨H, he 0, ?_, ?_⟩
  · intro γ x hx
    by_cases hγ : γ < a
    · obtain ⟨y, hy, hpy, _⟩ := accomplish ⟨γ, hγ⟩
        (some ⟨x, G.1.anti zero_le hx⟩) hx
      exact ⟨y, hy, hpy⟩
    · exact ⟨0, zero_mem _, by simp [G.1.eq_zero ((le_of_not_gt hγ).trans (le_succ _)) hx]⟩
  · intro γ hγ
    exact accomplish ⟨γ, hγ⟩ none (zero_mem _)

/-- A countable union of rounds supplies all prescribed roots and fresh elements
of order `p` in every layer below the cutoff. -/
private theorem reservoir {p : ℕ} (hp : p.Prime) (a : Ordinal) [Countable (Iio a)] :
    ∃ G : CountFil p a, Roots G.1 ∧ Plenty G.1 := by
  classical
  let G : ℕ → CountFil p a := Nat.rec ⟨trivialFil p a, by change Countable (⊥ : AddSubgroup U); infer_instance⟩
    (fun _ G => (round hp G).choose)
  have hg (n : ℕ) := (round hp (G n)).choose_spec
  obtain ⟨H, hH, he⟩ := countFilSeq G (fun n => (hg n).1)
  have hdir (α : Ordinal) : Directed (· ≤ ·) fun n => (G n).1.F α :=
    Monotone.directed_le (monotone_nat_of_le_succ fun n => (hg n).1.le α)
  have hmem (α : Ordinal) (x : U) : x ∈ H.1.F α ↔ ∃ n, x ∈ (G n).1.F α := by
    rw [hH]
    exact AddSubgroup.mem_iSup_of_directed (hdir _)
  refine ⟨H, ?_, ?_⟩
  · intro γ x hx
    obtain ⟨n, hn⟩ := (hmem _ _).1 hx
    obtain ⟨y, hy, hpy⟩ := (hg n).2.1 γ x hn
    exact ⟨y, (he (n+1)).le γ hy, hpy⟩
  · intro γ hγ T hT
    have hfin : ∃ n, ∀ z ∈ T, z ∈ (G n).1.F 0 := by
      induction T using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert z T h ih =>
        obtain ⟨m, hm⟩ := ih (fun w hw => hT w (Finset.mem_insert_of_mem hw))
        obtain ⟨n, hn⟩ := (hmem 0 z).1 (hT z (Finset.mem_insert_self _ _))
        obtain ⟨k, hmk, hnk⟩ := hdir 0 m n
        refine ⟨k, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hnk hn
        · exact hmk (hm w hw)
    obtain ⟨n, hn⟩ := hfin
    obtain ⟨y, hy, hpy, hsep⟩ := (hg n).2.2 γ hγ
    refine ⟨y, (he (n+1)).le γ hy, hpy, fun z hz h => hsep z (hn z hz) ?_⟩
    exact (he (n+1) _ _).2 ⟨sub_mem ((G (n+1)).1.anti zero_le hy)
      ((hg n).1.le 0 (hn z hz)), h⟩

private theorem Fil.grade {p : ℕ} {a : Ordinal} (G : Fil p a) {x : U}
    (hx : x ∈ G.F 0) (hn : x ≠ 0) :
    ∃ γ < a, x ∈ G.F γ ∧ x ∉ G.F (succ γ) := by
  have hex : ∃ β : Ordinal, x ∉ G.F β := ⟨a, fun h => hn (G.eq_zero le_rfl h)⟩
  obtain ⟨β, hb, hmin⟩ := wellFounded_lt.has_min _ hex
  have hm (δ : Ordinal) (hd : δ < β) : x ∈ G.F δ := by
    by_contra h
    exact hmin δ h hd
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
  · exact (hb hx).elim
  · exact ⟨γ, by
      by_contra h
      exact hn (G.eq_zero (le_of_not_gt h) (hm γ (lt_succ _))),
      hm γ (lt_succ _), hb⟩
  · exact (hb ((G.cont _ hlim _).2 hm)).elim

private structure Partial {p : ℕ} {a b : Ordinal} (G : Fil p a) (H : Fil p b) where
  graph : AddSubgroup (U × U)
  finite : Finite graph
  bound : ∀ w ∈ graph, w.1 ∈ G.F 0 ∧ w.2 ∈ H.F 0
  matchF : ∀ w ∈ graph, ∀ γ, w.1 ∈ G.F γ ↔ w.2 ∈ H.F γ

private theorem Partial.zero_iff {p : ℕ} {a b : Ordinal} {G : Fil p a} {H : Fil p b}
    (P : Partial G H) {w : U × U} (hw : w ∈ P.graph) : w.1 = 0 ↔ w.2 = 0 :=
  ⟨fun h => H.eq_zero le_rfl ((P.matchF w hw b).1 (h ▸ zero_mem _)),
    fun h => G.eq_zero le_rfl ((P.matchF w hw a).2 (h ▸ zero_mem _))⟩

private def swap : (U × U) ≃+ (U × U) := AddEquiv.prodComm

private def Partial.flip {p : ℕ} {a b : Ordinal} {G : Fil p a} {H : Fil p b}
    (P : Partial G H) : Partial H G where
  graph := P.graph.comap swap.toAddMonoidHom
  finite := by
    have : Finite P.graph := P.finite
    exact Finite.of_injective (fun x : P.graph.comap swap.toAddMonoidHom =>
      (⟨swap x.1, x.2⟩ : P.graph)) (fun _ _ h => Subtype.ext (swap.injective (congrArg Subtype.val h)))
  bound := fun _ h => (P.bound _ h).symm
  matchF := fun _ h _ => (P.matchF _ h _).symm

private theorem closureFinite {p : ℕ} {B : Type*} [AddCommGroup B] {P : AddSubgroup B}
    [Finite P] (hp : p ≠ 0) {x : B} (hx : ∃ k : ℕ, p ^ k • x = 0) : Finite ↥(P ⊔ AddSubgroup.zmultiples x) := by
  have hx' : IsOfFinAddOrder x := by
    obtain ⟨k, hk⟩ := hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos (Nat.pos_of_ne_zero hp) _, hk⟩
  have : Finite (AddSubgroup.zmultiples x) := by
    exact hx'.finite_zmultiples.to_subtype
  exact Finite.of_surjective
    (fun z : P × AddSubgroup.zmultiples x => (⟨z.1.1 + z.2.1, AddSubgroup.add_mem_sup z.1.2 z.2.2⟩ :
      ↥(P ⊔ AddSubgroup.zmultiples x))) (by
        rintro ⟨z, hz⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hz
        exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩)

private theorem pair_torsion {p : ℕ} {a b : Ordinal} {G : Fil p a} {H : Fil p b}
    {w : U × U} (h : w.1 ∈ G.F 0 ∧ w.2 ∈ H.F 0) : ∃ k : ℕ, p ^ k • w = 0 := by
  obtain ⟨k, hk⟩ := G.torsion _ h.1
  obtain ⟨l, hl⟩ := H.torsion _ h.2
  refine ⟨k + l, Prod.ext ?_ ?_⟩
  · change p ^ (k + l) • w.1 = 0
    rw [pow_add, mul_nsmul, hk, nsmul_zero]
  · change p ^ (k + l) • w.2 = 0
    rw [add_comm k l, pow_add, mul_nsmul, hl, nsmul_zero]

private theorem common_power {p : ℕ} {B : Type*} [AddCommGroup B] {x z : B}
    (hx : ∃ k : ℕ, p ^ k • x = 0) (hz : ∃ k : ℕ, p ^ k • z = 0) :
    ∃ k : ℕ, p ^ k • x = 0 ∧ p ^ k • z = 0 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hz
  refine ⟨k + l, ?_, ?_⟩
  · rw [pow_add, mul_nsmul, hk, nsmul_zero]
  · rw [add_comm k l, pow_add, mul_nsmul, hl, nsmul_zero]

private theorem unit_int {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (k : ℕ) :
    ∃ r s : ℤ, r * n + s * (p : ℤ) ^ k = 1 := by
  have h : p.Coprime n.natAbs := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact hn (Int.natCast_dvd.mpr hd))
  have h' : (n.gcd ((p : ℤ) ^ k)) = 1 := by
    simpa [Int.gcd, Int.natAbs_pow] using (h.pow_left k).symm
  exact ⟨n.gcdA ((p : ℤ) ^ k), n.gcdB ((p : ℤ) ^ k),
    by simpa [h', mul_comm] using (Int.gcd_eq_gcd_ab n ((p : ℤ) ^ k)).symm⟩

private theorem unit_action {B : Type*} [AddCommGroup B] {n r d s : ℤ}
    (h : r * n + s * d = 1) {x : B} (hx : d • x = 0) : r • (n • x) = x := by
  simpa [add_zsmul, mul_zsmul, hx] using congrArg (fun q : ℤ => q • x) h

private theorem Partial.adjoin {p : ℕ} (hp : p.Prime) {a b : Ordinal}
    {G : Fil p a} {H : Fil p b} (P : Partial G H) {γ : Ordinal} {w : U × U}
    (hw : w.1 ∈ G.F γ ∧ w.2 ∈ H.F γ) (hpw : p • w ∈ P.graph)
    (hx : ∀ v ∈ P.graph, v.1 + w.1 ∉ G.F (succ γ))
    (hy : ∀ v ∈ P.graph, v.2 + w.2 ∉ H.F (succ γ)) :
    ∃ Q : Partial G H, P.graph ≤ Q.graph ∧ w ∈ Q.graph := by
  have : Finite P.graph := P.finite
  have hwt := pair_torsion ⟨G.anti zero_le hw.1, H.anti zero_le hw.2⟩
  let S := P.graph ⊔ AddSubgroup.zmultiples w
  have hS (z : U × U) : z ∈ S ↔ ∃ v ∈ P.graph, ∃ n : ℤ, v + n • w = z := by
    simp only [S, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨v, hv, _, ⟨n, rfl⟩, rfl⟩
      exact ⟨v, hv, n, rfl⟩
    · rintro ⟨v, hv, n, rfl⟩
      exact ⟨v, hv, _, ⟨n, rfl⟩, rfl⟩
  have hB (z : U × U) (hz : z ∈ S) : z.1 ∈ G.F 0 ∧ z.2 ∈ H.F 0 := by
    obtain ⟨v, hv, n, rfl⟩ := (hS z).1 hz
    exact ⟨add_mem (P.bound v hv).1 (zsmul_mem (G.anti zero_le hw.1) n),
      add_mem (P.bound v hv).2 (zsmul_mem (H.anti zero_le hw.2) n)⟩
  refine ⟨⟨S, closureFinite (P := P.graph) hp.ne_zero hwt, hB, ?_⟩, le_sup_left,
    (hS w).2 ⟨0, zero_mem _, 1, by simp⟩⟩
  intro z hz β
  obtain ⟨v, hv, n, rfl⟩ := (hS z).1 hz
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    apply P.matchF
    rw [mul_comm, mul_zsmul, natCast_zsmul]
    exact add_mem hv (zsmul_mem hpw _)
  · obtain ⟨k, hwk, hvk⟩ := common_power hwt (pair_torsion (P.bound v hv))
    obtain ⟨r, s, hrs⟩ := unit_int hp hn k
    have wz : ((p : ℤ) ^ k) • w = 0 := by exact_mod_cast hwk
    have vz : ((p : ℤ) ^ k) • v = 0 := by exact_mod_cast hvk
    have iz : ((p : ℤ) ^ k) • (v + n • w) = 0 := by
      rw [smul_add, vz, smul_comm, wz, smul_zero, zero_add]
    have ZZ : r • (v + n • w) = r • v + w := by
      rw [smul_add, unit_action hrs wz]
    have ZZI : n • (r • v + w) = v + n • w := by
      rw [← ZZ, smul_comm n r, unit_action hrs iz]
    have move {B : Type} [AddCommGroup B] (f : U × U →+ B) (K : AddSubgroup B) :
        f (v + n • w) ∈ K ↔ f (r • v + w) ∈ K :=
      ⟨fun h => by rw [← ZZ, map_zsmul]; exact zsmul_mem h _,
       fun h => by rw [← ZZI, map_zsmul]; exact zsmul_mem h _⟩
    change (AddMonoidHom.fst U U) (v + n • w) ∈ G.F β ↔
      (AddMonoidHom.snd U U) (v + n • w) ∈ H.F β
    rw [move (AddMonoidHom.fst U U) (G.F β), move (AddMonoidHom.snd U U) (H.F β)]
    change (r • v).1 + w.1 ∈ G.F β ↔ (r • v).2 + w.2 ∈ H.F β
    have hr := P.graph.zsmul_mem hv r
    by_cases h : β ≤ γ
    · have cancelRight {K : AddSubgroup U} {x y : U} (hy : y ∈ K) :
          x + y ∈ K ↔ x ∈ K :=
        ⟨fun hz => by simpa using sub_mem hz hy, fun hx => add_mem hx hy⟩
      rw [cancelRight (G.anti h hw.1), cancelRight (H.anti h hw.2)]
      exact P.matchF _ hr _
    · have hβ : succ γ ≤ β := succ_le_of_lt (lt_of_not_ge h)
      exact iff_of_false (fun q => hx _ hr (G.anti hβ q)) (fun q => hy _ hr (H.anti hβ q))

private theorem proper_coset {p : ℕ} {a b : Ordinal} {G : Fil p a} {H : Fil p b}
    (P : Partial G H) {x : U} (hx : x ∈ G.F 0)
    (hnot : ∀ w ∈ P.graph, w.1 ≠ x) :
    ∃ v ∈ P.graph, ∃ γ < a, v.1 + x ∈ G.F γ ∧
        ∀ w ∈ P.graph, w.1 + (v.1 + x) ∉ G.F (succ γ) := by
  classical
  have : Finite P.graph := P.finite
  have grade (v : P.graph) : ∃ γ < a, v.1.1 + x ∈ G.F γ ∧ v.1.1 + x ∉ G.F (succ γ) :=
    G.grade (add_mem (P.bound _ v.2).1 hx) (by
      intro h
      exact hnot (-v.1) (neg_mem v.2) (by simpa using (add_eq_zero_iff_neg_eq.mp h)))
  let : Fintype P.graph := Fintype.ofFinite _
  let γ (v : P.graph) := (grade v).choose
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (Finset.univ : Finset P.graph) γ
    ⟨0, Finset.mem_univ _⟩
  refine ⟨v.1, v.2, γ v, (grade v).choose_spec.1, (grade v).choose_spec.2.1, ?_⟩
  intro w hw hz
  let u : P.graph := ⟨w + v.1, add_mem hw v.2⟩
  have hle : γ u ≤ γ v := hv u (Finset.mem_univ _)
  exact (grade u).choose_spec.2.2 (G.anti (succ_le_succ hle)
    (by simpa [u, add_assoc] using hz))

private theorem forwardStep {p : ℕ} (hp : p.Prime) {a b : Ordinal}
    {G : Fil p a} {H : Fil p b} (rH : Roots H) (qH : Plenty H)
    (P : Partial G H) {x : U} (hx : x ∈ G.F 0)
    (hcut : (∀ w ∈ P.graph, w.1 ≠ x) → ∀ w ∈ P.graph, w.1 + x ∉ G.F b)
    (hpx : ∃ v ∈ P.graph, v.1 = p • x) :
    ∃ Q : Partial G H, P.graph ≤ Q.graph ∧ ∃ v ∈ Q.graph, v.1 = x := by
  classical
  by_cases h : ∃ v ∈ P.graph, v.1 = x
  · exact ⟨P, le_rfl, h⟩
  push Not at h
  obtain ⟨v, hv, γ, hγ, hxγ, hxprop⟩ := proper_coset P hx h
  obtain ⟨s, hs, hsx⟩ := hpx
  let t := p • v + s
  have ht : t ∈ P.graph := add_mem (nsmul_mem hv _) hs
  have ht₁ : t.1 = p • (v.1 + x) := by change p • v.1 + s.1 = _; rw [hsx, nsmul_add]
  obtain ⟨y, hy, hpy⟩ := rH γ t.2 ((P.matchF _ ht _).1 (ht₁ ▸ G.rise hxγ))
  have : Finite P.graph := P.finite
  let : Fintype P.graph := Fintype.ofFinite _
  let I := (Finset.univ : Finset P.graph).image fun u => -(u.1.2 + y)
  have hγb : γ < b := not_le.mp fun hle => hcut h v hv (G.anti hle hxγ)
  obtain ⟨z, hz, hpz, hzprop⟩ := qH γ hγb I (by
    intro u hu
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hu
    exact neg_mem (add_mem (P.bound _ w.2).2 (H.anti zero_le hy)))
  have hpw : p • (v.1 + x, y + z) ∈ P.graph := by
    have eq : p • (v.1 + x, y + z) = t :=
      Prod.ext ht₁.symm (by change p • (y + z) = t.2; simp [hpy, hpz])
    exact eq ▸ ht
  obtain ⟨Q, hPQ, hw⟩ := P.adjoin hp ⟨hxγ, add_mem hy hz⟩ hpw hxprop (by
    intro u hu hmem
    apply hzprop (-(u.2 + y)) (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
    simpa only [sub_neg_eq_add, add_comm, add_left_comm, add_assoc] using hmem)
  exact ⟨Q, hPQ, (v.1 + x, y + z) - v, sub_mem hw (hPQ hv), by simp⟩

private theorem forward {p : ℕ} (hp : p.Prime) {a b : Ordinal}
    {G : Fil p a} {H : Fil p b} (rH : Roots H) (qH : Plenty H) (hab : a ≤ b)
    (P : Partial G H) {x : U} (hx : x ∈ G.F 0) :
    ∃ Q : Partial G H, P.graph ≤ Q.graph ∧ ∃ v ∈ Q.graph, v.1 = x := by
  obtain ⟨k, hk⟩ := G.torsion _ hx
  induction k generalizing x P with
  | zero =>
    have : x = 0 := by simpa using hk
    exact ⟨P, le_rfl, 0, zero_mem _, this.symm⟩
  | succ k ih =>
    obtain ⟨Q, hPQ, hQ⟩ := ih P (G.F 0 |>.nsmul_mem hx p)
      (by rwa [pow_succ, mul_nsmul, smul_comm p (p ^ k)] at hk)
    obtain ⟨R, hQR, hR⟩ := forwardStep hp rH qH Q hx (fun h w hw hwx =>
      h (-w) (neg_mem hw) (by simpa using add_eq_zero_iff_neg_eq.mp (G.eq_zero hab hwx))) hQ
    exact ⟨R, hPQ.trans hQR, hR⟩

private def Meets {p : ℕ} (H : Ordinal → AddSubgroup U)
    (P : AddSubgroup (U × U)) (z : U) (γ : Ordinal) : Prop :=
  ∃ w ∈ P, p • w.1 = 0 ∧ p • w.2 = 0 ∧ z - w.2 ∈ H (succ γ)

/-- If a target element of order `p` is congruent to an element of the partial
image at or above the source cutoff, that representative is already killed by `p`. -/
private theorem backward {p : ℕ} (hp : p.Prime) {a b : Ordinal}
    {G : Fil p a} {H : Fil p b} (rG : Roots G) (qG : Plenty G)
    (P : Partial G H) {γ : Ordinal} (hγ : γ < a) {z : U}
    (hz : z ∈ H.F 0) (hpz : p • z = 0) :
    ∃ Q : Partial G H, P.graph ≤ Q.graph ∧ Meets (p := p) H.F Q.graph z γ := by
  by_cases h : Meets (p := p) H.F P.graph z γ
  · exact ⟨P, le_rfl, h⟩
  have hc : ∀ w ∈ P.flip.graph, w.1 + z ∉ H.F a := by
    intro w hw hhigh
    have hw' : swap w ∈ P.graph := hw
    have hpw : p • w.1 ∈ H.F (succ a) := by
      simpa [nsmul_add, hpz] using H.rise hhigh
    have hpv : p • w.2 = 0 := G.eq_zero (le_succ a)
      ((P.matchF _ (nsmul_mem hw' p) _).2 hpw)
    have hpu : p • w.1 = 0 := (P.zero_iff (nsmul_mem hw' p)).1 hpv
    exact h ⟨-swap w, neg_mem hw', by simpa [nsmul_neg, hpv],
      by simpa [nsmul_neg, hpu], by
        simpa [swap, sub_neg_eq_add, add_comm] using H.anti (succ_le_of_lt hγ) hhigh⟩
  obtain ⟨Q, hPQ, w, hw, hwz⟩ := forwardStep hp rG qG P.flip hz (fun _ => hc)
    ⟨0, zero_mem _, hpz.symm⟩
  have hpw : p • w.1 = 0 := hwz ▸ hpz
  have hpv : p • w.2 = 0 := (Q.zero_iff (nsmul_mem hw p)).1 hpw
  refine ⟨Q.flip, fun v hv => hPQ (show swap (swap v) ∈ P.graph from by simpa [swap] using hv),
    swap w, ?_, hpv, hpw, ?_⟩
  · change swap (swap w) ∈ Q.graph
    simpa [swap] using hw
  · change z - w.1 ∈ H.F (succ γ)
    simp [hwz]

private def emptyPartial {p : ℕ} {a b : Ordinal} (G : Fil p a) (H : Fil p b) : Partial G H where
  graph := ⊥
  finite := inferInstance
  bound := by
    intro w hw
    obtain rfl := AddSubgroup.mem_bot.mp hw
    simp
  matchF := by
    intro w hw γ
    obtain rfl := AddSubgroup.mem_bot.mp hw
    simp

private theorem embedding {p : ℕ} (hp : p.Prime) {a b : Ordinal} (hab : a ≤ b)
    {G : Fil p a} {H : Fil p b} [Countable (Iio a)] [Countable (G.F 0)] [Countable (H.F 0)]
    (rG : Roots G) (qG : Plenty G) (rH : Roots H) (qH : Plenty H) :
    ∃ f : G.F 0 →+ H.F 0, Function.Injective f ∧
      (∀ α (x : G.F 0), (x : U) ∈ G.F α ↔ (f x : U) ∈ H.F α) ∧
      ∀ γ < a, ∀ z ∈ H.F γ, p • z = 0 →
        ∃ x : G.F 0, (x : U) ∈ G.F γ ∧ p • (x : U) = 0 ∧
          z - (f x : U) ∈ H.F (succ γ) := by
  classical
  let : Encodable (G.F 0) := Encodable.ofCountable _
  let : Encodable (Iio a × H.F 0) := Encodable.ofCountable _
  let front (n : ℕ) := Encodable.decode (α := G.F 0) n
  let back (n : ℕ) := Encodable.decode (α := Iio a × H.F 0) n
  have step (n : ℕ) (P : Partial G H) : ∃ Q : Partial G H, P.graph ≤ Q.graph ∧
      (∀ x : G.F 0, front n = some x → ∃ w ∈ Q.graph, w.1 = x.1) ∧
      ∀ (γ : Iio a) (z : H.F 0), back n = some (γ, z) → p • z.1 = 0 →
        Meets (p := p) H.F Q.graph z.1 γ.1 := by
    have one : ∃ R : Partial G H, P.graph ≤ R.graph ∧
        ∀ x : G.F 0, front n = some x → ∃ w ∈ R.graph, w.1 = x.1 := by
      cases h : front n with
      | none => exact ⟨P, le_rfl, by simp⟩
      | some x =>
        obtain ⟨R, hPR, hR⟩ := forward hp rH qH hab P x.2
        exact ⟨R, hPR, fun y he => (Option.some.inj he) ▸ hR⟩
    obtain ⟨R, hPR, he⟩ := one
    cases h : back n with
    | none => exact ⟨R, hPR, he, by simp⟩
    | some j =>
      by_cases hj : p • j.2.1 = 0
      · obtain ⟨Q, hRQ, hQ⟩ := backward hp rG qG R j.1.2 j.2.2 hj
        refine ⟨Q, hPR.trans hRQ, fun x ex => ?_, fun γ z ez _ => ?_⟩
        · obtain ⟨w, hw, ew⟩ := he x ex
          exact ⟨w, hRQ hw, ew⟩
        · have e := Option.some.inj ez
          subst j
          exact hQ
      · refine ⟨R, hPR, he, fun γ z e hz => ?_⟩
        have eq := Option.some.inj e
        subst j
        exact (hj hz).elim
  let P : ℕ → Partial G H := Nat.rec (emptyPartial G H) fun n P => (step n P).choose
  have hs (n : ℕ) := (step n (P n)).choose_spec
  have hdir : Directed (· ≤ ·) fun n => (P n).graph :=
    Monotone.directed_le (monotone_nat_of_le_succ fun n => (hs n).1)
  let S : AddSubgroup (U × U) := ⨆ n, (P n).graph
  have memS (w : U × U) : w ∈ S ↔ ∃ n, w ∈ (P n).graph := AddSubgroup.mem_iSup_of_directed hdir
  have bound (w : U × U) (hw : w ∈ S) : w.1 ∈ G.F 0 ∧ w.2 ∈ H.F 0 := by
    obtain ⟨n, hn⟩ := (memS w).1 hw
    exact (P n).bound w hn
  have matchF (w : U × U) (hw : w ∈ S) (γ : Ordinal) : w.1 ∈ G.F γ ↔ w.2 ∈ H.F γ := by
    obtain ⟨n, hn⟩ := (memS w).1 hw
    exact (P n).matchF w hn γ
  let fst : S →+ G.F 0 :=
    ((AddMonoidHom.fst U U).comp S.subtype).codRestrict _ fun w => (bound w.1 w.2).1
  let snd : S →+ H.F 0 :=
    ((AddMonoidHom.snd U U).comp S.subtype).codRestrict _ fun w => (bound w.1 w.2).2
  have infst : Function.Injective fst := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h₁ : w.1.1 = 0 := congrArg Subtype.val hw
    exact Subtype.ext (Prod.ext h₁ (H.eq_zero le_rfl ((matchF _ w.2 b).1 (h₁ ▸ zero_mem _))))
  have insnd : Function.Injective snd := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h₂ : w.1.2 = 0 := congrArg Subtype.val hw
    exact Subtype.ext (Prod.ext (G.eq_zero le_rfl ((matchF _ w.2 a).2 (h₂ ▸ zero_mem _))) h₂)
  have surfst : Function.Surjective fst := by
    intro x
    let n := Encodable.encode x
    obtain ⟨w, hw, hwx⟩ := (hs n).2.1 x (Encodable.encodek _)
    exact ⟨⟨w, (memS _).2 ⟨n+1, hw⟩⟩, Subtype.ext hwx⟩
  let e := AddEquiv.ofBijective fst ⟨infst, surfst⟩
  let f := snd.comp e.symm.toAddMonoidHom
  have he (w : S) : (f (fst w) : U) = w.1.2 := by
    change (snd (e.symm (e w)) : U) = w.1.2
    rw [e.symm_apply_apply]
    rfl
  refine ⟨f, insnd.comp e.symm.injective, ?_, ?_⟩
  · intro γ x
    obtain ⟨w, rfl⟩ := surfst x
    rw [he]
    exact matchF w.1 w.2 γ
  · intro γ hγ z hz hpz
    let j : Iio a × H.F 0 := (⟨γ, hγ⟩, ⟨z, H.anti zero_le hz⟩)
    let n := Encodable.encode j
    obtain ⟨w, hw, hpw₁, -, hwz⟩ := (hs n).2.2 j.1 j.2 (Encodable.encodek _) hpz
    let W : S := ⟨w, (memS w).2 ⟨n+1, hw⟩⟩
    have hwγ := (matchF w W.2 γ).2 (by
      have hh := sub_mem hz (H.anti (le_succ γ) hwz)
      change z - (z - w.2) ∈ H.F γ at hh
      simpa using hh)
    exact ⟨fst W, hwγ, hpw₁, by simpa only [he] using hwz⟩

private theorem relativeEmbedding {A B : Type} [AddCommGroup A] [AddCommGroup B] [Countable B]
    (j : A →+ U) (hj : Function.Injective j) (f : A →+ B) (hf : Function.Injective f) :
    ∃ g : B →+ U, g.comp f = j ∧ Function.Injective g := by
  classical
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible U).extension_property_addMonoidHom f hf j
  let Q := B ⧸ f.range
  let π : B →+ Q := QuotientAddGroup.mk' f.range
  have : Countable Q := (QuotientAddGroup.mk'_surjective f.range).countable
  have : Countable h.range := h.rangeRestrict_surjective.countable
  let s := active h.range
  have hs : s.Countable := active_countable _
  have : Infinite ↥(sᶜ) := by
    by_contra! hfinite
    have : Finite ↥(sᶜ) := hfinite
    have hu := hs.union (Set.countable_coe_iff.mp (inferInstance : Countable ↥(sᶜ)))
    rw [union_compl_self] at hu
    exact Set.not_countable_univ hu
  let : Encodable Q := Encodable.ofCountable _
  let e : Q ↪ ℝ := (Encodable.encode' Q).trans
    ((Infinite.natEmbedding ↥(sᶜ)).trans (Function.Embedding.subtype _))
  have he (q : Q) : e q ∉ s := (Infinite.natEmbedding ↥(sᶜ) _).2
  have char (q : Q) : ∃ c : CharacterModule Q, q ≠ 0 → c q ≠ 0 := by
    by_cases hq : q = 0
    · exact ⟨0, fun h => (h hq).elim⟩
    · obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq
      exact ⟨c, fun _ => hc⟩
  let c (q : Q) := (char q).choose
  let t (q : Q) (i : ℝ) : Circle := if hi : ∃ w, e w = i then c hi.choose q else 0
  have ts (q : Q) : (Function.support (t q)).Countable := (countable_range e).mono (by
    intro i hi
    by_contra hn
    exact hi (dif_neg hn))
  let k : Q →+ U :=
    { toFun := fun q => ⟨t q, ts q⟩
      map_zero' := by
        ext i
        change t 0 i = 0
        simp [t]
      map_add' := by
        intro q r
        ext i
        change t (q+r) i = t q i + t r i
        dsimp [t]
        split_ifs <;> simp }
  have tk (q w : Q) : coord (e w) (k q) = c w q := by
    change t q (e w) = _
    have hex : ∃ w', e w' = e w := ⟨w, rfl⟩
    dsimp [t]
    rw [dif_pos hex, e.injective hex.choose_spec]
  refine ⟨h + k.comp π, ?_, (injective_iff_map_eq_zero _).2 ?_⟩
  · apply AddMonoidHom.ext
    intro x
    have hp : π (f x) = 0 := (QuotientAddGroup.eq_zero_iff (N := f.range) (f x)).mpr ⟨x, rfl⟩
    have hx := DFunLike.congr_fun hh x
    change h (f x) + k (π (f x)) = j x
    simpa [hp] using hx
  · intro x hx
    change h x + k (π x) = 0 at hx
    have hπ : π x = 0 := by
      by_contra hn
      have hm := congrArg (coord (e (π x))) hx
      exact (char (π x)).choose_spec hn (by
        simpa [tk, coord_eq_zero (he (π x)) (show h x ∈ h.range from ⟨x, rfl⟩)] using hm)
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff (N := f.range) x).mp hπ
    have he := DFunLike.congr_fun hh a
    change h (f a) = j a at he
    have hz : j a = 0 := by rw [← he, ha]; simpa [hπ] using hx
    exact ha.symm.trans (by rw [(injective_iff_map_eq_zero _).mp hj _ hz, map_zero])

private def Stable {p : ℕ} {a b : Ordinal} (G : Fil p a) (H : Fil p b) : Prop :=
  ∀ γ < a, ∀ z ∈ H.F γ, p • z = 0 →
    ∃ x ∈ G.F γ, p • x = 0 ∧ z - x ∈ H.F (succ γ)

private theorem Stable.refl {p : ℕ} {a : Ordinal} (G : Fil p a) : Stable G G :=
  fun _ _ z hz hpz => ⟨z, hz, hpz, by simp⟩

private theorem Stable.trans {p : ℕ} {a b c : Ordinal} {G : Fil p a} {H : Fil p b}
    {J : Fil p c} (hab : a ≤ b) (he : H.Ext J)
    (h : Stable G H) (k : Stable H J) : Stable G J := by
  intro γ hγ z hz hpz
  obtain ⟨y, hy, hpy, hyz⟩ := k γ (hγ.trans_le hab) z hz hpz
  obtain ⟨x, hx, hpx, hxy⟩ := h γ hγ y hy hpy
  exact ⟨x, hx, hpx, by simpa using add_mem hyz (he.le _ hxy)⟩

private theorem transplant {p : ℕ} {a b : Ordinal} {G : Fil p a} {H : Fil p b}
    [Countable (H.F 0)] (rH : Roots H) (qH : Plenty H)
    (f : G.F 0 →+ H.F 0) (hf : Function.Injective f)
    (hF : ∀ α (x : G.F 0), (x : U) ∈ G.F α ↔ (f x : U) ∈ H.F α)
    (hrep : ∀ γ < a, ∀ z ∈ H.F γ, p • z = 0 → ∃ x : G.F 0,
        (x : U) ∈ G.F γ ∧ p • (x : U) = 0 ∧ z - (f x : U) ∈ H.F (succ γ)) :
    ∃ J : CountFil p b, G.Ext J.1 ∧ Stable G J.1 ∧ Roots J.1 ∧ Plenty J.1 := by
  obtain ⟨g, hg, hginj⟩ := relativeEmbedding (G.F 0).subtype Subtype.val_injective f hf
  have hgf (x : G.F 0) : g (f x) = x := DFunLike.congr_fun hg x
  let F : Ordinal → AddSubgroup U :=
    fun α => ((H.F α).addSubgroupOf (H.F 0)).map g
  have hm (α : Ordinal) (x : U) : x ∈ F α ↔ ∃ z : H.F 0, (z : U) ∈ H.F α ∧ g z = x :=
    Iff.rfl
  have hmem {z : H.F 0} (α : Ordinal) : g z ∈ F α ↔ (z : U) ∈ H.F α := by
    constructor
    · rintro ⟨w, hw, hwz⟩
      exact hginj hwz ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  have hanti : Antitone F := by
    intro α β h x hx
    obtain ⟨z, hz, rfl⟩ := (hm β x).1 hx
    exact (hm α _).2 ⟨z, H.anti h hz, rfl⟩
  let J : Fil p b :=
    { F := F
      anti := hanti
      vanish := by
        apply bot_unique
        rintro x ⟨z, hz, rfl⟩
        have h0 : z = 0 := Subtype.ext (H.eq_zero le_rfl hz)
        simp [h0]
      cont := by
        intro l hl x
        refine ⟨fun hx β hb => hanti hb.le hx, fun hx => ?_⟩
        obtain ⟨z, -, rfl⟩ := (hm 0 x).1 (hx 0 (bot_lt_iff_ne_bot.mpr hl.ne_bot))
        exact (hmem l).2 ((H.cont l hl (z : U)).2 fun β hβ => (hmem β).1 (hx β hβ))
      rise := by
        rintro α x ⟨z, hz, rfl⟩
        rw [← map_nsmul]
        exact (hmem _).2 (H.rise hz)
      torsion := by
        rintro x ⟨z, hz, rfl⟩
        obtain ⟨k, hk⟩ := H.torsion (z : U) hz
        exact ⟨k, by rw [← map_nsmul, show p ^ k • z = 0 from Subtype.ext hk, map_zero]⟩ }
  have hc : Countable (J.F 0) := by
    apply Set.countable_coe_iff.mpr
    exact (countable_range g).mono (by rintro x ⟨z, -, rfl⟩; exact ⟨z, rfl⟩)
  have ex : G.Ext J := by
    intro α x
    refine ⟨fun hx => ⟨G.anti zero_le hx, ?_⟩, ?_⟩
    · have x0 : x ∈ G.F 0 := G.anti zero_le hx
      exact ⟨f ⟨x, x0⟩, (hF α ⟨x, x0⟩).1 hx, hgf _⟩
    · rintro ⟨hx0, h⟩
      have hh : g (f ⟨x, hx0⟩) ∈ F α := hgf ⟨x, hx0⟩ ▸ h
      exact (hF α ⟨x, hx0⟩).2 ((hmem α).1 hh)
  refine ⟨⟨J, hc⟩, ex, ?_, ?_, ?_⟩
  · intro γ hγ z hz hpz
    obtain ⟨w, hw, rfl⟩ := (hm γ z).1 hz
    have hpw0 : p • w = 0 := (injective_iff_map_eq_zero _).mp hginj _ (by simpa using hpz)
    have hpw : p • (w : U) = 0 := congrArg Subtype.val hpw0
    obtain ⟨x, hx, hpx, hxw⟩ := hrep γ hγ (w : U) hw hpw
    refine ⟨x, hx, hpx, ?_⟩
    rw [← hgf x, ← map_sub]
    exact (hmem _).2 hxw
  · rintro γ x ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hpy⟩ := rH γ (z : U) hz
    let w : H.F 0 := ⟨y, H.anti zero_le hy⟩
    exact ⟨g w, (hmem _).2 hy, by rw [← map_nsmul, show p • w = z from Subtype.ext hpy]⟩
  · intro γ hγ T hT
    classical
    have hs (x : T) : ∃ z : H.F 0, g z = x.1 := by
      obtain ⟨z, -, hz⟩ := (hm 0 x.1).1 (hT x.1 x.2)
      exact ⟨z, hz⟩
    let S : Finset U := T.attach.image fun x => ((hs x).choose : U)
    obtain ⟨y, hy, hpy, hsep⟩ := qH γ hγ S (by
      intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact (hs x).choose.2)
    let w : H.F 0 := ⟨y, H.anti zero_le hy⟩
    refine ⟨g w, (hmem _).2 hy, by rw [← map_nsmul, show p • w = 0 from Subtype.ext hpy,
      map_zero], ?_⟩
    intro z hz hmz
    let x : T := ⟨z, hz⟩
    apply hsep ((hs x).choose : U) (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩)
    exact (hmem (z := w - (hs x).choose) _).1 (by
      rw [map_sub, (hs x).choose_spec]
      exact hmz)

private abbrev omegaOne : Ordinal.{0} := (Cardinal.aleph 1).ord

private theorem omegaOne_lim : IsSuccLimit omegaOne :=
  Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)

private theorem countable_ord {a : Ordinal.{0}} (ha : a < omegaOne) : Countable (Iio a) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp ha)

private def Thin {p : ℕ} {a : Ordinal} (G : Fil p a) (γ : Ordinal) : Prop :=
  ∃ S : Set U, S.Countable ∧ (∀ s ∈ S, s ∈ G.F γ ∧ p • s = 0) ∧
    ∀ x ∈ G.F γ, p • x = 0 → ∃ s ∈ S, x - s ∈ G.F (succ γ)

private theorem thin_countable {p : ℕ} {a : Ordinal} {G : Fil p a}
    (h : Countable (G.F 0)) (γ : Ordinal) : Thin G γ := by
  refine ⟨{x | x ∈ G.F γ ∧ p • x = 0}, ?_, fun _ hx => hx, ?_⟩
  · exact (Set.countable_coe_iff.mp h).mono (fun x hx => G.anti zero_le hx.1)
  · exact fun x hx hpx => ⟨x, ⟨hx, hpx⟩, by simp⟩

private theorem thin_above {p : ℕ} {a : Ordinal} {G : Fil p a} {γ : Ordinal}
    (h : a ≤ γ) : Thin G γ := by
  refine ⟨{0}, countable_singleton _, by simp, ?_⟩
  intro x hx _
  exact ⟨0, by simp, by simp [G.eq_zero h hx]⟩

private structure Model (p : ℕ) where
  cut : Ordinal.{0}
  cap : cut ≤ omegaOne
  fil : Fil p cut
  roots : Roots fil
  plenty : Plenty fil
  count : cut < omegaOne → Countable (fil.F 0)
  thin : ∀ γ, Thin fil γ

private def Model.Rel {p : ℕ} (G H : Model p) : Prop :=
  G = H ∨ (G.cut < H.cut ∧ G.fil.Ext H.fil ∧ Stable G.fil H.fil)

private instance {p : ℕ} : PartialOrder (Model p) where
  le := Model.Rel
  le_refl _ := Or.inl rfl
  le_trans G H J h k := by
    rcases h with rfl | ⟨h, he, hs⟩
    · exact k
    rcases k with rfl | ⟨k, ke, ks⟩
    · exact Or.inr ⟨h, he, hs⟩
    exact Or.inr ⟨h.trans k, he.trans ke, hs.trans h.le ke ks⟩
  le_antisymm G H h k := by
    rcases h with h | ⟨h, _, _⟩
    · exact h
    rcases k with k | ⟨k, _, _⟩
    · exact k.symm
    exact (h.asymm k).elim

private theorem Model.le_cut {p : ℕ} {G H : Model p} (h : G ≤ H) : G.cut ≤ H.cut :=
  h.elim (fun h => h ▸ le_rfl) (fun h => h.1.le)

private theorem Model.ext_of_le {p : ℕ} {G H : Model p} (h : G ≤ H) : G.fil.Ext H.fil :=
  h.elim (fun e => e ▸ Fil.Ext.refl _) (fun e => e.2.1)

private theorem Model.stable_of_le {p : ℕ} {G H : Model p} (h : G ≤ H) : Stable G.fil H.fil :=
  h.elim (fun e => e ▸ Stable.refl _) (fun e => e.2.2)

private def emptyModel (p : ℕ) : Model p where
  cut := 0
  cap := zero_le
  fil := trivialFil p 0
  roots := by
    intro γ x hx
    have h : x = 0 := AddSubgroup.mem_bot.mp hx
    exact ⟨0, zero_mem _, by simp [h]⟩
  plenty := by simp [Plenty]
  count := fun _ => by change Countable (⊥ : AddSubgroup U); infer_instance
  thin γ := thin_above (zero_le : (0 : Ordinal) ≤ γ)

private theorem Model.grow {p : ℕ} (hp : p.Prime) (G : Model p) (h : G.cut < omegaOne) :
    ∃ H : Model p, G < H := by
  let b := succ G.cut
  have hb : b < omegaOne := omegaOne_lim.succ_lt h
  have := countable_ord h
  have := countable_ord hb
  have := G.count h
  obtain ⟨K, rk, qk⟩ := reservoir hp b
  have : Countable (K.1.F 0) := K.2
  obtain ⟨f, hf, he, hs⟩ := embedding hp (le_succ G.cut) G.roots G.plenty rk qk
  obtain ⟨J, ext, stable, roots, plenty⟩ := transplant rk qk f hf he hs
  let H : Model p := ⟨b, hb.le, J.1, roots, plenty, fun _ => J.2, thin_countable J.2⟩
  refine ⟨H, lt_of_le_not_ge (Or.inr ⟨lt_succ _, ext, stable⟩) ?_⟩
  intro hn
  exact (not_le_of_gt (lt_succ G.cut)) (Model.le_cut hn)

/-- In a union with no last stage, a countable stage whose cutoff exceeds a
given height supplies all the order-`p` representatives at that height. -/
private theorem chain_bound {p : ℕ} (C : Set (Model p)) (hc : IsChain (· ≤ ·) C) :
    BddAbove C := by
  classical
  by_cases hn : C.Nonempty
  · have : Nonempty C := hn.to_subtype
    let a : Ordinal := ⨆ i : C, i.1.cut
    have hb : BddAbove (range fun i : C => i.1.cut) :=
      ⟨omegaOne, by rintro _ ⟨i, rfl⟩; exact i.1.cap⟩
    have ha (i : C) : i.1.cut ≤ a := le_ciSup hb i
    have hac : a ≤ omegaOne := ciSup_le fun i => i.1.cap
    have cmp (i j : C) : i.1 ≤ j.1 ∨ j.1 ≤ i.1 := hc.total i.2 j.2
    by_cases hmax : ∃ i : C, i.1.cut = a
    · obtain ⟨i, hi⟩ := hmax
      refine ⟨i.1, fun j hj => ?_⟩
      rcases cmp ⟨j, hj⟩ i with h | h
      · exact h
      · rcases h with rfl | ⟨hlt, _, _⟩
        · exact le_rfl
        · exact (hlt.not_ge (hi ▸ ha ⟨j, hj⟩)).elim
    · have hlt (i : C) : i.1.cut < a := lt_of_le_of_ne (ha i) (fun h => hmax ⟨i, h⟩)
      have cofinal (γ : Ordinal) (hγ : γ < a) : ∃ i : C, γ < i.1.cut := by
        by_contra! h
        exact hγ.not_ge (ciSup_le h)
      obtain ⟨H, hH, ext⟩ := unionFil (fun i : C => i.1.fil) ha
        (fun i j => (cmp i j).imp Model.ext_of_le Model.ext_of_le)
      have dir (γ : Ordinal) : Directed (· ≤ ·) fun i : C => i.1.fil.F γ := by
        intro i j
        rcases cmp i j with h | h
        · exact ⟨j, (Model.ext_of_le h).le γ, le_rfl⟩
        · exact ⟨i, le_rfl, (Model.ext_of_le h).le γ⟩
      have hm (γ : Ordinal) (x : U) : x ∈ H.F γ ↔ ∃ i : C, x ∈ i.1.fil.F γ := by
        rw [hH]
        exact AddSubgroup.mem_iSup_of_directed (dir γ)
      have stable (i : C) : Stable i.1.fil H := by
        intro γ hγ z hz hpz
        obtain ⟨j, hj⟩ := (hm γ z).1 hz
        rcases cmp i j with h | h
        · obtain ⟨x, hx, hpx, hxz⟩ := Model.stable_of_le h γ hγ z hj hpz
          exact ⟨x, hx, hpx, (ext j).le _ hxz⟩
        · exact ⟨z, (Model.ext_of_le h).le _ hj, hpz, by simp⟩
      have roots : Roots H := by
        intro γ z hz
        obtain ⟨i, hi⟩ := (hm _ z).1 hz
        obtain ⟨y, hy, hpy⟩ := i.1.roots γ z hi
        exact ⟨y, (ext i).le _ hy, hpy⟩
      have plenty : Plenty H := by
        intro γ hγ T hT
        obtain ⟨i, hi⟩ := cofinal γ hγ
        have hfinite : ∃ j : C, i.1 ≤ j.1 ∧ ∀ z ∈ T, z ∈ j.1.fil.F 0 := by
          induction T using Finset.induction_on with
          | empty => exact ⟨i, le_rfl, by simp⟩
          | @insert x T hx ih =>
            obtain ⟨j, hj, hj'⟩ := ih (fun z hz => hT z (Finset.mem_insert_of_mem hz))
            obtain ⟨k, hk⟩ := (hm 0 x).1 (hT x (Finset.mem_insert_self _ _))
            rcases cmp j k with h | h
            · refine ⟨k, hj.trans h, fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hk
              · exact (Model.ext_of_le h).le 0 (hj' z hz)
            · refine ⟨j, hj, fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact (Model.ext_of_le h).le 0 hk
              · exact hj' z hz
        obtain ⟨j, hj, hTj⟩ := hfinite
        obtain ⟨y, hy, hpy, hsep⟩ := j.1.plenty γ (hi.trans_le (Model.le_cut hj)) T hTj
        refine ⟨y, (ext j).le γ hy, hpy, fun z hz h => hsep z hz ?_⟩
        exact (ext j _ _).2 ⟨sub_mem (j.1.fil.anti zero_le hy) (hTj z hz), h⟩
      have small : a < omegaOne → Countable (H.F 0) := by
        intro haω
        have := countable_ord haω
        let cutMap (i : C) : Iio a := ⟨i.1.cut, hlt i⟩
        have hcutMap : Function.Injective cutMap := by
            intro i j he
            have he' : i.1.cut = j.1.cut := congrArg Subtype.val he
            apply Subtype.ext
            rcases cmp i j with h | h
            · rcases h with he | ⟨h, _, _⟩
              · exact he
              · exact (h.ne he').elim
            · rcases h with he | ⟨h, _, _⟩
              · exact he.symm
              · exact (h.ne he'.symm).elim
        have : Countable C := hcutMap.countable
        rw [hH]
        exact countable_Limit _ (dir 0) fun i => i.1.count ((hlt i).trans_le hac)
      have thin (γ : Ordinal) : Thin H γ := by
        by_cases hγ : γ < a
        · obtain ⟨i, hi⟩ := cofinal γ hγ
          refine ⟨{x | x ∈ i.1.fil.F γ ∧ p • x = 0}, ?_, ?_, ?_⟩
          · exact (Set.countable_coe_iff.mp (i.1.count ((hlt i).trans_le hac))).mono
              (fun _ hx => i.1.fil.anti zero_le hx.1)
          · exact fun _ hx => ⟨(ext i).le γ hx.1, hx.2⟩
          · intro z hz hpz
            obtain ⟨x, hx, hpx, hxz⟩ := stable i γ hi z hz hpz
            exact ⟨x, ⟨hx, hpx⟩, hxz⟩
        · exact thin_above (le_of_not_gt hγ)
      let M : Model p := ⟨a, hac, H, roots, plenty, small, thin⟩
      exact ⟨M, fun G hG => Or.inr ⟨hlt ⟨G, hG⟩, ext ⟨G, hG⟩, stable ⟨G, hG⟩⟩⟩
  · exact ⟨emptyModel p, fun t ht => (hn ⟨t, ht⟩).elim⟩

private theorem tallModel {p : ℕ} (hp : p.Prime) : ∃ G : Model p, G.cut = omegaOne := by
  obtain ⟨G, hG⟩ := zorn_le (chain_bound (p := p))
  refine ⟨G, G.cap.eq_of_not_lt ?_⟩
  intro hc
  obtain ⟨H, hH⟩ := G.grow hp hc
  exact hH.not_ge (hG hH.le)

end
end OMA.Mo376901

open OMA.Mo376901

theorem OMA.solution : type_of% @OMA.S_mo_376901.main := by
  intro p hp
  obtain ⟨G, hG⟩ := tallModel hp
  let A := ↥(G.fil.F 0)
  let F : Ordinal.{0} → AddSubgroup A := fun α => (G.fil.F α).addSubgroupOf (G.fil.F 0)
  have mem (α : Ordinal) (x : A) : x ∈ F α ↔ (x : U) ∈ G.fil.F α := Iff.rfl
  refine ⟨A, inferInstance, F, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := G.fil.torsion (x : U) x.2
    exact ⟨k, Subtype.ext hk⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact top_unique fun _ _ => (mem 0 _).2 (Subtype.property _)
    · intro α x
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨y, hy, hpy⟩ := G.roots α (x : U) ((mem _ _).1 hx)
        exact ⟨⟨y, G.fil.anti zero_le hy⟩, hy, Subtype.ext hpy.symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact (mem _ _).2 (G.fil.rise ((mem _ _).1 hy))
    · intro l hl x
      exact G.fil.cont l hl (x : U)
  · intro γ
    obtain ⟨S, hS, hSp, hrep⟩ := G.thin γ
    refine ⟨Subtype.val ⁻¹' S, hS.preimage Subtype.val_injective, ?_, ?_⟩
    · intro s hs
      exact ⟨(mem _ _).2 (hSp _ hs).1, Subtype.ext (hSp _ hs).2⟩
    · intro x hx hpx
      obtain ⟨s, hs, hxs⟩ := hrep (x : U) ((mem _ _).1 hx) (congrArg Subtype.val hpx)
      exact ⟨⟨s, G.fil.anti zero_le (hSp s hs).1⟩, hs, hxs⟩
  · intro γ hγ hdiv
    obtain ⟨y, hy, _, sep⟩ := G.plenty γ (hG ▸ hγ) {0} (by simp)
    let z : A := ⟨y, G.fil.anti zero_le hy⟩
    obtain ⟨w, hw, he⟩ := hdiv p hp.pos z ((mem _ _).2 hy)
    have hh : y = p • (w : U) := congrArg Subtype.val he
    have hy' : y ∈ G.fil.F (succ γ) := hh ▸ G.fil.rise ((mem _ _).1 hw)
    exact sep 0 (by simp) (by simpa using hy')
