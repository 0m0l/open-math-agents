import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H1`

Regime: `n = 13`, two 4-blocks `b₁, b₂`, `|L_3| = 11` (`n_3 = 9` triples), `12 ≤ |W|`, max degree `≤ 3`.

Builds the balanced solo-4-block 7-coloring (`exists_solo7_bal`) and 6-tier lexicographically optimal
schedule `S` (`exists_opt_schedule`), proves universal staircase bounds for `w ∈ {3, 4, 7}` and `w = 6`
(with the 1-move tie-break schedule `S'` for the unique `[7,6,6,6,3,3]` boundary), and closes via
`close_of_schedule`.
-/

namespace E19H42TwoFoursH4Ctx

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main
open scoped Classical

/-- Complete context for a `BASE.R1.H3.R1.H4` instance after `exists_solo7_bal` and `exists_opt_schedule`. -/
structure H4Ctx where
  L : Finset (Finset (Fin 13))
  L3 : Finset (Finset (Fin 13))
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  bstar : Finset (Fin 13)
  bother : Finset (Fin 13)
  c3 : ↑L3 → Fin 7
  U : Fin 6 → Finset (Fin 13)
  n3 : ℕ
  c_bo : Fin 6
  s0 : Fin 13
  S : Fin 13 → Finset (Fin 6)
  ord : Fin 6 ≃ Fin 6
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hbstarL : bstar ∈ L
  hbotherL : bother ∈ L
  hbbne : bstar ≠ bother
  hbstar4 : bstar.card = 4
  hbother4 : bother.card = 4
  hb3 : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3
  hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3
  hW12 : 12 ≤ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L3, v ∈ b).card
  hn3_lo : 7 ≤ n3
  hn3_hi : n3 ≤ 9
  hL3_card : L3.card = n3 + 2
  hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  hc6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar
  hU_mem : ∀ (c : Fin 6) (v : Fin 13), v ∈ U c ↔
    ∃ A : ↑L3, c3 A = c.castSucc ∧ v ∈ A.1
  hw_anti : ∀ i j : Fin 6, i ≤ j → (U j).card ≤ (U i).card
  hbo_sub : bother ⊆ U c_bo
  hw_bo : (U c_bo).card = 4 ∨ (U c_bo).card = 7
  hw_other : ∀ c : Fin 6, c ≠ c_bo → (U c).card = 3 ∨ (U c).card = 6
  hbo_eq_U : (U c_bo).card = 4 → U c_bo = bother
  hsmall_mem_L3 : ∀ c : Fin 6, (U c).card ≤ 4 → U c ∈ L3
  hsmall_ne_bstar : ∀ c : Fin 6, (U c).card ≤ 4 → U c ≠ bstar
  hsmall_inj : ∀ c1 c2 : Fin 6, (U c1).card ≤ 4 → (U c2).card ≤ 4 → c1 ≠ c2 → U c1 ≠ U c2
  hsum_w : ∑ c : Fin 6, (U c).card = 3 * n3 + 4
  hbig_card : (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card).card = n3 - 5
  hsmall_card : (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4).card = 11 - n3
  hs0_mem : s0 ∈ bstar
  hs0_max : ∀ v ∈ bstar,
    let d3x := fun x => (L3.filter fun b => x ∈ b).card
    let d2x := fun x => 12 - 2 * d3x x - (if x ∈ bstar then 1 else 0) - (if x ∈ bother then 1 else 0)
    d2x v - 5 ≤ d2x s0 - 5
  hord_anti : ∀ i j : Fin 6, i ≤ j →
    100 * (U (ord j)).card + (Finset.univ.filter fun v : Fin 13 => ord j ∈ S v).card ≤
    100 * (U (ord i)).card + (Finset.univ.filter fun v : Fin 13 => ord i ∈ S v).card

namespace H4Ctx

noncomputable section

def w (ctx : H4Ctx) (c : Fin 6) : ℕ := (ctx.U c).card
def small (ctx : H4Ctx) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => ctx.w c ≤ 4
def big (ctx : H4Ctx) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => 6 ≤ ctx.w c
def bstarNoS0 (ctx : H4Ctx) : Finset (Fin 13) := ctx.bstar.erase ctx.s0
def d3 (ctx : H4Ctx) (v : Fin 13) : ℕ := (ctx.L3.filter fun b => v ∈ b).card
def uCnt (ctx : H4Ctx) (v : Fin 13) : ℕ := (Finset.univ.filter fun c : Fin 6 => v ∈ ctx.U c).card
def d2 (ctx : H4Ctx) (v : Fin 13) : ℕ :=
  12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)
def base (ctx : H4Ctx) (v : Fin 13) : ℕ := if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6
def need (ctx : H4Ctx) (v : Fin 13) : ℕ := ctx.d2 v - ctx.base v
def k_bo (ctx : H4Ctx) : ℕ := (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card
def load (ctx : H4Ctx) (c : Fin 6) : ℕ := (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v).card
def Lval (ctx : H4Ctx) (c : Fin 6) : ℕ := ctx.load c + ctx.w c
def A (ctx : H4Ctx) (c : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v
def forbid0 (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => v ∈ ctx.U c
def forbid1 (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v ≤ 2 ∧ ctx.w 0 = 7 then insert 0 (ctx.forbid0 v) else ctx.forbid0 v
def smFree (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) := ctx.small \ ctx.forbid1 v
def forbid (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v = 0 then Finset.univ
  else if v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card then ctx.forbid1 v ∪ ctx.big
  else ctx.forbid1 v
def forced (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v = 0 then ∅
  else if v ∈ ctx.bstarNoS0 ∧ (ctx.smFree v).card < ctx.need v then ctx.smFree v
  else ∅
def isBad (ctx : H4Ctx) (v : Fin 13) : Prop :=
  (v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ 2) ∨ Disjoint (ctx.S v) ctx.small
def badCnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ ctx.isBad v).card
def low2Cnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (ctx.S v ∩ ctx.small).card ≤ 1).card
def w3 (ctx : H4Ctx) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => ctx.w c = 3
def smLowCnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)).card
def w3LowCnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1)).card
def fut (ctx : H4Ctx) (idx : Fin 6) (v : Fin 13) : ℕ :=
  (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v).card
def score (ctx : H4Ctx) (idx : Fin 6) (v : Fin 13) : ℕ :=
  ctx.base v + 1 + ctx.fut idx v - ctx.w (ctx.ord idx)

lemma hw_cases (ctx : H4Ctx) (c : Fin 6) : ctx.w c = 3 ∨ ctx.w c = 4 ∨ ctx.w c = 6 ∨ ctx.w c = 7 := by
  by_cases h : c = ctx.c_bo
  · subst h; rcases ctx.hw_bo with h4 | h7
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inr h7))
  · rcases ctx.hw_other c h with h3 | h6
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inl h6))

lemma hsmall_or_big (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.small ∨ c ∈ ctx.big := by
  simp only [small, big, mem_filter, mem_univ, true_and]
  rcases ctx.hw_cases c with h | h | h | h <;> omega

lemma hdisj_sm_big (ctx : H4Ctx) : Disjoint ctx.small ctx.big :=
  disjoint_left.mpr fun c h1 h2 => by
    simp only [small, big, mem_filter] at h1 h2; omega

lemma hsmall_iff (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.small ↔ ctx.w c ≤ 4 := by
  simp [small]

lemma hbig_iff (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.big ↔ 6 ≤ ctx.w c := by
  simp [big]

lemma hord_w_anti (ctx : H4Ctx) {i j : Fin 6} (hij : i ≤ j) : ctx.w (ctx.ord j) ≤ ctx.w (ctx.ord i) := by
  have h := ctx.hord_anti i j hij
  have hli : (Finset.univ.filter fun v : Fin 13 => ctx.ord i ∈ ctx.S v).card ≤ 13 :=
    (card_le_univ _).trans (by simp)
  change 100 * ctx.w (ctx.ord j) + _ ≤ 100 * ctx.w (ctx.ord i) + _ at h
  omega

lemma hord_load_anti (ctx : H4Ctx) {i j : Fin 6} (hij : i ≤ j) (hweq : ctx.w (ctx.ord i) = ctx.w (ctx.ord j)) :
    ctx.load (ctx.ord j) ≤ ctx.load (ctx.ord i) := by
  have h := ctx.hord_anti i j hij
  change 100 * ctx.w (ctx.ord j) + ctx.load (ctx.ord j) ≤ 100 * ctx.w (ctx.ord i) + ctx.load (ctx.ord i) at h
  omega

lemma hord_big_lt_small (ctx : H4Ctx) {i j : Fin 6} (hi : ctx.ord i ∈ ctx.big) (hj : ctx.ord j ∈ ctx.small) :
    i < j := by
  by_contra hle; push Not at hle
  have hw := ctx.hord_w_anti hle
  rw [hbig_iff] at hi; rw [hsmall_iff] at hj; omega

lemma hsmall_lin (ctx : H4Ctx) {c1 c2 : Fin 6} (h1 : c1 ∈ ctx.small) (h2 : c2 ∈ ctx.small) (hne : c1 ≠ c2) :
    (ctx.U c1 ∩ ctx.U c2).card ≤ 1 := by
  rw [hsmall_iff] at h1 h2
  have hL1 := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c1 h1)).1
  have hL2 := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c2 h2)).1
  exact ctx.hlin _ hL1 _ hL2 (ctx.hsmall_inj c1 c2 h1 h2 hne)

lemma hbstar_lin (ctx : H4Ctx) {c : Fin 6} (hc : c ∈ ctx.small) : (ctx.bstar ∩ ctx.U c).card ≤ 1 := by
  rw [hsmall_iff] at hc
  have hL := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c hc)).1
  exact ctx.hlin ctx.bstar ctx.hbstarL (ctx.U c) hL (ctx.hsmall_ne_bstar c hc).symm

lemma hbother_lin (ctx : H4Ctx) {c : Fin 6} (hc : ctx.w c = 3) : (ctx.bother ∩ ctx.U c).card ≤ 1 := by
  have hU3 : (ctx.U c).card = 3 := hc
  have hL := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c (by omega))).1
  have hne : ctx.bother ≠ ctx.U c := fun h => by
    have h4 := ctx.hbother4; rw [← h] at hU3; omega
  exact ctx.hlin ctx.bother ctx.hbotherL (ctx.U c) hL hne

lemma hd3_eq_uCnt (ctx : H4Ctx) (v : Fin 13) :
    ctx.d3 v = (if v ∈ ctx.bstar then 1 else 0) + ctx.uCnt v := by
  have hL3b : ctx.bstar ∈ ctx.L3 := ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by have := ctx.hbstar4; omega⟩
  have hsplit : (ctx.L3.filter fun b => v ∈ b).card =
      (if v ∈ ctx.bstar then 1 else 0) + ((ctx.L3.erase ctx.bstar).filter fun b => v ∈ b).card := by
    by_cases hv : v ∈ ctx.bstar
    · rw [if_pos hv]
      have hmem : ctx.bstar ∈ ctx.L3.filter fun b => v ∈ b := mem_filter.mpr ⟨hL3b, hv⟩
      have heq : (ctx.L3.erase ctx.bstar).filter (fun b => v ∈ b) =
          (ctx.L3.filter fun b => v ∈ b).erase ctx.bstar := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem hmem]
      have hpos := card_pos.mpr ⟨ctx.bstar, hmem⟩; omega
    · rw [if_neg hv, zero_add]
      congr 1; ext b; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hb, hvb⟩ => ⟨⟨fun h => hv (h ▸ hvb), hb⟩, hvb⟩, fun ⟨⟨_, hb⟩, hvb⟩ => ⟨hb, hvb⟩⟩
  change (ctx.L3.filter fun b => v ∈ b).card = _
  rw [hsplit]; congr 1; dsimp only [uCnt]
  refine card_bij (fun b hb => ⟨(ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1, by
      have hne6 : ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩ ≠ 6 := fun h =>
        (mem_erase.mp (mem_filter.mp hb).1).1 ((ctx.hc6 _).mp h)
      have hlt := (ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).2
      have hne' : (ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1 ≠ 6 := fun h => hne6 (Fin.ext h)
      omega⟩) ?_ ?_ ?_
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, (ctx.hU_mem _ v).mpr ⟨⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩,
      Fin.ext rfl, (mem_filter.mp hb).2⟩⟩
  · intro b1 hb1 b2 hb2 heq
    have hce : ctx.c3 ⟨b1, (mem_erase.mp (mem_filter.mp hb1).1).2⟩ =
        ctx.c3 ⟨b2, (mem_erase.mp (mem_filter.mp hb2).1).2⟩ := Fin.ext (Fin.mk.inj heq)
    by_contra hne
    exact ctx.hc3 ⟨b1, _⟩ ⟨b2, _⟩ (fun h => hne (congrArg Subtype.val h))
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ hce
  · intro c hc
    obtain ⟨A, hAc, hvA⟩ := (ctx.hU_mem c v).mp (mem_filter.mp hc).2
    have hne : A.1 ≠ ctx.bstar := fun h => by
      have h6 := (ctx.hc6 A).mpr h; rw [hAc] at h6
      have hval : (c.castSucc : Fin 7).1 = 6 := congrArg Fin.val h6
      have hc2 := c.2; simp at hval; omega
    refine ⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, A.2⟩, hvA⟩,
      Fin.ext (by have := congrArg Fin.val hAc; simpa using this)⟩

lemma hsum_d3 (ctx : H4Ctx) : ∑ v : Fin 13, ctx.d3 v = 3 * ctx.n3 + 8 := by
  have h1 : ∑ v : Fin 13, ctx.d3 v = ∑ b ∈ ctx.L3, b.card := by
    calc ∑ v : Fin 13, ctx.d3 v = ∑ v : Fin 13, ∑ b ∈ ctx.L3, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by rw [d3, card_filter]
      _ = ∑ b ∈ ctx.L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ ctx.L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; simp
  rw [h1]
  have hb1 : ctx.bstar ∈ ctx.L3 := ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by have := ctx.hbstar4; omega⟩
  have hb2 : ctx.bother ∈ ctx.L3.erase ctx.bstar :=
    mem_erase.mpr ⟨ctx.hbbne.symm, ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbotherL, by have := ctx.hbother4; omega⟩⟩
  rw [← add_sum_erase ctx.L3 Finset.card hb1, ← add_sum_erase (ctx.L3.erase ctx.bstar) Finset.card hb2]
  have hrest : ∑ b ∈ (ctx.L3.erase ctx.bstar).erase ctx.bother, b.card =
      ∑ _b ∈ (ctx.L3.erase ctx.bstar).erase ctx.bother, 3 :=
    sum_congr rfl fun b hb => by
      have hne2 : b ≠ ctx.bother := (mem_erase.mp hb).1
      have hne1 : b ≠ ctx.bstar := (mem_erase.mp (mem_erase.mp hb).2).1
      have hL3b := ctx.hL3_def ▸ (mem_erase.mp (mem_erase.mp hb).2).2
      have hge3 := (mem_filter.mp hL3b).2
      have hle3 := ctx.hb3 b (mem_filter.mp hL3b).1 hne1 hne2
      omega
  rw [hrest, sum_const, smul_eq_mul, card_erase_of_mem hb2, card_erase_of_mem hb1,
      ctx.hbstar4, ctx.hbother4, show ctx.L3.card = ctx.n3 + 2 from ctx.hL3_card]
  have := ctx.hn3_lo; omega

lemma hsum_need (ctx : H4Ctx) :
    ∑ v : Fin 13, ctx.need v + ctx.k_bo = 61 - 6 * ctx.n3 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
  have hpt : ∀ v : Fin 13,
      ctx.need v + 2 * ctx.d3 v + (if v ∈ ctx.bstar then 1 else 0) + (if v ∈ ctx.bother then 1 else 0) +
      ctx.base v = 12 + (if v ∈ ctx.bother ∧ ctx.d3 v = 3 then 1 else 0) +
      (if v = ctx.s0 ∧ ctx.d3 ctx.s0 = 3 then 1 else 0) := by
    intro v
    have hd := ctx.hdeg v
    change ctx.d3 v ≤ 3 at hd
    dsimp only [need, d2, base]
    by_cases hvs : v = ctx.s0
    · subst hvs; simp only [ctx.hs0_mem, true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      by_cases hbo : ctx.s0 ∈ ctx.bother
      · simp only [hbo, ↓reduceIte, true_and]
        have : ctx.d3 ctx.s0 = 0 ∨ ctx.d3 ctx.s0 = 1 ∨ ctx.d3 ctx.s0 = 2 ∨ ctx.d3 ctx.s0 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      · simp only [hbo, ↓reduceIte, false_and]
        have : ctx.d3 ctx.s0 = 0 ∨ ctx.d3 ctx.s0 = 1 ∨ ctx.d3 ctx.s0 = 2 ∨ ctx.d3 ctx.s0 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
    · simp only [hvs, false_and, ↓reduceIte, add_zero]
      by_cases hbs : v ∈ ctx.bstar
      · simp only [hbs, ↓reduceIte]
        by_cases hbo : v ∈ ctx.bother
        · simp only [hbo, ↓reduceIte, true_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h, hvs]
        · simp only [hbo, ↓reduceIte, false_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h, hvs]
      · simp only [hbs, false_and, ↓reduceIte]
        by_cases hbo : v ∈ ctx.bother
        · simp only [hbo, ↓reduceIte, true_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
        · simp only [hbo, ↓reduceIte, false_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
  have hsum := sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun v _ => hpt v
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hsb : ∑ v : Fin 13, (if v ∈ ctx.bstar then 1 else 0) = 4 := by
    rw [← card_filter]; simp [ctx.hbstar4]
  have hso : ∑ v : Fin 13, (if v ∈ ctx.bother then 1 else 0) = 4 := by
    rw [← card_filter]; simp [ctx.hbother4]
  have hsbase : ∑ v : Fin 13, ctx.base v = 75 := by
    have h1 : ∀ v : Fin 13, ctx.base v + (if v ∈ ctx.bstarNoS0 then 1 else 0) = 6 := fun v => by
      by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v = ctx.s0 <;> simp [base, bstarNoS0, h1, h2]
    have hs := sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun v _ => h1 v
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have h3 : ∑ v : Fin 13, (if v ∈ ctx.bstarNoS0 then 1 else 0) = 3 := by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
      dsimp only [bstarNoS0]; rw [card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
    omega
  have hsbo3 : ∑ v : Fin 13, (if v ∈ ctx.bother ∧ ctx.d3 v = 3 then 1 else 0) = 4 - ctx.k_bo := by
    have h1 : (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bother ∧ ctx.d3 v = 3).card + ctx.k_bo = 4 := by
      have hdisj : Disjoint (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bother ∧ ctx.d3 v = 3)
          (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) :=
        disjoint_left.mpr fun v h1 h2 => by
          have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2; omega
      have hunion : (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bother ∧ ctx.d3 v = 3) ∪
          (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) = ctx.bother := by
        ext v; simp only [mem_union, mem_filter, mem_univ, true_and]
        have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h3 : ctx.d3 v = 3; exact Or.inl ⟨h, h3⟩; exact Or.inr ⟨h, by omega⟩
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, ctx.hbother4] at hc; exact hc
    rw [← card_filter]; omega
  have hss0 : ∑ v : Fin 13, (if v = ctx.s0 ∧ ctx.d3 ctx.s0 = 3 then 1 else 0) =
      if ctx.d3 ctx.s0 = 3 then 1 else 0 := by
    by_cases h : ctx.d3 ctx.s0 = 3
    · simp [h]
    · simp [h]
  have hkbo_le4 : ctx.k_bo ≤ 4 := (card_filter_le _ _).trans (le_of_eq ctx.hbother4)
  rw [ctx.hsum_d3, hsb, hso, hsbase, hsbo3, hss0] at hsum
  have := ctx.hn3_lo; have := ctx.hn3_hi; omega

lemma hsum_load_eq_sum_need (ctx : H4Ctx) (hS_card : ∀ v, (ctx.S v).card = ctx.need v) :
    ∑ c : Fin 6, ctx.load c = ∑ v : Fin 13, ctx.need v := by
  calc ∑ c : Fin 6, ctx.load c = ∑ c : Fin 6, ∑ v : Fin 13, if c ∈ ctx.S v then 1 else 0 :=
        sum_congr rfl fun c _ => by rw [load, card_filter]
    _ = ∑ v : Fin 13, ∑ c : Fin 6, if c ∈ ctx.S v then 1 else 0 := sum_comm
    _ = ∑ v : Fin 13, (ctx.S v).card := sum_congr rfl fun v _ => by rw [← card_filter]; simp
    _ = ∑ v : Fin 13, ctx.need v := sum_congr rfl fun v _ => hS_card v

lemma hsum_L (ctx : H4Ctx) (hS_card : ∀ v, (ctx.S v).card = ctx.need v) :
    ∑ c : Fin 6, ctx.Lval c + ctx.k_bo = 65 - 3 * ctx.n3 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
  have h1 : ∑ c : Fin 6, ctx.Lval c = (∑ c : Fin 6, ctx.load c) + ∑ c : Fin 6, ctx.w c := sum_add_distrib
  rw [h1, ctx.hsum_load_eq_sum_need hS_card]
  have h2 := ctx.hsum_need
  have h3 : ∑ c : Fin 6, ctx.w c = 3 * ctx.n3 + 4 := ctx.hsum_w
  have := ctx.hn3_lo; have := ctx.hn3_hi; omega

lemma hload_le4_of_n9 (ctx : H4Ctx) (hS_card : ∀ v, (ctx.S v).card = ctx.need v)
    (hn9 : ctx.n3 = 9) (c : Fin 6) : ctx.load c ≤ 4 := by
  have h1 : ∀ v ∈ ctx.A c, 1 ≤ ctx.need v := fun v hv => by
    have hcv : c ∈ ctx.S v := (mem_filter.mp hv).2
    rw [← hS_card v]; exact card_pos.mpr ⟨c, hcv⟩
  have hneed1_sub : (ctx.A c).filter (fun v => ctx.need v = 1) ⊆
      (ctx.bother.filter fun v => ctx.d3 v ≤ 2) ∪
        (if ctx.d3 ctx.s0 = 2 then {ctx.s0} else ∅) := by
    intro v hv
    have hv1 : ctx.need v = 1 := (mem_filter.mp hv).2
    have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
    rw [mem_union]
    by_cases hbo : v ∈ ctx.bother
    · left; refine mem_filter.mpr ⟨hbo, ?_⟩
      dsimp only [need, d2, base] at hv1
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hv1; omega
      · by_cases hbs : v ∈ ctx.bstar
        · simp [hbs, hvs, hbo] at hv1; omega
        · simp [hbs, hbo] at hv1; omega
    · right
      dsimp only [need, d2, base] at hv1
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hv1
        have hd2 : ctx.d3 ctx.s0 = 2 := by omega
        simp [hd2]
      · by_cases hbs : v ∈ ctx.bstar
        · simp [hbs, hvs, hbo] at hv1; omega
        · simp [hbs, hbo] at hv1; omega
  have hcnt1 : ((ctx.A c).filter fun v => ctx.need v = 1).card ≤
      ctx.k_bo + (if ctx.d3 ctx.s0 = 2 then 1 else 0) := by
    have hc := (card_le_card hneed1_sub).trans (card_union_le _ _)
    split_ifs at hc with h <;> simp_all [k_bo]
  have h2sum : 2 * ctx.load c ≤ (∑ v ∈ ctx.A c, ctx.need v) +
      ((ctx.A c).filter fun v => ctx.need v = 1).card := by
    have hpt : ∀ v ∈ ctx.A c, 2 ≤ ctx.need v + (if ctx.need v = 1 then 1 else 0) := fun v hv => by
      have := h1 v hv; split_ifs <;> omega
    have hs := sum_le_sum hpt
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, ← card_filter] at hs
    exact hs
  have hsub_sum : ∑ v ∈ ctx.A c, ctx.need v ≤ ∑ v : Fin 13, ctx.need v :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsn := ctx.hsum_need
  rw [hn9] at hsn
  split_ifs at hsn hcnt1 <;> omega

lemma hsmFree_pos (ctx : H4Ctx) (v : Fin 13) (hv : v ∈ ctx.bstarNoS0) (hpos : 1 ≤ ctx.need v) :
    1 ≤ (ctx.smFree v).card := by
  have hv_bs : v ∈ ctx.bstar := (mem_erase.mp hv).2
  have hv_ne : v ≠ ctx.s0 := (mem_erase.mp hv).1
  have hu_le1 : ctx.uCnt v ≤ 1 := by
    have hd := ctx.hd3_eq_uCnt v; rw [if_pos hv_bs] at hd
    dsimp only [need, d2, base] at hpos
    simp only [hv_bs, hv_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hpos
    split_ifs at hpos <;> omega
  have hsm_ge2 : 2 ≤ ctx.small.card := by
    have h1 := ctx.hsmall_card; have h2 := ctx.hn3_hi
    have h3 : ctx.small.card = (Finset.univ.filter fun c : Fin 6 => (ctx.U c).card ≤ 4).card := rfl
    omega
  have h0_not_sm : ctx.w 0 = 7 → (0 : Fin 6) ∉ ctx.small := fun h7 h => by
    rw [hsmall_iff] at h; omega
  have hf1_inter : (ctx.forbid1 v ∩ ctx.small).card ≤ ctx.uCnt v := by
    have hsub : ctx.forbid1 v ∩ ctx.small ⊆ ctx.forbid0 v := by
      intro c hc; obtain ⟨hc1, hcs⟩ := mem_inter.mp hc
      dsimp only [forbid1] at hc1; split_ifs at hc1 with h
      · rcases mem_insert.mp hc1 with rfl | h0
        · exact absurd hcs (h0_not_sm h.2)
        · exact h0
      · exact hc1
    exact card_le_card hsub
  have hcard_sf : (ctx.smFree v).card + (ctx.forbid1 v ∩ ctx.small).card = ctx.small.card := by
    dsimp only [smFree]; rw [inter_comm, card_sdiff_add_card_inter]
  omega

lemma hcut_small (ctx : H4Ctx)
    (hS_forced : ∀ v, ctx.forced v ⊆ ctx.S v)
    (hS_disj : ∀ v, Disjoint (ctx.S v) (ctx.forbid v))
    (R : Finset (Fin 6))
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c c' : Fin 6} (hcR : c ∈ R) (hc'notR : c' ∉ R) (hc'sm : c' ∈ ctx.small)
    (v : Fin 13) (hvS : c ∈ ctx.S v) :
    c' ∈ ctx.S v ∨ v ∈ ctx.U c' := by
  have hneed_pos : 1 ≤ ctx.need v := by
    by_contra h0; have hne0 : ctx.need v = 0 := by omega
    have hf : ctx.forbid v = Finset.univ := by simp [forbid, hne0]
    exact disjoint_left.mp (hS_disj v) hvS (hf ▸ mem_univ c)
  have h0_not_sm : ctx.w 0 = 7 → c' ≠ 0 := fun h7 h => by
    rw [h, hsmall_iff] at hc'sm; omega
  by_cases hcf : c ∈ ctx.forced v
  · have hcond : v ∈ ctx.bstarNoS0 ∧ (ctx.smFree v).card < ctx.need v := by
      dsimp only [forced] at hcf; split_ifs at hcf with h1 h2
      · exact absurd hcf (notMem_empty _)
      · exact h2
      · exact absurd hcf (notMem_empty _)
    have hfeq : ctx.forced v = ctx.smFree v := by
      dsimp only [forced]; rw [if_neg (by omega), if_pos hcond]
    by_cases hvU : v ∈ ctx.U c'
    · exact Or.inr hvU
    · left; apply hS_forced v; rw [hfeq]; refine mem_sdiff.mpr ⟨hc'sm, fun hf1 => ?_⟩
      dsimp only [forbid1] at hf1; split_ifs at hf1 with h
      · rcases mem_insert.mp hf1 with rfl | h0
        · exact h0_not_sm h.2 rfl
        · exact hvU (mem_filter.mp h0).2
      · exact hvU (mem_filter.mp hf1).2
  · rcases hR c hcR v hvS hcf c' hc'notR with hS | hF
    · exact Or.inl hS
    · right
      dsimp only [forbid] at hF
      rw [if_neg (by omega)] at hF
      have hf1 : c' ∈ ctx.forbid1 v := by
        split_ifs at hF with h
        · rcases mem_union.mp hF with h1 | hbig
          · exact h1
          · exact absurd hbig (disjoint_left.mp ctx.hdisj_sm_big hc'sm)
        · exact hF
      dsimp only [forbid1] at hf1; split_ifs at hf1 with h
      · rcases mem_insert.mp hf1 with rfl | h0
        · exact absurd rfl (h0_not_sm h.2)
        · exact (mem_filter.mp h0).2
      · exact (mem_filter.mp hf1).2

lemma hscore_pos (ctx : H4Ctx)
    (hS_card : ∀ v, (ctx.S v).card = ctx.need v)
    (hS_forced : ∀ v, ctx.forced v ⊆ ctx.S v)
    (hS_disj : ∀ v, Disjoint (ctx.S v) (ctx.forbid v))
    (idx : Fin 6) (v : Fin 13) (hvS : ctx.ord idx ∈ ctx.S v) :
    1 ≤ ctx.score idx v := by
  have hneed_pos : 1 ≤ ctx.need v := by rw [← hS_card v]; exact card_pos.mpr ⟨_, hvS⟩
  rcases ctx.hw_cases (ctx.ord idx) with h3 | h4 | h6 | h7
  · dsimp only [score, base]; rw [h3]; split_ifs <;> omega
  · dsimp only [score, base]; rw [h4]; split_ifs <;> omega
  · by_cases hvb : v ∈ ctx.bstarNoS0
    · have hbig_ord : ctx.ord idx ∈ ctx.big := by rw [hbig_iff]; omega
      have hnot_forb : ctx.ord idx ∉ ctx.forbid v := disjoint_left.mp (hS_disj v) hvS
      have hsf_lt : (ctx.smFree v).card < ctx.need v := by
        by_contra hle; push Not at hle
        apply hnot_forb; dsimp only [forbid]
        rw [if_neg (by omega), if_pos ⟨hvb, hle⟩]
        exact mem_union_right _ hbig_ord
      have hfeq : ctx.forced v = ctx.smFree v := by
        dsimp only [forced]; rw [if_neg (by omega), if_pos ⟨hvb, hsf_lt⟩]
      obtain ⟨c_s, hcs⟩ := card_pos.mp (ctx.hsmFree_pos v hvb hneed_pos)
      have hcs_sm : c_s ∈ ctx.small := (mem_sdiff.mp hcs).1
      have hcs_S : c_s ∈ ctx.S v := hS_forced v (hfeq ▸ hcs)
      have hlt : idx < ctx.ord.symm c_s := ctx.hord_big_lt_small hbig_ord (by simpa using hcs_sm)
      have hfut1 : 1 ≤ ctx.fut idx v := card_pos.mpr
        ⟨ctx.ord.symm c_s, mem_filter.mpr ⟨mem_univ _, hlt, by simpa using hcs_S⟩⟩
      dsimp only [score, base]; rw [h6]; split_ifs <;> omega
    · have hbase6 : ctx.base v = 6 := by
        dsimp only [base]; rw [if_neg (fun h => hvb (mem_erase.mpr ⟨h.2, h.1⟩))]
      dsimp only [score]; rw [hbase6, h6]; omega
  · have hord0 : ctx.ord idx = 0 := by
      by_contra hne
      have hle0 : (0 : Fin 6) ≤ ctx.ord idx := Fin.zero_le _
      have hw0 : ctx.w 0 = 7 := by
        have h1 : ctx.w (ctx.ord idx) ≤ ctx.w 0 := ctx.hw_anti 0 (ctx.ord idx) hle0
        have h2 : ctx.w 0 ≤ 7 := by rcases ctx.hw_cases 0 with h | h | h | h <;> omega
        omega
      have hcbo1 : ctx.ord idx = ctx.c_bo := by
        by_contra hc; rcases ctx.hw_other _ hc with h | h <;> change ctx.w _ = _ at h <;> omega
      have hcbo2 : (0 : Fin 6) = ctx.c_bo := by
        by_contra hc; rcases ctx.hw_other _ hc with h | h <;> change ctx.w _ = _ at h <;> omega
      exact hne (hcbo1.trans hcbo2.symm)
    have hidx0 : idx = 0 := by
      by_contra hne
      have hgt : (0 : Fin 6) < idx := Fin.pos_of_ne_zero hne
      have hw0 := ctx.hord_w_anti (le_of_lt hgt)
      have h07 : ctx.w (ctx.ord 0) = 7 := by
        have : ctx.w (ctx.ord 0) ≤ 7 := by rcases ctx.hw_cases (ctx.ord 0) with h | h | h | h <;> omega
        omega
      have hc1 : ctx.ord 0 = ctx.c_bo := by
        by_contra hc; rcases ctx.hw_other _ hc with h | h <;> change ctx.w _ = _ at h <;> omega
      have hc2 : ctx.ord idx = ctx.c_bo := by
        by_contra hc; rcases ctx.hw_other _ hc with h | h <;> change ctx.w _ = _ at h <;> omega
      exact hne (ctx.ord.injective (hc2.trans hc1.symm))
    have hneed_ge3 : 3 ≤ ctx.need v := by
      by_contra hlt; push Not at hlt
      have h0f : (0 : Fin 6) ∈ ctx.forbid v := by
        have hw0 : ctx.w 0 = 7 := hord0 ▸ h7
        dsimp only [forbid]; rw [if_neg (by omega)]
        have hf1 : (0 : Fin 6) ∈ ctx.forbid1 v := by
          dsimp only [forbid1]; rw [if_pos ⟨by omega, hw0⟩]; exact mem_insert_self _ _
        split_ifs
        · exact mem_union_left _ hf1
        · exact hf1
      exact disjoint_left.mp (hS_disj v) (hord0 ▸ hvS) h0f
    have hfut_eq : ctx.fut idx v = ctx.need v - 1 := by
      rw [hidx0]
      have hbij : ctx.fut 0 v = ((ctx.S v).erase (ctx.ord 0)).card := by
        refine card_bij (fun j _ => ctx.ord j)
          (fun j hj => mem_erase.mpr ⟨fun h => (ne_of_gt (mem_filter.mp hj).2.1) (ctx.ord.injective h),
            (mem_filter.mp hj).2.2⟩)
          (fun j1 _ j2 _ h => ctx.ord.injective h)
          (fun c hc => ⟨ctx.ord.symm c, mem_filter.mpr ⟨mem_univ _,
            Fin.pos_of_ne_zero (fun h => (mem_erase.mp hc).1 (by rw [← ctx.ord.apply_symm_apply c, h])),
            by simpa using (mem_erase.mp hc).2⟩, ctx.ord.apply_symm_apply c⟩)
      rw [hbij, card_erase_of_mem (hidx0 ▸ hvS), hS_card v]
    have hscore_ge2 : 2 ≤ ctx.score idx v := by
      dsimp only [score]; rw [h7, hfut_eq]
      by_cases hvb : v ∈ ctx.bstarNoS0
      · have hvb' := mem_erase.mp hvb
        have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
        have hnotbo : v ∉ ctx.bother := fun hbo => by
          have hcbo : ctx.c_bo = 0 := by
            by_contra hc; rcases ctx.hw_other 0 (Ne.symm hc) with h | h <;>
              change ctx.w 0 = _ at h <;> rw [← hord0] at h <;> omega
          have hvU0 : v ∈ ctx.U 0 := hcbo ▸ ctx.hbo_sub hbo
          have h0f : (0 : Fin 6) ∈ ctx.forbid v := by
            dsimp only [forbid]; rw [if_neg (by omega)]
            have hf1 : (0 : Fin 6) ∈ ctx.forbid1 v := by
              dsimp only [forbid1]; split_ifs
              · exact mem_insert_self _ _
              · exact mem_filter.mpr ⟨mem_univ _, hvU0⟩
            split_ifs
            · exact mem_union_left _ hf1
            · exact hf1
          exact disjoint_left.mp (hS_disj v) (hord0 ▸ hvS) h0f
        have hneed4 : ctx.need v = 4 := by
          have hd1 : 1 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; rw [if_pos hvb'.2] at this; omega
          dsimp only [need, d2, base] at hneed_ge3 ⊢
          simp only [hvb'.2, hvb'.1, hnotbo, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hneed_ge3 ⊢; omega
        dsimp only [base]; rw [if_pos ⟨hvb'.2, hvb'.1⟩]; omega
      · have hbase6 : ctx.base v = 6 := by
          dsimp only [base]; rw [if_neg (fun h => hvb (mem_erase.mpr ⟨h.2, h.1⟩))]
        rw [hbase6]; omega
    omega

end

end H4Ctx

/-- Optimality and validity bundle for `ctx.S` produced by `exists_opt_schedule`. -/
structure H4Opt (ctx : H4Ctx) where
  hS_card : ∀ v : Fin 13, (ctx.S v).card = ctx.need v
  hS_forced : ∀ v : Fin 13, ctx.forced v ⊆ ctx.S v
  hS_disj : ∀ v : Fin 13, Disjoint (ctx.S v) (ctx.forbid v)
  hminE1 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2 ≤
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2
  hminE2 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2 ≤
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2
  hminE4 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 ≤
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2
  hminE5 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 ≤
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2
  hminE6 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2
  hminE7 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2
  hcut_all : ∀ c_hi : Fin 6, ∃ R : Finset (Fin 6),
    c_hi ∈ R ∧
    (∀ c ∈ R, ctx.Lval c_hi - 1 ≤ ctx.Lval c) ∧
    (c_hi ∈ ctx.small → ∀ c ∈ R, c ∈ ctx.big → ctx.Lval c_hi ≤ ctx.Lval c) ∧
    (c_hi ∈ ctx.small → ∀ c ∈ R, c ∈ ctx.small →
      ctx.Lval c + 1 = ctx.Lval c_hi → ctx.load c_hi ≤ ctx.load c + 1) ∧
    (∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)

set_option maxHeartbeats 800000 in
lemma build_H4Ctx_opt (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hge9 : 9 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hW12 : 12 ≤ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b).card)
    (b₁ b₂ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L)
    (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 3) :
    ∃ ctx : H4Ctx, Nonempty (H4Opt ctx) ∧ ctx.L = L ∧ ctx.L3 = L.filter fun b => 3 ≤ b.card := by
  let L3 : Finset (Finset (Fin 13)) := L.filter fun b => 3 ≤ b.card
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hb3_eq : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3 := fun b hb h1 h2 => by
    have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1 h1 h2; omega
  obtain ⟨bstar, bother, c3_raw, hchoice, hc3_raw, hc6_raw, hbal_lo, hbal_hi⟩ :=
    exists_solo7_bal L3 hlin3 hge9 hle11 b₁ b₂ hb₁L3 hb₂L3 hb12 hb₁4 hb₂4 hb3_eq hdeg
  have hbstarL : bstar ∈ L := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbotherL : bother ∈ L := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbbne : bstar ≠ bother := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb12; exact hb12.symm
  have hbstar4 : bstar.card = 4 := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbother4 : bother.card = 4 := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb3' : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3 := fun b hb h1 h2 => by
    rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb3 b hb h1 h2
    · exact hb3 b hb h2 h1
  have hbotherL3 : bother ∈ L3 := mem_filter.mpr ⟨hbotherL, by omega⟩
  let U_raw : Fin 6 → Finset (Fin 13) := fun c =>
    ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = c.castSucc).biUnion fun A => A.1
  obtain ⟨p, hp_anti⟩ := exists_antitone_perm 6 (fun c => (U_raw c).card)
  let U : Fin 6 → Finset (Fin 13) := fun c => U_raw (p c)
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h : (c3_raw A).1 < 6 then (p.symm ⟨(c3_raw A).1, h⟩).castSucc else 6
  have hc3_proper : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    have hraw := hc3_raw A B hne hint
    dsimp only [c3] at heq
    split_ifs at heq with hA hB hB
    · have h1 : p.symm ⟨(c3_raw A).1, hA⟩ = p.symm ⟨(c3_raw B).1, hB⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; simpa using this)
      exact hraw (Fin.ext (by have := congrArg Fin.val (p.symm.injective h1); simpa using this))
    · have h1 := congrArg Fin.val heq
      have h2 := (p.symm ⟨(c3_raw A).1, hA⟩).2; simp at h1; omega
    · have h1 := congrArg Fin.val heq
      have h2 := (p.symm ⟨(c3_raw B).1, hB⟩).2; simp at h1; omega
    · have hA6 : c3_raw A = 6 := Fin.ext (by have := (c3_raw A).2; omega)
      have hB6 : c3_raw B = 6 := Fin.ext (by have := (c3_raw B).2; omega)
      exact hraw (hA6.trans hB6.symm)
  have hc6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar := by
    intro A; rw [← hc6_raw A]; dsimp only [c3]
    split_ifs with hA
    · constructor
      · intro h; have h1 := congrArg Fin.val h; have := (p.symm ⟨(c3_raw A).1, hA⟩).2; simp at h1; omega
      · intro h; rw [h] at hA; simp at hA
    · constructor
      · intro _; exact Fin.ext (by have := (c3_raw A).2; omega)
      · intro _; rfl
  have hc3_cast_iff : ∀ (A : ↑L3) (c : Fin 6), c3 A = c.castSucc ↔ c3_raw A = (p c).castSucc := by
    intro A c; dsimp only [c3]
    split_ifs with hA
    · constructor
      · intro h
        have h1 : p.symm ⟨(c3_raw A).1, hA⟩ = c := Fin.ext (by have := congrArg Fin.val h; simpa using this)
        have h2 : (⟨(c3_raw A).1, hA⟩ : Fin 6) = p c := by rw [← h1, p.apply_symm_apply]
        exact Fin.ext (by have := congrArg Fin.val h2; simpa using this)
      · intro h
        have h1 : (⟨(c3_raw A).1, hA⟩ : Fin 6) = p c := Fin.ext (by have := congrArg Fin.val h; simpa using this)
        rw [h1, p.symm_apply_apply]
    · constructor
      · intro h; have h1 := congrArg Fin.val h; have := c.2; simp at h1; omega
      · intro h; have h1 := congrArg Fin.val h; have := (p c).2; simp at h1; omega
  have hU_mem : ∀ (c : Fin 6) (v : Fin 13), v ∈ U c ↔ ∃ A : ↑L3, c3 A = c.castSucc ∧ v ∈ A.1 := by
    intro c v; simp only [U, U_raw, mem_biUnion, mem_filter, mem_univ, true_and, hc3_cast_iff]
  have hC_card_lo : ∀ c : Fin 6, 1 ≤ ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card := by
    intro c
    have heq : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) =
        ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = (p c).castSucc) := by
      ext A; simp only [mem_filter, mem_univ, true_and, hc3_cast_iff]
    rw [heq]; exact hbal_lo (p c)
  have hC_card_hi : ∀ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card ≤ 2 := by
    intro c
    have heq : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) =
        ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = (p c).castSucc) := by
      ext A; simp only [mem_filter, mem_univ, true_and, hc3_cast_iff]
    rw [heq]; exact hbal_hi (p c)
  have hbo_ne6 : c3 ⟨bother, hbotherL3⟩ ≠ 6 := fun h => hbbne.symm ((hc6 _).mp h)
  let c_bo : Fin 6 := ⟨(c3 ⟨bother, hbotherL3⟩).1, by
    have hlt := (c3 ⟨bother, hbotherL3⟩).2
    have hne : (c3 ⟨bother, hbotherL3⟩).1 ≠ 6 := fun h => hbo_ne6 (Fin.ext h)
    omega⟩
  have hcbo_eq : c3 ⟨bother, hbotherL3⟩ = c_bo.castSucc := Fin.ext rfl
  have hbo_sub : bother ⊆ U c_bo := fun v hv => (hU_mem c_bo v).mpr ⟨⟨bother, hbotherL3⟩, hcbo_eq, hv⟩
  have hU_card_eq : ∀ c : Fin 6, (U c).card =
      ∑ A ∈ (Finset.univ : Finset ↑L3).filter (fun A => c3 A = c.castSucc), A.1.card := by
    intro c
    have hU_bi : U c = ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).biUnion fun A => A.1 := by
      ext v; simp only [hU_mem c v, mem_biUnion, mem_filter, mem_univ, true_and]
    rw [hU_bi]
    refine card_biUnion fun A hA B hB hne => ?_
    refine disjoint_left.mpr fun v hvA hvB =>
      hc3_proper A B hne ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hC_sizes : ∀ c : Fin 6,
      (U c).card = 3 * ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card +
        (if c = c_bo then 1 else 0) := by
    intro c
    rw [hU_card_eq c]
    let Cc := (Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc
    have hpt : ∀ A ∈ Cc, A.1.card = 3 + if A = ⟨bother, hbotherL3⟩ then 1 else 0 := fun A hA => by
      by_cases hAb : A = ⟨bother, hbotherL3⟩
      · subst hAb; simp [hbother4]
      · have hne1 : A.1 ≠ bstar := fun h => by
          have h6 := (hc6 A).mpr h; rw [(mem_filter.mp hA).2] at h6
          have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
        have hne2 : A.1 ≠ bother := fun h => hAb (Subtype.ext h)
        have hge3 := (mem_filter.mp A.2).2
        have hle3 := hb3' A.1 (mem_filter.mp A.2).1 hne1 hne2
        simp [hAb]; omega
    calc ∑ A ∈ Cc, A.1.card = ∑ A ∈ Cc, (3 + if A = ⟨bother, hbotherL3⟩ then 1 else 0) := sum_congr rfl hpt
      _ = (∑ _A ∈ Cc, 3) + ∑ A ∈ Cc, (if A = ⟨bother, hbotherL3⟩ then 1 else 0) := sum_add_distrib
      _ = 3 * Cc.card + if c = c_bo then 1 else 0 := by
        rw [sum_const, smul_eq_mul, mul_comm]; congr 1
        by_cases hc : c = c_bo
        · subst hc
          have hmem : (⟨bother, hbotherL3⟩ : ↑L3) ∈ Cc := mem_filter.mpr ⟨mem_univ _, hcbo_eq⟩
          simp [hmem]
        · have hnot : (⟨bother, hbotherL3⟩ : ↑L3) ∉ Cc := fun h => hc (by
            have h1 := (mem_filter.mp h).2; rw [hcbo_eq] at h1
            exact (Fin.ext (by have := congrArg Fin.val h1; simpa using this)).symm)
          simp [hc, hnot]
  have hw_bo : (U c_bo).card = 4 ∨ (U c_bo).card = 7 := by
    have h1 := hC_sizes c_bo; rw [if_pos rfl] at h1
    have hlo := hC_card_lo c_bo; have hhi := hC_card_hi c_bo; omega
  have hw_other : ∀ c : Fin 6, c ≠ c_bo → (U c).card = 3 ∨ (U c).card = 6 := by
    intro c hne; have h1 := hC_sizes c; rw [if_neg hne] at h1
    have hlo := hC_card_lo c; have hhi := hC_card_hi c; omega
  have hsmall_singleton : ∀ c : Fin 6, (U c).card ≤ 4 →
      ∃ A : ↑L3, c3 A = c.castSucc ∧ U c = A.1 := by
    intro c hle
    have h1 := hC_sizes c
    have hc1 : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card = 1 := by
      have hlo := hC_card_lo c; split_ifs at h1 <;> omega
    obtain ⟨A, hAeq⟩ := card_eq_one.mp hc1
    have hAc : c3 A = c.castSucc := by
      have hm : A ∈ (Finset.univ : Finset ↑L3).filter fun B => c3 B = c.castSucc := hAeq ▸ mem_singleton_self A
      exact (mem_filter.mp hm).2
    refine ⟨A, hAc, ?_⟩
    ext v; rw [hU_mem c v]
    constructor
    · rintro ⟨B, hBc, hvB⟩
      have hBm : B ∈ ({A} : Finset ↑L3) := hAeq ▸ mem_filter.mpr ⟨mem_univ B, hBc⟩
      rw [mem_singleton.mp hBm] at hvB; exact hvB
    · intro hvA; exact ⟨A, hAc, hvA⟩
  have hbo_eq_U : (U c_bo).card = 4 → U c_bo = bother := by
    intro h4
    obtain ⟨A, hAc, hUA⟩ := hsmall_singleton c_bo (by omega)
    have hsub : bother ⊆ A.1 := hUA ▸ hbo_sub
    have hle : A.1.card ≤ 4 := by rw [← hUA]; omega
    exact hUA.trans (eq_of_subset_of_card_le hsub (by omega)).symm
  have hsmall_mem_L3 : ∀ c : Fin 6, (U c).card ≤ 4 → U c ∈ L3 := by
    intro c hle; obtain ⟨A, _, hUA⟩ := hsmall_singleton c hle; exact hUA ▸ A.2
  have hsmall_ne_bstar : ∀ c : Fin 6, (U c).card ≤ 4 → U c ≠ bstar := by
    intro c hle; obtain ⟨A, hAc, hUA⟩ := hsmall_singleton c hle
    intro heq; have h6 := (hc6 A).mpr (hUA ▸ heq); rw [hAc] at h6
    have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
  have hsmall_inj : ∀ c1 c2 : Fin 6, (U c1).card ≤ 4 → (U c2).card ≤ 4 → c1 ≠ c2 → U c1 ≠ U c2 := by
    intro c1 c2 h1 h2 hne heq
    obtain ⟨A1, hA1c, hU1⟩ := hsmall_singleton c1 h1
    obtain ⟨A2, hA2c, hU2⟩ := hsmall_singleton c2 h2
    have hAeq : A1 = A2 := Subtype.ext (hU1.symm.trans (heq.trans hU2))
    rw [hAeq] at hA1c
    have hc := hA1c.symm.trans hA2c
    exact hne (Fin.ext (by have := congrArg Fin.val hc; simpa using this))
  let n3 : ℕ := L3.card - 2
  have hL3_ge9 : 9 ≤ L3.card := hge9
  have hL3_le11 : L3.card ≤ 11 := hle11
  have hn3_lo : 7 ≤ n3 := by omega
  have hn3_hi : n3 ≤ 9 := by omega
  have hL3_card : L3.card = n3 + 2 := by omega
  have hsum_Cc : ∑ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card = n3 + 1 := by
    have hbi : (Finset.univ : Finset (Fin 6)).biUnion
        (fun c => (Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) =
        (Finset.univ : Finset ↑L3).erase ⟨bstar, mem_filter.mpr ⟨hbstarL, by omega⟩⟩ := by
      ext A; simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro ⟨c, hc⟩ heq; have h6 := (hc6 A).mpr (congrArg Subtype.val heq)
        rw [hc] at h6; have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
      · intro hne
        have hne6 : c3 A ≠ 6 := fun h => hne (Subtype.ext ((hc6 A).mp h))
        refine ⟨⟨(c3 A).1, by have := (c3 A).2; have : (c3 A).1 ≠ 6 := fun h => hne6 (Fin.ext h); omega⟩,
          Fin.ext rfl⟩
    have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
        (fun c => (Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) := by
      intro c1 _ c2 _ hne
      exact disjoint_left.mpr fun A h1 h2 =>
        hne (Fin.ext (by have := congrArg Fin.val ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2); simpa using this))
    have hc := congrArg Finset.card hbi
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe] at hc
    omega
  have hsum_w : ∑ c : Fin 6, (U c).card = 3 * n3 + 4 := by
    calc ∑ c : Fin 6, (U c).card
        = ∑ c : Fin 6, (3 * ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card +
            if c = c_bo then 1 else 0) := sum_congr rfl fun c _ => hC_sizes c
      _ = 3 * (∑ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card) +
            ∑ c : Fin 6, (if c = c_bo then 1 else 0) := by rw [sum_add_distrib, ← mul_sum]
      _ = 3 * (n3 + 1) + 1 := by rw [hsum_Cc]; simp
      _ = 3 * n3 + 4 := by omega
  have hbig_card : (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card).card = n3 - 5 := by
    have hpt : ∀ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card =
        1 + if 6 ≤ (U c).card then 1 else 0 := fun c => by
      have h1 := hC_sizes c; have hlo := hC_card_lo c; have hhi := hC_card_hi c
      split_ifs at h1 ⊢ <;> omega
    have hs := sum_congr (s₁ := (Finset.univ : Finset (Fin 6))) rfl fun c _ => hpt c
    rw [hsum_Cc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter] at hs
    omega
  have hsmall_card : (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4).card = 11 - n3 := by
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4)
        (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card) :=
      disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4) ∪
        (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card) = Finset.univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : c = c_bo
      · subst h; rcases hw_bo with h4 | h7 <;> omega
      · rcases hw_other c h with h3 | h6 <;> omega
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hbig_card, card_univ, Fintype.card_fin] at hc; omega
  let d3x : Fin 13 → ℕ := fun x => (L3.filter fun b => x ∈ b).card
  let d2x : Fin 13 → ℕ := fun x => 12 - 2 * d3x x - (if x ∈ bstar then 1 else 0) - (if x ∈ bother then 1 else 0)
  have hbstar_ne : bstar.Nonempty := card_pos.mp (by omega)
  obtain ⟨s0, hs0_mem, hs0_max⟩ := Finset.exists_max_image bstar (fun x => d2x x - 5) hbstar_ne
  let small : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4
  let big : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card
  let bstarNoS0 : Finset (Fin 13) := bstar.erase s0
  let base : Fin 13 → ℕ := fun v => if v ∈ bstar ∧ v ≠ s0 then 5 else 6
  let need : Fin 13 → ℕ := fun v => d2x v - base v
  let forbid0 : Fin 13 → Finset (Fin 6) := fun v => Finset.univ.filter fun c : Fin 6 => v ∈ U c
  let forbid1 : Fin 13 → Finset (Fin 6) := fun v =>
    if need v ≤ 2 ∧ (U 0).card = 7 then insert 0 (forbid0 v) else forbid0 v
  let smFree : Fin 13 → Finset (Fin 6) := fun v => small \ forbid1 v
  let forbid : Fin 13 → Finset (Fin 6) := fun v =>
    if need v = 0 then Finset.univ
    else if v ∈ bstarNoS0 ∧ need v ≤ (smFree v).card then forbid1 v ∪ big
    else forbid1 v
  let forced : Fin 13 → Finset (Fin 6) := fun v =>
    if need v = 0 then ∅
    else if v ∈ bstarNoS0 ∧ (smFree v).card < need v then smFree v
    else ∅
  have hsmall_disj : Disjoint small big :=
    disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have huCnt_eq : ∀ v : Fin 13, d3x v = (if v ∈ bstar then 1 else 0) + (forbid0 v).card := by
    intro v
    have hL3b : bstar ∈ L3 := mem_filter.mpr ⟨hbstarL, by omega⟩
    have hsplit : (L3.filter fun b => v ∈ b).card =
        (if v ∈ bstar then 1 else 0) + ((L3.erase bstar).filter fun b => v ∈ b).card := by
      by_cases hv : v ∈ bstar
      · rw [if_pos hv]
        have hmem : bstar ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨hL3b, hv⟩
        have heq : (L3.erase bstar).filter (fun b => v ∈ b) = (L3.filter fun b => v ∈ b).erase bstar := by
          ext b; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq, card_erase_of_mem hmem]; have hpos := card_pos.mpr ⟨bstar, hmem⟩; omega
      · rw [if_neg hv, zero_add]; congr 1; ext b; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hb, hvb⟩ => ⟨⟨fun h => hv (h ▸ hvb), hb⟩, hvb⟩, fun ⟨⟨_, hb⟩, hvb⟩ => ⟨hb, hvb⟩⟩
    change (L3.filter fun b => v ∈ b).card = _; rw [hsplit]; congr 1
    refine card_bij (fun b hb => ⟨(c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1, by
        have hne6 : c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩ ≠ 6 := fun h =>
          (mem_erase.mp (mem_filter.mp hb).1).1 ((hc6 _).mp h)
        have hlt := (c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).2
        have hne' : (c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1 ≠ 6 := fun h => hne6 (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro b hb; refine mem_filter.mpr ⟨mem_univ _, (hU_mem _ v).mpr
        ⟨⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩, Fin.ext rfl, (mem_filter.mp hb).2⟩⟩
    · intro b1 hb1 b2 hb2 heq
      have hce : c3 ⟨b1, (mem_erase.mp (mem_filter.mp hb1).1).2⟩ =
          c3 ⟨b2, (mem_erase.mp (mem_filter.mp hb2).1).2⟩ := Fin.ext (Fin.mk.inj heq)
      by_contra hne
      exact hc3_proper ⟨b1, _⟩ ⟨b2, _⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ hce
    · intro c hc; obtain ⟨A, hAc, hvA⟩ := (hU_mem c v).mp (mem_filter.mp hc).2
      have hne : A.1 ≠ bstar := fun h => by
        have h6 := (hc6 A).mpr h; rw [hAc] at h6
        have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
      refine ⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, A.2⟩, hvA⟩,
        Fin.ext (by have := congrArg Fin.val hAc; simpa using this)⟩
  have hforbid_disj : ∀ v, Disjoint (forced v) (forbid v) := fun v => by
    dsimp only [forced, forbid]
    by_cases h0 : need v = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : v ∈ bstarNoS0 ∧ (smFree v).card < need v
      · rw [if_pos h1, if_neg (fun h => by omega)]
        exact disjoint_sdiff_self_left
      · rw [if_neg h1]; exact disjoint_empty_left _
  have hforced_le : ∀ v, (forced v).card ≤ need v := fun v => by
    dsimp only [forced]; split_ifs with h1 h2
    · simp
    · omega
    · simp
  have hfeas : ∀ v, need v + (forbid v).card ≤ 6 := fun v => by
    dsimp only [forbid]
    by_cases h0 : need v = 0
    · rw [if_pos h0, h0, zero_add, card_univ, Fintype.card_fin]
    · rw [if_neg h0]
      by_cases h1 : v ∈ bstarNoS0 ∧ need v ≤ (smFree v).card
      · rw [if_pos h1]
        have hsub : forbid1 v ∪ big ⊆ Finset.univ \ smFree v := by
          intro c hc; refine mem_sdiff.mpr ⟨mem_univ c, fun hsf => ?_⟩
          rcases mem_union.mp hc with hf1 | hbg
          · exact (mem_sdiff.mp hsf).2 hf1
          · exact disjoint_left.mp hsmall_disj (mem_sdiff.mp hsf).1 hbg
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle
        have hsf6 : (smFree v).card ≤ 6 := (card_le_univ _).trans (by simp)
        omega
      · rw [if_neg h1]
        have hu := huCnt_eq v; have hd : d3x v ≤ 3 := hdeg v
        have hnf1 : need v + (forbid1 v).card ≤ 6 := by
          dsimp only [forbid1]
          split_ifs with h2
          · have hle : (insert (0 : Fin 6) (forbid0 v)).card ≤ (forbid0 v).card + 1 := card_insert_le _ _
            have hu_le2 : (forbid0 v).card ≤ 2 := by
              by_contra hgt; push Not at hgt
              dsimp only [need, d2x, base] at h0
              by_cases hvs : v = s0
              · subst hvs; by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                  simp only [hbs, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hd h0 <;> omega
              · by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                  simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hd h0 <;> omega
            omega
          · dsimp only [need, d2x, base] at h0 ⊢
            by_cases hvs : v = s0
            · subst hvs; by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                simp only [hbs, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hd h0 ⊢ <;> omega
            · by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hd h0 ⊢ <;> omega
        exact hnf1
  obtain ⟨S, hVS, hminE1, hminE2, hminE4, hminE5, hminE6, hminE7, hcut_all⟩ :=
    exists_opt_schedule (fun c => (U c).card) small big hsmall_disj forbid forced need bstarNoS0
      hforbid_disj hforced_le hfeas
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 6
    (fun c => 100 * (U c).card + (Finset.univ.filter fun v : Fin 13 => c ∈ S v).card)
  let ctx : H4Ctx := {
    L := L, L3 := L3, hL3_def := rfl, bstar := bstar, bother := bother, c3 := c3, U := U,
    n3 := n3, c_bo := c_bo, s0 := s0, S := S, ord := ord,
    hsize := hsize, hlin := hlin, hcov := hcov, hbstarL := hbstarL, hbotherL := hbotherL,
    hbbne := hbbne, hbstar4 := hbstar4, hbother4 := hbother4, hb3 := hb3', hdeg := hdeg,
    hW12 := by convert hW12, hn3_lo := hn3_lo, hn3_hi := hn3_hi, hL3_card := hL3_card,
    hc3 := hc3_proper, hc6 := hc6, hU_mem := hU_mem, hw_anti := hp_anti, hbo_sub := hbo_sub,
    hw_bo := hw_bo, hw_other := hw_other, hbo_eq_U := hbo_eq_U,
    hsmall_mem_L3 := hsmall_mem_L3, hsmall_ne_bstar := hsmall_ne_bstar, hsmall_inj := hsmall_inj,
    hsum_w := hsum_w, hbig_card := hbig_card, hsmall_card := hsmall_card,
    hs0_mem := hs0_mem, hs0_max := hs0_max, hord_anti := hord_anti
  }
  exact ⟨ctx, ⟨⟨hVS.1, hVS.2.1, hVS.2.2, hminE1, hminE2, hminE4, hminE5, hminE6, hminE7, hcut_all⟩⟩, rfl, rfl⟩

end E19H42TwoFoursH4Ctx

namespace E19H42TwoFoursH4Ctx

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main
open scoped Classical

namespace H4Ctx

lemma hneed_pos_of_mem_S (ctx : H4Ctx) (opt : H4Opt ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) : 1 ≤ ctx.need v := by
  rw [← opt.hS_card v]; exact card_pos.mpr ⟨c, hc⟩

lemma hnot_U_of_mem_S (ctx : H4Ctx) (opt : H4Opt ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) : v ∉ ctx.U c := by
  intro hvU
  have hpos := ctx.hneed_pos_of_mem_S opt hc
  have hcf : c ∈ ctx.forbid v := by
    dsimp only [forbid]; rw [if_neg (by omega)]
    have hf1 : c ∈ ctx.forbid1 v := by
      dsimp only [forbid1]; split_ifs
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hvU⟩)
      · exact mem_filter.mpr ⟨mem_univ _, hvU⟩
    split_ifs
    · exact mem_union_left _ hf1
    · exact hf1
  exact disjoint_left.mp (opt.hS_disj v) hc hcf

lemma hdisj_A_U (ctx : H4Ctx) (opt : H4Opt ctx) (c : Fin 6) : Disjoint (ctx.A c) (ctx.U c) :=
  disjoint_left.mpr fun _ hvA => ctx.hnot_U_of_mem_S opt (mem_filter.mp hvA).2

lemma hnot_forced_of_not_bstarNoS0 (ctx : H4Ctx) {v : Fin 13} (hv : v ∉ ctx.bstarNoS0) (c : Fin 6) :
    c ∉ ctx.forced v := by
  dsimp only [forced]; split_ifs with h1 h2
  · exact notMem_empty _
  · exact absurd h2.1 hv
  · exact notMem_empty _

lemma hnot_forced_of_big (ctx : H4Ctx) {c : Fin 6} (hc : c ∈ ctx.big) (v : Fin 13) :
    c ∉ ctx.forced v := by
  dsimp only [forced]; split_ifs with h1 h2
  · exact notMem_empty _
  · intro hm; exact disjoint_left.mp ctx.hdisj_sm_big (mem_sdiff.mp hm).1 hc
  · exact notMem_empty _

lemma hforbid_of_big_mem_S (ctx : H4Ctx) (opt : H4Opt ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) (hcb : c ∈ ctx.big) : ctx.forbid v = ctx.forbid1 v := by
  have hpos := ctx.hneed_pos_of_mem_S opt hc
  have hnf : c ∉ ctx.forbid v := disjoint_left.mp (opt.hS_disj v) hc
  dsimp only [forbid] at hnf ⊢
  rw [if_neg (by omega)] at hnf ⊢
  split_ifs at hnf ⊢ with h
  · exact absurd (mem_union_right _ hcb) hnf
  · rfl

lemma hforbid_of_not_bstarNoS0 (ctx : H4Ctx) {v : Fin 13} (hv : v ∉ ctx.bstarNoS0)
    (hpos : 1 ≤ ctx.need v) : ctx.forbid v = ctx.forbid1 v := by
  dsimp only [forbid]; rw [if_neg (by omega), if_neg (fun h => hv h.1)]

lemma hd3_eq0_le1 (ctx : H4Ctx) : (Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0).card ≤ 1 := by
  have hdisj : Disjoint (Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0)
      (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ ctx.L3, v ∈ b) :=
    disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨b, hbL3, hvb⟩ := (mem_filter.mp h2).2
      have hpos : 1 ≤ ctx.d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
      have h0 : ctx.d3 v = 0 := (mem_filter.mp h1).2
      omega
  have hc := card_le_univ ((Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0) ∪
      (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ ctx.L3, v ∈ b))
  rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hc
  have := ctx.hW12; omega

lemma hforbid1_card_le (ctx : H4Ctx) (v : Fin 13) :
    (ctx.forbid1 v).card ≤ ctx.uCnt v + (if ctx.need v ≤ 2 ∧ ctx.w 0 = 7 then 1 else 0) := by
  dsimp only [forbid1]
  split_ifs with h
  · exact (card_insert_le _ _).trans (by simp [uCnt, forbid0])
  · simp [uCnt, forbid0]

lemma hneed_add_forbid1_ge6 (ctx : H4Ctx) (v : Fin 13) (hpos : 1 ≤ ctx.need v)
    (hge : 6 ≤ ctx.need v + (ctx.forbid1 v).card) : ctx.d3 v = 0 := by
  have hu := ctx.hd3_eq_uCnt v
  have hf := ctx.hforbid1_card_le v
  have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
  dsimp only [need, d2, base] at hpos hge hf
  by_cases hvs : v = ctx.s0
  · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
      simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hge hf <;>
      split_ifs at hf <;> omega
  · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
      simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hge hf <;>
      split_ifs at hf <;> omega

lemma hneed_add_forbid1_ge5 (ctx : H4Ctx) (v : Fin 13) (hpos : 1 ≤ ctx.need v)
    (hge : 5 ≤ ctx.need v + (ctx.forbid1 v).card) :
    v ∉ ctx.bstar ∧ v ∉ ctx.bother ∧
      ((ctx.uCnt v = 0 ∧ ctx.need v = 6) ∨
       (ctx.uCnt v = 1 ∧ ctx.need v = 4) ∨
       (ctx.uCnt v = 2 ∧ ctx.need v = 2 ∧ ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ ctx.forbid0 v)) := by
  have hu := ctx.hd3_eq_uCnt v
  have hf := ctx.hforbid1_card_le v
  have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
  have h1 : v ∉ ctx.bstar ∧ v ∉ ctx.bother := by
    dsimp only [need, d2, base] at hpos hge hf
    constructor
    · intro hbs
      by_cases hvs : v = ctx.s0
      · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
          simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hge hf <;>
          split_ifs at hf <;> omega
      · by_cases hbo : v ∈ ctx.bother <;>
          simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hge hf <;>
          split_ifs at hf <;> omega
    · intro hbo
      have hu1 : 1 ≤ ctx.uCnt v :=
        card_pos.mpr ⟨ctx.c_bo, mem_filter.mpr ⟨mem_univ _, ctx.hbo_sub hbo⟩⟩
      by_cases hvs : v = ctx.s0
      · subst hvs
        simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hge hf
        split_ifs at hf <;> omega
      · by_cases hbs : v ∈ ctx.bstar <;>
          simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hge hf <;>
          split_ifs at hf <;> omega
  refine ⟨h1.1, h1.2, ?_⟩
  have hneq : ctx.need v = 6 - 2 * ctx.uCnt v := by
    dsimp only [need, d2, base]
    simp only [h1.1, h1.2, false_and, ↓reduceIte] at hu ⊢; omega
  have hu_le2 : ctx.uCnt v ≤ 2 := by omega
  rcases (show ctx.uCnt v = 0 ∨ ctx.uCnt v = 1 ∨ ctx.uCnt v = 2 by omega) with h0 | h1u | h2u
  · exact Or.inl ⟨h0, by omega⟩
  · exact Or.inr (Or.inl ⟨h1u, by omega⟩)
  · right; right
    have hn2 : ctx.need v = 2 := by omega
    have hw0 : ctx.w 0 = 7 := by
      by_contra hne
      have hcard : (ctx.forbid1 v).card = 2 := by
        dsimp only [forbid1]; rw [if_neg (fun h => hne h.2)]; exact h2u
      omega
    have h0not : (0 : Fin 6) ∉ ctx.forbid0 v := by
      intro h0in
      have hcard : (ctx.forbid1 v).card = 2 := by
        dsimp only [forbid1]; rw [if_pos ⟨by omega, hw0⟩, insert_eq_of_mem h0in]; exact h2u
      omega
    exact ⟨h2u, hn2, hw0, h0not⟩

lemma hL_ge_load_of_cut_small (ctx : H4Ctx) (opt : H4Opt ctx)
    (R : Finset (Fin 6))
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c c' : Fin 6} (hcR : c ∈ R) (hc'notR : c' ∉ R) (hc'sm : c' ∈ ctx.small) :
    ctx.load c ≤ ctx.Lval c' := by
  have hsub : ctx.A c ⊆ ctx.A c' ∪ ctx.U c' := fun v hv => by
    rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR hcR hc'notR hc'sm v (mem_filter.mp hv).2 with hS | hU
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
    · exact mem_union_right _ hU
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (ctx.hdisj_A_U opt c')] at hc
  exact hc

lemma hload_ge_sub_kbo_of_cut_bo (ctx : H4Ctx) (opt : H4Opt ctx)
    (R : Finset (Fin 6))
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c c' : Fin 6} (hcR : c ∈ R) (hc'notR : c' ∉ R) (hw4 : ctx.w c' = 4) :
    ctx.load c ≤ ctx.load c' + ctx.k_bo := by
  have hcbo : c' = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other c' hne with h | h <;> change ctx.w c' = _ at h <;> omega
  have hUbo : ctx.U c' = ctx.bother := hcbo ▸ ctx.hbo_eq_U (hcbo ▸ hw4)
  have hsub : ctx.A c ⊆ ctx.A c' ∪ (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) := fun v hv => by
    rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR hcR hc'notR (by rw [hsmall_iff]; omega)
        v (mem_filter.mp hv).2 with hS | hU
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
    · apply mem_union_right; rw [hUbo] at hU
      have hpos := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2
      have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
      refine mem_filter.mpr ⟨hU, ?_⟩
      dsimp only [need, d2, base] at hpos
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hU, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hpos; omega
      · by_cases hbs : v ∈ ctx.bstar <;>
          simp only [hbs, hU, hvs, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte] at hpos <;> omega
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma hsum_L_le45 (ctx : H4Ctx) (opt : H4Opt ctx) :
    ∑ c : Fin 6, ctx.Lval c ≤ 45 := by
  have h := ctx.hsum_L opt.hS_card
  have := ctx.hn3_lo; split_ifs at h <;> omega

lemma hsum_L_le44_of_need_bstar (ctx : H4Ctx) (opt : H4Opt ctx)
    (v : Fin 13) (hv : v ∈ ctx.bstar) (hd : ctx.d3 v ≤ 2) :
    ∑ c : Fin 6, ctx.Lval c + ctx.k_bo ≤ 65 - 3 * ctx.n3 := by
  have hs0_le2 : ctx.d3 ctx.s0 ≤ 2 := by
    have hmax := ctx.hs0_max v hv
    by_contra hgt; have hd3 : ctx.d3 ctx.s0 = 3 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
    change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
      12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
    rw [if_pos hv, if_pos ctx.hs0_mem, hd3] at hmax
    by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;>
      simp only [h1, h2, ↓reduceIte] at hmax <;> omega
  have h := ctx.hsum_L opt.hS_card
  rw [if_neg (by omega)] at h; omega

/-- Complete staircase proof for Case 1: `w (ord idx) = 7` (hence `idx = 0`, `ord 0 = 0`). -/
lemma hstair_w7 (ctx : H4Ctx) (opt : H4Opt ctx) (idx : Fin 6) (hw7 : ctx.w (ctx.ord idx) = 7) :
    ∀ b : ℕ, ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  have hcbo : ctx.ord idx = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other _ hne with h | h <;> change ctx.w _ = _ at h <;> omega
  have hord0 : ctx.ord idx = 0 := by
    by_contra hne
    have h1 : ctx.w (ctx.ord idx) ≤ ctx.w 0 := ctx.hw_anti 0 (ctx.ord idx) (Fin.zero_le _)
    have h2 : ctx.w 0 ≤ 7 := by rcases ctx.hw_cases 0 with h | h | h | h <;> omega
    have h07 : ctx.w 0 = 7 := by omega
    have h0bo : (0 : Fin 6) = ctx.c_bo := by
      by_contra hc; rcases ctx.hw_other 0 hc with h | h <;> change ctx.w 0 = _ at h <;> omega
    exact hne (hcbo.trans h0bo.symm)
  have hidx0 : idx = 0 := by
    by_contra hne
    have h1 := ctx.hord_w_anti (Fin.zero_le idx)
    have h2 : ctx.w (ctx.ord 0) ≤ 7 := by rcases ctx.hw_cases (ctx.ord 0) with h | h | h | h <;> omega
    have h07 : ctx.w (ctx.ord 0) = 7 := by omega
    have h0bo : ctx.ord 0 = ctx.c_bo := by
      by_contra hc; rcases ctx.hw_other _ hc with h | h <;> change ctx.w _ = _ at h <;> omega
    exact hne (ctx.ord.injective (hcbo.trans h0bo.symm))
  have hw0_7 : ctx.w 0 = 7 := hord0 ▸ hw7
  have hbo_sub0 : ctx.bother ⊆ ctx.U 0 := (hcbo.symm.trans hord0) ▸ ctx.hbo_sub
  -- Every v ∈ A 0 has need ≥ 3, v ∉ bother, fut = need - 1, forbid v = forbid0 v, score ≥ 2.
  have hA0_props : ∀ v ∈ ctx.A 0, 3 ≤ ctx.need v ∧ v ∉ ctx.bother ∧
      ctx.forbid v = ctx.forbid0 v ∧ ctx.uCnt v ≤ 1 ∧ 2 ≤ ctx.score idx v ∧
      (ctx.score idx v = 2 → v ∈ ctx.bstar ∧ ctx.uCnt v = 0 ∧ ctx.forbid v = ∅) := by
    intro v hvA
    have hvS : (0 : Fin 6) ∈ ctx.S v := (mem_filter.mp hvA).2
    have hvnotU0 : v ∉ ctx.U 0 := ctx.hnot_U_of_mem_S opt hvS
    have hnotbo : v ∉ ctx.bother := fun h => hvnotU0 (hbo_sub0 h)
    have hpos := ctx.hneed_pos_of_mem_S opt hvS
    have hbig0 : (0 : Fin 6) ∈ ctx.big := by rw [hbig_iff]; omega
    have hfeq1 : ctx.forbid v = ctx.forbid1 v := ctx.hforbid_of_big_mem_S opt hvS hbig0
    have hneed3 : 3 ≤ ctx.need v := by
      by_contra hlt; push Not at hlt
      have h0f : (0 : Fin 6) ∈ ctx.forbid v := by
        rw [hfeq1]; dsimp only [forbid1]; rw [if_pos ⟨by omega, hw0_7⟩]; exact mem_insert_self _ _
      exact disjoint_left.mp (opt.hS_disj v) hvS h0f
    have hfeq0 : ctx.forbid v = ctx.forbid0 v := by
      rw [hfeq1]; dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
    have hu_le1 : ctx.uCnt v ≤ 1 := by
      have hu := ctx.hd3_eq_uCnt v
      dsimp only [need, d2, base] at hneed3
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hnotbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hneed3; omega
      · by_cases hbs : v ∈ ctx.bstar <;>
          simp only [hbs, hnotbo, hvs, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte] at hu hneed3 <;> omega
    have hfut_eq : ctx.fut idx v = ctx.need v - 1 := by
      rw [hidx0]
      have hbij : ctx.fut 0 v = ((ctx.S v).erase (ctx.ord 0)).card := by
        refine card_bij (fun j _ => ctx.ord j)
          (fun j hj => mem_erase.mpr ⟨fun h => (ne_of_gt (mem_filter.mp hj).2.1) (ctx.ord.injective h),
            (mem_filter.mp hj).2.2⟩)
          (fun j1 _ j2 _ h => ctx.ord.injective h)
          (fun c hc => ⟨ctx.ord.symm c, mem_filter.mpr ⟨mem_univ _,
            Fin.pos_of_ne_zero (fun h => (mem_erase.mp hc).1 (by rw [← ctx.ord.apply_symm_apply c, h])),
            by simpa using (mem_erase.mp hc).2⟩, ctx.ord.apply_symm_apply c⟩)
      rw [hbij, card_erase_of_mem (by rw [← hidx0, hord0]; exact hvS), opt.hS_card v]
    have hsc2 : 2 ≤ ctx.score idx v := by
      dsimp only [score]; rw [hw7, hfut_eq]
      by_cases hvb : v ∈ ctx.bstarNoS0
      · have hvb' := mem_erase.mp hvb
        have hu := ctx.hd3_eq_uCnt v; rw [if_pos hvb'.2] at hu
        have hneed4 : ctx.need v = 4 := by
          dsimp only [need, d2, base] at hneed3 ⊢
          simp only [hvb'.2, hvb'.1, hnotbo, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hneed3 ⊢; omega
        dsimp only [base]; rw [if_pos ⟨hvb'.2, hvb'.1⟩]; omega
      · have hbase6 : ctx.base v = 6 := by
          dsimp only [base]; rw [if_neg (fun h => hvb (mem_erase.mpr ⟨h.2, h.1⟩))]
        rw [hbase6]; omega
    refine ⟨hneed3, hnotbo, hfeq0, hu_le1, hsc2, fun hsc_eq2 => ?_⟩
    dsimp only [score] at hsc_eq2; rw [hw7, hfut_eq] at hsc_eq2
    have hu := ctx.hd3_eq_uCnt v
    by_cases hvs : v = ctx.s0
    · subst hvs
      have hu0 : ctx.uCnt ctx.s0 = 0 := by
        dsimp only [need, d2, base] at hneed3 hsc_eq2
        simp only [ctx.hs0_mem, hnotbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hneed3 hsc_eq2
        omega
      exact ⟨ctx.hs0_mem, hu0, by rw [hfeq0]; exact card_eq_zero.mp hu0⟩
    · by_cases hbs : v ∈ ctx.bstar
      · have hu0 : ctx.uCnt v = 0 := by
          dsimp only [need, d2, base] at hneed3 hsc_eq2
          simp only [hbs, hnotbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hneed3 hsc_eq2
          omega
        exact ⟨hbs, hu0, by rw [hfeq0]; exact card_eq_zero.mp hu0⟩
      · dsimp only [need, d2, base] at hneed3 hsc_eq2
        simp only [hbs, hnotbo, false_and, ↓reduceIte] at hu hneed3 hsc_eq2
        omega
  -- Prove load 0 ≤ 3!
  have hload0_le3 : ctx.load 0 ≤ 3 := by
    by_contra hgt; push Not at hgt
    obtain ⟨R, h0R, hR_L, _, _, hR_cut⟩ := opt.hcut_all 0
    have hL0 : 11 ≤ ctx.Lval 0 := by dsimp only [Lval]; omega
    have hR_ge10 : ∀ c ∈ R, 10 ≤ ctx.Lval c := fun c hc => by have := hR_L c hc; omega
    have hR_ne6 : R.card ≤ 5 := by
      by_contra h6
      have hReq : R = Finset.univ := eq_univ_of_card R (by have := card_le_univ R; rw [Fintype.card_fin] at this ⊢; omega)
      have hsum : 60 ≤ ∑ c : Fin 6, ctx.Lval c := by
        calc 60 = ∑ _c : Fin 6, 10 := by simp
          _ ≤ ∑ c : Fin 6, ctx.Lval c := sum_le_sum fun c _ => hR_ge10 c (hReq ▸ mem_univ c)
      have := ctx.hsum_L_le45 opt; omega
    have hA0_cut : ∀ v ∈ ctx.A 0, ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid0 v := fun v hv c' hc' => by
      have hp := hA0_props v hv
      have hnf : (0 : Fin 6) ∉ ctx.forced v := ctx.hnot_forced_of_big (by rw [hbig_iff]; omega) v
      rcases hR_cut 0 h0R v (mem_filter.mp hv).2 hnf c' hc' with hS | hF
      · exact Or.inl hS
      · exact Or.inr (hp.2.2.1 ▸ hF)
    -- For every v ∈ A 0: |(univ \ R) ∩ S v| ≥ (6 - |R|) - uCnt v ≥ 5 - |R|!
    have hR_ge2 : 2 ≤ R.card := by
      by_contra h1
      have hR1 : R.card = 1 := by have := card_pos.mpr ⟨0, h0R⟩; omega
      have hReq : R = {0} := by
        obtain ⟨x, hx⟩ := card_eq_one.mp hR1
        have : (0 : Fin 6) = x := mem_singleton.mp (hx ▸ h0R)
        rw [hx, ← this]
      have hsub : ctx.A 0 ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := fun v hv => by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hp := hA0_props v hv
        have hcov : Finset.univ.erase (0 : Fin 6) ⊆ (ctx.S v).erase 0 ∪ ctx.forbid0 v := fun c' hc' => by
          have hc'notR : c' ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hc').1
          rcases hA0_cut v hv c' hc'notR with hS | hF
          · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc').1, hS⟩)
          · exact mem_union_right _ hF
        have hc := (card_le_card hcov).trans (card_union_le _ _)
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
            card_erase_of_mem (mem_filter.mp hv).2, opt.hS_card v] at hc
        have hf1 : (ctx.forbid1 v).card = (ctx.forbid0 v).card := by
          dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
        exact ctx.hneed_add_forbid1_ge6 v (by omega) (by rw [hf1]; omega)
      have := (card_le_card hsub).trans ctx.hd3_eq0_le1
      change ctx.load 0 ≤ 1 at this; omega
    have hsum_R : 1 + 10 * R.card ≤ ∑ c ∈ R, ctx.Lval c := by
      rw [← add_sum_erase R ctx.Lval h0R]
      have hrest : 10 * (R.card - 1) ≤ ∑ c ∈ R.erase 0, ctx.Lval c := by
        calc 10 * (R.card - 1) = ∑ _c ∈ R.erase 0, 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
          _ ≤ ∑ c ∈ R.erase 0, ctx.Lval c := sum_le_sum fun c hc => hR_ge10 c (mem_erase.mp hc).2
      omega
    have hsum_w_out : 3 * (6 - R.card) ≤ ∑ c ∈ Finset.univ \ R, ctx.w c := by
      have hcard_out : (Finset.univ \ R).card = 6 - R.card := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
      calc 3 * (6 - R.card) = ∑ _c ∈ Finset.univ \ R, 3 := by rw [sum_const, smul_eq_mul, hcard_out, mul_comm]
        _ ≤ ∑ c ∈ Finset.univ \ R, ctx.w c := sum_le_sum fun c _ => by
            rcases ctx.hw_cases c with h | h | h | h <;> omega
    have hsum_load_out : ctx.load 0 * (5 - R.card) ≤ ∑ c ∈ Finset.univ \ R, ctx.load c := by
      have h1 : ∑ c ∈ Finset.univ \ R, ctx.load c =
          ∑ v : Fin 13, ((Finset.univ \ R) ∩ ctx.S v).card := by
        calc ∑ c ∈ Finset.univ \ R, ctx.load c
            = ∑ c ∈ Finset.univ \ R, ∑ v : Fin 13, if c ∈ ctx.S v then 1 else 0 :=
              sum_congr rfl fun c _ => by rw [load, card_filter]
          _ = ∑ v : Fin 13, ∑ c ∈ Finset.univ \ R, if c ∈ ctx.S v then 1 else 0 := sum_comm
          _ = ∑ v : Fin 13, ((Finset.univ \ R) ∩ ctx.S v).card := sum_congr rfl fun v _ => by
              rw [← card_filter]; rfl
      rw [h1]
      have h2 : ∑ v ∈ ctx.A 0, (5 - R.card) ≤ ∑ v ∈ ctx.A 0, ((Finset.univ \ R) ∩ ctx.S v).card := by
        refine sum_le_sum fun v hv => ?_
        have hp := hA0_props v hv
        have hcov : Finset.univ \ R ⊆ ((Finset.univ \ R) ∩ ctx.S v) ∪ ctx.forbid0 v := fun c' hc' => by
          rcases hA0_cut v hv c' (mem_sdiff.mp hc').2 with hS | hF
          · exact mem_union_left _ (mem_inter.mpr ⟨hc', hS⟩)
          · exact mem_union_right _ hF
        have hc := (card_le_card hcov).trans (card_union_le _ _)
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin] at hc
        change 6 - R.card ≤ _ + ctx.uCnt v at hc; omega
      have h3 : ∑ v ∈ ctx.A 0, ((Finset.univ \ R) ∩ ctx.S v).card ≤
          ∑ v : Fin 13, ((Finset.univ \ R) ∩ ctx.S v).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [sum_const, smul_eq_mul] at h2
      exact h2.trans h3
    have hsplit : ∑ c : Fin 6, ctx.Lval c = (∑ c ∈ R, ctx.Lval c) +
        (∑ c ∈ Finset.univ \ R, ctx.load c) + (∑ c ∈ Finset.univ \ R, ctx.w c) := by
      rw [add_assoc, ← sum_add_distrib, ← sum_sdiff (subset_univ R), add_comm]; rfl
    have hsum_le45 := ctx.hsum_L_le45 opt
    -- If |R| ≥ 3, 1 + 10*|R| + 4*(5-|R|) + 3*(6-|R|) ≥ 47 > 45!
    have hR2 : R.card = 2 := by
      have hmul : 4 * (5 - R.card) ≤ ctx.load 0 * (5 - R.card) := Nat.mul_le_mul_right _ hgt
      omega
    -- Now |R| = 2! Equality forces ∑ L = 45, load 0 = 4, L c1 = 10, d3 s0 = 3, k_bo = 0, ∑_{out} w = 12!
    have hL45 : ∑ c : Fin 6, ctx.Lval c = 45 := by
      have hmul : 4 * 3 ≤ ctx.load 0 * (5 - R.card) := by rw [hR2]; exact Nat.mul_le_mul_right 3 hgt
      omega
    have hload0_4 : ctx.load 0 = 4 := by
      have hmul : ctx.load 0 * 3 ≤ 12 := by rw [hR2] at hsum_load_out; omega
      omega
    have hd3s0 : ctx.d3 ctx.s0 = 3 := by
      have h := ctx.hsum_L opt.hS_card; have := ctx.hn3_lo
      by_contra hne; rw [if_neg hne] at h; omega
    have hkbo0 : ctx.k_bo = 0 := by
      have h := ctx.hsum_L opt.hS_card; have := ctx.hn3_lo; rw [if_pos hd3s0] at h; omega
    -- Every v ∈ bstar ∪ bother has need v = 0!
    have hbb_need0 : ∀ v ∈ ctx.bstar ∪ ctx.bother, ctx.need v = 0 := by
      intro v hv
      rcases mem_union.mp hv with hbs | hbo
      · have hmax := ctx.hs0_max v hbs
        change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
          12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
        rw [if_pos hbs, if_pos ctx.hs0_mem, hd3s0] at hmax
        have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
        dsimp only [need, d2, base]
        by_cases hvs : v = ctx.s0 <;> by_cases hbo' : v ∈ ctx.bother <;> by_cases hsbo : ctx.s0 ∈ ctx.bother <;>
          simp only [hbs, hvs, hbo', hsbo, ne_eq, not_true_eq_false, not_false_eq_true,
            and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
      · have hd3v : ctx.d3 v = 3 := by
          have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
          by_contra hne
          have hpos : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨hbo, by omega⟩⟩
          omega
        dsimp only [need, d2, base]
        by_cases hbs : v ∈ ctx.bstar <;> by_cases hvs : v = ctx.s0 <;>
          simp only [hbs, hbo, hvs, hd3v, ne_eq, not_true_eq_false, not_false_eq_true,
            and_true, and_false, false_and, ↓reduceIte] <;> omega
    -- Let c1 ∈ R \ {0}: L c1 = 10, w c1 ≤ 6, so load c1 ≥ 4!
    have hR_er : (R.erase 0).card = 1 := by rw [card_erase_of_mem h0R, hR2]
    obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hR_er
    have hc1_mem : c1 ∈ R.erase 0 := hc1_eq ▸ mem_singleton_self c1
    have hc1_ne0 : c1 ≠ 0 := (mem_erase.mp hc1_mem).1
    have hc1R : c1 ∈ R := (mem_erase.mp hc1_mem).2
    have hwc1_le6 : ctx.w c1 ≤ 6 := by
      have hne_bo : c1 ≠ ctx.c_bo := fun h => hc1_ne0 (h.trans (by
        by_contra hc; rcases ctx.hw_other 0 (Ne.symm hc) with h | h <;> change ctx.w 0 = _ at h <;> omega))
      rcases ctx.hw_other c1 hne_bo with h | h <;> change ctx.w c1 = _ at h <;> omega
    have hload1_ge4 : 4 ≤ ctx.load c1 := by have := hR_ge10 c1 hc1R; dsimp only [Lval] at this; omega
    -- A c1 ⊆ Fin 13 \ (bstar ∪ bother), and at most 1 vertex of A 0 is in A c1 (the d3=0 vertex)!
    have hA1_sub : ctx.A c1 ⊆ ((Finset.univ \ (ctx.bstar ∪ ctx.bother)) \ ctx.A 0) ∪
        (Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0) := by
      intro v hv
      have hpos := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2
      have hnotbb : v ∉ ctx.bstar ∪ ctx.bother := fun h => by have := hbb_need0 v h; omega
      by_cases hvA0 : v ∈ ctx.A 0
      · apply mem_union_right; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hp := hA0_props v hvA0
        have hcov : Finset.univ \ R ⊆ ((Finset.univ \ R) ∩ ctx.S v) ∪ ctx.forbid0 v := fun c' hc' => by
          rcases hA0_cut v hvA0 c' (mem_sdiff.mp hc').2 with hS | hF
          · exact mem_union_left _ (mem_inter.mpr ⟨hc', hS⟩)
          · exact mem_union_right _ hF
        have hc := (card_le_card hcov).trans (card_union_le _ _)
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2] at hc
        have hdisj_01 : Disjoint ({0, c1} : Finset (Fin 6)) ((Finset.univ \ R) ∩ ctx.S v) :=
          disjoint_left.mpr fun x hx1 hx2 => by
            have hxR : x ∈ R := by
              rcases mem_insert.mp hx1 with rfl | h1
              · exact h0R
              · rw [mem_singleton.mp h1]; exact hc1R
            exact (mem_sdiff.mp (mem_inter.mp hx2).1).2 hxR
        have hsubS : ({0, c1} : Finset (Fin 6)) ∪ ((Finset.univ \ R) ∩ ctx.S v) ⊆ ctx.S v :=
          union_subset (insert_subset (mem_filter.mp hvA0).2 (singleton_subset_iff.mpr (mem_filter.mp hv).2))
            inter_subset_right
        have hSc := card_le_card hsubS
        rw [card_union_of_disjoint hdisj_01, card_pair hc1_ne0.symm, opt.hS_card v] at hSc
        have hf1 : (ctx.forbid1 v).card = (ctx.forbid0 v).card := by
          dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
        exact ctx.hneed_add_forbid1_ge6 v (by omega) (by rw [hf1]; omega)
      · apply mem_union_left; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hnotbb⟩, hvA0⟩
    have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
      have h1 := card_union_add_card_inter ctx.bstar ctx.bother
      have h2 := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
      have := ctx.hbstar4; have := ctx.hbother4; omega
    have hA0_sub : ctx.A 0 ⊆ Finset.univ \ (ctx.bstar ∪ ctx.bother) := fun v hv =>
      mem_sdiff.mpr ⟨mem_univ v, fun h => by have := hbb_need0 v h; have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2; omega⟩
    have hcard_rem : ((Finset.univ \ (ctx.bstar ∪ ctx.bother)) \ ctx.A 0).card ≤ 2 := by
      rw [card_sdiff_of_subset hA0_sub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      change 13 - (ctx.bstar ∪ ctx.bother).card - ctx.load 0 ≤ 2; omega
    have hle3 := (card_le_card hA1_sub).trans ((card_union_le _ _).trans (Nat.add_le_add hcard_rem ctx.hd3_eq0_le1))
    change ctx.load c1 ≤ 3 at hle3; omega
  -- Now prove #{v ∈ A 0 | score ≤ 2} ≤ 2!
  have hsc2_le2 : ((ctx.A 0).filter fun v : Fin 13 => ctx.score idx v ≤ 2).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    let B2 := (ctx.A 0).filter fun v : Fin 13 => ctx.score idx v ≤ 2
    have hB2_ge3 : 3 ≤ B2.card := by dsimp only [B2]; omega
    have hload0_3 : ctx.load 0 = 3 := by
      have h1 : B2.card ≤ ctx.load 0 := card_filter_le _ _
      omega
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < B2.card)
    have hv0_p := hA0_props v0 (mem_filter.mp hv0).1
    have hv0_sc2 : ctx.score idx v0 = 2 := by have := (mem_filter.mp hv0).2; omega
    have hv0_bs := (hv0_p.2.2.2.2.2 hv0_sc2).1
    have hv0_u0 := (hv0_p.2.2.2.2.2 hv0_sc2).2.1
    have hsum_le44 : ∑ c : Fin 6, ctx.Lval c ≤ 44 := by
      have hd1 : ctx.d3 v0 ≤ 2 := by have := ctx.hd3_eq_uCnt v0; rw [if_pos hv0_bs, hv0_u0] at this; omega
      have h := ctx.hsum_L_le44_of_need_bstar opt v0 hv0_bs hd1
      have := ctx.hn3_lo; omega
    obtain ⟨R, h0R, hR_L, _, _, hR_cut⟩ := opt.hcut_all 0
    have hL0 : ctx.Lval 0 = 10 := by dsimp only [Lval]; omega
    have hR_ge9 : ∀ c ∈ R, 9 ≤ ctx.Lval c := fun c hc => by have := hR_L c hc; omega
    -- Every v ∈ B2 has forbid v = ∅ and 0 ∉ forced v, so Finset.univ \ R ⊆ S v!
    have hB2_out : ∀ v ∈ B2, Finset.univ \ R ⊆ ctx.S v := fun v hv c' hc' => by
      have hp := hA0_props v (mem_filter.mp hv).1
      have hsc : ctx.score idx v = 2 := by have := (mem_filter.mp hv).2; omega
      have hf0 : ctx.forbid v = ∅ := (hp.2.2.2.2.2 hsc).2.2
      have hnf : (0 : Fin 6) ∉ ctx.forced v := ctx.hnot_forced_of_big (by rw [hbig_iff]; omega) v
      rcases hR_cut 0 h0R v (mem_filter.mp (mem_filter.mp hv).1).2 hnf c' (mem_sdiff.mp hc').2 with hS | hF
      · exact hS
      · rw [hf0] at hF; exact absurd hF (notMem_empty _)
    -- Thus for EVERY c' ∉ R: B2 ⊆ A c', so load c' ≥ 3, hence Lval c' ≥ 6!
    have hout_ge6 : ∀ c' ∈ Finset.univ \ R, 6 ≤ ctx.Lval c' := fun c' hc' => by
      have hsub : B2 ⊆ ctx.A c' := fun v hv => mem_filter.mpr ⟨mem_univ v, hB2_out v hv hc'⟩
      have hld : 3 ≤ ctx.load c' := hB2_ge3.trans (card_le_card hsub)
      have hw : 3 ≤ ctx.w c' := by rcases ctx.hw_cases c' with h | h | h | h <;> omega
      dsimp only [Lval]; omega
    -- Also for v0 ∈ B2: 0 ∈ S v0, Finset.univ \ R ⊆ S v0, and need v0 ≤ 4, so |univ \ R| ≤ 3, hence |R| ≥ 3!
    have hR_ge3 : 3 ≤ R.card := by
      have hsub : insert (0 : Fin 6) (Finset.univ \ R) ⊆ ctx.S v0 :=
        insert_subset (mem_filter.mp (mem_filter.mp hv0).1).2 (hB2_out v0 hv0)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 h0R),
          card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, opt.hS_card v0] at hc
      have hneed_le4 : ctx.need v0 ≤ 4 := by
        dsimp only [need, d2, base]; rw [if_pos hv0_bs]
        have hd1 : ctx.d3 v0 = 1 := by have := ctx.hd3_eq_uCnt v0; rw [if_pos hv0_bs, hv0_u0] at this; exact this
        rw [hd1]; split_ifs <;> omega
      omega
    have hsplit : ∑ c : Fin 6, ctx.Lval c = (∑ c ∈ R, ctx.Lval c) + ∑ c ∈ Finset.univ \ R, ctx.Lval c := by
      rw [← sum_sdiff (subset_univ R), add_comm]
    have hsR : 1 + 9 * R.card ≤ ∑ c ∈ R, ctx.Lval c := by
      rw [← add_sum_erase R ctx.Lval h0R]
      have hrest : 9 * (R.card - 1) ≤ ∑ c ∈ R.erase 0, ctx.Lval c := by
        calc 9 * (R.card - 1) = ∑ _c ∈ R.erase 0, 9 := by rw [sum_const, smul_eq_mul, card_erase_of_mem h0R, mul_comm]
          _ ≤ ∑ c ∈ R.erase 0, ctx.Lval c := sum_le_sum fun c hc => hR_ge9 c (mem_erase.mp hc).2
      omega
    have hsOut : 6 * (6 - R.card) ≤ ∑ c ∈ Finset.univ \ R, ctx.Lval c := by
      have hcard_out : (Finset.univ \ R).card = 6 - R.card := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
      calc 6 * (6 - R.card) = ∑ _c ∈ Finset.univ \ R, 6 := by rw [sum_const, smul_eq_mul, hcard_out, mul_comm]
        _ ≤ ∑ c ∈ Finset.univ \ R, ctx.Lval c := sum_le_sum fun c hc => hout_ge6 c hc
    have hR_le6 : R.card ≤ 6 := (card_le_univ R).trans (by simp)
    omega
  -- Combine all b : ℕ!
  intro b
  rw [hord0]
  by_cases hb1 : b ≤ 1
  · have hemp : ((ctx.A 0).filter fun v : Fin 13 => ctx.score idx v ≤ b) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have h1 := (hA0_props v (mem_filter.mp hv).1).2.2.2.2.1
      have h2 := (mem_filter.mp hv).2; omega
    rw [hemp, card_empty]; omega
  · by_cases hb2 : b = 2
    · subst hb2; exact hsc2_le2
    · exact (card_filter_le _ _).trans (by change ctx.load 0 ≤ b; omega)

end H4Ctx

end E19H42TwoFoursH4Ctx

namespace E19H42TwoFoursH4Ctx

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main
open scoped Classical

namespace H4Ctx

lemma hneed_le2_all_of_not_bstarNoS0 (ctx : H4Ctx)
    (h : ∀ v : Fin 13, v ∉ ctx.bstarNoS0 → ctx.need v ≤ 2) :
    ∀ v : Fin 13, ctx.need v ≤ 2 := by
  intro v
  by_cases hvb : v ∈ ctx.bstarNoS0
  · have hvb' := mem_erase.mp hvb
    have hs0_not : ctx.s0 ∉ ctx.bstarNoS0 := fun hm => (mem_erase.mp hm).1 rfl
    have hs0_le2 : ctx.need ctx.s0 ≤ 2 := h ctx.s0 hs0_not
    have hmax := ctx.hs0_max v hvb'.2
    have hd_v : 1 ≤ ctx.d3 v ∧ ctx.d3 v ≤ 3 := by
      have h1 := ctx.hd3_eq_uCnt v; rw [if_pos hvb'.2] at h1
      have h2 := ctx.hdeg v; change ctx.d3 v ≤ 3 at h2; omega
    have hd_s : 1 ≤ ctx.d3 ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 3 := by
      have h1 := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at h1
      have h2 := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at h2; omega
    have hds_bo : ctx.s0 ∈ ctx.bother → 2 ≤ ctx.d3 ctx.s0 := fun hbo => by
      have hsub : ({ctx.bstar, ctx.bother} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => ctx.s0 ∈ b :=
        insert_subset (mem_filter.mpr ⟨ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by have := ctx.hbstar4; omega⟩, ctx.hs0_mem⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbotherL, by have := ctx.hbother4; omega⟩, hbo⟩))
      have hc := card_le_card hsub; rw [card_pair ctx.hbbne] at hc; exact hc
    change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
      12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
    dsimp only [need, d2, base] at hs0_le2 ⊢
    by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother
    · have := hds_bo h2; simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
    · simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
    · have := hds_bo h2; simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
    · simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
  · exact h v hvb

lemma hsum_load_le_of_need_le2 (ctx : H4Ctx) (opt : H4Opt ctx)
    (h : ∀ v : Fin 13, ctx.need v ≤ 2) :
    ∑ c : Fin 6, ctx.load c ≤ 18 + 2 * ctx.k_bo := by
  rw [ctx.hsum_load_eq_sum_need opt.hS_card]
  let B3 := ctx.bother.filter fun v : Fin 13 => ctx.d3 v = 3
  have hB3_card : B3.card = 4 - ctx.k_bo := by
    have hdisj : Disjoint B3 (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : B3 ∪ (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) = ctx.bother := by
      ext v; simp only [B3, mem_union, mem_filter]
      have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb; by_cases h3 : ctx.d3 v = 3; exact Or.inl ⟨hb, h3⟩; exact Or.inr ⟨hb, by omega⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, ctx.hbother4] at hc
    change B3.card + ctx.k_bo = 4 at hc; omega
  have hB3_zero : ∀ v ∈ B3, ctx.need v = 0 := fun v hv => by
    have hbo := (mem_filter.mp hv).1; have hd3 := (mem_filter.mp hv).2
    dsimp only [need, d2, base]
    by_cases hvs : v = ctx.s0
    · subst hvs; simp only [ctx.hs0_mem, hbo, hd3, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    · by_cases hbs : v ∈ ctx.bstar <;>
        simp only [hbs, hbo, hvs, hd3, ne_eq, not_false_eq_true, and_true, ↓reduceIte] <;> omega
  have hsp : ∑ v : Fin 13, ctx.need v = (∑ v ∈ B3, ctx.need v) + ∑ v ∈ Finset.univ \ B3, ctx.need v := by
    rw [← sum_sdiff (subset_univ B3), add_comm]
  have h0 : ∑ v ∈ B3, ctx.need v = 0 := sum_eq_zero hB3_zero
  have hrest : ∑ v ∈ Finset.univ \ B3, ctx.need v ≤ 2 * (13 - B3.card) := by
    calc ∑ v ∈ Finset.univ \ B3, ctx.need v
        ≤ ∑ _v ∈ Finset.univ \ B3, 2 := sum_le_sum fun v _ => h v
      _ = 2 * (Finset.univ \ B3).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 2 * (13 - B3.card) := by rw [card_sdiff_of_subset (subset_univ B3), card_univ, Fintype.card_fin]
  have hkbo_le4 : ctx.k_bo ≤ 4 := (card_filter_le _ _).trans (le_of_eq ctx.hbother4)
  omega

lemma hsum_load_le_of_two_zero_out (ctx : H4Ctx) (opt : H4Opt ctx)
    (R : Finset (Fin 6)) (hR2 : 2 ≤ R.card)
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c1 c2 : Fin 6} (hc1 : c1 ∉ R) (hc2 : c2 ∉ R) (hne : c1 ≠ c2)
    (hl1 : ctx.load c1 = 0) (hl2 : ctx.load c2 = 0) :
    ∑ c : Fin 6, ctx.load c ≤ 18 + 2 * ctx.k_bo := by
  apply ctx.hsum_load_le_of_need_le2 opt
  apply ctx.hneed_le2_all_of_not_bstarNoS0
  intro v hvnotb
  by_contra hgt; push Not at hgt
  have hnotS1 : c1 ∉ ctx.S v := fun h => by
    have hpos : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
  have hnotS2 : c2 ∉ ctx.S v := fun h => by
    have hpos : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
  have hdisjR : Disjoint (ctx.S v) R := by
    refine disjoint_left.mpr fun c hcS hcR => ?_
    have hnf := ctx.hnot_forced_of_not_bstarNoS0 hvnotb c
    have hf_eq : ctx.forbid v = ctx.forbid0 v := by
      rw [ctx.hforbid_of_not_bstarNoS0 hvnotb (by omega)]
      dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
    have hc1U : c1 ∈ ctx.forbid0 v := by
      rcases hR c hcR v hcS hnf c1 hc1 with hS | hF
      · exact absurd hS hnotS1
      · exact hf_eq ▸ hF
    have hc2U : c2 ∈ ctx.forbid0 v := by
      rcases hR c hcR v hcS hnf c2 hc2 with hS | hF
      · exact absurd hS hnotS2
      · exact hf_eq ▸ hF
    have hu2 : 2 ≤ ctx.uCnt v := by
      have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
        insert_subset hc1U (singleton_subset_iff.mpr hc2U)
      have hc := card_le_card hsub; rw [card_pair hne] at hc; exact hc
    have hu := ctx.hd3_eq_uCnt v
    dsimp only [need, d2, base] at hgt
    by_cases hvs : v = ctx.s0
    · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
        simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hgt <;> omega
    · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
        simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hgt <;> omega
  have hsub : ctx.S v ⊆ (Finset.univ \ R) \ {c1, c2} := fun c hc =>
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisjR hc⟩, fun hm => by
      rcases mem_insert.mp hm with rfl | h2
      · exact hnotS1 hc
      · rw [mem_singleton.mp h2] at hc; exact hnotS2 hc⟩
  have hpair_sub : ({c1, c2} : Finset (Fin 6)) ⊆ Finset.univ \ R :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _, hc1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hc2⟩))
  have hc := card_le_card hsub
  rw [opt.hS_card v, card_sdiff_of_subset hpair_sub, card_sdiff_of_subset (subset_univ R),
      card_univ, Fintype.card_fin, card_pair hne] at hc
  omega

lemma hbb_need0_of_d3s0_3_kbo0 (ctx : H4Ctx) (hd3s0 : ctx.d3 ctx.s0 = 3) (hkbo0 : ctx.k_bo = 0) :
    (∀ v ∈ ctx.bstar ∪ ctx.bother, ctx.need v = 0) ∧ (∀ v : Fin 13, ctx.need v % 2 = 0) := by
  have hbb : ∀ v ∈ ctx.bstar ∪ ctx.bother, ctx.need v = 0 := by
    intro v hv
    rcases mem_union.mp hv with hbs | hbo
    · have hmax := ctx.hs0_max v hbs
      change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
        12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
      rw [if_pos hbs, if_pos ctx.hs0_mem, hd3s0] at hmax
      have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
      dsimp only [need, d2, base]
      by_cases hvs : v = ctx.s0 <;> by_cases hbo' : v ∈ ctx.bother <;> by_cases hsbo : ctx.s0 ∈ ctx.bother <;>
        simp only [hbs, hvs, hbo', hsbo, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
    · have hd3v : ctx.d3 v = 3 := by
        have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
        by_contra hne
        have hpos : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨hbo, by omega⟩⟩
        omega
      dsimp only [need, d2, base]
      by_cases hbs : v ∈ ctx.bstar <;> by_cases hvs : v = ctx.s0 <;>
        simp only [hbs, hbo, hvs, hd3v, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ↓reduceIte] <;> omega
  refine ⟨hbb, fun v => ?_⟩
  by_cases hmem : v ∈ ctx.bstar ∪ ctx.bother
  · rw [hbb v hmem]
  · have hnotbs : v ∉ ctx.bstar := fun h => hmem (mem_union_left _ h)
    have hnotbo : v ∉ ctx.bother := fun h => hmem (mem_union_right _ h)
    dsimp only [need, d2, base]
    simp only [hnotbs, hnotbo, false_and, ↓reduceIte]; omega

lemma hload_u3_le5_of_d3s0_3_kbo0 (ctx : H4Ctx) (opt : H4Opt ctx)
    (hd3s0 : ctx.d3 ctx.s0 = 3) (hkbo0 : ctx.k_bo = 0) {c : Fin 6} (hw3 : ctx.w c = 3) :
    ctx.load c ≤ 5 := by
  have hbb := (ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0).1
  have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
    have h1 := card_union_add_card_inter ctx.bstar ctx.bother
    have h2 := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
    have := ctx.hbstar4; have := ctx.hbother4; omega
  have hU_out : 1 ≤ (ctx.U c \ (ctx.bstar ∪ ctx.bother)).card := by
    have h1 : (ctx.U c ∩ (ctx.bstar ∪ ctx.bother)).card ≤ 2 := by
      have hsub : ctx.U c ∩ (ctx.bstar ∪ ctx.bother) ⊆ (ctx.bstar ∩ ctx.U c) ∪ (ctx.bother ∩ ctx.U c) := by
        intro v hv; obtain ⟨hvU, hvbb⟩ := mem_inter.mp hv
        rcases mem_union.mp hvbb with hbs | hbo
        · exact mem_union_left _ (mem_inter.mpr ⟨hbs, hvU⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hbo, hvU⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have hlin1 := ctx.hbstar_lin (by rw [hsmall_iff]; omega : c ∈ ctx.small)
      have hlin2 := ctx.hbother_lin hw3
      omega
    have hsp := card_sdiff_add_card_inter (ctx.U c) (ctx.bstar ∪ ctx.bother)
    change (ctx.U c).card = 3 at hw3; omega
  have hsub : ctx.A c ⊆ (Finset.univ \ (ctx.bstar ∪ ctx.bother)) \ (ctx.U c \ (ctx.bstar ∪ ctx.bother)) := by
    intro v hv
    have hpos := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2
    have hnotbb : v ∉ ctx.bstar ∪ ctx.bother := fun h => by have := hbb v h; omega
    have hnotU : v ∉ ctx.U c := ctx.hnot_U_of_mem_S opt (mem_filter.mp hv).2
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hnotbb⟩, fun h => hnotU (mem_sdiff.mp h).1⟩
  have hsub_u : ctx.U c \ (ctx.bstar ∪ ctx.bother) ⊆ Finset.univ \ (ctx.bstar ∪ ctx.bother) :=
    fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset hsub_u, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hc
  change ctx.load c ≤ _ at hc; omega

lemma hR_ge2_of_load_ge5 (ctx : H4Ctx) (opt : H4Opt ctx)
    {c_hi : Fin 6} (hl5 : 5 ≤ ctx.load c_hi)
    (R : Finset (Fin 6)) (hhiR : c_hi ∈ R)
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v) :
    2 ≤ R.card := by
  by_contra hlt
  have hR1 : R.card = 1 := by have := card_pos.mpr ⟨c_hi, hhiR⟩; omega
  have hReq : R = {c_hi} := by
    obtain ⟨x, hx⟩ := card_eq_one.mp hR1
    have : c_hi = x := mem_singleton.mp (hx ▸ hhiR); rw [hx, ← this]
  have hsub : ctx.A c_hi \ ctx.bstarNoS0 ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := by
    intro v hv
    obtain ⟨hvA, hvnb⟩ := mem_sdiff.mp hv
    have hvS : c_hi ∈ ctx.S v := (mem_filter.mp hvA).2
    have hpos := ctx.hneed_pos_of_mem_S opt hvS
    have hnf := ctx.hnot_forced_of_not_bstarNoS0 hvnb c_hi
    have hf_eq := ctx.hforbid_of_not_bstarNoS0 hvnb hpos
    have hcov : Finset.univ.erase c_hi ⊆ (ctx.S v).erase c_hi ∪ ctx.forbid1 v := fun c' hc' => by
      have hc'notR : c' ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hc').1
      rcases hR c_hi hhiR v hvS hnf c' hc'notR with hS | hF
      · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc').1, hS⟩)
      · exact mem_union_right _ (hf_eq ▸ hF)
    have hc := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_erase_of_mem hvS, opt.hS_card v] at hc
    exact mem_filter.mpr ⟨mem_univ v, ctx.hneed_add_forbid1_ge6 v hpos (by omega)⟩
  have hcard_nb : 2 ≤ (ctx.A c_hi \ ctx.bstarNoS0).card := by
    have h1 : (ctx.bstarNoS0).card = 3 := by dsimp only [bstarNoS0]; rw [card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
    have h2 := card_sdiff_add_card_inter (ctx.A c_hi) ctx.bstarNoS0
    have h3 : (ctx.A c_hi ∩ ctx.bstarNoS0).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq h1)
    change _ = ctx.load c_hi at h2; omega
  have hle1 := (card_le_card hsub).trans ctx.hd3_eq0_le1
  omega

lemma hR_ge2_of_big_load_ge2 (ctx : H4Ctx) (opt : H4Opt ctx)
    {c_hi : Fin 6} (hbig : c_hi ∈ ctx.big) (hl2 : 2 ≤ ctx.load c_hi)
    (R : Finset (Fin 6)) (hhiR : c_hi ∈ R)
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v) :
    2 ≤ R.card := by
  by_contra hlt
  have hR1 : R.card = 1 := by have := card_pos.mpr ⟨c_hi, hhiR⟩; omega
  have hReq : R = {c_hi} := by
    obtain ⟨x, hx⟩ := card_eq_one.mp hR1
    have : c_hi = x := mem_singleton.mp (hx ▸ hhiR); rw [hx, ← this]
  have hsub : ctx.A c_hi ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := by
    intro v hvA
    have hvS : c_hi ∈ ctx.S v := (mem_filter.mp hvA).2
    have hpos := ctx.hneed_pos_of_mem_S opt hvS
    have hnf := ctx.hnot_forced_of_big hbig v
    have hf_eq := ctx.hforbid_of_big_mem_S opt hvS hbig
    have hcov : Finset.univ.erase c_hi ⊆ (ctx.S v).erase c_hi ∪ ctx.forbid1 v := fun c' hc' => by
      have hc'notR : c' ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hc').1
      rcases hR c_hi hhiR v hvS hnf c' hc'notR with hS | hF
      · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc').1, hS⟩)
      · exact mem_union_right _ (hf_eq ▸ hF)
    have hc := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_erase_of_mem hvS, opt.hS_card v] at hc
    exact mem_filter.mpr ⟨mem_univ v, ctx.hneed_add_forbid1_ge6 v hpos (by omega)⟩
  have hle1 := (card_le_card hsub).trans ctx.hd3_eq0_le1
  change ctx.load c_hi ≤ 1 at hle1; omega

/-- Helper: `ctx.w (ctx.ord 5) = 3` ALWAYS! -/
lemma hw_ord5_eq3 (ctx : H4Ctx) : ctx.w (ctx.ord 5) = 3 := by
  have hsm_ge2 : 2 ≤ ctx.small.card := by
    have h1 := ctx.hsmall_card; have h2 := ctx.hn3_hi
    have h3 : ctx.small.card = (Finset.univ.filter fun c : Fin 6 => (ctx.U c).card ≤ 4).card := rfl
    omega
  have hex3 : ∃ c : Fin 6, ctx.w c = 3 := by
    have h1 : 1 ≤ (ctx.small.erase ctx.c_bo).card := by
      have := card_erase_le (a := ctx.c_bo) (s := ctx.small)
      by_cases hm : ctx.c_bo ∈ ctx.small
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨c, hc⟩ := card_pos.mp h1
    refine ⟨c, ?_⟩
    have hsm : ctx.w c ≤ 4 := (hsmall_iff ctx c).mp (mem_erase.mp hc).2
    rcases ctx.hw_other c (mem_erase.mp hc).1 with h | h <;> change ctx.w c = _ at h <;> omega
  obtain ⟨c3, hc3⟩ := hex3
  have hle : ctx.w (ctx.ord 5) ≤ ctx.w (ctx.ord (ctx.ord.symm c3)) := ctx.hord_w_anti (Fin.le_last _)
  rw [ctx.ord.apply_symm_apply] at hle
  rcases ctx.hw_cases (ctx.ord 5) with h | h | h | h <;> omega

set_option maxHeartbeats 800000 in
/-- Universal last-round load bound: `ctx.load (ctx.ord 5) ≤ 4`. -/
lemma hload_last_le4 (ctx : H4Ctx) (opt : H4Opt ctx) : ctx.load (ctx.ord 5) ≤ 4 := by
  by_cases hn9 : ctx.n3 = 9
  · exact ctx.hload_le4_of_n9 opt.hS_card hn9 (ctx.ord 5)
  by_contra hgt; push Not at hgt
  let c5 := ctx.ord 5
  have hgt' : 5 ≤ ctx.load c5 := by change 5 ≤ ctx.load (ctx.ord 5); omega
  have hw5 : ctx.w c5 = 3 := ctx.hw_ord5_eq3
  have h5_sm : c5 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hL5 : 8 ≤ ctx.Lval c5 := by dsimp only [Lval]; omega
  -- Every c with w c = 3 has load c ≥ load c5 ≥ 5, hence Lval c ≥ 8!
  have hall3_ge5 : ∀ c : Fin 6, ctx.w c = 3 → 5 ≤ ctx.load c ∧ 8 ≤ ctx.Lval c := by
    intro c hw3
    have hle : ctx.load (ctx.ord 5) ≤ ctx.load (ctx.ord (ctx.ord.symm c)) :=
      ctx.hord_load_anti (Fin.le_last _) (by rw [ctx.ord.apply_symm_apply]; change ctx.w c = ctx.w c5; omega)
    rw [ctx.ord.apply_symm_apply] at hle
    exact ⟨by omega, by dsimp only [Lval]; omega⟩
  let S3 := Finset.univ.filter fun c : Fin 6 => ctx.w c = 3
  let Trest := Finset.univ \ S3
  have hS3_ge8 : ∀ c ∈ S3, 8 ≤ ctx.Lval c := fun c hc => (hall3_ge5 c (mem_filter.mp hc).2).2
  obtain ⟨R, h5R, hR_L, hR_big, hR_sm, hR_cut⟩ := opt.hcut_all c5
  -- Every c ∈ R ∩ Trest has Lval c ≥ 8 (since either c ∈ big or w c = 4 and hR_sm excludes load ≤ 3)!
  have hR_Trest_ge8 : ∀ c ∈ R ∩ Trest, 8 ≤ ctx.Lval c := by
    intro c hc
    have hcR := (mem_inter.mp hc).1
    have hcnot3 : ctx.w c ≠ 3 := fun h => (mem_sdiff.mp (mem_inter.mp hc).2).2 (mem_filter.mpr ⟨mem_univ c, h⟩)
    rcases ctx.hw_cases c with h3 | h4 | h6 | h7
    · exact absurd h3 hcnot3
    · have hge7 := hR_L c hcR
      by_contra hlt
      have heq1 : ctx.Lval c + 1 = ctx.Lval c5 := by omega
      have hld := hR_sm h5_sm c hcR (by rw [hsmall_iff]; omega) heq1
      dsimp only [Lval] at heq1; omega
    · exact hL5.trans (hR_big h5_sm c hcR (by rw [hbig_iff]; omega))
    · exact hL5.trans (hR_big h5_sm c hcR (by rw [hbig_iff]; omega))
  -- Split by (n3 = 8 vs n3 = 7) and (w c_bo = 7 vs w c_bo = 4)!
  have hn78 : ctx.n3 = 7 ∨ ctx.n3 = 8 := by have := ctx.hn3_lo; have := ctx.hn3_hi; omega
  have hS3_card : S3.card = 11 - ctx.n3 - (if ctx.w ctx.c_bo = 4 then 1 else 0) := by
    have hsm_c : ctx.small.card = 11 - ctx.n3 := ctx.hsmall_card
    by_cases hbo4 : ctx.w ctx.c_bo = 4
    · rw [if_pos hbo4]
      have heq : S3 = ctx.small.erase ctx.c_bo := by
        ext c; simp only [S3, small, mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · intro h3; exact ⟨fun h => by rw [h] at h3; omega, by omega⟩
        · rintro ⟨hne, hle4⟩; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
      rw [heq, card_erase_of_mem (by rw [hsmall_iff]; omega), hsm_c]
    · rw [if_neg hbo4, Nat.sub_zero]
      have hbo7 : ctx.w ctx.c_bo = 7 := by rcases ctx.hw_bo with h | h <;> change ctx.w _ = _ at h <;> omega
      have heq : S3 = ctx.small := by
        ext c; simp only [S3, small, mem_filter, mem_univ, true_and]
        constructor
        · intro h3; omega
        · intro hle4; have hne : c ≠ ctx.c_bo := fun h => by rw [h] at hle4; omega
          rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
      rw [heq, hsm_c]
  have hsum_L := ctx.hsum_L opt.hS_card
  have hsum_S3 : 8 * S3.card ≤ ∑ c ∈ S3, ctx.Lval c := by
    calc 8 * S3.card = ∑ _c ∈ S3, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ S3, ctx.Lval c := sum_le_sum hS3_ge8
  have hsum_w_Trest : ∑ c ∈ Trest, ctx.w c = 3 * ctx.n3 + 4 - 3 * S3.card := by
    have h1 : ∑ c ∈ S3, ctx.w c = 3 * S3.card := by
      calc ∑ c ∈ S3, ctx.w c = ∑ _c ∈ S3, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
        _ = 3 * S3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsp : (∑ c ∈ Trest, ctx.w c) + ∑ c ∈ S3, ctx.w c = 3 * ctx.n3 + 4 := by
      rw [sum_sdiff (subset_univ S3)]; exact ctx.hsum_w
    omega
  have hsplit_L : ∑ c : Fin 6, ctx.Lval c = (∑ c ∈ S3, ctx.Lval c) +
      (∑ c ∈ Trest, ctx.load c) + ∑ c ∈ Trest, ctx.w c := by
    rw [add_assoc, ← sum_add_distrib, ← sum_sdiff (subset_univ S3), add_comm]; rfl
  rcases ctx.hw_bo with hbo4 | hbo7
  · -- Case w c_bo = 4 (so w 0 = 6, forbid1 = forbid0 for all v!)
    have hbo4' : ctx.w ctx.c_bo = 4 := hbo4
    have hw0_ne7 : ctx.w 0 ≠ 7 := by
      intro h7
      have h0bo : (0 : Fin 6) = ctx.c_bo := by
        by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
      rw [h0bo] at h7; omega
    have hTrest_load : ∑ c ∈ Trest, ctx.load c + ctx.k_bo ≤
        (if ctx.n3 = 7 then 4 else 3) + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
      rw [if_pos hbo4'] at hS3_card
      rcases hn78 with hn7 | hn8
      · rw [hn7] at hS3_card hsum_w_Trest hsum_L ⊢; split_ifs at hsum_L ⊢ <;> omega
      · rw [hn8] at hS3_card hsum_w_Trest hsum_L ⊢; split_ifs at hsum_L ⊢ <;> omega
    have hbo_Trest : ctx.c_bo ∈ Trest := mem_sdiff.mpr ⟨mem_univ _, fun h => by have := (mem_filter.mp h).2; omega⟩
    have hbig_sub_Trest : ctx.big ⊆ Trest := fun c hc =>
      mem_sdiff.mpr ⟨mem_univ c, fun h => by have := (mem_filter.mp h).2; rw [hbig_iff] at hc; omega⟩
    have hTrest_eq : Trest = insert ctx.c_bo ctx.big := by
      ext c; simp only [Trest, S3, big, mem_sdiff, mem_univ, true_and, mem_filter, mem_insert]
      rcases ctx.hw_cases c with h3 | h4 | h6 | h7
      · simp [h3, show c ≠ ctx.c_bo from fun h => by rw [h] at h3; omega]
      · have : c = ctx.c_bo := by by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
        simp [this, hbo4']
      · simp [h6]
      · exfalso; have : c = ctx.c_bo := by by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
        rw [this] at h7; omega
    have hbo_not_big : ctx.c_bo ∉ ctx.big := fun h => by rw [hbig_iff] at h; omega
    have hbig_w6 : ∀ c ∈ ctx.big, ctx.w c = 6 := fun c hc => by
      have hne : c ≠ ctx.c_bo := fun h => hbo_not_big (h ▸ hc)
      rw [hbig_iff] at hc; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
    have hR_big_ge2 : ∀ c ∈ R ∩ ctx.big, 2 ≤ ctx.load c := fun c hc => by
      have h8 := hR_Trest_ge8 c (mem_inter.mpr ⟨(mem_inter.mp hc).1, hbig_sub_Trest (mem_inter.mp hc).2⟩)
      have h6 := hbig_w6 c (mem_inter.mp hc).2; dsimp only [Lval] at h8; omega
    -- Subcase A: c_bo ∉ R! Then load c_bo + k_bo ≥ load c5 ≥ 5!
    by_cases hboR : ctx.c_bo ∈ R
    · have hload_bo4 : 4 ≤ ctx.load ctx.c_bo := by
        have h8 := hR_Trest_ge8 ctx.c_bo (mem_inter.mpr ⟨hboR, hbo_Trest⟩); dsimp only [Lval] at h8; omega
      have hbig_load_sum : ∑ c ∈ ctx.big, ctx.load c + ctx.load ctx.c_bo = ∑ c ∈ Trest, ctx.load c := by
        rw [hTrest_eq, sum_insert hbo_not_big, add_comm]
      -- So ∑_{c ∈ big} load c ≤ 1 (if n3=7, d3 s0=3) or 0 (otherwise)!
      have hbig_sum_le1 : ∑ c ∈ ctx.big, ctx.load c ≤ 1 := by
        split_ifs at hTrest_load <;> omega
      -- Hence NO big color can be in R (each would need load ≥ 2)!
      have hbig_out : ∀ c ∈ ctx.big, c ∉ R := fun c hc hcR => by
        have h2 := hR_big_ge2 c (mem_inter.mpr ⟨hcR, hc⟩)
        have hle : ctx.load c ≤ ∑ x ∈ ctx.big, ctx.load x := single_le_sum (fun _ _ => Nat.zero_le _) hc
        omega
      have hbig_card : ctx.big.card = ctx.n3 - 5 := ctx.hbig_card
      -- Pick two distinct c1, c2 ∈ big (since |big| = n3 - 5 ≥ 2)!
      have h2big : 2 ≤ ctx.big.card := by have := ctx.hn3_lo; omega
      obtain ⟨c1, hc1b⟩ := card_pos.mp (by omega : 0 < ctx.big.card)
      obtain ⟨c2, hc2b'⟩ := card_pos.mp (by rw [card_erase_of_mem hc1b]; omega : 0 < (ctx.big.erase c1).card)
      have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2b').1
      have hc2b : c2 ∈ ctx.big := (mem_erase.mp hc2b').2
      have hR2 : 2 ≤ R.card := by
        have hsub : ({c5, ctx.c_bo} : Finset (Fin 6)) ⊆ R := insert_subset h5R (singleton_subset_iff.mpr hboR)
        have hne5 : c5 ≠ ctx.c_bo := fun h => by rw [h] at hw5; omega
        have hc := card_le_card hsub; rw [card_pair hne5] at hc; exact hc
      by_cases hzero : ctx.load c1 = 0 ∧ ctx.load c2 = 0
      · have hle18 := ctx.hsum_load_le_of_two_zero_out opt R hR2 hR_cut (hbig_out c1 hc1b) (hbig_out c2 hc2b)
          hc2ne.symm hzero.1 hzero.2
        -- Wait: ∑ load = ∑ L - (3*n3 + 4) ≥ 8*S3.card + 4 + 4 + 6*big.card - (3*n3 + 4) = 5*S3.card + 4!
        have hlb : 5 * S3.card + 4 ≤ ∑ c : Fin 6, ctx.load c := by
          have h1 : 5 * S3.card ≤ ∑ c ∈ S3, ctx.load c := by
            calc 5 * S3.card = ∑ _c ∈ S3, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ c ∈ S3, ctx.load c := sum_le_sum fun c hc => (hall3_ge5 c (mem_filter.mp hc).2).1
          have hsp : ∑ c : Fin 6, ctx.load c = (∑ c ∈ S3, ctx.load c) + ∑ c ∈ Trest, ctx.load c := by
            rw [← sum_sdiff (subset_univ S3), add_comm]
          omega
        rw [if_pos hbo4'] at hS3_card
        rcases hn78 with hn7 | hn8
        · -- n3 = 7: S3.card = 3, hlb ≥ 19, while k_bo = 0 (since load c_bo ≥ 4 and hTrest_load ≤ 4 + 1)!
          -- Wait: if k_bo = 0 then hle18 ≤ 18 < 19! If k_bo = 1 then d3 s0 = 3 and load c_bo = 4, ∑ load = 19, wait hsum_need!
          have hk0 : ctx.k_bo = 0 := by
            by_cases hd3 : ctx.d3 ctx.s0 = 3
            · -- d3 s0 = 3, k_bo ≥ 1 ⇒ ∑ load = 19 - k_bo + 1 = 20 - k_bo; wait hTrest_load gives 4 + k_bo ≤ 5, so k_bo ≤ 1!
              -- If k_bo = 1: ∑_{big} load = 0, ALL 5 of A c5 (since d3 s0 = 3, A c5 ∩ bstarNoS0 = ∅!) are in U c1 ∩ U c2,
              -- AND U c_bo = bother, wait ∑_v need v = 19 AND every v ∈ A c5 (5 vertices) has need ≤ 2, wait:
              -- since hzero holds, ∀ v, need v ≤ 2, AND 4 - k_bo = 3 of bother have need = 0, AND ALL 4 of bstar have need = 0 (d3 s0 = 3)!
              by_contra hkpos
              have hle_all2 : ∀ v : Fin 13, ctx.need v ≤ 2 := by
                have := hle18 -- re-prove directly using bstar + bother!
                apply ctx.hneed_le2_all_of_not_bstarNoS0
                intro v hvnb; by_contra hgt2; push Not at hgt2
                have hnS1 : c1 ∉ ctx.S v := fun h => by have h1 : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
                have hnS2 : c2 ∉ ctx.S v := fun h => by have h1 : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
                have hdisjR : Disjoint (ctx.S v) R := disjoint_left.mpr fun c hcS hcR => by
                  have hf_eq : ctx.forbid v = ctx.forbid0 v := by
                    rw [ctx.hforbid_of_not_bstarNoS0 hvnb (by omega)]; dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
                  have h1U : c1 ∈ ctx.forbid0 v := (hR_cut c hcR v hcS (ctx.hnot_forced_of_not_bstarNoS0 hvnb c) c1 (hbig_out c1 hc1b)).elim (fun h => absurd h hnS1) (fun h => hf_eq ▸ h)
                  have h2U : c2 ∈ ctx.forbid0 v := (hR_cut c hcR v hcS (ctx.hnot_forced_of_not_bstarNoS0 hvnb c) c2 (hbig_out c2 hc2b)).elim (fun h => absurd h hnS2) (fun h => hf_eq ▸ h)
                  have hu2 : 2 ≤ ctx.uCnt v := by
                    have hc := card_le_card (insert_subset h1U (singleton_subset_iff.mpr h2U)); rw [card_pair hc2ne.symm] at hc; exact hc
                  have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hgt2
                  by_cases hvs : v = ctx.s0
                  · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hgt2 <;> omega
                  · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hgt2 <;> omega
                have hsub : ctx.S v ⊆ (Finset.univ \ R) \ {c1, c2} := fun c hc =>
                  mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisjR hc⟩, fun hm => by
                    rcases mem_insert.mp hm with rfl | h2; exact hnS1 hc; rw [mem_singleton.mp h2] at hc; exact hnS2 hc⟩
                have hc := card_le_card hsub
                rw [opt.hS_card v, card_sdiff_of_subset (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hbig_out c1 hc1b⟩)
                    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hbig_out c2 hc2b⟩))),
                    card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, card_pair hc2ne.symm] at hc; omega
              have hbs0 : ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
                have hmax := ctx.hs0_max v hv
                change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
                  12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
                rw [if_pos hv, if_pos ctx.hs0_mem, hd3] at hmax
                have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; dsimp only [need, d2, base]
                by_cases hvs : v = ctx.s0 <;> by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;>
                  simp only [hv, hvs, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
              have hsum18 : ∑ c : Fin 6, ctx.load c ≤ 18 := by
                rw [ctx.hsum_load_eq_sum_need opt.hS_card]
                have hsp : ∑ v : Fin 13, ctx.need v = (∑ v ∈ ctx.bstar, ctx.need v) + ∑ v ∈ Finset.univ \ ctx.bstar, ctx.need v := by
                  rw [← sum_sdiff (subset_univ ctx.bstar), add_comm]
                have h0 : ∑ v ∈ ctx.bstar, ctx.need v = 0 := sum_eq_zero hbs0
                have hr : ∑ v ∈ Finset.univ \ ctx.bstar, ctx.need v ≤ 18 := by
                  calc ∑ v ∈ Finset.univ \ ctx.bstar, ctx.need v ≤ ∑ _v ∈ Finset.univ \ ctx.bstar, 2 := sum_le_sum fun v _ => hle_all2 v
                    _ = 2 * (13 - 4) := by rw [sum_const, smul_eq_mul, mul_comm, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ctx.hbstar4]
                    _ = 18 := by norm_num
                omega
              omega
            · rw [if_neg hd3] at hTrest_load; rw [if_pos hn7] at hTrest_load; omega
          omega
        · -- n3 = 8: |big| = 3, hTrest_load ≤ 3 + 1 = 4, load c_bo ≥ 4 ⇒ d3 s0 = 3, k_bo = 0, load c_bo = 4,
          -- ∑_{big} load = 0, so ALL 3 big colors have load = 0!
          -- Wait: if n3 = 8 and d3 s0 = 3 and k_bo = 0, then S3.card = 2, hlb = 5*2 + 4 = 14, ∑ load = 14!
          -- Every v ∈ A c5 (5 vertices, ALL in V_rem since bstar ∪ bother has need = 0!) is in U c1 ∩ U c2 ∩ U c3 (3 big colors!),
          -- giving uCnt v ≥ 3 ⇒ need v = 0, CONTRADICTION!
          have hd3 : ctx.d3 ctx.s0 = 3 := by by_contra hne; rw [if_neg (show ctx.n3 ≠ 7 by omega), if_neg hne] at hTrest_load; omega
          have hk0 : ctx.k_bo = 0 := by rw [if_neg (show ctx.n3 ≠ 7 by omega), if_pos hd3] at hTrest_load; omega
          have hbig0 : ∀ c ∈ ctx.big, ctx.load c = 0 := fun c hc => by
            have hle : ctx.load c ≤ ∑ x ∈ ctx.big, ctx.load x := single_le_sum (fun _ _ => Nat.zero_le _) hc
            rw [if_neg (show ctx.n3 ≠ 7 by omega), if_pos hd3] at hTrest_load; omega
          obtain ⟨v0, hv0A⟩ := card_pos.mp (by change 0 < ctx.load c5; omega : 0 < (ctx.A c5).card)
          have hv0S : c5 ∈ ctx.S v0 := (mem_filter.mp hv0A).2
          have hv0_pos := ctx.hneed_pos_of_mem_S opt hv0S
          have hv0_notbb : v0 ∉ ctx.bstar ∪ ctx.bother := fun h => by
            have := (ctx.hbb_need0_of_d3s0_3_kbo0 hd3 hk0).1 v0 h; omega
          have hv0_nb : v0 ∉ ctx.bstarNoS0 := fun h => hv0_notbb (mem_union_left _ (mem_erase.mp h).2)
          have hbig_sub_f0 : ctx.big ⊆ ctx.forbid0 v0 := fun c hc => by
            have hnS : c ∉ ctx.S v0 := fun h => by
              have h1 : 1 ≤ ctx.load c := card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ _, h⟩⟩
              have := hbig0 c hc; omega
            rcases hR_cut c5 h5R v0 hv0S (ctx.hnot_forced_of_not_bstarNoS0 hv0_nb c5) c (hbig_out c hc) with hS | hF
            · exact absurd hS hnS
            · rw [ctx.hforbid_of_not_bstarNoS0 hv0_nb hv0_pos] at hF
              dsimp only [forbid1] at hF; rw [if_neg (fun h => hw0_ne7 h.2)] at hF; exact hF
          have hu3 : 3 ≤ ctx.uCnt v0 := by
            have hc := card_le_card hbig_sub_f0; rw [hbig_card, hn8] at hc; exact hc
          have hu := ctx.hd3_eq_uCnt v0; dsimp only [need, d2, base] at hv0_pos
          have hnb1 : v0 ∉ ctx.bstar := fun h => hv0_notbb (mem_union_left _ h)
          have hnb2 : v0 ∉ ctx.bother := fun h => hv0_notbb (mem_union_right _ h)
          simp only [hnb1, hnb2, false_and, ↓reduceIte] at hu hv0_pos; omega
      · -- Not both c1, c2 have load 0 ⇒ n3 = 7, d3 s0 = 3, k_bo = 0, load c_bo = 4, ∑_{big} load = 1!
        have hn7 : ctx.n3 = 7 := by
          rcases hn78 with h | h; exact h
          exfalso; have hsum0 : ∑ c ∈ ctx.big, ctx.load c = 0 := by
            rw [if_neg (show ctx.n3 ≠ 7 by omega)] at hTrest_load; split_ifs at hTrest_load <;> omega
          have h1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
          have h2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
          exact hzero ⟨h1, h2⟩
        have hd3 : ctx.d3 ctx.s0 = 3 := by
          by_contra hne; rw [if_pos hn7, if_neg hne] at hTrest_load
          have h1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
          have h2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
          exact hzero ⟨h1, h2⟩
        have hk0 : ctx.k_bo = 0 := by
          by_contra hk; rw [if_pos hn7, if_pos hd3] at hTrest_load
          have h1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
          have h2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
          exact hzero ⟨h1, h2⟩
        -- So n3 = 7, d3 s0 = 3, k_bo = 0, ∑ load = 20, load c1 + load c2 = 1!
        -- Thus ALL 5 vertices of A c5 are outside bstar ∪ bother (|V_rem| ≤ 6), and at least 4 of them are in U c1 ∩ U c2 (need ≤ 2),
        -- and ALL 5 of them are in U c_zero (need ≤ 4), plus at most 1 remaining vertex in V_rem (need ≤ 6):
        -- ∑ need ≤ 4*2 + 1*4 + 1*6 = 18 < 20!
        have hbb0 := (ctx.hbb_need0_of_d3s0_3_kbo0 hd3 hk0).1
        have hsum20 : ∑ v : Fin 13, ctx.need v = 20 := by
          have := ctx.hsum_need; rw [hn7, hk0, if_pos hd3] at this; omega
        have hc12_sum : ctx.load c1 + ctx.load c2 ≤ 1 := by
          have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ ctx.big := insert_subset hc1b (singleton_subset_iff.mpr hc2b)
          have hs := sum_le_sum_of_subset_of_nonneg (f := ctx.load) hsub (fun _ _ _ => Nat.zero_le _)
          rw [sum_pair hc2ne.symm] at hs; omega
        -- Every v ∈ A c5 has c1 ∈ S v ∨ v ∈ U c1 AND c2 ∈ S v ∨ v ∈ U c2!
        have hA5_cut : ∀ v ∈ ctx.A c5, (c1 ∈ ctx.S v ∨ v ∈ ctx.U c1) ∧ (c2 ∈ ctx.S v ∨ v ∈ ctx.U c2) := by
          intro v hvA
          have hvS : c5 ∈ ctx.S v := (mem_filter.mp hvA).2
          have hpos := ctx.hneed_pos_of_mem_S opt hvS
          have hnb : v ∉ ctx.bstarNoS0 := fun h => by
            have := hbb0 v (mem_union_left _ (mem_erase.mp h).2); omega
          have hf0 : ctx.forbid v = ctx.forbid0 v := by
            rw [ctx.hforbid_of_not_bstarNoS0 hnb hpos]; dsimp only [forbid1]; rw [if_neg (fun h => hw0_ne7 h.2)]
          constructor
          · rcases hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c1 (hbig_out c1 hc1b) with hS | hF
            · exact Or.inl hS
            · have hf : c1 ∈ ctx.forbid0 v := hf0 ▸ hF; exact Or.inr (mem_filter.mp hf).2
          · rcases hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c2 (hbig_out c2 hc2b) with hS | hF
            · exact Or.inl hS
            · have hf : c2 ∈ ctx.forbid0 v := hf0 ▸ hF; exact Or.inr (mem_filter.mp hf).2
        -- Let B_both = (A c5) \ (A c1 ∪ A c2): card ≥ 5 - 1 = 4, every v ∈ B_both has need v ≤ 2!
        let B_both := ctx.A c5 \ (ctx.A c1 ∪ ctx.A c2)
        have hBb_ge4 : 4 ≤ B_both.card := by
          have h1 := card_sdiff_add_card_inter (ctx.A c5) (ctx.A c1 ∪ ctx.A c2)
          have h2 : (ctx.A c5 ∩ (ctx.A c1 ∪ ctx.A c2)).card ≤ 1 :=
            (card_le_card inter_subset_right).trans ((card_union_le _ _).trans hc12_sum)
          change B_both.card + (ctx.A c5 ∩ (ctx.A c1 ∪ ctx.A c2)).card = ctx.load c5 at h1; omega
        have hBb_le2 : ∀ v ∈ B_both, ctx.need v ≤ 2 := fun v hv => by
          obtain ⟨hv5, hvnot⟩ := mem_sdiff.mp hv
          have hc := hA5_cut v hv5
          have hvU1 : v ∈ ctx.U c1 := hc.1.resolve_left (fun h => hvnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
          have hvU2 : v ∈ ctx.U c2 := hc.2.resolve_left (fun h => hvnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
          have hu2 : 2 ≤ ctx.uCnt v := by
            have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hvU1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvU2⟩))
            have hcd := card_le_card hsub; rw [card_pair hc2ne.symm] at hcd; exact hcd
          have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base]
          by_cases hvs : v = ctx.s0
          · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu ⊢ <;> omega
          · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu ⊢ <;> omega
        have hA5_le4 : ∀ v ∈ ctx.A c5, ctx.need v ≤ 4 := fun v hv => by
          have hc := hA5_cut v hv
          have hu1 : 1 ≤ ctx.uCnt v := by
            rcases (show ctx.load c1 = 0 ∨ ctx.load c2 = 0 by omega) with hz | hz
            · have hvU : v ∈ ctx.U c1 := hc.1.resolve_left (fun h => by have h1 : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
              exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ _, hvU⟩⟩
            · have hvU : v ∈ ctx.U c2 := hc.2.resolve_left (fun h => by have h1 : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
              exact card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ _, hvU⟩⟩
          have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base]
          by_cases hvs : v = ctx.s0
          · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu ⊢ <;> omega
          · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu ⊢ <;> omega
        -- Sum need over (bstar ∪ bother), B_both, A c5 \ B_both, and V_rem \ A c5!
        let Vrem := Finset.univ \ (ctx.bstar ∪ ctx.bother)
        have hVrem_le6 : Vrem.card ≤ 6 := by
          have hbb7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
            have := card_union_add_card_inter ctx.bstar ctx.bother
            have := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
            have := ctx.hbstar4; have := ctx.hbother4; omega
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hA5_sub_Vrem : ctx.A c5 ⊆ Vrem := fun v hv =>
          mem_sdiff.mpr ⟨mem_univ v, fun h => by have := hbb0 v h; have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2; omega⟩
        have hsum_Vrem : ∑ v : Fin 13, ctx.need v = ∑ v ∈ Vrem, ctx.need v := by
          rw [← sum_sdiff (subset_univ (ctx.bstar ∪ ctx.bother)), sum_eq_zero hbb0, add_zero]
        have hsum_A5 : ∑ v ∈ ctx.A c5, ctx.need v ≤ 2 * B_both.card + 4 * (ctx.A c5 \ B_both).card := by
          have hspA : (∑ v ∈ ctx.A c5 \ B_both, ctx.need v) + ∑ v ∈ B_both, ctx.need v = ∑ v ∈ ctx.A c5, ctx.need v :=
            sum_sdiff (sdiff_subset : B_both ⊆ ctx.A c5)
          have h1 : ∑ v ∈ B_both, ctx.need v ≤ 2 * B_both.card :=
            (sum_le_sum hBb_le2).trans (by rw [sum_const, smul_eq_mul, mul_comm])
          have h2 : ∑ v ∈ ctx.A c5 \ B_both, ctx.need v ≤ 4 * (ctx.A c5 \ B_both).card :=
            (sum_le_sum fun v hv => hA5_le4 v (mem_sdiff.mp hv).1).trans (by rw [sum_const, smul_eq_mul, mul_comm])
          linarith
        have hsum_rest : ∑ v ∈ Vrem \ ctx.A c5, ctx.need v ≤ 6 * (Vrem \ ctx.A c5).card :=
          (sum_le_sum fun v _ => by
            have h1 : ctx.need v = (ctx.S v).card := (opt.hS_card v).symm
            have h2 : (ctx.S v).card ≤ 6 := (card_le_univ (ctx.S v)).trans (by simp)
            exact h1.le.trans h2).trans
            (by rw [sum_const, smul_eq_mul, mul_comm])
        rw [hsum_Vrem, ← sum_sdiff hA5_sub_Vrem] at hsum20
        have hc1 : (ctx.A c5 \ B_both).card + B_both.card = ctx.load c5 := by
          have := card_sdiff_add_card_eq_card (sdiff_subset : B_both ⊆ ctx.A c5)
          exact this
        have hc2 : (Vrem \ ctx.A c5).card + ctx.load c5 = Vrem.card :=
          card_sdiff_add_card_eq_card hA5_sub_Vrem
        omega
    · -- Subcase B: c_bo ∉ R! Then load c_bo + k_bo ≥ load c5 ≥ 5!
      have hbo_lb : 5 ≤ ctx.load ctx.c_bo + ctx.k_bo :=
        hgt'.trans (ctx.hload_ge_sub_kbo_of_cut_bo opt R hR_cut h5R hboR hbo4')
      have hbig_sum_eq : ∑ c ∈ ctx.big, ctx.load c + ctx.load ctx.c_bo = ∑ c ∈ Trest, ctx.load c := by
        rw [hTrest_eq, sum_insert hbo_not_big, add_comm]
      -- Wait: hTrest_load says ∑_{big} load + load c_bo + k_bo ≤ (4 or 3) + (1 if d3 s0 = 3 else 0)!
      -- Since load c_bo + k_bo ≥ 5, THIS IMMEDIATELY FORCES n3 = 7, d3 s0 = 3, ∑_{big} load = 0, load c_bo + k_bo = 5!
      have hn7 : ctx.n3 = 7 := by rcases hn78 with h | h; exact h; split_ifs at hTrest_load <;> omega
      have hd3 : ctx.d3 ctx.s0 = 3 := by by_contra hne; rw [if_pos hn7, if_neg hne] at hTrest_load; omega
      have hbig_sum0 : ∑ c ∈ ctx.big, ctx.load c = 0 := by rw [if_pos hn7, if_pos hd3] at hTrest_load; omega
      have hbig_out : ∀ c ∈ ctx.big, c ∉ R := fun c hc hcR => by
        have h2 := hR_big_ge2 c (mem_inter.mpr ⟨hcR, hc⟩)
        have hle := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc; omega
      have hbig_card : ctx.big.card = 2 := by have h1 : ctx.big.card = ctx.n3 - 5 := ctx.hbig_card; omega
      obtain ⟨c1, hc1b⟩ := card_pos.mp (by omega : 0 < ctx.big.card)
      obtain ⟨c2, hc2b'⟩ := card_pos.mp (by rw [card_erase_of_mem hc1b]; omega : 0 < (ctx.big.erase c1).card)
      have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2b').1
      have hc2b : c2 ∈ ctx.big := (mem_erase.mp hc2b').2
      have hl1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
      have hl2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
      -- Every v ∈ A c5 is outside bstar (since d3 s0 = 3 ⇒ bstar has need 0!) AND in U c1 ∩ U c2!
      -- Therefore v ∉ U c_bo = bother (otherwise uCnt v ≥ 3 ⇒ d3 v ≥ 3 ⇒ need v = 0)!
      have hbs0 : ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
        have hmax := ctx.hs0_max v hv
        change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
          12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
        rw [if_pos hv, if_pos ctx.hs0_mem, hd3] at hmax
        have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; dsimp only [need, d2, base]
        by_cases hvs : v = ctx.s0 <;> by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;>
          simp only [hv, hvs, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
      have hA5_sub_Abo : ctx.A c5 ⊆ ctx.A ctx.c_bo := by
        intro v hvA
        have hvS : c5 ∈ ctx.S v := (mem_filter.mp hvA).2
        have hpos := ctx.hneed_pos_of_mem_S opt hvS
        have hnb : v ∉ ctx.bstarNoS0 := fun h => by have := hbs0 v (mem_erase.mp h).2; omega
        have hf0 : ctx.forbid v = ctx.forbid0 v := by
          rw [ctx.hforbid_of_not_bstarNoS0 hnb hpos]; dsimp only [forbid1]; rw [if_neg (fun h => hw0_ne7 h.2)]
        have hvU1 : v ∈ ctx.U c1 := (hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c1 (hbig_out c1 hc1b)).elim
          (fun h => by have h1 : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
          (fun h => by have hf : c1 ∈ ctx.forbid0 v := hf0 ▸ h; exact (mem_filter.mp hf).2)
        have hvU2 : v ∈ ctx.U c2 := (hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c2 (hbig_out c2 hc2b)).elim
          (fun h => by have h1 : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
          (fun h => by have hf : c2 ∈ ctx.forbid0 v := hf0 ▸ h; exact (mem_filter.mp hf).2)
        have hvnotbo : v ∉ ctx.U ctx.c_bo := fun hvUbo => by
          have hsub : ({c1, c2, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hvU1⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ _, hvU2⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvUbo⟩)))
          have hne1 : c1 ≠ ctx.c_bo := fun h => hbo_not_big (h ▸ hc1b)
          have hne2 : c2 ≠ ctx.c_bo := fun h => hbo_not_big (h ▸ hc2b)
          have hcd := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hc2ne.symm, hne1]), card_pair hne2] at hcd
          change 3 ≤ ctx.uCnt v at hcd
          have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hpos
          by_cases hvs : v = ctx.s0
          · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos <;> omega
          · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos <;> omega
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut h5R hboR (by rw [hsmall_iff]; omega) v hvS with hS | hU
        · exact mem_filter.mpr ⟨mem_univ v, hS⟩
        · exact absurd hU hvnotbo
      have hload_bo5 : 5 ≤ ctx.load ctx.c_bo := hgt'.trans (card_le_card hA5_sub_Abo)
      have hk0 : ctx.k_bo = 0 := by rw [if_pos hn7, if_pos hd3] at hTrest_load; omega
      have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt hgt' R h5R hR_cut
      have hle18 := ctx.hsum_load_le_of_two_zero_out opt R hR2 hR_cut (hbig_out c1 hc1b) (hbig_out c2 hc2b)
        hc2ne.symm hl1 hl2
      have hsum20 : ∑ c : Fin 6, ctx.load c = 20 := by
        rw [ctx.hsum_load_eq_sum_need opt.hS_card]; have := ctx.hsum_need; rw [hn7, hk0, if_pos hd3] at this; omega
      omega
  · -- Case w c_bo = 7!
    have hbo7' : ctx.w ctx.c_bo = 7 := hbo7
    rw [if_neg (show ctx.w ctx.c_bo ≠ 4 by omega), Nat.sub_zero] at hS3_card
    rcases hn78 with hn7 | hn8
    · -- n3 = 7 [7,6,3,3,3,3]: S3.card = 4, 8*4 + 13 = 45!
      -- Forces ∑ L = 45, d3 s0 = 3, k_bo = 0, load c = 0 for BOTH c ∈ big = Trest!
      rw [hn7] at hS3_card hsum_w_Trest hsum_L
      have hd3 : ctx.d3 ctx.s0 = 3 := by by_contra hne; rw [if_neg hne] at hsum_L; omega
      have hk0 : ctx.k_bo = 0 := by rw [if_pos hd3] at hsum_L; omega
      have hTrest0 : ∑ c ∈ Trest, ctx.load c = 0 := by rw [if_pos hd3, hk0] at hsum_L; omega
      have hTrest_eq : Trest = ctx.big := by
        ext c; simp only [Trest, S3, big, mem_sdiff, mem_univ, true_and, mem_filter]
        rcases ctx.hw_cases c with h3 | h4 | h6 | h7
        · simp [h3]
        · have : c = ctx.c_bo := by by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
          rw [this] at h4; omega
        · simp [h6]
        · simp [h7]
      have hbig_out : ∀ c ∈ ctx.big, c ∉ R := fun c hc hcR => by
        have h8 := hR_Trest_ge8 c (mem_inter.mpr ⟨hcR, hTrest_eq ▸ hc⟩)
        have hl0 : ctx.load c = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) (hTrest_eq ▸ hc); omega
        have hw7 : ctx.w c ≤ 7 := by rcases ctx.hw_cases c with h | h | h | h <;> omega
        dsimp only [Lval] at h8; omega
      have hbig_card : ctx.big.card = 2 := by have h1 : ctx.big.card = ctx.n3 - 5 := ctx.hbig_card; omega
      obtain ⟨c1, hc1b⟩ := card_pos.mp (by omega : 0 < ctx.big.card)
      obtain ⟨c2, hc2b'⟩ := card_pos.mp (by rw [card_erase_of_mem hc1b]; omega : 0 < (ctx.big.erase c1).card)
      have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2b').1
      have hc2b : c2 ∈ ctx.big := (mem_erase.mp hc2b').2
      have hl1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) (hTrest_eq ▸ hc1b); omega
      have hl2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) (hTrest_eq ▸ hc2b); omega
      have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt hgt' R h5R hR_cut
      have hle18 := ctx.hsum_load_le_of_two_zero_out opt R hR2 hR_cut (hbig_out c1 hc1b) (hbig_out c2 hc2b)
        hc2ne.symm hl1 hl2
      have hsum20 : ∑ c : Fin 6, ctx.load c = 20 := by
        rw [ctx.hsum_load_eq_sum_need opt.hS_card]; have := ctx.hsum_need; rw [hn7, hk0, if_pos hd3] at this; omega
      omega
    · -- n3 = 8 [7,6,6,3,3,3]: S3.card = 3, 8*3 + 19 = 43 > 42! INSTANT CONTRADICTION!
      rw [hn8] at hS3_card hsum_w_Trest hsum_L
      split_ifs at hsum_L <;> omega

end H4Ctx

end E19H42TwoFoursH4Ctx

namespace E19H42TwoFoursH4Ctx

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main
open scoped Classical

namespace H4Ctx

/-- For `n3 = 9`, total vertex deficiency `∑ v, (3 - d3 v) = 4`. -/
lemma hsum_def_n9 (ctx : H4Ctx) (hn9 : ctx.n3 = 9) :
    ∑ v : Fin 13, (3 - ctx.d3 v) = 4 := by
  have h1 : ∑ v : Fin 13, (3 - ctx.d3 v) + ∑ v : Fin 13, ctx.d3 v = ∑ _v : Fin 13, 3 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
  rw [ctx.hsum_d3, hn9, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

/-- Every vertex with `1 ≤ need v` has `d3 v ≤ 2`. -/
lemma hd3_le2_of_need_pos (ctx : H4Ctx) {v : Fin 13} (hpos : 1 ≤ ctx.need v) :
    ctx.d3 v ≤ 2 := by
  have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
  dsimp only [need, d2, base] at hpos
  by_cases h3 : v = ctx.s0
  · subst h3; by_cases h2 : ctx.s0 ∈ ctx.bother <;>
      simp only [ctx.hs0_mem, h2, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hpos <;> omega
  · by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;>
      simp only [h1, h2, h3, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hpos <;> omega

/-- For `n3 = 9`, at most 4 vertices have `d3 v ≤ 2`. -/
lemma hcard_d3_le2_n9 (ctx : H4Ctx) (hn9 : ctx.n3 = 9) :
    (Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card ≤ 4 := by
  have h1 := ctx.hsum_def_n9 hn9
  have h2 : (Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => ctx.d3 v ≤ 2), (3 - ctx.d3 v) := by
    calc (Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin 13 => ctx.d3 v ≤ 2), 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => ctx.d3 v ≤ 2), (3 - ctx.d3 v) :=
          sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
  have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ (Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2))
    (f := fun v => 3 - ctx.d3 v) (fun _ _ _ => Nat.zero_le _)
  omega

/-- If `v ∈ bstarNoS0` has `1 ≤ need v` and `v ∉ bother`, then `need v + 2 * uCnt v = 4` and `d3 s0 ≤ 2`, `s0 ∉ bother`. -/
lemma hbstarNoS0_not_bother_props (ctx : H4Ctx) {v : Fin 13}
    (hv : v ∈ ctx.bstarNoS0) (hnb : v ∉ ctx.bother) (hpos : 1 ≤ ctx.need v) :
    ctx.need v + 2 * ctx.uCnt v = 4 ∧ 2 ≤ ctx.need v ∧ ctx.d3 ctx.s0 ≤ 2 ∧ ctx.s0 ∉ ctx.bother := by
  have hvbs : v ∈ ctx.bstar := (mem_erase.mp hv).2
  have hvne : v ≠ ctx.s0 := (mem_erase.mp hv).1
  have hu := ctx.hd3_eq_uCnt v; rw [if_pos hvbs] at hu
  have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
  have hpar : ctx.need v + 2 * ctx.uCnt v = 4 := by
    dsimp only [need, d2, base] at hpos ⊢
    simp only [hvbs, hvne, hnb, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hpos ⊢; omega
  have hmax := ctx.hs0_max v hvbs
  change (12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)) - 5 ≤
    (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 at hmax
  have hds0 := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at hds0
  have hs0_props : ctx.d3 ctx.s0 ≤ 2 ∧ ctx.s0 ∉ ctx.bother := by
    by_cases hbo : ctx.s0 ∈ ctx.bother
    · simp only [hvbs, hnb, ctx.hs0_mem, hbo, ↓reduceIte] at hmax
      have hu0 := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at hu0
      have hbo_u : 1 ≤ ctx.uCnt ctx.s0 := card_pos.mpr ⟨ctx.c_bo, mem_filter.mpr ⟨mem_univ _, ctx.hbo_sub hbo⟩⟩
      omega
    · simp only [hvbs, hnb, ctx.hs0_mem, hbo, ↓reduceIte] at hmax; exact ⟨by omega, hbo⟩
  exact ⟨hpar, by omega, hs0_props.1, hs0_props.2⟩

/-- For `n3 = 9`, `w (ord idx) = 3` staircase is immediate since `load c ≤ 4` and `|bstarNoS0| = 3`. -/
lemma hstair_w3_n9 (ctx : H4Ctx) (opt : H4Opt ctx) (hn9 : ctx.n3 = 9)
    (idx : Fin 6) (hw3 : ctx.w (ctx.ord idx) = 3) :
    ∀ b : ℕ, ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  intro b
  by_cases hb0 : b = 0
  · subst hb0
    have hemp : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 0) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hv h0; have := ctx.hscore_pos opt.hS_card opt.hS_forced opt.hS_disj idx v (mem_filter.mp hv).2; omega
    rw [hemp]; simp
  by_cases hb4 : 4 ≤ b
  · exact (card_filter_le _ _).trans ((ctx.hload_le4_of_n9 opt.hS_card hn9 (ctx.ord idx)).trans hb4)
  by_cases hb3 : b = 3
  · subst hb3
    have hsub : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 3) ⊆ ctx.bstarNoS0 := by
      intro v hv
      have hsc := (mem_filter.mp hv).2
      dsimp only [score, base] at hsc; rw [hw3] at hsc
      by_contra hnb
      have : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨h1, h2⟩ => hnb (mem_erase.mpr ⟨h2, h1⟩)
      rw [if_neg this] at hsc; omega
    exact (card_le_card hsub).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
  · have hemp : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ b) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hsc; dsimp only [score, base] at hsc; rw [hw3] at hsc; split_ifs at hsc <;> omega
    rw [hemp]; simp

set_option maxHeartbeats 600000 in
/-- For `n3 = 9`, `w (ord idx) = 4` staircase (profile `[6,6,6,6,4,3]`). -/
lemma hstair_w4_n9 (ctx : H4Ctx) (opt : H4Opt ctx) (hn9 : ctx.n3 = 9)
    (idx : Fin 6) (hw4 : ctx.w (ctx.ord idx) = 4) :
    ∀ b : ℕ, ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  have hbo_eq : ctx.ord idx = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other _ hne with h | h <;> change ctx.w _ = _ at h <;> omega
  have hw_bo4 : ctx.w ctx.c_bo = 4 := hbo_eq ▸ hw4
  have hU_bo : ctx.U ctx.c_bo = ctx.bother := ctx.hbo_eq_U hw_bo4
  have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
    have h0bo : (0 : Fin 6) = ctx.c_bo := by
      by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
    rw [h0bo] at h7; omega
  have hforb1_eq : ∀ v : Fin 13, ctx.forbid1 v = ctx.forbid0 v := fun v => by
    dsimp only [forbid1]; rw [if_neg (fun h => hw0_ne7 h.2)]
  have hsm_card : ctx.small.card = 2 := by have := ctx.hsmall_card; rw [hn9] at this; exact this
  have hbig_card : ctx.big.card = 4 := by have := ctx.hbig_card; rw [hn9] at this; exact this
  have hbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  obtain ⟨c5, hc5_mem⟩ := card_pos.mp (by rw [card_erase_of_mem hbo_sm, hsm_card]; omega : 0 < (ctx.small.erase ctx.c_bo).card)
  have hc5_ne : c5 ≠ ctx.c_bo := (mem_erase.mp hc5_mem).1
  have hc5_sm : c5 ∈ ctx.small := (mem_erase.mp hc5_mem).2
  have hw5 : ctx.w c5 = 3 := by
    rw [hsmall_iff] at hc5_sm; rcases ctx.hw_other c5 hc5_ne with h | h <;> change ctx.w c5 = _ at h <;> omega
  have hsm_eq : ctx.small = {ctx.c_bo, c5} := by
    refine (eq_of_subset_of_card_le (insert_subset hbo_sm (singleton_subset_iff.mpr hc5_sm)) ?_).symm
    rw [card_pair hc5_ne.symm, hsm_card]
  have hidx_lt5 : idx < ctx.ord.symm c5 := by
    by_contra hge; push Not at hge
    have h1 := ctx.hord_w_anti hge
    rw [Equiv.apply_symm_apply] at h1; omega
  have hbig_w6 : ∀ x ∈ ctx.big, ctx.w x = 6 := fun x hx => by
    have hne : x ≠ ctx.c_bo := fun h => by rw [hbig_iff, h] at hx; omega
    rw [hbig_iff] at hx; rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
  have hload_bo_le4 : ctx.load ctx.c_bo ≤ 4 := ctx.hload_le4_of_n9 opt.hS_card hn9 ctx.c_bo
  intro b
  by_cases hb0 : b = 0
  · subst hb0
    have hemp : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 0) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hv h0; have := ctx.hscore_pos opt.hS_card opt.hS_forced opt.hS_disj idx v (mem_filter.mp hv).2; omega
    rw [hemp]; simp
  by_cases hb4 : 4 ≤ b
  · exact (card_filter_le _ _).trans (by rw [hbo_eq]; change ctx.load ctx.c_bo ≤ b; omega)
  by_cases hb1 : b = 1
  · subst hb1
    have hemp : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 1) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hsc; dsimp only [score, base] at hsc; rw [hw4] at hsc; split_ifs at hsc <;> omega
    rw [hemp]; simp
  by_cases hb2 : b = 2
  · subst hb2
    -- Every v ∈ A c_bo with score idx v ≤ 2 has v ∈ bstarNoS0 and c5 ∉ S v, which forces v ∈ U c5!
    -- Hence card ≤ |bstar ∩ U c5| ≤ 1 ≤ 2!
    have hsub : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 2) ⊆ ctx.bstar ∩ ctx.U c5 := by
      intro v hv
      have hvA : ctx.c_bo ∈ ctx.S v := hbo_eq ▸ (mem_filter.mp (mem_filter.mp hv).1).2
      have hsc := (mem_filter.mp hv).2
      dsimp only [score, base] at hsc; rw [hw4] at hsc
      have hvb0 : v ∈ ctx.bstarNoS0 := by
        by_contra hnb
        have : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨h1, h2⟩ => hnb (mem_erase.mpr ⟨h2, h1⟩)
        rw [if_neg this] at hsc; omega
      have h1 : v ∈ ctx.bstar ∧ v ≠ ctx.s0 := ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩
      rw [if_pos h1] at hsc
      have hfut0 : ctx.fut idx v = 0 := by omega
      have hc5_notS : c5 ∉ ctx.S v := fun hc5 => by
        have hpos : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm c5,
          mem_filter.mpr ⟨mem_univ _, hidx_lt5, by rw [Equiv.apply_symm_apply]; exact hc5⟩⟩
        omega
      refine mem_inter.mpr ⟨h1.1, ?_⟩
      by_contra hvnotU5
      have hpos := ctx.hneed_pos_of_mem_S opt hvA
      have hvnb : v ∉ ctx.bother := hU_bo ▸ ctx.hnot_U_of_mem_S opt hvA
      have hvp := ctx.hbstarNoS0_not_bother_props hvb0 hvnb hpos
      have hsmf_eq : ctx.smFree v = {ctx.c_bo, c5} := by
        ext x; simp only [smFree, mem_sdiff, hsm_eq, mem_insert, mem_singleton, hforb1_eq v, forbid0, mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, ctx.hnot_U_of_mem_S opt hvA⟩
          · exact ⟨Or.inr rfl, hvnotU5⟩
      have hsmf_card : (ctx.smFree v).card = 2 := by rw [hsmf_eq, card_pair hc5_ne.symm]
      by_cases hn2 : ctx.need v ≤ 2
      · have hforb_big : ctx.big ⊆ ctx.forbid v := by
          dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hvb0, by omega⟩]; exact subset_union_right
        have hS_sub_sm : ctx.S v ⊆ ctx.smFree v := fun x hx => by
          have hnf := disjoint_left.mp (opt.hS_disj v) hx
          have hxsm : x ∈ ctx.small := (ctx.hsmall_or_big x).resolve_right (fun hb => hnf (hforb_big hb))
          have hnf1 : x ∉ ctx.forbid1 v := fun hf1 => by
            apply hnf; dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hvb0, by omega⟩]; exact mem_union_left _ hf1
          exact mem_sdiff.mpr ⟨hxsm, hnf1⟩
        have hS_eq : ctx.S v = ctx.smFree v := eq_of_subset_of_card_le hS_sub_sm (by rw [opt.hS_card v, hsmf_card]; omega)
        exact hc5_notS (hS_eq.symm ▸ (hsmf_eq.symm ▸ by simp))
      · have hc5_forced : c5 ∈ ctx.forced v := by
          dsimp only [forced]; rw [if_neg (by omega), if_pos ⟨hvb0, by omega⟩, hsmf_eq]; simp
        exact hc5_notS (opt.hS_forced v hc5_forced)
    exact (card_le_card hsub).trans ((ctx.hbstar_lin hc5_sm).trans (by omega))
  · have hb3 : b = 3 := by omega
    subst hb3
    by_contra hgt; push Not at hgt
    have hload_bo4 : ctx.load ctx.c_bo = 4 := by
      have hle := card_filter_le (ctx.A (ctx.ord idx)) (fun v => ctx.score idx v ≤ 3)
      rw [hbo_eq] at hle hgt; change _ ≤ ctx.load ctx.c_bo at hle; omega
    have hF3_eq : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 3) = ctx.A ctx.c_bo := by
      rw [hbo_eq] at hgt ⊢
      exact eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load ctx.c_bo ≤ _; omega)
    have hAbo_d3_2 : ∀ v ∈ ctx.A ctx.c_bo, ctx.d3 v = 2 := fun v hv => by
      have hsub : ctx.A ctx.c_bo ⊆ Finset.univ.filter (fun x : Fin 13 => ctx.d3 x ≤ 2) :=
        fun x hx => mem_filter.mpr ⟨mem_univ x, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx).2)⟩
      have h1 : ∀ x ∈ ctx.A ctx.c_bo, 1 ≤ 3 - ctx.d3 x := fun x hx => by
        have := (mem_filter.mp (hsub hx)).2; omega
      by_contra hne
      have hge2 : 2 ≤ 3 - ctx.d3 v := by have := (mem_filter.mp (hsub hv)).2; omega
      have hgt4 : 5 ≤ ∑ x ∈ ctx.A ctx.c_bo, (3 - ctx.d3 x) := by
        rw [← add_sum_erase _ _ hv]
        have hr : 3 ≤ ∑ x ∈ (ctx.A ctx.c_bo).erase v, (3 - ctx.d3 x) := by
          calc 3 = ((ctx.A ctx.c_bo).erase v).card := by rw [card_erase_of_mem hv]; change 3 = ctx.load ctx.c_bo - 1; omega
            _ = ∑ _x ∈ (ctx.A ctx.c_bo).erase v, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ x ∈ (ctx.A ctx.c_bo).erase v, (3 - ctx.d3 x) := sum_le_sum fun x hx => h1 x (mem_erase.mp hx).2
        omega
      have hle4 := (sum_le_sum_of_subset_of_nonneg (subset_univ (ctx.A ctx.c_bo)) (f := fun x => 3 - ctx.d3 x) fun _ _ _ => Nat.zero_le _).trans (le_of_eq (ctx.hsum_def_n9 hn9))
      omega
    have hout_d3_3 : ∀ v : Fin 13, v ∉ ctx.A ctx.c_bo → ctx.d3 v = 3 := fun v hnv => by
      have hsub : ctx.A ctx.c_bo ⊆ Finset.univ.filter (fun x : Fin 13 => ctx.d3 x ≤ 2) :=
        fun x hx => mem_filter.mpr ⟨mem_univ x, by have := hAbo_d3_2 x hx; omega⟩
      have heq : ctx.A ctx.c_bo = Finset.univ.filter (fun x : Fin 13 => ctx.d3 x ≤ 2) :=
        eq_of_subset_of_card_le hsub (by change _ ≤ ctx.load ctx.c_bo; have := ctx.hcard_d3_le2_n9 hn9; omega)
      have hnot : v ∉ Finset.univ.filter (fun x : Fin 13 => ctx.d3 x ≤ 2) := heq ▸ hnv
      have hle := ctx.hdeg v; change ctx.d3 v ≤ 3 at hle
      simp only [mem_filter, mem_univ, true_and, not_le] at hnot; omega
    have hAc5_sub_b0 : ctx.A c5 ⊆ ctx.A ctx.c_bo ∩ ctx.bstarNoS0 := fun v hv => by
      have hvAbo : v ∈ ctx.A ctx.c_bo := by
        by_contra hno; have hd3 := hout_d3_3 v hno
        have hd2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2); omega
      refine mem_inter.mpr ⟨hvAbo, ?_⟩
      have hvF : v ∈ (ctx.A (ctx.ord idx)).filter fun x : Fin 13 => ctx.score idx x ≤ 3 := hF3_eq.symm ▸ hvAbo
      have hsc := (mem_filter.mp hvF).2
      have hfut1 : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm c5,
        mem_filter.mpr ⟨mem_univ _, hidx_lt5, by rw [Equiv.apply_symm_apply]; exact (mem_filter.mp hv).2⟩⟩
      dsimp only [score, base] at hsc; rw [hw4] at hsc
      by_contra hnb
      have : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨h1, h2⟩ => hnb (mem_erase.mpr ⟨h2, h1⟩)
      rw [if_neg this] at hsc; omega
    have hAbo_sub_Ac5Uc5 : ctx.A ctx.c_bo ⊆ ctx.A c5 ∪ ctx.U c5 := fun v hv => by
      by_cases hc5S : c5 ∈ ctx.S v
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hc5S⟩)
      · refine mem_union_right _ ?_
        by_contra hvnotU5
        have hvA := (mem_filter.mp hv).2
        have hpos := ctx.hneed_pos_of_mem_S opt hvA
        have hvnb : v ∉ ctx.bother := hU_bo ▸ ctx.hnot_U_of_mem_S opt hvA
        have hload5_le3 : ctx.load c5 ≤ 3 :=
          (card_le_card hAc5_sub_b0).trans ((card_le_card inter_subset_right).trans
            (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]))
        have hc5_notf : c5 ∉ ctx.forbid v := by
          dsimp only [forbid]; rw [if_neg (by omega)]
          split_ifs
          · rw [mem_union, not_or]; exact ⟨by rw [hforb1_eq v]; exact fun h => hvnotU5 (mem_filter.mp h).2,
              fun h => disjoint_left.mp ctx.hdisj_sm_big hc5_sm h⟩
          · rw [hforb1_eq v]; exact fun h => hvnotU5 (mem_filter.mp h).2
        have hbo_notf : ctx.c_bo ∉ ctx.forced v := by
          dsimp only [forced]; rw [if_neg (by omega)]
          split_ifs with h
          · exfalso
            have hvp := ctx.hbstarNoS0_not_bother_props h.1 hvnb hpos
            have hd2 := hAbo_d3_2 v hv
            have hu_eq := ctx.hd3_eq_uCnt v; rw [if_pos (mem_erase.mp h.1).2] at hu_eq
            have hneed2 : ctx.need v = 2 := by omega
            have hsub : ({ctx.c_bo, c5} : Finset (Fin 6)) ⊆ ctx.smFree v :=
              insert_subset (mem_sdiff.mpr ⟨hbo_sm, by rw [hforb1_eq v]; exact fun hf => ctx.hnot_U_of_mem_S opt hvA (mem_filter.mp hf).2⟩)
                (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hc5_sm, by rw [hforb1_eq v]; exact fun hf => hvnotU5 (mem_filter.mp hf).2⟩))
            have hc := card_le_card hsub; rw [card_pair hc5_ne.symm] at hc; omega
          · exact notMem_empty _
        have hE1 := move1_E1_bound ctx.w ctx.forbid ctx.forced ctx.need ctx.S
          ⟨opt.hS_card, opt.hS_forced, opt.hS_disj⟩ opt.hminE1 v ctx.c_bo c5 hvA hbo_notf hc5S hc5_notf
        change ctx.load ctx.c_bo + ctx.w ctx.c_bo ≤ ctx.load c5 + ctx.w c5 + 1 at hE1; omega
    have hload5_ge1 : 1 ≤ ctx.load c5 := by
      have h1 := (card_le_card hAbo_sub_Ac5Uc5).trans (card_union_le _ _)
      change ctx.load ctx.c_bo ≤ ctx.load c5 + ctx.w c5 at h1; omega
    obtain ⟨u, hu⟩ := card_pos.mp (by change 0 < ctx.load c5; omega : 0 < (ctx.A c5).card)
    have huAbo := (mem_inter.mp (hAc5_sub_b0 hu)).1
    have hub0 := (mem_inter.mp (hAc5_sub_b0 hu)).2
    have huA := (mem_filter.mp huAbo).2
    have hunb : u ∉ ctx.bother := hU_bo ▸ ctx.hnot_U_of_mem_S opt huA
    have hup := ctx.hbstarNoS0_not_bother_props hub0 hunb (ctx.hneed_pos_of_mem_S opt huA)
    have hsum_big_le2 : ∑ x ∈ ctx.big, ctx.load x ≤ 2 := by
      have hsp : ∑ x : Fin 6, ctx.load x = (∑ x ∈ ctx.small, ctx.load x) + ∑ x ∈ ctx.big, ctx.load x := by
        rw [← sum_union ctx.hdisj_sm_big]
        congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
      rw [hsm_eq, sum_pair hc5_ne.symm] at hsp
      have h1 := ctx.hsum_load_eq_sum_need opt.hS_card
      have h2 := ctx.hsum_need; rw [hn9, if_neg (by omega)] at h2; omega
    have hzeros_ge2 : 2 ≤ (ctx.big.filter fun x => ctx.load x = 0).card := by
      have hnz : (ctx.big.filter fun x => ¬ ctx.load x = 0).card ≤ ∑ x ∈ ctx.big, ctx.load x := by
        calc (ctx.big.filter fun x => ¬ ctx.load x = 0).card
            = ∑ _x ∈ ctx.big.filter (fun x => ¬ ctx.load x = 0), 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ ctx.big.filter (fun x => ¬ ctx.load x = 0), ctx.load x :=
              sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
          _ ≤ ∑ x ∈ ctx.big, ctx.load x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      have htot := card_filter_add_card_filter_not (s := ctx.big) (p := fun x => ctx.load x = 0)
      omega
    obtain ⟨b1, hb1m, b2, hb2m, hb12⟩ := one_lt_card.mp (by omega : 1 < (ctx.big.filter fun x => ctx.load x = 0).card)
    have hb1_big := (mem_filter.mp hb1m).1; have hb1_l0 := (mem_filter.mp hb1m).2
    have hb2_big := (mem_filter.mp hb2m).1; have hb2_l0 := (mem_filter.mp hb2m).2
    -- Look at u ∈ A c5 ⊆ A c_bo ∩ bstarNoS0: u has d3 u = 2 => uCnt u = 1, need u = 2, S u = {c_bo, c5}!
    -- Wait: u ∉ U c5 (c5 ∈ S u), u ∉ U c_bo (c_bo ∈ S u), so smFree u = {c_bo, c5} (card 2 = need u)!
    -- So big ⊆ forbid u! Wait: we can't move u to b1, b2 because b1, b2 ∈ forbid u!!
    -- INSTEAD, pick a vertex v ∈ A c_bo \ bstarNoS0! (Card ≥ 4 - 3 = 1!)
    -- Wait: for v ∈ A c_bo \ bstarNoS0: c_bo ∉ forced v AND big ⊈ forbid v (forbid v = forbid0 v)!
    -- So v ∈ U b1 ∩ U b2 AND v ∈ U c5 (since v ∉ A c5 ⊆ bstarNoS0, by hAbo_sub_Ac5Uc5)!!
    -- THEREFORE uCnt v ≥ 3 (b1, b2, c5 ∈ forbid0 v) => d3 v ≥ 3, CONTRADICTING hAbo_d3_2 v (d3 v = 2)!!
    obtain ⟨v, hv⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0
      have h2 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
      change _ + _ = ctx.load ctx.c_bo at h1; omega : 0 < (ctx.A ctx.c_bo \ ctx.bstarNoS0).card)
    have hvAbo := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
    have hvA := (mem_filter.mp hvAbo).2
    have hvnotAc5 : v ∉ ctx.A c5 := fun h => hvnb0 (mem_inter.mp (hAc5_sub_b0 h)).2
    have hvUc5 : v ∈ ctx.U c5 := (mem_union.mp (hAbo_sub_Ac5Uc5 hvAbo)).resolve_left hvnotAc5
    have hv_in_U0 : ∀ b0 ∈ ctx.big, ctx.load b0 = 0 → v ∈ ctx.U b0 := fun b0 hb0b hb0l => by
      by_contra hvnotUb0
      have hpos := ctx.hneed_pos_of_mem_S opt hvA
      have hb0_notS : b0 ∉ ctx.S v := fun h => by
        have : 1 ≤ ctx.load b0 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
      have hb0_notf : b0 ∉ ctx.forbid v := by
        rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 hpos, hforb1_eq v]; exact fun h => hvnotUb0 (mem_filter.mp h).2
      have hE1 := move1_E1_bound ctx.w ctx.forbid ctx.forced ctx.need ctx.S
        ⟨opt.hS_card, opt.hS_forced, opt.hS_disj⟩ opt.hminE1 v ctx.c_bo b0 hvA
        (ctx.hnot_forced_of_not_bstarNoS0 hvnb0 ctx.c_bo) hb0_notS hb0_notf
      have hwb0 := hbig_w6 b0 hb0b
      change ctx.load ctx.c_bo + ctx.w ctx.c_bo ≤ ctx.load b0 + ctx.w b0 + 1 at hE1; omega
    have hvUb1 := hv_in_U0 b1 hb1_big hb1_l0
    have hvUb2 := hv_in_U0 b2 hb2_big hb2_l0
    have hu3 : 3 ≤ ctx.uCnt v := by
      have hne1 : c5 ≠ b1 := fun h => disjoint_left.mp ctx.hdisj_sm_big hc5_sm (h ▸ hb1_big)
      have hne2 : c5 ≠ b2 := fun h => disjoint_left.mp ctx.hdisj_sm_big hc5_sm (h ▸ hb2_big)
      have hsub : ({c5, b1, b2} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hvUc5⟩)
          (insert_subset (mem_filter.mpr ⟨mem_univ _, hvUb1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvUb2⟩)))
      have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hb12] at hc; exact hc
    have hu_eq := ctx.hd3_eq_uCnt v; have hd2 := hAbo_d3_2 v hvAbo; omega

/-- Universal cut-sum bound for `n3 = 9` when `R ⊆ big` and either `|R| ≤ 3` with `(w 0 = 7 → 0 ∈ R)` OR `|R| ≤ 2`. -/
lemma hsum_R_load_le_n9_big (ctx : H4Ctx) (opt : H4Opt ctx) (hn9 : ctx.n3 = 9)
    (R : Finset (Fin 6)) (hR_big : ∀ x ∈ R, x ∈ ctx.big)
    (hR_cond : (R.card ≤ 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)) ∨ R.card ≤ 2)
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v) :
    ∑ x ∈ R, ctx.load x ≤ 4 := by
  have hsum_eq : ∑ x ∈ R, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ R).card := by
    calc ∑ x ∈ R, ctx.load x = ∑ x ∈ R, ∑ v : Fin 13, if x ∈ ctx.S v then 1 else 0 :=
          sum_congr rfl fun x _ => by rw [load, card_filter]
      _ = ∑ v : Fin 13, ∑ x ∈ R, if x ∈ ctx.S v then 1 else 0 := sum_comm
      _ = ∑ v : Fin 13, (ctx.S v ∩ R).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
  have hpt : ∀ v : Fin 13, (ctx.S v ∩ R).card + ctx.d3 v ≤ 3 := fun v => by
    by_cases hemp : (ctx.S v ∩ R).card = 0
    · have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (ctx.S v ∩ R).card)
    have hcS := (mem_inter.mp hc).1; have hcR := (mem_inter.mp hc).2
    have hpos := ctx.hneed_pos_of_mem_S opt hcS
    have hc_big := hR_big c hcR
    have hnf := ctx.hnot_forced_of_big hc_big v
    have hforb_eq : ctx.forbid v = ctx.forbid1 v := ctx.hforbid_of_big_mem_S opt hcS hc_big
    let outSafe : Finset (Fin 6) := if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R then (Finset.univ \ R).erase 0 else Finset.univ \ R
    have hout_ge3 : 3 ≤ outSafe.card := by
      dsimp only [outSafe]; split_ifs with h
      · rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ 0, h.2⟩), card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
        rcases hR_cond with ⟨_, h0⟩ | h2
        · exact absurd (h0 h.1) h.2
        · omega
      · rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
        rcases hR_cond with ⟨h3, _⟩ | h2 <;> omega
    have hcov : outSafe ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
      have hy_notR : y ∉ R := by
        dsimp only [outSafe] at hy; split_ifs at hy
        · exact (mem_sdiff.mp (mem_erase.mp hy).2).2
        · exact (mem_sdiff.mp hy).2
      rcases hR_cut c hcR v hcS hnf y hy_notR with hS | hF
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hy_notR⟩)
      · refine mem_union_right _ ?_
        rw [hforb_eq] at hF; dsimp only [forbid1] at hF
        split_ifs at hF with h0
        · rcases mem_insert.mp hF with rfl | hf0
          · exfalso; dsimp only [outSafe] at hy
            by_cases h0R : (0 : Fin 6) ∈ R
            · exact hy_notR h0R
            · rw [if_pos ⟨h0.2, h0R⟩] at hy; exact (mem_erase.mp hy).1 rfl
          · exact hf0
        · exact hF
    have hcard_out : 3 ≤ (ctx.S v \ R).card + ctx.uCnt v :=
      hout_ge3.trans ((card_le_card hcov).trans (card_union_le _ _))
    have hS_sp := card_sdiff_add_card_inter (ctx.S v) R
    rw [opt.hS_card v] at hS_sp
    have hu := ctx.hd3_eq_uCnt v
    dsimp only [need, d2, base] at hpos hS_sp
    by_cases hvs : v = ctx.s0
    · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
        simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp <;> omega
    · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
        simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp <;> omega
  have hs := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt v
  rw [sum_add_distrib, ← hsum_eq, ctx.hsum_d3, hn9, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

set_option maxHeartbeats 800000 in
/-- For `n3 = 9`, every `w = 6` color has `load c ≤ 2`. -/
lemma hload_u6_le2_n9 (ctx : H4Ctx) (opt : H4Opt ctx) (hn9 : ctx.n3 = 9)
    (c : Fin 6) (hw6 : ctx.w c = 6) : ctx.load c ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hc_big : c ∈ ctx.big := by rw [hbig_iff]; omega
  obtain ⟨R, hcR, hR_L, _, _, hR_cut⟩ := opt.hcut_all c
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_big_load_ge2 opt hc_big (by omega) R hcR hR_cut
  have hsum_load_le8 : ∑ x : Fin 6, ctx.load x ≤ 8 := by
    have h1 := ctx.hsum_load_eq_sum_need opt.hS_card
    have h2 := ctx.hsum_need; rw [hn9] at h2; split_ifs at h2 <;> omega
  have hR_no_w3 : ∀ x ∈ R, ctx.w x ≠ 3 := fun x hx hw3 => by
    have hL := hR_L x hx; have hl4 := ctx.hload_le4_of_n9 opt.hS_card hn9 x
    dsimp only [Lval] at hL; omega
  by_cases hbo_in_R : ctx.c_bo ∈ R ∧ ctx.w ctx.c_bo = 4
  · have hLbo := hR_L ctx.c_bo hbo_in_R.1; dsimp only [Lval] at hLbo
    have hload_bo4 : 4 ≤ ctx.load ctx.c_bo := by omega
    have hne : ctx.c_bo ≠ c := fun h => by rw [h] at hbo_in_R; omega
    have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
      have h0bo : (0 : Fin 6) = ctx.c_bo := by
        by_contra hne0; rcases ctx.hw_other 0 hne0 with h | h <;> change ctx.w 0 = _ at h <;> omega
      rw [h0bo] at h7; omega
    have hR_eq : R = {c, ctx.c_bo} := by
      refine (eq_of_subset_of_card_le (insert_subset hcR (singleton_subset_iff.mpr hbo_in_R.1)) ?_).symm
      rw [card_pair hne.symm]
      by_contra hgt2; push Not at hgt2
      obtain ⟨x, hx⟩ := card_pos.mp (by
        have := card_sdiff_add_card_eq_card (insert_subset hcR (singleton_subset_iff.mpr hbo_in_R.1))
        rw [card_pair hne.symm] at this; omega : 0 < (R \ {c, ctx.c_bo}).card)
      have hxR := (mem_sdiff.mp hx).1
      have hxne1 : x ≠ c := fun h => (mem_sdiff.mp hx).2 (by simp [h])
      have hxne2 : x ≠ ctx.c_bo := fun h => (mem_sdiff.mp hx).2 (by simp [h])
      have hwx : ctx.w x = 6 := by
        have hnw3 := hR_no_w3 x hxR
        rcases ctx.hw_other x hxne2 with h | h <;> change ctx.w x = _ at h <;> omega
      have hLx := hR_L x hxR; dsimp only [Lval] at hLx
      have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({c, ctx.c_bo, x} : Finset (Fin 6))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
      rw [sum_insert (by simp [hne.symm, hxne1.symm]), sum_pair hxne2.symm] at hs; omega
    have hzeros_ge2 : 2 ≤ ((ctx.big.erase c).filter fun x => ctx.load x = 0).card := by
      have hbc : ctx.big.card = 4 := by have := ctx.hbig_card; rw [hn9] at this; exact this
      have hbe3 : (ctx.big.erase c).card = 3 := by rw [card_erase_of_mem hc_big, hbc]
      have hsum_be : ∑ x ∈ ctx.big.erase c, ctx.load x ≤ 1 := by
        have hdisj : Disjoint ({c, ctx.c_bo} : Finset (Fin 6)) (ctx.big.erase c) := disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact (mem_erase.mp h2).1 rfl
          · rw [mem_singleton.mp h1'] at h2; have := (mem_erase.mp h2).2; rw [hbig_iff] at this; omega
        have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({c, ctx.c_bo} ∪ ctx.big.erase c)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
        rw [sum_union hdisj, sum_pair hne.symm] at hs; omega
      have hnz : ((ctx.big.erase c).filter fun x => ¬ ctx.load x = 0).card ≤ 1 := by
        calc ((ctx.big.erase c).filter fun x => ¬ ctx.load x = 0).card
            = ∑ _x ∈ (ctx.big.erase c).filter (fun x => ¬ ctx.load x = 0), 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ (ctx.big.erase c).filter (fun x => ¬ ctx.load x = 0), ctx.load x :=
              sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
          _ ≤ ∑ x ∈ ctx.big.erase c, ctx.load x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
          _ ≤ 1 := hsum_be
      have htot := card_filter_add_card_filter_not (s := ctx.big.erase c) (p := fun x => ctx.load x = 0)
      omega
    obtain ⟨b1, hb1m, b2, hb2m, hb12⟩ := one_lt_card.mp (by omega : 1 < ((ctx.big.erase c).filter fun x => ctx.load x = 0).card)
    have hb1_ne_c := (mem_erase.mp (mem_filter.mp hb1m).1).1; have hb1_big := (mem_erase.mp (mem_filter.mp hb1m).1).2
    have hb1_l0 := (mem_filter.mp hb1m).2
    have hb2_ne_c := (mem_erase.mp (mem_filter.mp hb2m).1).1; have hb2_big := (mem_erase.mp (mem_filter.mp hb2m).1).2
    have hb2_l0 := (mem_filter.mp hb2m).2
    have hb1_notR : b1 ∉ R := fun h => by
      rw [hR_eq] at h; rcases mem_insert.mp h with rfl | h'; exact hb1_ne_c rfl
      rw [mem_singleton.mp h'] at hb1_big; rw [hbig_iff] at hb1_big; omega
    have hb2_notR : b2 ∉ R := fun h => by
      rw [hR_eq] at h; rcases mem_insert.mp h with rfl | h'; exact hb2_ne_c rfl
      rw [mem_singleton.mp h'] at hb2_big; rw [hbig_iff] at hb2_big; omega
    have hsm_card : ctx.small.card = 2 := by have := ctx.hsmall_card; rw [hn9] at this; exact this
    have hbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
    obtain ⟨c5, hc5m⟩ := card_pos.mp (by rw [card_erase_of_mem hbo_sm, hsm_card]; omega : 0 < (ctx.small.erase ctx.c_bo).card)
    have hc5_ne := (mem_erase.mp hc5m).1; have hc5_sm := (mem_erase.mp hc5m).2
    have hc5_notR : c5 ∉ R := fun h => by
      rw [hR_eq] at h; rcases mem_insert.mp h with rfl | h'
      · exact disjoint_left.mp ctx.hdisj_sm_big hc5_sm hc_big
      · exact hc5_ne (mem_singleton.mp h')
    have hc5_l0_or_1 : ctx.load c5 ≤ 1 := by
      have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({c, ctx.c_bo, c5} : Finset (Fin 6))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
      have hc5_ne_c : c5 ≠ c := fun h => disjoint_left.mp ctx.hdisj_sm_big hc5_sm (h ▸ hc_big)
      rw [sum_insert (by simp [hne.symm, hc5_ne_c.symm]), sum_pair hc5_ne.symm] at hs; omega
    obtain ⟨v, hv⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (ctx.A c) (ctx.A c5)
      have h2 : (ctx.A c ∩ ctx.A c5).card ≤ 1 := (card_le_card inter_subset_right).trans hc5_l0_or_1
      change _ + _ = ctx.load c at h1; omega : 0 < (ctx.A c \ ctx.A c5).card)
    have hvAc := (mem_sdiff.mp hv).1; have hvnot5 := (mem_sdiff.mp hv).2
    have hvcS : c ∈ ctx.S v := (mem_filter.mp hvAc).2
    have hvc5 : c5 ∉ ctx.S v := fun h => hvnot5 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hforb_eq : ctx.forbid v = ctx.forbid0 v := by
      rw [ctx.hforbid_of_big_mem_S opt hvcS hc_big]; dsimp only [forbid1]; rw [if_neg (fun h => hw0_ne7 h.2)]
    have hnf := ctx.hnot_forced_of_big hc_big v
    have hvb1 : b1 ∈ ctx.forbid0 v := by
      rcases hR_cut c hcR v hvcS hnf b1 hb1_notR with hS | hF
      · exfalso; have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS⟩⟩; omega
      · exact hforb_eq ▸ hF
    have hvb2 : b2 ∈ ctx.forbid0 v := by
      rcases hR_cut c hcR v hvcS hnf b2 hb2_notR with hS | hF
      · exfalso; have : 1 ≤ ctx.load b2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS⟩⟩; omega
      · exact hforb_eq ▸ hF
    have hvc5U : c5 ∈ ctx.forbid0 v := by
      rcases hR_cut c hcR v hvcS hnf c5 hc5_notR with hS | hF
      · exact absurd hS hvc5
      · exact hforb_eq ▸ hF
    have hu3 : 3 ≤ ctx.uCnt v := by
      have hne1 : c5 ≠ b1 := fun h => disjoint_left.mp ctx.hdisj_sm_big hc5_sm (h ▸ hb1_big)
      have hne2 : c5 ≠ b2 := fun h => disjoint_left.mp ctx.hdisj_sm_big hc5_sm (h ▸ hb2_big)
      have hsub : ({c5, b1, b2} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
        insert_subset hvc5U (insert_subset hvb1 (singleton_subset_iff.mpr hvb2))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hb12] at hc; exact hc
    have hu_eq := ctx.hd3_eq_uCnt v
    have hd2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hvcS); omega
  · have hR_big : ∀ x ∈ R, x ∈ ctx.big := fun x hx => by
      rcases ctx.hw_cases x with h | h | h | h
      · exact absurd h (hR_no_w3 x hx)
      · exfalso
        have hxbo : x = ctx.c_bo := by
          by_contra hne; rcases ctx.hw_other x hne with h' | h' <;> change ctx.w x = _ at h' <;> omega
        exact hbo_in_R ⟨hxbo ▸ hx, hxbo ▸ h⟩
      · rw [hbig_iff]; omega
      · rw [hbig_iff]; omega
    have hsm_card : ctx.small.card = 2 := by have := ctx.hsmall_card; rw [hn9] at this; exact this
    obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < ctx.small.card)
    have hsm_eq : ctx.small = {s1, s2} :=
      (eq_of_subset_of_card_le (insert_subset hs1 (singleton_subset_iff.mpr hs2)) (by rw [card_pair hs12, hsm_card])).symm
    have hsm_notR : s1 ∉ R ∧ s2 ∉ R := ⟨fun h => disjoint_left.mp ctx.hdisj_sm_big hs1 (hR_big s1 h),
      fun h => disjoint_left.mp ctx.hdisj_sm_big hs2 (hR_big s2 h)⟩
    -- Helper: if load s1 + load s2 ≤ 1, then ≥ 2 vertices of A c are in U s1 ∩ U s2, contradicting hsmall_lin!
    have hsm_sum_ge2 : 2 ≤ ctx.load s1 + ctx.load s2 := by
      by_contra hlt; push Not at hlt
      have h2 : 2 ≤ (ctx.A c \ (ctx.A s1 ∪ ctx.A s2)).card := by
        have h1 := card_sdiff_add_card_inter (ctx.A c) (ctx.A s1 ∪ ctx.A s2)
        have hu : (ctx.A c ∩ (ctx.A s1 ∪ ctx.A s2)).card ≤ (ctx.A s1).card + (ctx.A s2).card :=
          (card_le_card inter_subset_right).trans (card_union_le (ctx.A s1) (ctx.A s2))
        change _ + _ = ctx.load c at h1; change _ ≤ ctx.load s1 + ctx.load s2 at hu; omega
      have hsub : ctx.A c \ (ctx.A s1 ∪ ctx.A s2) ⊆ ctx.U s1 ∩ ctx.U s2 := fun v hv => by
        have hvcS : c ∈ ctx.S v := (mem_filter.mp (mem_sdiff.mp hv).1).2
        have hnot1 : s1 ∉ ctx.S v := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
        have hnot2 : s2 ∉ ctx.S v := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
        exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsm_notR.1 hs1 v hvcS).resolve_left hnot1,
          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsm_notR.2 hs2 v hvcS).resolve_left hnot2⟩
      have hle1 := (card_le_card hsub).trans (ctx.hsmall_lin hs1 hs2 hs12); omega
    have hsum_R_le6 : ∑ z ∈ R, ctx.load z ≤ 6 := by
      have hsp : ∑ z : Fin 6, ctx.load z = (∑ z ∈ ctx.small, ctx.load z) + ∑ z ∈ ctx.big, ctx.load z := by
        rw [← sum_union ctx.hdisj_sm_big]
        congr 1; ext z; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big z
      rw [hsm_eq, sum_pair hs12] at hsp
      have hle := sum_le_sum_of_subset_of_nonneg hR_big (f := ctx.load) fun _ _ _ => Nat.zero_le _
      omega
    -- Check |R| ≥ 4 or |R| = 3 with (w 0 = 7 ∧ 0 ∉ R): every x ∈ R \ {c} has w x = 6 (load ≥ 2) except at most c_bo (load ≥ 1)!
    -- If |R| = 4: ∑_{R} load ≥ 3 + 1 + 2 + 2 = 8 > 6!
    -- If |R| = 3 and w 0 = 7 and 0 ∉ R: ALL 3 of R have w = 6, so ∑_{R} load ≥ 3 + 2 + 2 = 7 > 6!
    -- Otherwise hsum_R_load_le_n9_big applies and gives ∑_{R} load ≤ 4!
    by_cases hcond : (R.card ≤ 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)) ∨ R.card ≤ 2
    · have hsumR := ctx.hsum_R_load_le_n9_big opt hn9 R hR_big hcond hR_cut
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hcR]; omega : 0 < (R.erase c).card)
      have hx_ne := (mem_erase.mp hx).1; have hxR := (mem_erase.mp hx).2
      have hLx := hR_L x hxR; dsimp only [Lval] at hLx
      by_cases hwx7 : ctx.w x = 7
      · have hx0 : x = 0 := by
          have hxbo : x = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
          have h0_ge := ctx.hw_anti 0 x (Fin.zero_le x); change ctx.w x ≤ ctx.w 0 at h0_ge
          have h0_le : ctx.w 0 ≤ 7 := by rcases ctx.hw_cases 0 with h | h | h | h <;> omega
          have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          exact hxbo.trans h0bo.symm
        have hR2_eq : R.card = 2 := by
          by_contra hne2
          have hR3_eq : R.card = 3 := by rcases hcond with ⟨h3, _⟩ | h2 <;> omega
          obtain ⟨y, hy⟩ := card_pos.mp (by
            have h1 := card_sdiff_add_card_eq_card (insert_subset hcR (singleton_subset_iff.mpr hxR))
            rw [card_pair hx_ne.symm] at h1; omega : 0 < (R \ {c, x}).card)
          have hyR := (mem_sdiff.mp hy).1
          have hy_ne_x : y ≠ x := fun h => (mem_sdiff.mp hy).2 (by simp [h])
          have hy_ne_c : y ≠ c := fun h => (mem_sdiff.mp hy).2 (by simp [h])
          have hxbo : x = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
          have hwy6 : ctx.w y = 6 := by
            have hyb := hR_big y hyR; rw [hbig_iff] at hyb
            rcases ctx.hw_other y (hxbo ▸ hy_ne_x) with h | h <;> change ctx.w y = _ at h <;> omega
          have hLy := hR_L y hyR; dsimp only [Lval] at hLy
          have hs := sum_le_sum_of_subset_of_nonneg (insert_subset hcR (insert_subset hxR (singleton_subset_iff.mpr hyR))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hx_ne.symm, hy_ne_c.symm]), sum_pair hy_ne_x.symm] at hs; omega
        -- |R| = 2 and 0 = x ∈ R, so forbid1 v \ R = forbid0 v \ R and |univ \ R| = 4!
        -- Hence every v ∈ A c gets |S v ∩ R| + d3 v ≤ 2, so ∑_{R} load ≤ 4 - load c ≤ 1 < 3!
        have hsum_eq : ∑ z ∈ R, ctx.load z = ∑ v : Fin 13, (ctx.S v ∩ R).card := by
          calc ∑ z ∈ R, ctx.load z = ∑ z ∈ R, ∑ v : Fin 13, if z ∈ ctx.S v then 1 else 0 :=
                sum_congr rfl fun z _ => by rw [load, card_filter]
            _ = ∑ v : Fin 13, ∑ z ∈ R, if z ∈ ctx.S v then 1 else 0 := sum_comm
            _ = ∑ v : Fin 13, (ctx.S v ∩ R).card := sum_congr rfl fun v _ => by
                rw [← card_filter]; congr 1; ext z; simp [mem_filter, mem_inter, and_comm]
        have hpt2 : ∀ v : Fin 13, (ctx.S v ∩ R).card + ctx.d3 v ≤ 3 - (if v ∈ ctx.A c then 1 else 0) := fun v => by
          by_cases hvA : v ∈ ctx.A c
          · rw [if_pos hvA]
            have hvcS : c ∈ ctx.S v := (mem_filter.mp hvA).2
            have hpos := ctx.hneed_pos_of_mem_S opt hvcS
            have hnf := ctx.hnot_forced_of_big hc_big v
            have hforb_eq : ctx.forbid v = ctx.forbid1 v := ctx.hforbid_of_big_mem_S opt hvcS hc_big
            have hcov : Finset.univ \ R ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
              have hynR := (mem_sdiff.mp hy).2
              rcases hR_cut c hcR v hvcS hnf y hynR with hS | hF
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hynR⟩)
              · rw [hforb_eq] at hF; dsimp only [forbid1] at hF
                split_ifs at hF
                · rcases mem_insert.mp hF with rfl | hf0
                  · exact absurd (hx0 ▸ hxR) hynR
                  · exact mem_union_right _ hf0
                · exact mem_union_right _ hF
            have hcard_out : 4 ≤ (ctx.S v \ R).card + ctx.uCnt v := by
              have h1 := (card_le_card hcov).trans (card_union_le _ _)
              rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2_eq] at h1; exact h1
            have hS_sp := card_sdiff_add_card_inter (ctx.S v) R; rw [opt.hS_card v] at hS_sp
            have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hpos hS_sp
            by_cases hvs : v = ctx.s0
            · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
                simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp <;> omega
            · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
                simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp <;> omega
          · rw [if_neg hvA]
            by_cases hemp : (ctx.S v ∩ R).card = 0
            · have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
            obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (ctx.S v ∩ R).card)
            have hzS := (mem_inter.mp hz).1; have hzR := (mem_inter.mp hz).2
            have hpos := ctx.hneed_pos_of_mem_S opt hzS; have hzb := hR_big z hzR
            have hnf := ctx.hnot_forced_of_big hzb v
            have hforb_eq : ctx.forbid v = ctx.forbid1 v := ctx.hforbid_of_big_mem_S opt hzS hzb
            have hcov : Finset.univ \ R ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
              have hynR := (mem_sdiff.mp hy).2
              rcases hR_cut z hzR v hzS hnf y hynR with hS | hF
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hynR⟩)
              · rw [hforb_eq] at hF; dsimp only [forbid1] at hF
                split_ifs at hF
                · rcases mem_insert.mp hF with rfl | hf0
                  · exact absurd (hx0 ▸ hxR) hynR
                  · exact mem_union_right _ hf0
                · exact mem_union_right _ hF
            have hcard_out : 4 ≤ (ctx.S v \ R).card + ctx.uCnt v := by
              have h1 := (card_le_card hcov).trans (card_union_le _ _)
              rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2_eq] at h1; exact h1
            have hS_sp := card_sdiff_add_card_inter (ctx.S v) R; rw [opt.hS_card v] at hS_sp
            have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hpos hS_sp
            by_cases hvs : v = ctx.s0
            · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
                simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp <;> omega
            · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
                simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp <;> omega
        have hs := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt2 v
        have hrhs : ∑ v : Fin 13, (3 - if v ∈ ctx.A c then 1 else 0) = 39 - ctx.load c := by
          have h1 : ∑ v : Fin 13, (3 - if v ∈ ctx.A c then 1 else 0) + ∑ v : Fin 13, (if v ∈ ctx.A c then 1 else 0) = ∑ _v : Fin 13, 3 := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by split_ifs <;> omega
          rw [← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
          have h2 : (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.A c).card = ctx.load c := by
            congr 1; ext v; simp [A, mem_filter]
          rw [h2] at h1; omega
        rw [sum_add_distrib, ← hsum_eq, ctx.hsum_d3, hn9, hrhs] at hs
        have hcle : ctx.load c ≤ ∑ z ∈ R, ctx.load z := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hcR
        omega
      · have hwx6 : ctx.w x = 6 := by
          have hxb := hR_big x hxR; rcases ctx.hw_cases x with h | h | h | h <;> rw [hbig_iff] at hxb <;> omega
        have h2le : ctx.load c + ctx.load x ≤ ∑ z ∈ R, ctx.load z := by
          rw [← sum_pair hx_ne.symm]
          exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hxR)) fun _ _ _ => Nat.zero_le _
        omega
    · -- Either |R| = 4 (so ∑_R load ≥ 3 + 1 + 2 + 2 = 8 > 6) or (|R| = 3 ∧ w 0 = 7 ∧ 0 ∉ R, so ∑_R load ≥ 3 + 2 + 2 = 7 > 6)!
      push Not at hcond
      have hge7 : 7 ≤ ∑ z ∈ R, ctx.load z := by
        rw [← add_sum_erase R ctx.load hcR]
        by_cases hR3 : R.card = 3
        · have h07 : ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R := hcond.1 (le_of_eq hR3)
          have h0bo : (0 : Fin 6) = ctx.c_bo := by
            by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          have h2c : (R.erase c).card = 2 := by rw [card_erase_of_mem hcR, hR3]
          have hr : 4 ≤ ∑ z ∈ R.erase c, ctx.load z := by
            calc 4 = 2 * (R.erase c).card := by rw [h2c]
              _ = ∑ _z ∈ R.erase c, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ R.erase c, ctx.load z := sum_le_sum fun z hz => by
                  have hzR := (mem_erase.mp hz).2; have hzb := hR_big z hzR; rw [hbig_iff] at hzb
                  have hzne : z ≠ ctx.c_bo := fun h => h07.2 (h0bo ▸ h ▸ hzR)
                  have hwz6 : ctx.w z = 6 := by rcases ctx.hw_other z hzne with h | h <;> change ctx.w z = _ at h <;> omega
                  have hLz := hR_L z hzR; dsimp only [Lval] at hLz; omega
          omega
        · have hbc : ctx.big.card = 4 := by have := ctx.hbig_card; rw [hn9] at this; exact this
          have hR4 : R.card = 4 := by
            have hle := card_le_card hR_big; omega
          have h3c : (R.erase c).card = 3 := by rw [card_erase_of_mem hcR, hR4]
          by_cases hbo7 : ctx.w ctx.c_bo = 7
          · have hboR : ctx.c_bo ∈ R.erase c := by
              have hReq : R = ctx.big := eq_of_subset_of_card_le hR_big (by omega)
              exact mem_erase.mpr ⟨fun h => by rw [h] at hbo7; omega, hReq ▸ (by rw [hbig_iff]; omega)⟩
            rw [← add_sum_erase (R.erase c) ctx.load hboR]
            have hLbo := hR_L ctx.c_bo (mem_erase.mp hboR).2; dsimp only [Lval] at hLbo
            have hr : 4 ≤ ∑ z ∈ (R.erase c).erase ctx.c_bo, ctx.load z := by
              calc 4 = 2 * ((R.erase c).erase ctx.c_bo).card := by rw [card_erase_of_mem hboR, h3c]
                _ = ∑ _z ∈ (R.erase c).erase ctx.c_bo, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ z ∈ (R.erase c).erase ctx.c_bo, ctx.load z := sum_le_sum fun z hz => by
                    have hzne := (mem_erase.mp hz).1; have hzR := (mem_erase.mp (mem_erase.mp hz).2).2
                    have hzb := hR_big z hzR; rw [hbig_iff] at hzb
                    have hwz6 : ctx.w z = 6 := by rcases ctx.hw_other z hzne with h | h <;> change ctx.w z = _ at h <;> omega
                    have hLz := hR_L z hzR; dsimp only [Lval] at hLz; omega
            omega
          · have hr : 6 ≤ ∑ z ∈ R.erase c, ctx.load z := by
              calc 6 = 2 * (R.erase c).card := by rw [h3c]
                _ = ∑ _z ∈ R.erase c, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ z ∈ R.erase c, ctx.load z := sum_le_sum fun z hz => by
                    have hzR := (mem_erase.mp hz).2; have hzb := hR_big z hzR; rw [hbig_iff] at hzb
                    have hwz6 : ctx.w z = 6 := by
                      rcases ctx.hw_cases z with h | h | h | h
                      · omega
                      · omega
                      · exact h
                      · exfalso; have hzb' : z = ctx.c_bo := by
                          by_contra hne; rcases ctx.hw_other z hne with h' | h' <;> change ctx.w z = _ at h' <;> omega
                        exact hbo7 (hzb' ▸ h)
                    have hLz := hR_L z hzR; dsimp only [Lval] at hLz; omega
            omega
      omega

set_option maxHeartbeats 1200000 in
/-- For `n3 = 9`, either every `w = 6` round satisfies the staircase bound for `ctx.S`,
    or `ctx` is in the unique `[7,6,6,6,3,3]` tie-break configuration where moving one `bstarNoS0`
    vertex `w` from `c` to `b1` yields a valid schedule `S'` and ordering `ord'` satisfying the
    staircase bound for ALL 6 rounds. -/
lemma hstair_w6_or_alt_n9 (ctx : H4Ctx) (opt : H4Opt ctx) (hn9 : ctx.n3 = 9)
    (idx : Fin 6) (hw6 : ctx.w (ctx.ord idx) = 6) :
    (∀ b : ℕ, ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b) ∨
    (∃ (S' : Fin 13 → Finset (Fin 6)) (ord' : Fin 6 ≃ Fin 6),
      (∀ v : Fin 13, (S' v).card = ctx.need v) ∧
      (∀ v : Fin 13, ∀ c' ∈ S' v, v ∉ ctx.U c') ∧
      ∀ idx' : Fin 6, ∀ b : ℕ,
        let c' := ord' idx'
        ((Finset.univ.filter fun v : Fin 13 => c' ∈ S' v).filter fun v : Fin 13 =>
          (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
            (Finset.univ.filter fun j : Fin 6 => idx' < j ∧ ord' j ∈ S' v).card - (ctx.U c').card ≤ b).card ≤ b) := by
  by_cases hok : ∀ b : ℕ, ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b
  · exact Or.inl hok
  right
  push Not at hok
  obtain ⟨b, hgt⟩ := hok
  let c := ctx.ord idx
  have hwc6 : ctx.w c = 6 := hw6
  change b < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ b).card at hgt
  have hload_le2 : ctx.load c ≤ 2 := ctx.hload_u6_le2_n9 opt hn9 c hwc6
  have hb_ne0 : b ≠ 0 := by
    intro hb0; subst hb0
    have hemp : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 0) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hv h0; have := ctx.hscore_pos opt.hS_card opt.hS_forced opt.hS_disj idx v (mem_filter.mp hv).2; omega
    rw [hemp] at hgt; simp at hgt
  have hb_lt2 : b < 2 := by
    by_contra h2; push Not at h2
    have := (card_filter_le (ctx.A c) (fun v => ctx.score idx v ≤ b)).trans (hload_le2.trans h2); omega
  have hb1 : b = 1 := by omega
  subst hb1
  have hload_c2 : ctx.load c = 2 := by
    have hle := card_filter_le (ctx.A c) (fun v => ctx.score idx v ≤ 1)
    change _ ≤ ctx.load c at hle; omega
  have hF1_eq : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 1) = ctx.A c :=
    eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load c ≤ _; omega)
  have hc_big : c ∈ ctx.big := by rw [hbig_iff]; omega
  have hsm_card : ctx.small.card = 2 := by have := ctx.hsmall_card; rw [hn9] at this; exact this
  have hbig_card : ctx.big.card = 4 := by have := ctx.hbig_card; rw [hn9] at this; exact this
  obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < ctx.small.card)
  have hsm_eq : ctx.small = {s1, s2} :=
    (eq_of_subset_of_card_le (insert_subset hs1 (singleton_subset_iff.mpr hs2)) (by rw [card_pair hs12, hsm_card])).symm
  have hno_hi : ∀ v ∈ ctx.A c, v ∈ ctx.bstarNoS0 → ctx.need v ≤ 2 := fun v hv hvb0 => by
    by_contra hgt2; push Not at hgt2
    have hvcS : c ∈ ctx.S v := (mem_filter.mp hv).2
    have hvbs : v ∈ ctx.bstar := (mem_erase.mp hvb0).2
    have hvne : v ≠ ctx.s0 := (mem_erase.mp hvb0).1
    have hvnb : v ∉ ctx.bother := fun hbo => by
      have hu := ctx.hd3_eq_uCnt v; rw [if_pos hvbs] at hu
      have h1u : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨ctx.c_bo, mem_filter.mpr ⟨mem_univ _, ctx.hbo_sub hbo⟩⟩
      dsimp only [need, d2, base] at hgt2
      simp only [hvbs, hvne, hbo, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hgt2; omega
    have hvp := ctx.hbstarNoS0_not_bother_props hvb0 hvnb (by omega)
    have hdv1 : ctx.d3 v = 1 := by have := ctx.hd3_eq_uCnt v; rw [if_pos hvbs] at this; omega
    have hds01 : ctx.d3 ctx.s0 = 1 := by
      have hmax := ctx.hs0_max v hvbs
      change (12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)) - 5 ≤
        (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 at hmax
      simp only [hvbs, hvnb, ctx.hs0_mem, hvp.2.2.2, ↓reduceIte] at hmax
      have := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at this; omega
    have hu0_s0 : ctx.uCnt ctx.s0 = 0 := by have := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at this; omega
    have hout3 : ∀ x : Fin 13, x ≠ v → x ≠ ctx.s0 → ctx.d3 x = 3 := fun x hxv hxs => by
      have hsum4 := ctx.hsum_def_n9 hn9
      have hs2' : ∑ y ∈ ({v, ctx.s0} : Finset (Fin 13)), (3 - ctx.d3 y) = 4 := by rw [sum_pair hvne]; omega
      have hrest : ∑ y ∈ Finset.univ \ ({v, ctx.s0} : Finset (Fin 13)), (3 - ctx.d3 y) = 0 := by
        have := sum_sdiff (subset_univ ({v, ctx.s0} : Finset (Fin 13))) (f := fun y => 3 - ctx.d3 y); omega
      have h0 : 3 - ctx.d3 x = 0 := (sum_eq_zero_iff.mp hrest) x (mem_sdiff.mpr ⟨mem_univ x, by simp [hxv, hxs]⟩)
      have := ctx.hdeg x; change ctx.d3 x ≤ 3 at this; omega
    have hAc_sub : ctx.A c ⊆ {v, ctx.s0} := fun x hx => by
      by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
      have := hout3 x hnot.1 hnot.2
      have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx).2); omega
    have hAc_eq : ctx.A c = {v, ctx.s0} := eq_of_subset_of_card_le hAc_sub (by rw [card_pair hvne]; change 2 ≤ ctx.load c; omega)
    have hs0_Ac : ctx.s0 ∈ ctx.A c := hAc_eq ▸ by simp
    have hs0_S : c ∈ ctx.S ctx.s0 := (mem_filter.mp hs0_Ac).2
    have hs0_s1 : s1 ∈ ctx.S ctx.s0 := by
      have hAs_sub : ctx.A s1 ⊆ {v, ctx.s0} := fun x hx => by
        by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
        have := hout3 x hnot.1 hnot.2
        have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx).2); omega
      have hls_le2 : ctx.load s1 ≤ 2 := (card_le_card hAs_sub).trans (by rw [card_pair hvne])
      have hws_le4 : ctx.w s1 ≤ 4 := (hsmall_iff ctx s1).mp hs1
      by_contra hnotS
      have hnotf : s1 ∉ ctx.forbid ctx.s0 := by
        rw [ctx.hforbid_of_big_mem_S opt hs0_S hc_big]; dsimp only [forbid1]
        split_ifs with h0
        · rw [mem_insert, not_or]; exact ⟨fun h => by rw [h, hsmall_iff] at hs1; omega,
            fun hf => by have : 0 < ctx.uCnt ctx.s0 := card_pos.mpr ⟨s1, hf⟩; omega⟩
        · exact fun hf => by have : 0 < ctx.uCnt ctx.s0 := card_pos.mpr ⟨s1, hf⟩; omega
      have hE1 := move1_E1_bound ctx.w ctx.forbid ctx.forced ctx.need ctx.S
        ⟨opt.hS_card, opt.hS_forced, opt.hS_disj⟩ opt.hminE1 ctx.s0 c s1 hs0_S (ctx.hnot_forced_of_big hc_big ctx.s0) hnotS hnotf
      change ctx.load c + ctx.w c ≤ ctx.load s1 + ctx.w s1 + 1 at hE1; omega
    have hs0_F1 : ctx.s0 ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 1 := hF1_eq.symm ▸ hs0_Ac
    have hsc := (mem_filter.mp hs0_F1).2
    dsimp only [score, base] at hsc; rw [show ctx.w (ctx.ord idx) = 6 from hw6] at hsc
    have hns0 : ¬ (ctx.s0 ∈ ctx.bstar ∧ ctx.s0 ≠ ctx.s0) := fun h => h.2 rfl
    rw [if_neg hns0] at hsc
    have hfut1 : 1 ≤ ctx.fut idx ctx.s0 := card_pos.mpr ⟨ctx.ord.symm s1,
      mem_filter.mpr ⟨mem_univ _, ctx.hord_big_lt_small (by rw [hbig_iff]; omega) (by rw [Equiv.apply_symm_apply]; exact hs1),
        by rw [Equiv.apply_symm_apply]; exact hs0_s1⟩⟩
    omega
  have hAc_bad : ∀ v ∈ ctx.A c, ctx.isBad v := fun v hv => by
    have hvF : v ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 1 := hF1_eq.symm ▸ hv
    have hsc := (mem_filter.mp hvF).2
    dsimp only [score, base] at hsc; rw [show ctx.w (ctx.ord idx) = 6 from hw6] at hsc
    by_cases hvb0 : v ∈ ctx.bstarNoS0
    · exact Or.inl ⟨hvb0, hno_hi v hv hvb0⟩
    · have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hvb0 (mem_erase.mpr ⟨hb, ha⟩)
      rw [if_neg h1] at hsc
      refine Or.inr (disjoint_left.mpr fun s hsS hs_sm => ?_)
      have hpos : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s,
        mem_filter.mpr ⟨mem_univ _, ctx.hord_big_lt_small (by rw [hbig_iff]; omega) (by rw [Equiv.apply_symm_apply]; exact hs_sm),
          by rw [Equiv.apply_symm_apply]; exact hsS⟩⟩
      omega
  have hbad_c2 : ctx.badCnt c = 2 := by
    have h1 : ctx.badCnt c ≤ ctx.load c := card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.1⟩
    have h2 : ctx.load c ≤ ctx.badCnt c := card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2, hAc_bad v hv⟩
    omega
  obtain ⟨v1, hv1Ac, v2, hv2Ac, hv12⟩ := one_lt_card.mp (by change 1 < ctx.load c; omega : 1 < (ctx.A c).card)
  have hAc_eq : ctx.A c = {v1, v2} :=
    (eq_of_subset_of_card_le (insert_subset hv1Ac (singleton_subset_iff.mpr hv2Ac)) (by rw [card_pair hv12]; change ctx.load c ≤ 2; omega)).symm
  have hsum_load_le8 : ∑ x : Fin 6, ctx.load x ≤ 8 := by
    have h1 := ctx.hsum_load_eq_sum_need opt.hS_card
    have h2 := ctx.hsum_need; rw [hn9] at h2; split_ifs at h2 <;> omega
  obtain ⟨R, hcR, hR_L, _, _, hR_cut⟩ := opt.hcut_all c
  have hnot_both_sm : ¬ (s1 ∈ R ∧ s2 ∈ R) := fun ⟨h1R, h2R⟩ => by
    have hL1 := hR_L s1 h1R; have hL2 := hR_L s2 h2R; dsimp only [Lval] at hL1 hL2
    have hws_sum : ctx.w s1 + ctx.w s2 ≤ 7 := by
      rcases ctx.hw_cases s1 with h1 | h1 | h1 | h1 <;> rcases ctx.hw_cases s2 with h2 | h2 | h2 | h2
      all_goals try (rw [hsmall_iff] at hs1 hs2; omega)
      have h1bo : s1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s1 hne with h' | h' <;> change ctx.w s1 = _ at h' <;> omega
      have h2bo : s2 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s2 hne with h' | h' <;> change ctx.w s2 = _ at h' <;> omega
      exact absurd (h1bo.trans h2bo.symm) hs12
    have hne1 : c ≠ s1 := fun h => disjoint_left.mp ctx.hdisj_sm_big hs1 (h ▸ hc_big)
    have hne2 : c ≠ s2 := fun h => disjoint_left.mp ctx.hdisj_sm_big hs2 (h ▸ hc_big)
    have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({c, s1, s2} : Finset (Fin 6))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
    rw [sum_insert (by simp [hne1, hne2]), sum_pair hs12] at hs; omega
  have hex_sm : ∃ s_lo s_hi : Fin 6, s_lo ∈ ctx.small ∧ s_hi ∈ ctx.small ∧ s_lo ≠ s_hi ∧ s_lo ∉ R ∧ ctx.small = {s_lo, s_hi} := by
    by_cases h1R : s1 ∈ R
    · exact ⟨s2, s1, hs2, hs1, hs12.symm, fun h2R => hnot_both_sm ⟨h1R, h2R⟩, by rw [hsm_eq]; exact pair_comm s1 s2⟩
    · exact ⟨s1, s2, hs1, hs2, hs12, h1R, hsm_eq⟩
  obtain ⟨s_lo, s_hi, hslo_sm, hshi_sm, hslh, hslo_notR, hsm_eq'⟩ := hex_sm
  have hshi_notR_of_miss : ∀ u w : Fin 13, u ∈ ctx.A c → w ∈ ctx.A c → u ≠ w → u ∉ ctx.A s_hi → s_hi ∉ R := by
    intro u w huAc hwAc huw hunAshi hshiR
    have hLhi := hR_L s_hi hshiR; dsimp only [Lval] at hLhi
    have hAhi_sub : insert u (ctx.A s_hi) ⊆ Finset.univ.filter fun x : Fin 13 => ctx.d3 x ≤ 2 := fun x hx => by
      rcases mem_insert.mp hx with rfl | hxA
      · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp huAc).2)⟩
      · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hxA).2)⟩
    have hc4 := (card_le_card hAhi_sub).trans (ctx.hcard_d3_le2_n9 hn9)
    rw [card_insert_of_notMem hunAshi] at hc4; change ctx.load s_hi + 1 ≤ 4 at hc4
    have hwhi4 : ctx.w s_hi = 4 := by rw [hsmall_iff] at hshi_sm; rcases ctx.hw_cases s_hi with h | h | h | h <;> omega
    have hshibo : s_hi = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s_hi hne with h | h <;> change ctx.w s_hi = _ at h <;> omega
    have hUhi : ctx.U s_hi = ctx.bother := hshibo ▸ ctx.hbo_eq_U (hshibo ▸ hwhi4)
    have hload_hi3 : ctx.load s_hi = 3 := by omega
    have hdef_eq : insert u (ctx.A s_hi) = Finset.univ.filter fun x : Fin 13 => ctx.d3 x ≤ 2 :=
      eq_of_subset_of_card_le hAhi_sub (by rw [card_insert_of_notMem hunAshi]; change _ ≤ ctx.load s_hi + 1; exact (ctx.hcard_d3_le2_n9 hn9).trans (by omega))
    have hwd3 : ctx.d3 w ≤ 2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hwAc).2)
    have hwAhi : w ∈ ctx.A s_hi := (mem_insert.mp (hdef_eq.symm ▸ mem_filter.mpr ⟨mem_univ w, hwd3⟩)).resolve_left huw.symm
    have hwS_hi : s_hi ∈ ctx.S w := (mem_filter.mp hwAhi).2
    have hwS_c : c ∈ ctx.S w := (mem_filter.mp hwAc).2
    have hwb0 : w ∈ ctx.bstarNoS0 := by
      rcases hAc_bad w hwAc with ⟨hb, _⟩ | hdj
      · exact hb
      · exact absurd hshi_sm (disjoint_left.mp hdj hwS_hi)
    have hwnb : w ∉ ctx.bother := hUhi ▸ ctx.hnot_U_of_mem_S opt hwS_hi
    have hwp := ctx.hbstarNoS0_not_bother_props hwb0 hwnb (ctx.hneed_pos_of_mem_S opt hwS_c)
    have hw_need2 : ctx.need w = 2 := by have := hno_hi w hwAc hwb0; omega
    have hw_Sw : ctx.S w = {c, s_hi} := by
      have hne : c ≠ s_hi := fun h => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (h ▸ hc_big)
      exact (eq_of_subset_of_card_le (insert_subset hwS_c (singleton_subset_iff.mpr hwS_hi))
        (by rw [card_pair hne, opt.hS_card w, hw_need2])).symm
    have hw_nlo : s_lo ∉ ctx.S w := by
      rw [hw_Sw]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hc_big), hslh⟩
    have hw_Ulo : w ∈ ctx.U s_lo :=
      (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm w hwS_c).resolve_left hw_nlo
    have hall_d3_2 : ∀ x ∈ insert u (ctx.A s_hi), ctx.d3 x = 2 := fun x hx => by
      have hsum4 := ctx.hsum_def_n9 hn9
      have h1 : ∀ y ∈ insert u (ctx.A s_hi), 1 ≤ 3 - ctx.d3 y := fun y hy => by
        have := (mem_filter.mp (hAhi_sub hy)).2; omega
      by_contra hne
      have hge2 : 2 ≤ 3 - ctx.d3 x := by have := (mem_filter.mp (hAhi_sub hx)).2; omega
      have hgt4 : 5 ≤ ∑ y ∈ insert u (ctx.A s_hi), (3 - ctx.d3 y) := by
        rw [← add_sum_erase _ _ hx]
        have hr : 3 ≤ ∑ y ∈ (insert u (ctx.A s_hi)).erase x, (3 - ctx.d3 y) := by
          calc 3 = ((insert u (ctx.A s_hi)).erase x).card := by
                rw [card_erase_of_mem hx, card_insert_of_notMem hunAshi]; change 3 = ctx.load s_hi + 1 - 1; omega
            _ = ∑ _y ∈ (insert u (ctx.A s_hi)).erase x, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ y ∈ (insert u (ctx.A s_hi)).erase x, (3 - ctx.d3 y) := sum_le_sum fun y hy => h1 y (mem_erase.mp hy).2
        omega
      have hle4 := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert u (ctx.A s_hi))) (f := fun y => 3 - ctx.d3 y) fun _ _ _ => Nat.zero_le _).trans (le_of_eq hsum4)
      omega
    have hs0_mem : ctx.s0 ∈ insert u (ctx.A s_hi) := hdef_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hwp.2.2.1⟩
    have hs0_d3 : ctx.d3 ctx.s0 = 2 := hall_d3_2 ctx.s0 hs0_mem
    have hs0_need1 : ctx.need ctx.s0 = 1 := by
      dsimp only [need, d2, base]
      simp only [ctx.hs0_mem, hwp.2.2.2, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; omega
    have hs0_Ulo : ctx.s0 ∈ ctx.U s_lo := by
      rcases mem_insert.mp hs0_mem with hsu | hsA
      · have hsAc : ctx.s0 ∈ ctx.A c := hsu.symm ▸ huAc
        have hsSc : c ∈ ctx.S ctx.s0 := (mem_filter.mp hsAc).2
        have hs_S : ctx.S ctx.s0 = {c} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsSc) (by rw [card_singleton, opt.hS_card, hs0_need1])).symm
        have hnslo : s_lo ∉ ctx.S ctx.s0 := by
          rw [hs_S, mem_singleton]; exact fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hc_big)
        exact (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm ctx.s0 hsSc).resolve_left hnslo
      · have hsShi : s_hi ∈ ctx.S ctx.s0 := (mem_filter.mp hsA).2
        have hs_S : ctx.S ctx.s0 = {s_hi} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsShi) (by rw [card_singleton, opt.hS_card, hs0_need1])).symm
        have hnslo : s_lo ∉ ctx.S ctx.s0 := by rw [hs_S, mem_singleton]; exact hslh
        exact (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hshiR hslo_notR hslo_sm ctx.s0 hsShi).resolve_left hnslo
    have h2le1 : 2 ≤ (ctx.bstar ∩ ctx.U s_lo).card := by
      have hsub : ({w, ctx.s0} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_lo :=
        insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwb0).2, hw_Ulo⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ctx.hs0_mem, hs0_Ulo⟩))
      have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hwb0).1] at hc; exact hc
    have := ctx.hbstar_lin hslo_sm; omega
  have hshi_notR : s_hi ∉ R := by
    by_cases h1dj : Disjoint (ctx.S v1) ctx.small
    · exact hshi_notR_of_miss v1 v2 hv1Ac hv2Ac hv12 (fun h => disjoint_left.mp h1dj (mem_filter.mp h).2 hshi_sm)
    · by_cases h2dj : Disjoint (ctx.S v2) ctx.small
      · exact hshi_notR_of_miss v2 v1 hv2Ac hv1Ac hv12.symm (fun h => disjoint_left.mp h2dj (mem_filter.mp h).2 hshi_sm)
      · have hv1b0 : v1 ∈ ctx.bstarNoS0 := ((hAc_bad v1 hv1Ac).resolve_right h1dj).1
        have hv2b0 : v2 ∈ ctx.bstarNoS0 := ((hAc_bad v2 hv2Ac).resolve_right h2dj).1
        have hnot_both_Ulo : ¬ (v1 ∈ ctx.U s_lo ∧ v2 ∈ ctx.U s_lo) := fun ⟨hu1, hu2⟩ => by
          have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_lo :=
            insert_subset (mem_inter.mpr ⟨(mem_erase.mp hv1b0).2, hu1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hv2b0).2, hu2⟩))
          have hc := card_le_card hsub; rw [card_pair hv12] at hc; have := ctx.hbstar_lin hslo_sm; omega
        have hmiss : ∀ u : Fin 13, u ∈ ctx.A c → u ∈ ctx.bstarNoS0 → u ∉ ctx.U s_lo → u ∉ ctx.A s_hi := fun u huAc hub0 hunUlo huAhi => by
          have huSc : c ∈ ctx.S u := (mem_filter.mp huAc).2
          have huSlo : s_lo ∈ ctx.S u := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm u huSc).resolve_right hunUlo
          have huShi : s_hi ∈ ctx.S u := (mem_filter.mp huAhi).2
          have hne1 : c ≠ s_lo := fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hc_big)
          have hne2 : c ≠ s_hi := fun h => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (h ▸ hc_big)
          have hsub : ({c, s_lo, s_hi} : Finset (Fin 6)) ⊆ ctx.S u :=
            insert_subset huSc (insert_subset huSlo (singleton_subset_iff.mpr huShi))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hslh, opt.hS_card u] at hc
          have := hno_hi u huAc hub0; omega
        by_cases h1U : v1 ∈ ctx.U s_lo
        · exact hshi_notR_of_miss v2 v1 hv2Ac hv1Ac hv12.symm (hmiss v2 hv2Ac hv2b0 (fun h2U => hnot_both_Ulo ⟨h1U, h2U⟩))
        · exact hshi_notR_of_miss v1 v2 hv1Ac hv2Ac hv12 (hmiss v1 hv1Ac hv1b0 h1U)
  have hR_sub_big : R ⊆ ctx.big := fun x hx => by
    rcases ctx.hsmall_or_big x with hsm | hbig
    · exfalso; rw [hsm_eq'] at hsm; rcases mem_insert.mp hsm with rfl | h'
      · exact hslo_notR hx
      · exact hshi_notR (mem_singleton.mp h' ▸ hx)
    · exact hbig
  have hnot_both_dj : ¬ (Disjoint (ctx.S v1) ctx.small ∧ Disjoint (ctx.S v2) ctx.small) := fun ⟨hd1, hd2⟩ => by
    have h1lo := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm v1 (mem_filter.mp hv1Ac).2).resolve_left (fun h => disjoint_left.mp hd1 h hslo_sm)
    have h1hi := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hshi_notR hshi_sm v1 (mem_filter.mp hv1Ac).2).resolve_left (fun h => disjoint_left.mp hd1 h hshi_sm)
    have h2lo := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm v2 (mem_filter.mp hv2Ac).2).resolve_left (fun h => disjoint_left.mp hd2 h hslo_sm)
    have h2hi := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hshi_notR hshi_sm v2 (mem_filter.mp hv2Ac).2).resolve_left (fun h => disjoint_left.mp hd2 h hshi_sm)
    have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U s_lo ∩ ctx.U s_hi :=
      insert_subset (mem_inter.mpr ⟨h1lo, h1hi⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2lo, h2hi⟩))
    have hc := card_le_card hsub; rw [card_pair hv12] at hc; have := ctx.hsmall_lin hslo_sm hshi_sm hslh; omega
  have hex_wb0 : ∃ w u : Fin 13, w ∈ ctx.A c ∧ u ∈ ctx.A c ∧ w ≠ u ∧ w ∈ ctx.bstarNoS0 ∧ ctx.A c = {w, u} := by
    by_cases h1dj : Disjoint (ctx.S v1) ctx.small
    · have h2ndj : ¬ Disjoint (ctx.S v2) ctx.small := fun h2 => hnot_both_dj ⟨h1dj, h2⟩
      exact ⟨v2, v1, hv2Ac, hv1Ac, hv12.symm, ((hAc_bad v2 hv2Ac).resolve_right h2ndj).1, by rw [hAc_eq]; exact pair_comm v1 v2⟩
    · exact ⟨v1, v2, hv1Ac, hv2Ac, hv12, ((hAc_bad v1 hv1Ac).resolve_right h1dj).1, hAc_eq⟩
  obtain ⟨w, u, hwAc, huAc, hwu, hwb0, hAc_wu⟩ := hex_wb0
  have hwSc : c ∈ ctx.S w := (mem_filter.mp hwAc).2
  have huSc : c ∈ ctx.S u := (mem_filter.mp huAc).2
  have hnb_of_Ac_b0 : ∀ x ∈ ctx.A c, x ∈ ctx.bstarNoS0 → x ∉ ctx.bother := fun x hxAc hxb0 hbo => by
    have hxSc : c ∈ ctx.S x := (mem_filter.mp hxAc).2
    have hpos := ctx.hneed_pos_of_mem_S opt hxSc
    have hu_eq := ctx.hd3_eq_uCnt x; rw [if_pos (mem_erase.mp hxb0).2] at hu_eq
    have h1u : 1 ≤ ctx.uCnt x := card_pos.mpr ⟨ctx.c_bo, mem_filter.mpr ⟨mem_univ _, ctx.hbo_sub hbo⟩⟩
    have hnd1 : ctx.need x = 1 := by
      dsimp only [need, d2, base] at hpos ⊢
      simp only [(mem_erase.mp hxb0).2, (mem_erase.mp hxb0).1, hbo, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hpos ⊢; omega
    have hsmf1 : 1 ≤ (ctx.smFree x).card := ctx.hsmFree_pos x hxb0 hpos
    have hcbig_f : c ∈ ctx.forbid x := by
      dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hxb0, by omega⟩]; exact mem_union_right _ hc_big
    exact disjoint_left.mp (opt.hS_disj x) hxSc hcbig_f
  have hwnb : w ∉ ctx.bother := hnb_of_Ac_b0 w hwAc hwb0
  have hwp := ctx.hbstarNoS0_not_bother_props hwb0 hwnb (ctx.hneed_pos_of_mem_S opt hwSc)
  have hw_need2 : ctx.need w = 2 := by have := hno_hi w hwAc hwb0; omega
  have hw_u1 : ctx.uCnt w = 1 := by omega
  have hsum_load_le7 : ∑ x : Fin 6, ctx.load x ≤ 7 := by
    have h1 := ctx.hsum_load_eq_sum_need opt.hS_card
    have h2 := ctx.hsum_need; rw [hn9, if_neg (by omega)] at h2; omega
  have hw_sm_dich : (s_lo ∈ ctx.S w ∧ w ∈ ctx.U s_hi) ∨ (s_hi ∈ ctx.S w ∧ w ∈ ctx.U s_lo) := by
    have hlo := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm w hwSc
    have hhi := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hshi_notR hshi_sm w hwSc
    rcases hlo with hloS | hloU
    · rcases hhi with hhiS | hhiU
      · exfalso
        have hne1 : c ≠ s_lo := fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hc_big)
        have hne2 : c ≠ s_hi := fun h => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (h ▸ hc_big)
        have hsub : ({c, s_lo, s_hi} : Finset (Fin 6)) ⊆ ctx.S w := insert_subset hwSc (insert_subset hloS (singleton_subset_iff.mpr hhiS))
        have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hslh, opt.hS_card w] at hc; omega
      · exact Or.inl ⟨hloS, hhiU⟩
    · rcases hhi with hhiS | hhiU
      · exact Or.inr ⟨hhiS, hloU⟩
      · exfalso
        have hsub : ({s_lo, s_hi} : Finset (Fin 6)) ⊆ ctx.forbid0 w :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hloU⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hhiU⟩))
        have hc := card_le_card hsub; rw [card_pair hslh] at hc; change 2 ≤ ctx.uCnt w at hc; omega
  have hw_not_S_big : ∀ b ∈ ctx.big, b ≠ c → b ∉ ctx.S w := fun b hbb hbc => by
    rcases hw_sm_dich with ⟨hS, _⟩ | ⟨hS, _⟩
    · have hne1 : c ≠ s_lo := fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hc_big)
      have hSw : ctx.S w = {c, s_lo} :=
        (eq_of_subset_of_card_le (insert_subset hwSc (singleton_subset_iff.mpr hS)) (by rw [card_pair hne1, opt.hS_card w, hw_need2])).symm
      rw [hSw]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hbc, fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hbb)⟩
    · have hne1 : c ≠ s_hi := fun h => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (h ▸ hc_big)
      have hSw : ctx.S w = {c, s_hi} :=
        (eq_of_subset_of_card_le (insert_subset hwSc (singleton_subset_iff.mpr hS)) (by rw [card_pair hne1, opt.hS_card w, hw_need2])).symm
      rw [hSw]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hbc, fun h => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (h ▸ hbb)⟩
  have hw_not_forb_w6 : ∀ b ∈ ctx.big, ctx.w b = 6 → b ∉ ctx.forbid w := fun b hbb hwb6 => by
    rw [ctx.hforbid_of_big_mem_S opt hwSc hc_big]; dsimp only [forbid1]
    have hnot0 : b ∉ ctx.forbid0 w := by
      rcases hw_sm_dich with ⟨_, hU⟩ | ⟨_, hU⟩
      · have hFw : ctx.forbid0 w = {s_hi} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s_hi, hU⟩ : s_hi ∈ ctx.forbid0 w)) (by rw [card_singleton]; change ctx.uCnt w ≤ 1; omega)).symm
        rw [hFw, mem_singleton]; exact fun h => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (h ▸ hbb)
      · have hFw : ctx.forbid0 w = {s_lo} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s_lo, hU⟩ : s_lo ∈ ctx.forbid0 w)) (by rw [card_singleton]; change ctx.uCnt w ≤ 1; omega)).symm
        rw [hFw, mem_singleton]; exact fun h => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (h ▸ hbb)
    split_ifs with h0
    · rw [mem_insert, not_or]; exact ⟨fun h => by rw [h] at hwb6; omega, hnot0⟩
    · exact hnot0
  have hw6_in_R : ∀ b ∈ ctx.big, ctx.w b = 6 → b ∈ R := fun b hbb hwb6 => by
    by_cases hbc : b = c
    · exact hbc ▸ hcR
    · by_contra hbnotR
      rcases hR_cut c hcR w hwSc (ctx.hnot_forced_of_big hc_big w) b hbnotR with hS | hF
      · exact hw_not_S_big b hbb hbc hS
      · exact hw_not_forb_w6 b hbb hwb6 hF
  have hw6_load_ge1 : ∀ b ∈ ctx.big.erase c, ctx.w b = 6 → 1 ≤ ctx.load b := fun b hb hwb6 => by
    have hLb := hR_L b (hw6_in_R b (mem_erase.mp hb).2 hwb6); dsimp only [Lval] at hLb; omega
  have hsum_sp : ∑ x : Fin 6, ctx.load x = (∑ x ∈ ctx.small, ctx.load x) + ∑ x ∈ ctx.big, ctx.load x := by
    rw [← sum_union ctx.hdisj_sm_big]
    congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
  rw [hsm_eq', sum_pair hslh] at hsum_sp
  let B6e := (ctx.big.erase c).filter fun b => ctx.w b = 6
  have hB6e_ge2 : 2 ≤ B6e.card := by
    by_cases hbo7 : ctx.w ctx.c_bo = 7
    · have hsub : (ctx.big.erase c).erase ctx.c_bo ⊆ B6e := fun b hb => by
        have hne := (mem_erase.mp hb).1; have hbe := (mem_erase.mp hb).2; have hbb := (mem_erase.mp hbe).2
        rw [hbig_iff] at hbb; refine mem_filter.mpr ⟨hbe, ?_⟩
        rcases ctx.hw_other b hne with h | h <;> change ctx.w b = _ at h <;> omega
      have hc := card_le_card hsub
      have hbo_in : ctx.c_bo ∈ ctx.big.erase c := mem_erase.mpr ⟨fun h => by rw [h] at hbo7; omega, by rw [hbig_iff]; omega⟩
      rw [card_erase_of_mem hbo_in, card_erase_of_mem hc_big, hbig_card] at hc; exact hc
    · have hsub : ctx.big.erase c ⊆ B6e := fun b hb => by
        have hbb := (mem_erase.mp hb).2; rw [hbig_iff] at hbb; refine mem_filter.mpr ⟨hb, ?_⟩
        rcases ctx.hw_cases b with h | h | h | h
        · omega
        · omega
        · exact h
        · exfalso; have hzb : b = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b hne with h' | h' <;> change ctx.w b = _ at h' <;> omega
          exact hbo7 (hzb ▸ h)
      have hc := card_le_card hsub; rw [card_erase_of_mem hc_big, hbig_card] at hc; omega
  by_cases hudj : Disjoint (ctx.S u) ctx.small
  · exfalso
    have hu_Ulo := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm u huSc).resolve_left (fun h => disjoint_left.mp hudj h hslo_sm)
    have hu_Uhi := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hshi_notR hshi_sm u huSc).resolve_left (fun h => disjoint_left.mp hudj h hshi_sm)
    have hu_u2 : 2 ≤ ctx.uCnt u := by
      have hsub : ({s_lo, s_hi} : Finset (Fin 6)) ⊆ ctx.forbid0 u :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hu_Ulo⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hu_Uhi⟩))
      have hc := card_le_card hsub; rw [card_pair hslh] at hc; exact hc
    have hunbs : u ∉ ctx.bstar := fun hbs => by
      have hu_eq := ctx.hd3_eq_uCnt u; rw [if_pos hbs] at hu_eq
      have hd2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt huSc); omega
    have hu_need_le2 : ctx.need u ≤ 2 := by
      have hu_eq := ctx.hd3_eq_uCnt u; rw [if_neg hunbs] at hu_eq
      have hns0 : u ≠ ctx.s0 := fun h => hunbs (h ▸ ctx.hs0_mem)
      dsimp only [need, d2, base]
      by_cases hbo : u ∈ ctx.bother <;> simp only [hunbs, hbo, false_and, ↓reduceIte] <;> omega
    have hu_not_load1 : ∀ b ∈ B6e, ctx.load b = 1 → u ∉ ctx.A b := fun b hb hlb1 huAb => by
      have hidx_lt : idx < ctx.ord.symm b := by
        by_contra hge; push Not at hge
        have h1 := ctx.hord_load_anti hge (by rw [Equiv.apply_symm_apply, (mem_filter.mp hb).2, hw6])
        rw [Equiv.apply_symm_apply] at h1; change ctx.load c ≤ ctx.load b at h1; omega
      have huF : u ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 1 := hF1_eq.symm ▸ huAc
      have hsc := (mem_filter.mp huF).2
      dsimp only [score, base] at hsc; rw [show ctx.w (ctx.ord idx) = 6 from hw6] at hsc
      have hnu : ¬ (u ∈ ctx.bstar ∧ u ≠ ctx.s0) := fun h => hunbs h.1
      rw [if_neg hnu] at hsc
      have hfut1 : 1 ≤ ctx.fut idx u := card_pos.mpr ⟨ctx.ord.symm b,
        mem_filter.mpr ⟨mem_univ _, hidx_lt, by rw [Equiv.apply_symm_apply]; exact (mem_filter.mp huAb).2⟩⟩
      omega
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < B6e.card)
    have hb1e := (mem_filter.mp hb1).1; have hb1_w6 := (mem_filter.mp hb1).2
    have hb2e := (mem_filter.mp hb2).1; have hb2_w6 := (mem_filter.mp hb2).2
    have hb1_big := (mem_erase.mp hb1e).2; have hb1_ne := (mem_erase.mp hb1e).1
    have hb2_big := (mem_erase.mp hb2e).2; have hb2_ne := (mem_erase.mp hb2e).1
    have hb1_ge1 := hw6_load_ge1 b1 hb1e hb1_w6; have hb2_ge1 := hw6_load_ge1 b2 hb2e hb2_w6
    have hx_in_sm : ∀ b ∈ B6e, ∀ x ∈ ctx.A b, x ≠ u → x ∈ ctx.A s_lo ∪ ctx.A s_hi := fun b hb x hx hxu => by
      have hbb := (mem_erase.mp (mem_filter.mp hb).1).2
      have hbR := hw6_in_R b hbb (mem_filter.mp hb).2
      by_contra hnot; rw [mem_union, not_or] at hnot
      have hxUlo := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hbR hslo_notR hslo_sm x (mem_filter.mp hx).2).resolve_left
        (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hxUhi := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hbR hshi_notR hshi_sm x (mem_filter.mp hx).2).resolve_left
        (fun h => hnot.2 (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hsub : ({x, u} : Finset (Fin 13)) ⊆ ctx.U s_lo ∩ ctx.U s_hi :=
        insert_subset (mem_inter.mpr ⟨hxUlo, hxUhi⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu_Ulo, hu_Uhi⟩))
      have hc := card_le_card hsub; rw [card_pair hxu] at hc; have := ctx.hsmall_lin hslo_sm hshi_sm hslh; omega
    have hload1_is_b0 : ∀ b ∈ B6e, ctx.load b = 1 → ∀ x ∈ ctx.A b, x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2 := fun b hb hlb1 x hx => by
      have hbe := (mem_filter.mp hb).1; have hbw6 := (mem_filter.mp hb).2
      have hbb := (mem_erase.mp hbe).2; have hbne := (mem_erase.mp hbe).1
      have hE4 := (move1_big_E4_E5 ctx.w ctx.small ctx.big ctx.hdisj_sm_big ctx.forbid ctx.forced ctx.need ctx.bstarNoS0 ctx.S
        ⟨opt.hS_card, opt.hS_forced, opt.hS_disj⟩ opt.hminE4 opt.hminE5
        w c b hc_big hbb (by change ctx.load b + ctx.w b + 1 = ctx.load c + ctx.w c; omega) hwSc (ctx.hnot_forced_of_big hc_big w) (hw_not_S_big b hbb hbne) (hw_not_forb_w6 b hbb hbw6)).1 (hAc_bad w hwAc)
      have hbad_le : ctx.badCnt c ≤ ctx.badCnt b + 1 := by
        have heq1 : ctx.badCnt c = (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ ((v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ 2) ∨ Disjoint (ctx.S v) ctx.small)).card := by
          dsimp only [badCnt]; congr 1; ext v; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, isBad]
        have heq2 : ctx.badCnt b = (Finset.univ.filter fun v : Fin 13 => b ∈ ctx.S v ∧ ((v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ 2) ∨ Disjoint (ctx.S v) ctx.small)).card := by
          dsimp only [badCnt]; congr 1; ext v; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, isBad]
        omega
      obtain ⟨z, hz⟩ := card_pos.mp (by change 0 < ctx.badCnt b; omega : 0 < (Finset.univ.filter fun v : Fin 13 => b ∈ ctx.S v ∧ ctx.isBad v).card)
      have hzAb : z ∈ ctx.A b := mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
      have hxz : x = z := by
        by_contra hne
        have hsub : ({x, z} : Finset (Fin 13)) ⊆ ctx.A b := insert_subset hx (singleton_subset_iff.mpr hzAb)
        have hc := card_le_card hsub; rw [card_pair hne] at hc; change 2 ≤ ctx.load b at hc; omega
      have hxbad : ctx.isBad x := hxz ▸ (mem_filter.mp hz).2.2
      have hxu : x ≠ u := fun h => hu_not_load1 b hb hlb1 (h ▸ hx)
      have hxsm := hx_in_sm b hb x hx hxu
      have hndj : ¬ Disjoint (ctx.S x) ctx.small := fun hdj => by
        rcases mem_union.mp hxsm with h | h
        · exact disjoint_left.mp hdj (mem_filter.mp h).2 hslo_sm
        · exact disjoint_left.mp hdj (mem_filter.mp h).2 hshi_sm
      exact hxbad.resolve_right hndj
    have hnot_both_l1 : ¬ (ctx.load b1 = 1 ∧ ctx.load b2 = 1) := fun ⟨hl1, hl2⟩ => by
      obtain ⟨x1, hx1⟩ := card_pos.mp (by change 0 < ctx.load b1; omega : 0 < (ctx.A b1).card)
      obtain ⟨x2, hx2⟩ := card_pos.mp (by change 0 < ctx.load b2; omega : 0 < (ctx.A b2).card)
      have h1b0 := hload1_is_b0 b1 hb1 hl1 x1 hx1
      have h2b0 := hload1_is_b0 b2 hb2 hl2 x2 hx2
      have hx1w : x1 ≠ w := fun h => hw_not_S_big b1 hb1_big hb1_ne (h ▸ (mem_filter.mp hx1).2)
      have hx2w : x2 ≠ w := fun h => hw_not_S_big b2 hb2_big hb2_ne (h ▸ (mem_filter.mp hx2).2)
      have hx1u : x1 ≠ u := fun h => hu_not_load1 b1 hb1 hl1 (h ▸ hx1)
      have hx2u : x2 ≠ u := fun h => hu_not_load1 b2 hb2 hl2 (h ▸ hx2)
      have hx12 : x1 ≠ x2 := fun h => by
        subst h
        have hx1sm := hx_in_sm b1 hb1 x1 hx1 hx1u
        obtain ⟨sy, hsy_sm, hsy_S⟩ : ∃ sy ∈ ctx.small, sy ∈ ctx.S x1 := by
          rcases mem_union.mp hx1sm with h' | h'
          · exact ⟨s_lo, hslo_sm, (mem_filter.mp h').2⟩
          · exact ⟨s_hi, hshi_sm, (mem_filter.mp h').2⟩
        have hne1 : sy ≠ b1 := fun he => disjoint_left.mp ctx.hdisj_sm_big hsy_sm (he ▸ hb1_big)
        have hne2 : sy ≠ b2 := fun he => disjoint_left.mp ctx.hdisj_sm_big hsy_sm (he ▸ hb2_big)
        have hsub : ({sy, b1, b2} : Finset (Fin 6)) ⊆ ctx.S x1 :=
          insert_subset hsy_S (insert_subset (mem_filter.mp hx1).2 (singleton_subset_iff.mpr (mem_filter.mp hx2).2))
        have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hb12, opt.hS_card x1] at hc; omega
      have hsub : ({w, x1, x2, u, ctx.s0} : Finset (Fin 13)) ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2 := fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hwSc)⟩
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx1).2)⟩
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx2).2)⟩
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt huSc)⟩
        · exact mem_filter.mpr ⟨mem_univ _, hwp.2.2.1⟩
      have h5 := (card_le_card hsub).trans (ctx.hcard_d3_le2_n9 hn9)
      have hw_s0 := (mem_erase.mp hwb0).1; have hx1_s0 := (mem_erase.mp h1b0.1).1; have hx2_s0 := (mem_erase.mp h2b0.1).1
      have hu_s0 : u ≠ ctx.s0 := fun h => hunbs (h ▸ ctx.hs0_mem)
      rw [card_insert_of_notMem (by simp [hx1w.symm, hx2w.symm, hwu, hw_s0]),
          card_insert_of_notMem (by simp [hx12, hx1u, hx1_s0]),
          card_insert_of_notMem (by simp [hx2u, hx2_s0]), card_pair hu_s0] at h5; omega
    have hex_bh : ∃ b_hi b_lo : Fin 6, b_hi ∈ B6e ∧ b_lo ∈ B6e ∧ b_hi ≠ b_lo ∧ 2 ≤ ctx.load b_hi := by
      by_cases hl1 : ctx.load b1 = 1
      · exact ⟨b2, b1, hb2, hb1, hb12.symm, by have : ctx.load b2 ≠ 1 := fun hl2 => hnot_both_l1 ⟨hl1, hl2⟩; omega⟩
      · exact ⟨b1, b2, hb1, hb2, hb12, by omega⟩
    obtain ⟨b_hi, b_lo, hbhi, hblo, hbh_ne, hl_bhi_ge2⟩ := hex_bh
    have hbhie := (mem_filter.mp hbhi).1; have hbloe := (mem_filter.mp hblo).1
    have hbhi_big := (mem_erase.mp hbhie).2; have hbhi_ne := (mem_erase.mp hbhie).1
    have hblo_big := (mem_erase.mp hbloe).2; have hblo_ne := (mem_erase.mp hbloe).1
    have hl_blo_ge1 := hw6_load_ge1 b_lo hbloe (mem_filter.mp hblo).2
    obtain ⟨x1, hx1s⟩ := card_pos.mp (by
      by_cases huA : u ∈ ctx.A b_hi
      · rw [card_erase_of_mem huA]; change 0 < ctx.load b_hi - 1; omega
      · rw [erase_eq_of_notMem huA]; change 0 < ctx.load b_hi; omega : 0 < ((ctx.A b_hi).erase u).card)
    have hx1u := (mem_erase.mp hx1s).1; have hx1 := (mem_erase.mp hx1s).2
    have hx1w : x1 ≠ w := fun h => hw_not_S_big b_hi hbhi_big hbhi_ne (h ▸ (mem_filter.mp hx1).2)
    have hx1_sm := hx_in_sm b_hi hbhi x1 hx1 hx1u
    have hw_sm : w ∈ ctx.A s_lo ∪ ctx.A s_hi := by
      rcases hw_sm_dich with ⟨h, _⟩ | ⟨h, _⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hsm_ge2 : 2 ≤ ctx.load s_lo + ctx.load s_hi := by
      have hsub : ({w, x1} : Finset (Fin 13)) ⊆ ctx.A s_lo ∪ ctx.A s_hi := insert_subset hw_sm (singleton_subset_iff.mpr hx1_sm)
      have hc := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hx1w.symm] at hc; exact hc
    have h3big_le : ctx.load c + ctx.load b_hi + ctx.load b_lo ≤ ∑ x ∈ ctx.big, ctx.load x := by
      have hsub : ({c, b_hi, b_lo} : Finset (Fin 6)) ⊆ ctx.big := insert_subset hc_big (insert_subset hbhi_big (singleton_subset_iff.mpr hblo_big))
      have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
      rw [sum_insert (by simp [hbhi_ne.symm, hblo_ne.symm]), sum_pair hbh_ne] at hs; omega
    have hl_blo1 : ctx.load b_lo = 1 := by omega
    have hsm_eq2 : ctx.load s_lo + ctx.load s_hi = 2 := by omega
    obtain ⟨x2, hx2⟩ := card_pos.mp (by change 0 < ctx.load b_lo; omega : 0 < (ctx.A b_lo).card)
    have h2b0 := hload1_is_b0 b_lo hblo hl_blo1 x2 hx2
    have hx2u : x2 ≠ u := fun h => hu_not_load1 b_lo hblo hl_blo1 (h ▸ hx2)
    have hx2w : x2 ≠ w := fun h => hw_not_S_big b_lo hblo_big hblo_ne (h ▸ (mem_filter.mp hx2).2)
    have hx2_sm := hx_in_sm b_lo hblo x2 hx2 hx2u
    have hx12 : x1 = x2 := by
      by_contra hne
      have hsub : ({w, x1, x2} : Finset (Fin 13)) ⊆ ctx.A s_lo ∪ ctx.A s_hi :=
        insert_subset hw_sm (insert_subset hx1_sm (singleton_subset_iff.mpr hx2_sm))
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_insert_of_notMem (by simp [hx1w.symm, hx2w.symm]), card_pair hne] at hc
      change 3 ≤ ctx.load s_lo + ctx.load s_hi at hc; omega
    subst hx12
    obtain ⟨sy, hsy_sm, hsy_S⟩ : ∃ sy ∈ ctx.small, sy ∈ ctx.S x1 := by
      rcases mem_union.mp hx1_sm with h' | h'
      · exact ⟨s_lo, hslo_sm, (mem_filter.mp h').2⟩
      · exact ⟨s_hi, hshi_sm, (mem_filter.mp h').2⟩
    have hne1 : sy ≠ b_hi := fun he => disjoint_left.mp ctx.hdisj_sm_big hsy_sm (he ▸ hbhi_big)
    have hne2 : sy ≠ b_lo := fun he => disjoint_left.mp ctx.hdisj_sm_big hsy_sm (he ▸ hblo_big)
    have hsub : ({sy, b_hi, b_lo} : Finset (Fin 6)) ⊆ ctx.S x1 :=
      insert_subset hsy_S (insert_subset (mem_filter.mp hx1).2 (singleton_subset_iff.mpr (mem_filter.mp hx2).2))
    have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hbh_ne, opt.hS_card x1] at hc; omega
  · -- Case 2: BOTH w and u are in bstarNoS0 (need = 2 each)!
    have hub0 : u ∈ ctx.bstarNoS0 := ((hAc_bad u huAc).resolve_right hudj).1
    have hunb : u ∉ ctx.bother := hnb_of_Ac_b0 u huAc hub0
    have hup := ctx.hbstarNoS0_not_bother_props hub0 hunb (ctx.hneed_pos_of_mem_S opt huSc)
    have hu_need2 : ctx.need u = 2 := by have := hno_hi u huAc hub0; omega
    have hu_u1 : ctx.uCnt u = 1 := by omega
    -- Pick s_a, s_b ∈ {s_lo, s_hi} such that w ∈ A s_a ∩ U s_b and u ∈ A s_b ∩ U s_a!
    have hex_sab : ∃ s_a s_b : Fin 6, s_a ∈ ctx.small ∧ s_b ∈ ctx.small ∧ s_a ≠ s_b ∧
        ctx.small = {s_a, s_b} ∧ s_a ∉ R ∧ s_b ∉ R ∧
        s_a ∈ ctx.S w ∧ w ∈ ctx.U s_b ∧ s_b ∈ ctx.S u ∧ u ∈ ctx.U s_a := by
      have hlo_u := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hslo_notR hslo_sm u huSc
      have hhi_u := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hshi_notR hshi_sm u huSc
      rcases hw_sm_dich with ⟨hwlo, hwUhi⟩ | ⟨hwhi, hwUlo⟩
      · have hu_nUhi : u ∉ ctx.U s_hi := fun h => by
          have hsub : ({w, u} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_hi :=
            insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwb0).2, hwUhi⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hub0).2, h⟩))
          have hc := card_le_card hsub; rw [card_pair hwu] at hc; have := ctx.hbstar_lin hshi_sm; omega
        have huhi := hhi_u.resolve_right hu_nUhi
        have hu_nlo : s_lo ∉ ctx.S u := fun h => by
          have hne1 : c ≠ s_lo := fun e => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (e ▸ hc_big)
          have hne2 : c ≠ s_hi := fun e => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (e ▸ hc_big)
          have hsub : ({c, s_lo, s_hi} : Finset (Fin 6)) ⊆ ctx.S u := insert_subset huSc (insert_subset h (singleton_subset_iff.mpr huhi))
          have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hslh, opt.hS_card u] at hc; omega
        exact ⟨s_lo, s_hi, hslo_sm, hshi_sm, hslh, hsm_eq', hslo_notR, hshi_notR, hwlo, hwUhi, huhi, hlo_u.resolve_left hu_nlo⟩
      · have hu_nUlo : u ∉ ctx.U s_lo := fun h => by
          have hsub : ({w, u} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_lo :=
            insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwb0).2, hwUlo⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hub0).2, h⟩))
          have hc := card_le_card hsub; rw [card_pair hwu] at hc; have := ctx.hbstar_lin hslo_sm; omega
        have hulo := hlo_u.resolve_right hu_nUlo
        have hu_nhi : s_hi ∉ ctx.S u := fun h => by
          have hne1 : c ≠ s_lo := fun e => disjoint_left.mp ctx.hdisj_sm_big hslo_sm (e ▸ hc_big)
          have hne2 : c ≠ s_hi := fun e => disjoint_left.mp ctx.hdisj_sm_big hshi_sm (e ▸ hc_big)
          have hsub : ({c, s_lo, s_hi} : Finset (Fin 6)) ⊆ ctx.S u := insert_subset huSc (insert_subset hulo (singleton_subset_iff.mpr h))
          have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hslh, opt.hS_card u] at hc; omega
        exact ⟨s_hi, s_lo, hshi_sm, hslo_sm, hslh.symm, by rw [hsm_eq']; exact pair_comm s_lo s_hi, hshi_notR, hslo_notR, hwhi, hwUlo, hulo, hhi_u.resolve_left hu_nhi⟩
    obtain ⟨s_a, s_b, hsa_sm, hsb_sm, hsab, hsm_ab, hsa_notR, hsb_notR, hwSa, hwUb, huSb, huUa⟩ := hex_sab
    have hs0_nUa : ctx.s0 ∉ ctx.U s_a := fun h => by
      have hsub : ({u, ctx.s0} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_a :=
        insert_subset (mem_inter.mpr ⟨(mem_erase.mp hub0).2, huUa⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ctx.hs0_mem, h⟩))
      have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hub0).1] at hc; have := ctx.hbstar_lin hsa_sm; omega
    have hs0_nUb : ctx.s0 ∉ ctx.U s_b := fun h => by
      have hsub : ({w, ctx.s0} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_b :=
        insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwb0).2, hwUb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ctx.hs0_mem, h⟩))
      have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hwb0).1] at hc; have := ctx.hbstar_lin hsb_sm; omega
    have hu_not_S_big : ∀ b ∈ ctx.big, b ≠ c → b ∉ ctx.S u := fun b hbb hbc => by
      have hne1 : c ≠ s_b := fun h => disjoint_left.mp ctx.hdisj_sm_big hsb_sm (h ▸ hc_big)
      have hSu : ctx.S u = {c, s_b} :=
        (eq_of_subset_of_card_le (insert_subset huSc (singleton_subset_iff.mpr huSb)) (by rw [card_pair hne1, opt.hS_card u, hu_need2])).symm
      rw [hSu]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hbc, fun h => disjoint_left.mp ctx.hdisj_sm_big hsb_sm (h ▸ hbb)⟩
    have hsum_B6e_ge : B6e.card ≤ ∑ b ∈ B6e, ctx.load b := by
      calc B6e.card = ∑ _b ∈ B6e, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ B6e, ctx.load b := sum_le_sum fun b hb => hw6_load_ge1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    have hbig_ge_cB6 : ctx.load c + ∑ b ∈ B6e, ctx.load b ≤ ∑ b ∈ ctx.big, ctx.load b := by
      rw [← add_sum_erase ctx.big ctx.load hc_big]
      have := sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => ctx.w b = 6) (ctx.big.erase c)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
      dsimp only [B6e]; omega
    have hsm_sum_eq : ∑ x ∈ ctx.small, ctx.load x = ctx.load s_a + ctx.load s_b := by rw [hsm_ab, sum_pair hsab]
    have hsum_sp_ab : ∑ x : Fin 6, ctx.load x = ctx.load s_a + ctx.load s_b + ∑ x ∈ ctx.big, ctx.load x := by
      have h1 : ∑ x : Fin 6, ctx.load x = (∑ x ∈ ctx.small, ctx.load x) + ∑ x ∈ ctx.big, ctx.load x := by
        rw [← sum_union ctx.hdisj_sm_big]
        congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
      omega
    have hla_ge1 : 1 ≤ ctx.load s_a := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hwSa⟩⟩
    have hlb_ge1 : 1 ≤ ctx.load s_b := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huSb⟩⟩
    -- s0 cannot be in A b for any b ∈ B6e (else s0 ∈ A s_a ∩ A s_b => load s_a ≥ 2, load s_b ≥ 2 => sum ≥ 8 > 7)!
    have hs0_not_B6e : ∀ b ∈ B6e, b ∉ ctx.S ctx.s0 := fun b hb hs0b => by
      have hbb := (mem_erase.mp (mem_filter.mp hb).1).2
      have hbR := hw6_in_R b hbb (mem_filter.mp hb).2
      have hs0Sa := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hbR hsa_notR hsa_sm ctx.s0 hs0b).resolve_right hs0_nUa
      have hs0Sb := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hbR hsb_notR hsb_sm ctx.s0 hs0b).resolve_right hs0_nUb
      have hla2 : 2 ≤ ctx.load s_a := by
        have hsub : ({w, ctx.s0} : Finset (Fin 13)) ⊆ ctx.A s_a := insert_subset (mem_filter.mpr ⟨mem_univ _, hwSa⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs0Sa⟩))
        have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hwb0).1] at hc; exact hc
      have hlb2 : 2 ≤ ctx.load s_b := by
        have hsub : ({u, ctx.s0} : Finset (Fin 13)) ⊆ ctx.A s_b := insert_subset (mem_filter.mpr ⟨mem_univ _, huSb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs0Sb⟩))
        have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hub0).1] at hc; exact hc
      omega
    -- s0 cannot be in A 0 (when w 0 = 7) either, because need s0 ≥ 3 => d3 s0 = 1 => {w, u, s0} uses all 4 deficiencies => A b1 ⊆ {s0}!
    have hs0_not_big : ∀ b ∈ ctx.big, b ∉ ctx.S ctx.s0 := fun b hbb hs0b => by
      by_cases hbc : b = c
      · rw [hbc] at hs0b
        have hmem : ctx.s0 ∈ ctx.A c := mem_filter.mpr ⟨mem_univ _, hs0b⟩
        rw [hAc_wu] at hmem; rcases mem_insert.mp hmem with h1 | h2
        · exact (mem_erase.mp hwb0).1 h1.symm
        · exact (mem_erase.mp hub0).1 (mem_singleton.mp h2).symm
      · by_cases hwb6 : ctx.w b = 6
        · exact hs0_not_B6e b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbc, hbb⟩, hwb6⟩) hs0b
        · have hwb7 : ctx.w b = 7 := by rcases ctx.hw_cases b with h | h | h | h <;> rw [hbig_iff] at hbb <;> omega
          have hb0 : b = 0 := by
            have h0ge := ctx.hw_anti 0 b (Fin.zero_le b); change ctx.w b ≤ ctx.w 0 at h0ge
            have h0le : ctx.w 0 ≤ 7 := by rcases ctx.hw_cases 0 with h | h | h | h <;> omega
            have hbbo : b = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b hne with h | h <;> change ctx.w b = _ at h <;> omega
            have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
            exact hbbo.trans h0bo.symm
          have hneed3 : 3 ≤ ctx.need ctx.s0 := by
            by_contra hle2; push Not at hle2
            have h0f : b ∈ ctx.forbid ctx.s0 := by
              have hpos := ctx.hneed_pos_of_mem_S opt hs0b
              have hns0 : ctx.s0 ∉ ctx.bstarNoS0 := fun h => (mem_erase.mp h).1 rfl
              rw [ctx.hforbid_of_not_bstarNoS0 hns0 hpos]; dsimp only [forbid1]
              rw [if_pos ⟨by omega, hb0 ▸ hwb7⟩, hb0]; simp
            exact disjoint_left.mp (opt.hS_disj ctx.s0) hs0b h0f
          have hds01 : ctx.d3 ctx.s0 ≤ 1 := by
            dsimp only [need, d2, base] at hneed3
            simp only [ctx.hs0_mem, hwp.2.2.2, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hneed3; omega
          obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < B6e.card)
          obtain ⟨x1, hx1⟩ := card_pos.mp (by have := hw6_load_ge1 b1 (mem_filter.mp hb1).1 (mem_filter.mp hb1).2; change 1 ≤ (ctx.A b1).card at this; omega : 0 < (ctx.A b1).card)
          have hx1w : x1 ≠ w := fun h => hw_not_S_big b1 (mem_erase.mp (mem_filter.mp hb1).1).2 (mem_erase.mp (mem_filter.mp hb1).1).1 (h ▸ (mem_filter.mp hx1).2)
          have hx1u : x1 ≠ u := fun h => hu_not_S_big b1 (mem_erase.mp (mem_filter.mp hb1).1).2 (mem_erase.mp (mem_filter.mp hb1).1).1 (h ▸ (mem_filter.mp hx1).2)
          have hx1s0 : x1 ≠ ctx.s0 := fun h => hs0_not_B6e b1 hb1 (h ▸ (mem_filter.mp hx1).2)
          have hsub : ({w, u, ctx.s0, x1} : Finset (Fin 13)) ⊆ Finset.univ := subset_univ _
          have hs := (sum_le_sum_of_subset_of_nonneg hsub (f := fun v => 3 - ctx.d3 v) fun _ _ _ => Nat.zero_le _).trans (le_of_eq (ctx.hsum_def_n9 hn9))
          rw [sum_insert (by simp [hwu, (mem_erase.mp hwb0).1, hx1w.symm]),
              sum_insert (by simp [(mem_erase.mp hub0).1, hx1u.symm]), sum_pair hx1s0.symm] at hs
          have hdw := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hwSc)
          have hdu := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt huSc)
          have hdx := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx1).2); omega
    -- Therefore s0 ∈ A s_a ∪ A s_b, so load s_a + load s_b ≥ 3!
    have hs0_need_pos : 1 ≤ ctx.need ctx.s0 := by
      dsimp only [need, d2, base]
      simp only [ctx.hs0_mem, hwp.2.2.2, ne_eq, not_true_eq_false, and_false, ↓reduceIte]; omega
    obtain ⟨cs0, hcs0S⟩ := card_pos.mp (by rw [opt.hS_card ctx.s0]; exact hs0_need_pos : 0 < (ctx.S ctx.s0).card)
    have hcs0_sm : cs0 ∈ ctx.small := (ctx.hsmall_or_big cs0).resolve_right (fun hb => hs0_not_big cs0 hb hcs0S)
    have hsm_ge3 : 3 ≤ ctx.load s_a + ctx.load s_b := by
      rw [hsm_ab] at hcs0_sm; rcases mem_insert.mp hcs0_sm with hcs0a | h'
      · rw [hcs0a] at hcs0S
        have h2 : 2 ≤ ctx.load s_a := by
          have hsub : ({w, ctx.s0} : Finset (Fin 13)) ⊆ ctx.A s_a :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hwSa⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcs0S⟩))
          have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hwb0).1] at hc; exact hc
        omega
      · rw [mem_singleton.mp h'] at hcs0S
        have h2 : 2 ≤ ctx.load s_b := by
          have hsub : ({u, ctx.s0} : Finset (Fin 13)) ⊆ ctx.A s_b :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, huSb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcs0S⟩))
          have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hub0).1] at hc; exact hc
        omega
    -- Forces B6e.card = 2, load s_a + load s_b = 3, ∑_{B6e} load = 2, load c_bo = 0 (w c_bo = 7)!
    have hB6e_eq2 : B6e.card = 2 := by omega
    have hsm_eq3 : ctx.load s_a + ctx.load s_b = 3 := by omega
    have hB6e_sum2 : ∑ b ∈ B6e, ctx.load b = 2 := by omega
    have hbig_sum4 : ∑ b ∈ ctx.big, ctx.load b = 4 := by omega
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < B6e.card)
    have hB6e_eq : B6e = {b1, b2} :=
      (eq_of_subset_of_card_le (insert_subset hb1 (singleton_subset_iff.mpr hb2)) (by rw [card_pair hb12, hB6e_eq2])).symm
    have hb1e := (mem_filter.mp hb1).1; have hb1_w6 := (mem_filter.mp hb1).2
    have hb2e := (mem_filter.mp hb2).1; have hb2_w6 := (mem_filter.mp hb2).2
    have hb1_big := (mem_erase.mp hb1e).2; have hb1_ne := (mem_erase.mp hb1e).1
    have hb2_big := (mem_erase.mp hb2e).2; have hb2_ne := (mem_erase.mp hb2e).1
    have hlb1_ge1 := hw6_load_ge1 b1 hb1e hb1_w6; have hlb2_ge1 := hw6_load_ge1 b2 hb2e hb2_w6
    rw [hB6e_eq, sum_pair hb12] at hB6e_sum2
    have hlb1_1 : ctx.load b1 = 1 := by omega
    have hlb2_1 : ctx.load b2 = 1 := by omega
    -- Also w c_bo = 7 and load c_bo = 0!
    have hbo7 : ctx.w ctx.c_bo = 7 := by
      by_contra hne7
      have hsub : ctx.big.erase c ⊆ B6e := fun b hb => by
        have hbb := (mem_erase.mp hb).2; rw [hbig_iff] at hbb; refine mem_filter.mpr ⟨hb, ?_⟩
        rcases ctx.hw_cases b with h | h | h | h
        · omega
        · omega
        · exact h
        · exfalso; have hzb : b = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b hne with h' | h' <;> change ctx.w b = _ at h' <;> omega
          exact hne7 (hzb ▸ h)
      have hc := card_le_card hsub; rw [card_erase_of_mem hc_big, hbig_card, hB6e_eq2] at hc; omega
    have hbo_big : ctx.c_bo ∈ ctx.big := by rw [hbig_iff]; omega
    have hbo_ne_c : ctx.c_bo ≠ c := fun h => by rw [h] at hbo7; omega
    have hbo_ne_b1 : ctx.c_bo ≠ b1 := fun h => by rw [h] at hbo7; omega
    have hbo_ne_b2 : ctx.c_bo ≠ b2 := fun h => by rw [h] at hbo7; omega
    have hbig_eq4 : ctx.big = {ctx.c_bo, b1, c, b2} := by
      refine (eq_of_subset_of_card_le (insert_subset hbo_big (insert_subset hb1_big (insert_subset hc_big (singleton_subset_iff.mpr hb2_big)))) ?_).symm
      rw [card_insert_of_notMem (by simp [hbo_ne_b1, hbo_ne_c, hbo_ne_b2]),
          card_insert_of_notMem (by simp [hb1_ne, hb12]), card_pair hb2_ne.symm, hbig_card]
    have hlbo0 : ctx.load ctx.c_bo = 0 := by
      rw [hbig_eq4, sum_insert (by simp [hbo_ne_b1, hbo_ne_c, hbo_ne_b2]),
          sum_insert (by simp [hb1_ne, hb12]), sum_pair hb2_ne.symm] at hbig_sum4; omega
    -- Unique x1 ∈ A b1 = A b2!
    obtain ⟨x1, hx1⟩ := card_pos.mp (by change 0 < ctx.load b1; omega : 0 < (ctx.A b1).card)
    obtain ⟨x2, hx2⟩ := card_pos.mp (by change 0 < ctx.load b2; omega : 0 < (ctx.A b2).card)
    have hx1w : x1 ≠ w := fun h => hw_not_S_big b1 hb1_big hb1_ne (h ▸ (mem_filter.mp hx1).2)
    have hx1u : x1 ≠ u := fun h => hu_not_S_big b1 hb1_big hb1_ne (h ▸ (mem_filter.mp hx1).2)
    have hx1s0 : x1 ≠ ctx.s0 := fun h => hs0_not_big b1 hb1_big (h ▸ (mem_filter.mp hx1).2)
    have hx2w : x2 ≠ w := fun h => hw_not_S_big b2 hb2_big hb2_ne (h ▸ (mem_filter.mp hx2).2)
    have hx2u : x2 ≠ u := fun h => hu_not_S_big b2 hb2_big hb2_ne (h ▸ (mem_filter.mp hx2).2)
    have hx2s0 : x2 ≠ ctx.s0 := fun h => hs0_not_big b2 hb2_big (h ▸ (mem_filter.mp hx2).2)
    have hx12 : x1 = x2 := by
      by_contra hne
      have hsub : ({w, u, ctx.s0, x1, x2} : Finset (Fin 13)) ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2 := fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hwSc)⟩
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt huSc)⟩
        · exact mem_filter.mpr ⟨mem_univ _, hwp.2.2.1⟩
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx1).2)⟩
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hx2).2)⟩
      have h5 := (card_le_card hsub).trans (ctx.hcard_d3_le2_n9 hn9)
      rw [card_insert_of_notMem (by simp [hwu, (mem_erase.mp hwb0).1, hx1w.symm, hx2w.symm]),
          card_insert_of_notMem (by simp [(mem_erase.mp hub0).1, hx1u.symm, hx2u.symm]),
          card_insert_of_notMem (by simp [hx1s0.symm, hx2s0.symm]), card_pair hne] at h5; omega
    subst hx12
    have hAb1_eq : ctx.A b1 = {x1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx1) (by rw [card_singleton]; exact le_of_eq hlb1_1)).symm
    have hAb2_eq : ctx.A b2 = {x1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx2) (by rw [card_singleton]; exact le_of_eq hlb2_1)).symm
    have hAbo_eq : ctx.A ctx.c_bo = ∅ := card_eq_zero.mp hlbo0
    -- Construct the 1-move schedule S' := update ctx.S w (insert b1 ((ctx.S w).erase c)) and explicit ordering ord' = [c_bo, b1, c, b2, s_a, s_b]!
    let S' : Fin 13 → Finset (Fin 6) := Function.update ctx.S w (insert b1 ((ctx.S w).erase c))
    let f : Fin 6 → Fin 6 := ![ctx.c_bo, b1, c, b2, s_a, s_b]
    have hf_inj : Function.Injective f := by
      have hne_sb : ∀ x ∈ ({ctx.c_bo, b1, c, b2} : Finset (Fin 6)), x ≠ s_a ∧ x ≠ s_b := fun x hx =>
        ⟨fun e => disjoint_left.mp ctx.hdisj_sm_big hsa_sm (e ▸ hbig_eq4.symm ▸ hx),
         fun e => disjoint_left.mp ctx.hdisj_sm_big hsb_sm (e ▸ hbig_eq4.symm ▸ hx)⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
      all_goals try rfl
      all_goals try exact absurd hij hbo_ne_b1
      all_goals try exact absurd hij hbo_ne_b1.symm
      all_goals try exact absurd hij hbo_ne_c
      all_goals try exact absurd hij hbo_ne_c.symm
      all_goals try exact absurd hij hbo_ne_b2
      all_goals try exact absurd hij hbo_ne_b2.symm
      all_goals try exact absurd hij hb1_ne
      all_goals try exact absurd hij hb1_ne.symm
      all_goals try exact absurd hij hb12
      all_goals try exact absurd hij hb12.symm
      all_goals try exact absurd hij hb2_ne.symm
      all_goals try exact absurd hij hb2_ne
      all_goals try exact absurd hij hsab
      all_goals try exact absurd hij hsab.symm
      all_goals try exact absurd hij (hne_sb ctx.c_bo (by simp)).1
      all_goals try exact absurd hij (hne_sb ctx.c_bo (by simp)).2
      all_goals try exact absurd hij.symm (hne_sb ctx.c_bo (by simp)).1
      all_goals try exact absurd hij.symm (hne_sb ctx.c_bo (by simp)).2
      all_goals try exact absurd hij (hne_sb b1 (by simp)).1
      all_goals try exact absurd hij (hne_sb b1 (by simp)).2
      all_goals try exact absurd hij.symm (hne_sb b1 (by simp)).1
      all_goals try exact absurd hij.symm (hne_sb b1 (by simp)).2
      all_goals try exact absurd hij (hne_sb c (by simp)).1
      all_goals try exact absurd hij (hne_sb c (by simp)).2
      all_goals try exact absurd hij.symm (hne_sb c (by simp)).1
      all_goals try exact absurd hij.symm (hne_sb c (by simp)).2
      all_goals try exact absurd hij (hne_sb b2 (by simp)).1
      all_goals try exact absurd hij (hne_sb b2 (by simp)).2
      all_goals try exact absurd hij.symm (hne_sb b2 (by simp)).1
      all_goals try exact absurd hij.symm (hne_sb b2 (by simp)).2
    let ord' : Fin 6 ≃ Fin 6 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hV' := (move1_build ctx.forbid ctx.forced ctx.need ctx.S ⟨opt.hS_card, opt.hS_forced, opt.hS_disj⟩
      w c b1 hwSc (ctx.hnot_forced_of_big hc_big w) (hw_not_S_big b1 hb1_big hb1_ne) (hw_not_forb_w6 b1 hb1_big hb1_w6)).1
    refine ⟨S', ord', hV'.1, fun v c' hc' hvU => ?_, fun idx' b' => ?_⟩
    · have hnf := disjoint_left.mp (hV'.2.2 v) hc'
      have hpos : 1 ≤ ctx.need v := by rw [← hV'.1 v]; exact card_pos.mpr ⟨c', hc'⟩
      have hc'f0 : c' ∈ ctx.forbid0 v := mem_filter.mpr ⟨mem_univ _, hvU⟩
      apply hnf; dsimp only [forbid]; rw [if_neg (by omega)]
      split_ifs
      · apply mem_union_left; dsimp only [forbid1]; split_ifs; exact mem_insert_of_mem hc'f0; exact hc'f0
      · dsimp only [forbid1]; split_ifs; exact mem_insert_of_mem hc'f0; exact hc'f0
    · -- Verify all 6 rounds of ord' = [c_bo, b1, c, b2, s_a, s_b]!
      have hS'_w : S' w = insert b1 ((ctx.S w).erase c) := Function.update_self w _ ctx.S
      have hS'_ne : ∀ v : Fin 13, v ≠ w → S' v = ctx.S v := fun v hv => Function.update_of_ne hv _ ctx.S
      have hA'_bo : (Finset.univ.filter fun v : Fin 13 => ctx.c_bo ∈ S' v) = ∅ := by
        ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        by_cases hv : v = w
        · subst hv; rw [hS'_w, mem_insert, mem_erase]; push Not
          exact ⟨hbo_ne_b1, fun _ => hw_not_S_big ctx.c_bo hbo_big hbo_ne_c⟩
        · rw [hS'_ne v hv]; intro h; have : v ∈ ctx.A ctx.c_bo := mem_filter.mpr ⟨mem_univ _, h⟩; rw [hAbo_eq] at this; exact notMem_empty v this
      have hA'_b1 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ S' v) = {w, x1} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases hv : v = w
        · subst hv; rw [hS'_w]; simp
        · rw [hS'_ne v hv]; constructor
          · intro h; right; exact mem_singleton.mp (hAb1_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
          · rintro (rfl | rfl); exact absurd rfl hv; exact (mem_filter.mp hx1).2
      have hA'_c : (Finset.univ.filter fun v : Fin 13 => c ∈ S' v) = {u} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hv : v = w
        · subst hv; rw [hS'_w, mem_insert, mem_erase]; simp [hb1_ne.symm, hwu]
        · rw [hS'_ne v hv]; constructor
          · intro h; have hm : v ∈ ctx.A c := mem_filter.mpr ⟨mem_univ _, h⟩; rw [hAc_wu] at hm
            exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hv)
          · rintro rfl; exact huSc
      have hA'_b2 : (Finset.univ.filter fun v : Fin 13 => b2 ∈ S' v) = {x1} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hv : v = w
        · subst hv; rw [hS'_w, mem_insert, mem_erase]; simp [hb12.symm, hw_not_S_big b2 hb2_big hb2_ne, hx1w.symm]
        · rw [hS'_ne v hv]; constructor
          · intro h; exact mem_singleton.mp (hAb2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
          · rintro rfl; exact (mem_filter.mp hx2).2
      have hA'_sa_card : (Finset.univ.filter fun v : Fin 13 => s_a ∈ S' v).card ≤ 2 := by
        have heq : (Finset.univ.filter fun v : Fin 13 => s_a ∈ S' v) = ctx.A s_a := by
          ext v; simp only [A, mem_filter, mem_univ, true_and]
          by_cases hv : v = w
          · subst hv; rw [hS'_w, mem_insert, mem_erase]
            have h1 : s_a ≠ b1 := fun e => disjoint_left.mp ctx.hdisj_sm_big hsa_sm (e ▸ hb1_big)
            have h2 : s_a ≠ c := fun e => disjoint_left.mp ctx.hdisj_sm_big hsa_sm (e ▸ hc_big)
            simp [h1, h2]
          · rw [hS'_ne v hv]
        rw [heq]; change ctx.load s_a ≤ 2; omega
      have hA'_sb_card : (Finset.univ.filter fun v : Fin 13 => s_b ∈ S' v).card ≤ 2 := by
        have heq : (Finset.univ.filter fun v : Fin 13 => s_b ∈ S' v) = ctx.A s_b := by
          ext v; simp only [A, mem_filter, mem_univ, true_and]
          by_cases hv : v = w
          · subst hv; rw [hS'_w, mem_insert, mem_erase]
            have h1 : s_b ≠ b1 := fun e => disjoint_left.mp ctx.hdisj_sm_big hsb_sm (e ▸ hb1_big)
            have h2 : s_b ≠ c := fun e => disjoint_left.mp ctx.hdisj_sm_big hsb_sm (e ▸ hc_big)
            simp [h1, h2]
          · rw [hS'_ne v hv]
        rw [heq]; change ctx.load s_b ≤ 2; omega
      have hw_sa3 : ctx.w s_a = 3 := by
        have hne : s_a ≠ ctx.c_bo := fun h => by rw [h, hsmall_iff] at hsa_sm; omega
        rw [hsmall_iff] at hsa_sm; rcases ctx.hw_other s_a hne with h | h <;> change ctx.w s_a = _ at h <;> omega
      have hw_sb3 : ctx.w s_b = 3 := by
        have hne : s_b ≠ ctx.c_bo := fun h => by rw [h, hsmall_iff] at hsb_sm; omega
        rw [hsmall_iff] at hsb_sm; rcases ctx.hw_other s_b hne with h | h <;> change ctx.w s_b = _ at h <;> omega
      have hord'_eq : ∀ k : Fin 6, ord' k = f k := fun _ => rfl
      have hord'_val : ord' 0 = ctx.c_bo ∧ ord' 1 = b1 ∧ ord' 2 = c ∧ ord' 3 = b2 ∧ ord' 4 = s_a ∧ ord' 5 = s_b :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      fin_cases idx' <;> dsimp only
      · -- idx' = 0 (c_bo): A' = ∅!
        rw [show ord' ⟨0, by decide⟩ = ctx.c_bo from rfl, hA'_bo]; simp
      · -- idx' = 1 (b1, w = 6): A' = {w, x1}; w has score ≥ 1 (s_a at 4), x1 has score ≥ 2 (b2 at 3, x1 ∉ bstarNoS0)!
        rw [show ord' ⟨1, by decide⟩ = b1 from rfl, hA'_b1]
        have hw_fut1 : 1 ≤ (Finset.univ.filter fun j : Fin 6 => (⟨1, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' w).card := by
          refine card_pos.mpr ⟨4, mem_filter.mpr ⟨mem_univ _, by decide, ?_⟩⟩
          rw [hord'_val.2.2.2.2.1, hS'_w]
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => disjoint_left.mp ctx.hdisj_sm_big hsa_sm (e ▸ hc_big), hwSa⟩)
        have hx1_fut1 : 1 ≤ (Finset.univ.filter fun j : Fin 6 => (⟨1, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' x1).card := by
          refine card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_univ _, by decide, ?_⟩⟩
          rw [hord'_val.2.2.2.1, hS'_ne x1 hx1w]; exact (mem_filter.mp hx2).2
        have hx1_nb0 : x1 ∉ ctx.bstarNoS0 := fun h => by
          have hx1_nsb : s_b ∉ ctx.S x1 := fun hS => by
            have hsub : ({w, u, ctx.s0, x1} : Finset (Fin 13)) ⊆ ctx.A s_a ∪ ctx.A s_b :=
              insert_subset (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hwSa⟩))
                (insert_subset (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, huSb⟩))
                  (insert_subset (by rw [hsm_ab] at hcs0_sm; rcases mem_insert.mp hcs0_sm with rfl | h'; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hcs0S⟩); exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_singleton.mp h' ▸ hcs0S⟩))
                    (singleton_subset_iff.mpr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hS⟩)))))
            have hc := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_insert_of_notMem (by simp [hwu, (mem_erase.mp hwb0).1, hx1w.symm]),
                card_insert_of_notMem (by simp [(mem_erase.mp hub0).1, hx1u.symm]), card_pair hx1s0.symm] at hc
            change 4 ≤ ctx.load s_a + ctx.load s_b at hc; omega
          have hx1Ub := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut (hw6_in_R b1 hb1_big hb1_w6) hsb_notR hsb_sm x1 (mem_filter.mp hx1).2).resolve_left hx1_nsb
          have hsub : ({w, x1} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_b :=
            insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwb0).2, hwUb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h).2, hx1Ub⟩))
          have hc := card_le_card hsub; rw [card_pair hx1w.symm] at hc; have := ctx.hbstar_lin hsb_sm; omega
        by_cases hb0' : b' = 0
        · subst hb0'
          have hemp : ({w, x1} : Finset (Fin 13)).filter (fun v : Fin 13 =>
              (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
                (Finset.univ.filter fun j : Fin 6 => (⟨1, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' v).card - (ctx.U b1).card ≤ 0) = ∅ := by
            ext v; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hle <;> (change _ - ctx.w b1 ≤ 0 at hle; rw [hb1_w6] at hle; split_ifs at hle <;> omega)
          rw [hemp]; simp
        by_cases hb1' : b' = 1
        · subst hb1'
          have hsub : ({w, x1} : Finset (Fin 13)).filter (fun v : Fin 13 =>
              (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
                (Finset.univ.filter fun j : Fin 6 => (⟨1, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' v).card - (ctx.U b1).card ≤ 1) ⊆ {w} := by
            intro v hv; simp only [mem_filter, mem_insert, mem_singleton] at hv ⊢
            rcases hv.1 with rfl | rfl
            · rfl
            · exfalso; have hle := hv.2; change _ - ctx.w b1 ≤ 1 at hle; rw [hb1_w6] at hle
              have hnx : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨h1, h2⟩ => hx1_nb0 (mem_erase.mpr ⟨h2, h1⟩)
              rw [if_neg hnx] at hle; omega
          exact (card_le_card hsub).trans (by simp)
        · exact (card_filter_le _ _).trans (by rw [card_pair hx1w.symm]; omega)
      · -- idx' = 2 (c, w = 6): A' = {u}, u has fut ≥ 1 (s_b at 5) => score ≥ 1!
        rw [show ord' ⟨2, by decide⟩ = c from rfl, hA'_c]
        have hu_fut1 : 1 ≤ (Finset.univ.filter fun j : Fin 6 => (⟨2, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' u).card := by
          refine card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_univ _, by decide, ?_⟩⟩
          rw [hord'_val.2.2.2.2.2, hS'_ne u hwu.symm]; exact huSb
        by_cases hb0' : b' = 0
        · subst hb0'
          have hemp : ({u} : Finset (Fin 13)).filter (fun v : Fin 13 =>
              (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
                (Finset.univ.filter fun j : Fin 6 => (⟨2, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' v).card - (ctx.U c).card ≤ 0) = ∅ := by
            ext v; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
            rintro rfl hle; change _ - ctx.w c ≤ 0 at hle; rw [hwc6] at hle; split_ifs at hle <;> omega
          rw [hemp]; simp
        · exact (card_filter_le _ _).trans (by rw [card_singleton]; omega)
      · -- idx' = 3 (b2, w = 6): A' = {x1}, x1 ∉ bstarNoS0 => score ≥ 1!
        rw [show ord' ⟨3, by decide⟩ = b2 from rfl, hA'_b2]
        have hx1_nb0 : x1 ∉ ctx.bstarNoS0 := fun h => by
          have hx1_nsb : s_b ∉ ctx.S x1 := fun hS => by
            have hsub : ({w, u, ctx.s0, x1} : Finset (Fin 13)) ⊆ ctx.A s_a ∪ ctx.A s_b :=
              insert_subset (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hwSa⟩))
                (insert_subset (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, huSb⟩))
                  (insert_subset (by rw [hsm_ab] at hcs0_sm; rcases mem_insert.mp hcs0_sm with rfl | h'; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hcs0S⟩); exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_singleton.mp h' ▸ hcs0S⟩))
                    (singleton_subset_iff.mpr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hS⟩)))))
            have hc := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_insert_of_notMem (by simp [hwu, (mem_erase.mp hwb0).1, hx1w.symm]),
                card_insert_of_notMem (by simp [(mem_erase.mp hub0).1, hx1u.symm]), card_pair hx1s0.symm] at hc
            change 4 ≤ ctx.load s_a + ctx.load s_b at hc; omega
          have hx1Ub := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut (hw6_in_R b1 hb1_big hb1_w6) hsb_notR hsb_sm x1 (mem_filter.mp hx1).2).resolve_left hx1_nsb
          have hsub : ({w, x1} : Finset (Fin 13)) ⊆ ctx.bstar ∩ ctx.U s_b :=
            insert_subset (mem_inter.mpr ⟨(mem_erase.mp hwb0).2, hwUb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h).2, hx1Ub⟩))
          have hc := card_le_card hsub; rw [card_pair hx1w.symm] at hc; have := ctx.hbstar_lin hsb_sm; omega
        by_cases hb0' : b' = 0
        · subst hb0'
          have hemp : ({x1} : Finset (Fin 13)).filter (fun v : Fin 13 =>
              (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
                (Finset.univ.filter fun j : Fin 6 => (⟨3, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' v).card - (ctx.U b2).card ≤ 0) = ∅ := by
            ext v; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
            rintro rfl hle; change _ - ctx.w b2 ≤ 0 at hle; rw [hb2_w6] at hle
            have hnx : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨h1, h2⟩ => hx1_nb0 (mem_erase.mpr ⟨h2, h1⟩)
            rw [if_neg hnx] at hle; omega
          rw [hemp]; simp
        · exact (card_filter_le _ _).trans (by rw [card_singleton]; omega)
      · -- idx' = 4 (s_a, w = 3): load ≤ 2, score ≥ 3!
        rw [show ord' ⟨4, by decide⟩ = s_a from rfl]
        by_cases hb2' : b' ≤ 2
        · have hemp : (Finset.univ.filter fun v : Fin 13 => s_a ∈ S' v).filter (fun v : Fin 13 =>
              (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
                (Finset.univ.filter fun j : Fin 6 => (⟨4, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' v).card - (ctx.U s_a).card ≤ b') = ∅ := by
            ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
            intro _ hle; change _ - ctx.w s_a ≤ b' at hle; rw [hw_sa3] at hle; split_ifs at hle <;> omega
          rw [hemp]; simp
        · exact (card_filter_le _ _).trans (hA'_sa_card.trans (by omega))
      · -- idx' = 5 (s_b, w = 3): load ≤ 2, score ≥ 3!
        rw [show ord' ⟨5, by decide⟩ = s_b from rfl]
        by_cases hb2' : b' ≤ 2
        · have hemp : (Finset.univ.filter fun v : Fin 13 => s_b ∈ S' v).filter (fun v : Fin 13 =>
              (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
                (Finset.univ.filter fun j : Fin 6 => (⟨5, by decide⟩ : Fin 6) < j ∧ ord' j ∈ S' v).card - (ctx.U s_b).card ≤ b') = ∅ := by
            ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
            intro _ hle; change _ - ctx.w s_b ≤ b' at hle; rw [hw_sb3] at hle; split_ifs at hle <;> omega
          rw [hemp]; simp
        · exact (card_filter_le _ _).trans (hA'_sb_card.trans (by omega))

/-- Complete schedule existence for `n3 = 9` (either `ctx.S` works directly or the 1-move `S'` works). -/
lemma hexists_stair_n9 (ctx : H4Ctx) (opt : H4Opt ctx) (hn9 : ctx.n3 = 9) :
    ∃ (S' : Fin 13 → Finset (Fin 6)) (ord' : Fin 6 ≃ Fin 6),
      (∀ v : Fin 13, (S' v).card = ctx.need v) ∧
      (∀ v : Fin 13, ∀ c' ∈ S' v, v ∉ ctx.U c') ∧
      ∀ idx' : Fin 6, ∀ b : ℕ,
        let c' := ord' idx'
        ((Finset.univ.filter fun v : Fin 13 => c' ∈ S' v).filter fun v : Fin 13 =>
          (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
            (Finset.univ.filter fun j : Fin 6 => idx' < j ∧ ord' j ∈ S' v).card - (ctx.U c').card ≤ b).card ≤ b := by
  by_cases hall : ∀ idx : Fin 6, ∀ b : ℕ, ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b
  · exact ⟨ctx.S, ctx.ord, opt.hS_card, fun v c hc => ctx.hnot_U_of_mem_S opt hc, hall⟩
  · push Not at hall
    obtain ⟨idx, b, hgt⟩ := hall
    rcases ctx.hw_cases (ctx.ord idx) with hw | hw | hw | hw
    · exact absurd (ctx.hstair_w3_n9 opt hn9 idx hw b) (not_le_of_gt hgt)
    · exact absurd (ctx.hstair_w4_n9 opt hn9 idx hw b) (not_le_of_gt hgt)
    · exact (ctx.hstair_w6_or_alt_n9 opt hn9 idx hw).resolve_left (fun h => not_le_of_gt hgt (h b))
    · exact absurd (ctx.hstair_w7 opt idx hw b) (not_le_of_gt hgt)

end H4Ctx

end E19H42TwoFoursH4Ctx

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main E19H42TwoFoursH4Ctx in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  classical
  intro L L3 hsize hlin hcov hMcore hcard11 _hLlo _hLhi hW12 hex4 hdeg
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hb3⟩ := hex4
  have hge9 : 9 ≤ (L.filter fun b => 3 ≤ b.card).card := by change 9 ≤ L3.card; omega
  have hle11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11 := by change L3.card ≤ 11; omega
  have hW12' : 12 ≤ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b).card := by
    have heq : (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b) = L3.biUnion id := by
      ext v; simp [L3, mem_biUnion]
    rw [heq]; exact hW12
  obtain ⟨ctx, ⟨opt⟩, hL_eq, hL3_eq⟩ := build_H4Ctx_opt L hsize hlin hcov hge9 hle11 hW12'
    b₁ b₂ hb₁L hb₂L hb12 hb₁4 hb₂4 hb3 hdeg
  have hn9 : ctx.n3 = 9 := by
    have h1 := ctx.hL3_card
    rw [hL3_eq] at h1
    change L3.card = ctx.n3 + 2 at h1
    omega
  obtain ⟨S', ord', hS'_card, hS'_disj, hS'_stair⟩ := ctx.hexists_stair_n9 opt hn9
  have hMcore' : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L3, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑ctx.L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    rw [hL_eq, hL3_eq]; exact hMcore
  exact False.elim (close_of_schedule ctx.L ctx.L3 ctx.hL3_def ctx.hsize ctx.hlin ctx.hcov
    ctx.bstar ctx.bother ctx.hbstarL ctx.hbotherL ctx.hbbne ctx.hbstar4 ctx.hbother4 ctx.hb3 ctx.hdeg
    hMcore' ctx.c3 ctx.hc3 ctx.hc6 ctx.U (fun c A hA v hv => (ctx.hU_mem c v).mpr ⟨A, hA, hv⟩)
    ctx.s0 S' ord' hS'_card hS'_disj hS'_stair)
