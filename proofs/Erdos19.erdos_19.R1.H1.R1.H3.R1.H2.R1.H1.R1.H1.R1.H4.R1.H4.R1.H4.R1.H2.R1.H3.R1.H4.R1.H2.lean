import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2`

Regime: `n = 13`, two 4-blocks `b₁, b₂`, `|L_3| = 10` (`n_3 = 8` triples), `12 ≤ |W|`, max degree `≤ 3`.

Builds the balanced solo-4-block 7-coloring (`exists_solo7_bal`) and 6-tier lexicographically optimal
schedule `S` (`exists_opt_schedule`), proves the `n_3 = 8` load bounds (`load ≤ 5, 4, 3` for `w = 3, 4, 6`)
and staircase bounds (`hstair_w3_n8`, `hstair_w4_n8`, `hstair_w6_n8`, `hstair_w7`), and closes via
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


namespace H4Ctx

/-- For `n3 = 8`, total vertex deficiency `∑ v, (3 - d3 v) = 7`. -/
lemma hsum_def_n8 (ctx : H4Ctx) (hn8 : ctx.n3 = 8) :
    ∑ v : Fin 13, (3 - ctx.d3 v) = 7 := by
  have h1 : ∑ v : Fin 13, (3 - ctx.d3 v) + ∑ v : Fin 13, ctx.d3 v = ∑ _v : Fin 13, 3 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
  rw [ctx.hsum_d3, hn8, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

/-- For `n3 = 8`, at most 7 vertices satisfy `d3 v ≤ 2`. -/
lemma hcard_d3_le2_n8 (ctx : H4Ctx) (hn8 : ctx.n3 = 8) :
    (Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card ≤ 7 := by
  have hsum := ctx.hsum_def_n8 hn8
  calc (Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card
      = ∑ _v ∈ Finset.univ.filter (fun v : Fin 13 => ctx.d3 v ≤ 2), 1 := by
          rw [sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => ctx.d3 v ≤ 2), (3 - ctx.d3 v) :=
        sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
    _ ≤ ∑ v : Fin 13, (3 - ctx.d3 v) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = 7 := hsum

/-- For `n3 = 8`, total load is at most `14`, and at most `13` whenever `d3 s0 ≤ 2`. -/
lemma hsum_load_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8) :
    (∑ x : Fin 6, ctx.load x ≤ 14) ∧ (ctx.d3 ctx.s0 ≤ 2 → ∑ x : Fin 6, ctx.load x ≤ 13) := by
  have h1 := ctx.hsum_load_eq_sum_need opt.hS_card
  have h2 := ctx.hsum_need; rw [hn8] at h2
  constructor
  · split_ifs at h2 <;> omega
  · intro hd; rw [if_neg (by omega)] at h2; omega

/-- If `1 ≤ need v`, then `d3 v ≤ 2`. -/
lemma hd3_le2_of_need_pos (ctx : H4Ctx) {v : Fin 13} (hpos : 1 ≤ ctx.need v) : ctx.d3 v ≤ 2 := by
  dsimp only [need, d2, base] at hpos
  by_cases h3 : v = ctx.s0
  · subst h3; by_cases h2 : ctx.s0 ∈ ctx.bother <;>
      simp only [ctx.hs0_mem, h2, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hpos <;> omega
  · by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;>
      simp only [h1, h2, h3, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hpos <;> omega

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

/-- If `d3 s0 = 3`, then every vertex in `bstar` has `need v = 0`. -/
lemma hneed0_of_d3s0_3 (ctx : H4Ctx) (hd3 : ctx.d3 ctx.s0 = 3) :
    ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
  have hmax := ctx.hs0_max v hv
  change (12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)) - 5 ≤
    (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 at hmax
  dsimp only [need, d2, base]
  by_cases h1 : ctx.s0 ∈ ctx.bother <;> by_cases h2 : v ∈ ctx.bother <;> by_cases h3 : v = ctx.s0 <;>
    simp only [hv, ctx.hs0_mem, hd3, h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega

/-- If `v ∈ bstarNoS0` and `need v ≥ 1`, then `d3 s0 ≤ 2`. -/
lemma hd3_s0_le2_of_bstarNoS0_pos (ctx : H4Ctx) {v : Fin 13} (hvb0 : v ∈ ctx.bstarNoS0)
    (hpos : 1 ≤ ctx.need v) : ctx.d3 ctx.s0 ≤ 2 := by
  by_contra hgt; push Not at hgt
  have h3 : ctx.d3 ctx.s0 = 3 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
  have := ctx.hneed0_of_d3s0_3 h3 v (mem_erase.mp hvb0).2; omega

/-- If `3 ≤ need v`, then `d3 v ≤ 1`. -/
lemma hd3_le1_of_need_ge3 (ctx : H4Ctx) {v : Fin 13} (h3 : 3 ≤ ctx.need v) : ctx.d3 v ≤ 1 := by
  dsimp only [need, d2, base] at h3
  by_cases hvs : v = ctx.s0
  · subst hvs; by_cases h2 : ctx.s0 ∈ ctx.bother <;>
      simp only [ctx.hs0_mem, h2, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at h3 <;> omega
  · by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;>
      simp only [h1, h2, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at h3 <;> omega

/-- Every color `b` with `w b = 6` has `U b = A1 ∪ A2` for two distinct 3-blocks `A1, A2 ∈ L3`
    with `c3 = b.castSucc`. -/
lemma hU_w6_fiber_card2 (ctx : H4Ctx) {b : Fin 6} (hwb6 : ctx.w b = 6) :
    ∃ A1 A2 : ↑ctx.L3, A1 ≠ A2 ∧ ctx.c3 A1 = b.castSucc ∧ ctx.c3 A2 = b.castSucc ∧
      A1.1.card = 3 ∧ A2.1.card = 3 ∧ ctx.U b = A1.1 ∪ A2.1 := by
  let F : Finset ↑ctx.L3 := Finset.univ.filter fun A : ↑ctx.L3 => ctx.c3 A = b.castSucc
  have hUb_eq : ctx.U b = F.biUnion fun A => A.1 := by
    ext v; simp only [ctx.hU_mem b v, mem_biUnion, F, mem_filter, mem_univ, true_and]
  have hdisj : Set.PairwiseDisjoint (F : Set ↑ctx.L3) (fun A => A.1) := by
    intro A hA B hB hAB
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne
    exact ctx.hc3 A B hAB (nonempty_iff_ne_empty.mpr hne)
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hnbstar_F : ∀ A ∈ F, A.1 ≠ ctx.bstar := fun A hA h => by
    have h6 := (ctx.hc6 A).mpr h; rw [(mem_filter.mp hA).2] at h6
    have hv := congrArg Fin.val h6; have h6v : (6 : Fin 7).val = 6 := rfl
    simp only [Fin.val_castSucc, h6v] at hv; omega
  have hmemL : ∀ X : ↑ctx.L3, X.1 ∈ ctx.L ∧ 3 ≤ X.1.card := fun X =>
    (fun s (hs : s ∈ ctx.L3) => mem_filter.mp (ctx.hL3_def ▸ hs)) X.1 X.2
  have hcard_F := congrArg Finset.card hUb_eq
  rw [card_biUnion hdisj] at hcard_F
  have hA_card3 : ∀ A ∈ F, A.1.card = 3 := fun A hA => by
    have hnbother : A.1 ≠ ctx.bother := fun hbo => by
      have hrest3 : ∀ B ∈ F.erase A, B.1.card = 3 := fun B hB => by
        have hBF := (mem_erase.mp hB).2
        have hBne : B.1 ≠ ctx.bother := fun h => (mem_erase.mp hB).1 (Subtype.ext (h.trans hbo.symm))
        have hge := (hmemL B).2
        have hle := ctx.hb3 B.1 (hmemL B).1 (hnbstar_F B hBF) hBne
        omega
      rw [← add_sum_erase F (fun X : ↑ctx.L3 => X.1.card) hA, hbo, ctx.hbother4,
          sum_congr rfl hrest3, sum_const, smul_eq_mul] at hcard_F
      change ctx.w b = _ at hcard_F; omega
    have hge := (hmemL A).2
    have hle := ctx.hb3 A.1 (hmemL A).1 (hnbstar_F A hA) hnbother
    omega
  have hF_card2 : F.card = 2 := by
    rw [sum_congr rfl hA_card3, sum_const, smul_eq_mul] at hcard_F
    change ctx.w b = _ at hcard_F; omega
  obtain ⟨A1, hA1, A2, hA2, h12⟩ := one_lt_card.mp (by omega : 1 < F.card)
  have hF_eq : F = {A1, A2} :=
    (eq_of_subset_of_card_le (insert_subset hA1 (singleton_subset_iff.mpr hA2)) (by rw [card_pair h12, hF_card2])).symm
  refine ⟨A1, A2, h12, (mem_filter.mp hA1).2, (mem_filter.mp hA2).2, hA_card3 A1 hA1, hA_card3 A2 hA2, ?_⟩
  rw [hUb_eq, hF_eq, biUnion_insert, singleton_biUnion]

/-- Two distinct `w = 6` colors intersect in at most 4 vertices. -/
lemma hU_inter_w6_le4 (ctx : H4Ctx) {b1 b2 : Fin 6} (hb1 : ctx.w b1 = 6) (hb2 : ctx.w b2 = 6)
    (hne : b1 ≠ b2) : (ctx.U b1 ∩ ctx.U b2).card ≤ 4 := by
  obtain ⟨A1, A2, _, hA1c, hA2c, _, _, hU1⟩ := ctx.hU_w6_fiber_card2 hb1
  obtain ⟨B1, B2, _, hB1c, hB2c, _, _, hU2⟩ := ctx.hU_w6_fiber_card2 hb2
  have hmemL : ∀ X : ↑ctx.L3, X.1 ∈ ctx.L := fun X =>
    ((fun s (hs : s ∈ ctx.L3) => (mem_filter.mp (ctx.hL3_def ▸ hs) : s ∈ ctx.L ∧ 3 ≤ s.card).1) X.1 X.2)
  have hpair : ∀ (A B : ↑ctx.L3), ctx.c3 A = b1.castSucc → ctx.c3 B = b2.castSucc → (A.1 ∩ B.1).card ≤ 1 :=
    fun A B hAc hBc => ctx.hlin A.1 (hmemL A) B.1 (hmemL B)
      (fun h => hne (Fin.castSucc_injective 6 (hAc.symm.trans ((congrArg ctx.c3 (Subtype.ext h)).trans hBc))))
  rw [hU1, hU2]
  have hsub : (A1.1 ∪ A2.1) ∩ (B1.1 ∪ B2.1) ⊆ (A1.1 ∩ B1.1) ∪ (A1.1 ∩ B2.1) ∪ (A2.1 ∩ B1.1) ∪ (A2.1 ∩ B2.1) := by
    intro v hv; simp only [mem_inter, mem_union] at hv ⊢
    rcases hv.1 with h | h <;> rcases hv.2 with h' | h'
    · exact Or.inl (Or.inl (Or.inl ⟨h, h'⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, h'⟩))
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr ⟨h, h'⟩
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have h11 := hpair A1 B1 hA1c hB1c; have h12 := hpair A1 B2 hA1c hB2c
  have h21 := hpair A2 B1 hA2c hB1c; have h22 := hpair A2 B2 hA2c hB2c
  omega

/-- A `w = 4` color (`c_bo`) and a `w = 6` color intersect in at most 2 vertices. -/
lemma hU_inter_w4_w6_le2 (ctx : H4Ctx) {b : Fin 6} (hwbo4 : ctx.w ctx.c_bo = 4) (hwb6 : ctx.w b = 6) :
    (ctx.U ctx.c_bo ∩ ctx.U b).card ≤ 2 := by
  obtain ⟨B1, B2, _, _, _, hB13, hB23, hUb⟩ := ctx.hU_w6_fiber_card2 hwb6
  have hUbo := ctx.hbo_eq_U hwbo4
  have hmemL : ∀ X : ↑ctx.L3, X.1 ∈ ctx.L := fun X =>
    ((fun s (hs : s ∈ ctx.L3) => (mem_filter.mp (ctx.hL3_def ▸ hs) : s ∈ ctx.L ∧ 3 ≤ s.card).1) X.1 X.2)
  have hpair : ∀ B : ↑ctx.L3, B.1.card = 3 → (ctx.bother ∩ B.1).card ≤ 1 := fun B hB3 =>
    ctx.hlin ctx.bother ctx.hbotherL B.1 (hmemL B)
      (fun h => by rw [← h, ctx.hbother4] at hB3; omega)
  rw [hUbo, hUb, inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add (hpair B1 hB13) (hpair B2 hB23))

/-- Helper: pointwise bound `(S v ∩ R).card + d3 v + k ≤ 6` whenever `S v ∩ R` contains an unforced
    color, `forbid v = forbid1 v`, and `k ≤ outSafe.card`. -/
private lemma hpt_cut_unforced (ctx : H4Ctx) (opt : H4Opt ctx)
    (R : Finset (Fin 6))
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v)
    (v : Fin 13) (c : Fin 6) (hcS : c ∈ ctx.S v) (hcR : c ∈ R) (hnf : c ∉ ctx.forced v)
    (hfb : ctx.forbid v = ctx.forbid1 v)
    (k : ℕ)
    (hk : k ≤ (if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R then (Finset.univ \ R).erase 0 else Finset.univ \ R).card) :
    (ctx.S v ∩ R).card + ctx.d3 v + k ≤ 6 := by
  have hpos := ctx.hneed_pos_of_mem_S opt hcS
  let outSafe : Finset (Fin 6) := if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R then (Finset.univ \ R).erase 0 else Finset.univ \ R
  have hcov : outSafe ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
    have hy_notR : y ∉ R := by
      dsimp only [outSafe] at hy; split_ifs at hy
      · exact (mem_sdiff.mp (mem_erase.mp hy).2).2
      · exact (mem_sdiff.mp hy).2
    rcases hR_cut c hcR v hcS hnf y hy_notR with hS | hF
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hy_notR⟩)
    · refine mem_union_right _ ?_
      rw [hfb] at hF; dsimp only [forbid1] at hF
      split_ifs at hF with h0
      · rcases mem_insert.mp hF with rfl | hf0
        · exfalso; dsimp only [outSafe] at hy
          by_cases h0R : (0 : Fin 6) ∈ R
          · exact hy_notR h0R
          · rw [if_pos ⟨h0.2, h0R⟩] at hy; exact (mem_erase.mp hy).1 rfl
        · exact hf0
      · exact hF
  have hcard_out : k ≤ (ctx.S v \ R).card + ctx.uCnt v :=
    hk.trans ((card_le_card hcov).trans (card_union_le _ _))
  have hS_sp := card_sdiff_add_card_inter (ctx.S v) R
  rw [opt.hS_card v] at hS_sp
  have hu := ctx.hd3_eq_uCnt v
  dsimp only [need, d2, base] at hpos hS_sp
  by_cases hvs : v = ctx.s0
  · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
      simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp <;> omega
  · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
      simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp <;> omega

/-- Universal cut-sum bound for `n3 = 8`. -/
lemma hsum_R_load_le_n8_gen (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (R : Finset (Fin 6))
    (hR_cond : (R.card ≤ 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)) ∨ R.card ≤ 2)
    (hR_sm2 : (R ∩ ctx.small).card ≤ 2)
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v)
    (T : Finset (Fin 13))
    (hT : ∀ v ∈ T, (R.card = 2 ∧ (ctx.w 0 ≠ 7 ∨ (0 : Fin 6) ∈ R)) ∧
      ctx.forbid v = ctx.forbid1 v ∧ ∃ c ∈ ctx.S v ∩ R, c ∉ ctx.forced v) :
    ∑ x ∈ R, ctx.load x + T.card ≤ 7 + (if (R ∩ ctx.small).card = 2 then 1 else 0) := by
  have hsum_eq : ∑ x ∈ R, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ R).card := by
    calc ∑ x ∈ R, ctx.load x = ∑ x ∈ R, ∑ v : Fin 13, if x ∈ ctx.S v then 1 else 0 :=
          sum_congr rfl fun x _ => by rw [load, card_filter]
      _ = ∑ v : Fin 13, ∑ x ∈ R, if x ∈ ctx.S v then 1 else 0 := sum_comm
      _ = ∑ v : Fin 13, (ctx.S v ∩ R).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
  have hout3 : 3 ≤ (if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R then (Finset.univ \ R).erase 0 else Finset.univ \ R).card := by
    split_ifs with h
    · rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ 0, h.2⟩), card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
      rcases hR_cond with ⟨_, h0⟩ | h2
      · exact absurd (h0 h.1) h.2
      · omega
    · rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
      rcases hR_cond with ⟨h3, _⟩ | h2 <;> omega
  have hpt_base : ∀ v : Fin 13,
      (v ∈ T → (ctx.S v ∩ R).card + ctx.d3 v ≤ 2) ∧
      ((R ∩ ctx.small).card ≤ 1 → (ctx.S v ∩ R).card + ctx.d3 v ≤ 3) := fun v => by
    constructor
    · intro hvT
      obtain ⟨⟨hR2, h0ok⟩, hfb, c, hc, hnf⟩ := hT v hvT
      have hout4 : 4 ≤ (if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R then (Finset.univ \ R).erase 0 else Finset.univ \ R).card := by
        rw [if_neg (by rcases h0ok with h | h <;> tauto), card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega
      have := ctx.hpt_cut_unforced opt R hR_cut v c (mem_inter.mp hc).1 (mem_inter.mp hc).2 hnf hfb 4 hout4; omega
    · intro hsm1
      by_cases hemp : (ctx.S v ∩ R).card = 0
      · have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
      by_cases hex : ∃ c ∈ ctx.S v ∩ R, c ∉ ctx.forced v
      · obtain ⟨c, hc, hnf⟩ := hex
        have hcS := (mem_inter.mp hc).1; have hcR := (mem_inter.mp hc).2
        have hpos := ctx.hneed_pos_of_mem_S opt hcS
        by_cases hfb : ctx.forbid v = ctx.forbid1 v
        · have := ctx.hpt_cut_unforced opt R hR_cut v c hcS hcR hnf hfb 3 hout3; omega
        · have hvb0 : v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card := by
            by_contra hnot; apply hfb; dsimp only [forbid]; rw [if_neg (by omega), if_neg hnot]
          have hS_sub_sm : ctx.S v ⊆ ctx.small := fun x hx => by
            have hnf' := disjoint_left.mp (opt.hS_disj v) hx
            have hbig_f : ctx.big ⊆ ctx.forbid v := fun b hb => by
              dsimp only [forbid]; rw [if_neg (by omega), if_pos hvb0]; exact mem_union_right _ hb
            exact (ctx.hsmall_or_big x).resolve_right (fun hb => hnf' (hbig_f hb))
          have hle1 : (ctx.S v ∩ R).card ≤ 1 :=
            (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, hS_sub_sm (mem_inter.mp hx).1⟩)).trans hsm1
          have := ctx.hd3_le2_of_need_pos hpos; omega
      · push Not at hex
        obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (ctx.S v ∩ R).card)
        have hcf := hex c hc; have hpos := ctx.hneed_pos_of_mem_S opt (mem_inter.mp hc).1
        have hvb0 : v ∈ ctx.bstarNoS0 ∧ (ctx.smFree v).card < ctx.need v := by
          by_contra hnot; dsimp only [forced] at hcf; rw [if_neg (by omega), if_neg hnot] at hcf; exact notMem_empty _ hcf
        have hSR_sm : ctx.S v ∩ R ⊆ R ∩ ctx.small := fun x hx => by
          have hf := hex x hx; dsimp only [forced] at hf; rw [if_neg (by omega), if_pos hvb0] at hf
          exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp hf).1⟩
        have hle1 := (card_le_card hSR_sm).trans hsm1
        have := ctx.hd3_le2_of_need_pos hpos; omega
  by_cases hsm2 : (R ∩ ctx.small).card = 2
  · rw [if_pos hsm2]
    have hsm3 : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
    have hex_out : (ctx.small \ R).Nonempty := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter ctx.small R
      rw [inter_comm] at h1; omega)
    obtain ⟨s_out, hs_out⟩ := hex_out
    have hs_sm := (mem_sdiff.mp hs_out).1; have hs_notR := (mem_sdiff.mp hs_out).2
    have hpt2 : ∀ v : Fin 13, (ctx.S v ∩ R).card + ctx.d3 v + (if v ∈ T then 1 else 0) ≤
        3 + (if v ∈ ctx.bstar ∩ ctx.U s_out then 1 else 0) := fun v => by
      by_cases hvT : v ∈ T
      · rw [if_pos hvT]; have := (hpt_base v).1 hvT; omega
      · rw [if_neg hvT]
        by_cases hemp : (ctx.S v ∩ R).card = 0
        · have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
        by_cases hex : ∃ c ∈ ctx.S v ∩ R, c ∉ ctx.forced v
        · obtain ⟨c, hc, hnf⟩ := hex
          have hcS := (mem_inter.mp hc).1; have hcR := (mem_inter.mp hc).2
          have hpos := ctx.hneed_pos_of_mem_S opt hcS
          by_cases hfb : ctx.forbid v = ctx.forbid1 v
          · have := ctx.hpt_cut_unforced opt R hR_cut v c hcS hcR hnf hfb 3 hout3; omega
          · have hvb0 : v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card := by
              by_contra hnot; apply hfb; dsimp only [forbid]; rw [if_neg (by omega), if_neg hnot]
            have hS_sub_sm : ctx.S v ⊆ ctx.small := fun x hx => by
              have hnf' := disjoint_left.mp (opt.hS_disj v) hx
              have hbig_f : ctx.big ⊆ ctx.forbid v := fun b hb => by
                dsimp only [forbid]; rw [if_neg (by omega), if_pos hvb0]; exact mem_union_right _ hb
              exact (ctx.hsmall_or_big x).resolve_right (fun hb => hnf' (hbig_f hb))
            have hle2 : (ctx.S v ∩ R).card ≤ 2 :=
              (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, hS_sub_sm (mem_inter.mp hx).1⟩)).trans hR_sm2
            have hd2 := ctx.hd3_le2_of_need_pos hpos
            by_cases hge4 : (ctx.S v ∩ R).card + ctx.d3 v ≤ 3
            · omega
            · have hSR2 : (ctx.S v ∩ R).card = 2 := by omega
              have hdv2 : ctx.d3 v = 2 := by omega
              have hu := ctx.hd3_eq_uCnt v; rw [if_pos (mem_erase.mp hvb0.1).2] at hu
              have hnd2 : ctx.need v ≤ 2 := by
                dsimp only [need, d2, base]; by_cases hbo : v ∈ ctx.bother <;>
                  simp only [(mem_erase.mp hvb0.1).2, (mem_erase.mp hvb0.1).1, hbo, ne_eq, not_false_eq_true, and_self, ↓reduceIte] <;> omega
              have hSeq : ctx.S v ∩ R = ctx.S v :=
                eq_of_subset_of_card_le inter_subset_left (by rw [opt.hS_card v, hSR2]; omega)
              have hns : s_out ∉ ctx.S v := fun h => hs_notR (mem_inter.mp (hSeq.symm ▸ h)).2
              have hvUs := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hs_notR hs_sm v hcS).resolve_left hns
              rw [if_pos (mem_inter.mpr ⟨(mem_erase.mp hvb0.1).2, hvUs⟩)]; omega
        · push Not at hex
          obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (ctx.S v ∩ R).card)
          have hcf := hex c hc; have hpos := ctx.hneed_pos_of_mem_S opt (mem_inter.mp hc).1
          have hvb0 : v ∈ ctx.bstarNoS0 ∧ (ctx.smFree v).card < ctx.need v := by
            by_contra hnot; dsimp only [forced] at hcf; rw [if_neg (by omega), if_neg hnot] at hcf; exact notMem_empty _ hcf
          have hSR_sub : ctx.S v ∩ R ⊆ ctx.forced v ∩ R := fun x hx => mem_inter.mpr ⟨hex x hx, (mem_inter.mp hx).2⟩
          have hSR_sm : ctx.S v ∩ R ⊆ R ∩ ctx.small := fun x hx => by
            have hf := hex x hx; dsimp only [forced] at hf; rw [if_neg (by omega), if_pos hvb0] at hf
            exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp hf).1⟩
          have hd2 := ctx.hd3_le2_of_need_pos hpos
          by_cases hdv2 : ctx.d3 v = 2
          · have hu := ctx.hd3_eq_uCnt v; rw [if_pos (mem_erase.mp hvb0.1).2] at hu
            have hnd2 : ctx.need v ≤ 2 := by
              dsimp only [need, d2, base]; by_cases hbo : v ∈ ctx.bother <;>
                simp only [(mem_erase.mp hvb0.1).2, (mem_erase.mp hvb0.1).1, hbo, ne_eq, not_false_eq_true, and_self, ↓reduceIte] <;> omega
            have hfc : (ctx.forced v).card ≤ 1 := by dsimp only [forced]; rw [if_neg (by omega), if_pos hvb0]; omega
            have := (card_le_card hSR_sub).trans ((card_le_card inter_subset_left).trans hfc); omega
          · have := (card_le_card hSR_sm).trans hR_sm2; omega
    have hs := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt2 v
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← hsum_eq, ctx.hsum_d3, hn8,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter, ← card_filter] at hs
    have hT_eq : (Finset.univ.filter fun v : Fin 13 => v ∈ T).card = T.card := by congr 1; ext v; simp
    have hb_eq : (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bstar ∩ ctx.U s_out).card = (ctx.bstar ∩ ctx.U s_out).card := by
      congr 1; ext v; simp
    rw [hT_eq, hb_eq] at hs
    have hbl := ctx.hbstar_lin hs_sm; omega
  · rw [if_neg hsm2]
    have hsm1 : (R ∩ ctx.small).card ≤ 1 := by omega
    have hpt1 : ∀ v : Fin 13, (ctx.S v ∩ R).card + ctx.d3 v + (if v ∈ T then 1 else 0) ≤ 3 := fun v => by
      by_cases hvT : v ∈ T
      · rw [if_pos hvT]; have := (hpt_base v).1 hvT; omega
      · rw [if_neg hvT]; have := (hpt_base v).2 hsm1; omega
    have hs := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt1 v
    rw [sum_add_distrib, sum_add_distrib, ← hsum_eq, ctx.hsum_d3, hn8,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter] at hs
    have hT_eq : (Finset.univ.filter fun v : Fin 13 => v ∈ T).card = T.card := by congr 1; ext v; simp
    rw [hT_eq] at hs; omega

/-- Tighter `|R| = 2`, `R ⊆ big`, `w 0 = 7`, `0 ∉ R` bound for `n3 = 8`: `∑ x ∈ R, load x ≤ 6`. -/
lemma hsum_R_load_le6_of_R2_big_not0_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (R : Finset (Fin 6)) (hR2 : R.card = 2) (hR_big : ∀ x ∈ R, x ∈ ctx.big)
    (hw07 : ctx.w 0 = 7) (h0notR : (0 : Fin 6) ∉ R)
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v) :
    ∑ x ∈ R, ctx.load x ≤ 6 := by
  have h0bo : (0 : Fin 6) = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
  have hsum_eq : ∑ x ∈ R, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ R).card := by
    calc ∑ x ∈ R, ctx.load x = ∑ x ∈ R, ∑ v : Fin 13, if x ∈ ctx.S v then 1 else 0 :=
          sum_congr rfl fun x _ => by rw [load, card_filter]
      _ = ∑ v : Fin 13, ∑ x ∈ R, if x ∈ ctx.S v then 1 else 0 := sum_comm
      _ = ∑ v : Fin 13, (ctx.S v ∩ R).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
  have hout3 : 3 ≤ (if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R then (Finset.univ \ R).erase 0 else Finset.univ \ R).card := by
    rw [if_pos ⟨hw07, h0notR⟩, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ 0, h0notR⟩),
        card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega
  have hpt : ∀ v : Fin 13, (ctx.S v ∩ R).card + ctx.d3 v ≤ 3 := fun v => by
    by_cases hemp : (ctx.S v ∩ R).card = 0
    · have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (ctx.S v ∩ R).card)
    have hcS := (mem_inter.mp hc).1; have hcR := (mem_inter.mp hc).2
    have hcb := hR_big c hcR
    have := ctx.hpt_cut_unforced opt R hR_cut v c hcS hcR (ctx.hnot_forced_of_big hcb v)
      (ctx.hforbid_of_big_mem_S opt hcS hcb) 3 hout3; omega
  have hpt_drop : ∀ v : Fin 13, 1 ≤ (ctx.S v ∩ R).card →
      (v ∈ ctx.bstar ∪ ctx.bother ∨ ctx.d3 v ≤ 1) →
      (ctx.S v ∩ R).card + ctx.d3 v ≤ 2 := fun v hposR hcond => by
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (ctx.S v ∩ R).card)
    have hcS := (mem_inter.mp hc).1; have hcR := (mem_inter.mp hc).2
    have hcb := hR_big c hcR; have hnf := ctx.hnot_forced_of_big hcb v
    have hfb := ctx.hforbid_of_big_mem_S opt hcS hcb
    have hpos := ctx.hneed_pos_of_mem_S opt hcS
    by_cases h0f0 : ctx.forbid1 v = ctx.forbid0 v
    · have hcov4 : Finset.univ \ R ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
        rcases hR_cut c hcR v hcS hnf y (mem_sdiff.mp hy).2 with hS | hF
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, (mem_sdiff.mp hy).2⟩)
        · rw [hfb, h0f0] at hF; exact mem_union_right _ hF
      have hcard4 : 4 ≤ (ctx.S v \ R).card + ctx.uCnt v := by
        calc 4 = (Finset.univ \ R).card := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega
          _ ≤ ((ctx.S v \ R) ∪ ctx.forbid0 v).card := card_le_card hcov4
          _ ≤ (ctx.S v \ R).card + ctx.uCnt v := card_union_le _ _
      have hS_sp := card_sdiff_add_card_inter (ctx.S v) R; rw [opt.hS_card v] at hS_sp
      have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hpos hS_sp
      by_cases hvs : v = ctx.s0
      · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
          simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp <;> omega
      · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
          simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp <;> omega
    · have hnd2 : ctx.need v ≤ 2 := by
        by_contra hgt; apply h0f0; dsimp only [forbid1]; rw [if_neg (by omega)]
      have hnb : v ∉ ctx.bother := fun hbo => by
        apply h0f0; dsimp only [forbid1]; rw [if_pos ⟨hnd2, hw07⟩]
        exact insert_eq_of_mem (mem_filter.mpr ⟨mem_univ 0, h0bo ▸ ctx.hbo_sub hbo⟩)
      have hcard3 : 3 ≤ (ctx.S v \ R).card + ctx.uCnt v := by
        have hcov3 : (Finset.univ \ R).erase 0 ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
          have hyR := (mem_sdiff.mp (mem_erase.mp hy).2).2
          rcases hR_cut c hcR v hcS hnf y hyR with hS | hF
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hyR⟩)
          · rw [hfb] at hF; dsimp only [forbid1] at hF; rw [if_pos ⟨hnd2, hw07⟩] at hF
            exact mem_union_right _ ((mem_insert.mp hF).resolve_left (mem_erase.mp hy).1)
        calc 3 = ((Finset.univ \ R).erase 0).card := by
              rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ 0, h0notR⟩),
                  card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]; omega
          _ ≤ ((ctx.S v \ R) ∪ ctx.forbid0 v).card := card_le_card hcov3
          _ ≤ (ctx.S v \ R).card + ctx.uCnt v := card_union_le _ _
      have hS_sp := card_sdiff_add_card_inter (ctx.S v) R; rw [opt.hS_card v] at hS_sp
      have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hpos hS_sp hnd2
      rcases hcond with hbb | hd1
      · have hbs : v ∈ ctx.bstar := (mem_union.mp hbb).resolve_right hnb
        by_cases hvs : v = ctx.s0
        · subst hvs; simp only [ctx.hs0_mem, hnb, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp hnd2; omega
        · simp only [hbs, hnb, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp hnd2; omega
      · by_cases hvs : v = ctx.s0
        · subst hvs; simp only [ctx.hs0_mem, hnb, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hS_sp hnd2; omega
        · by_cases hbs : v ∈ ctx.bstar <;>
            simp only [hbs, hnb, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hS_sp hnd2 <;> omega
  by_cases hex : ∃ v : Fin 13, 1 ≤ (ctx.S v ∩ R).card ∧ (v ∈ ctx.bstar ∪ ctx.bother ∨ ctx.d3 v ≤ 1)
  · obtain ⟨v0, hv0pos, hv0cond⟩ := hex
    have hdrop := hpt_drop v0 hv0pos hv0cond
    have hs : ∑ v : Fin 13, ((ctx.S v ∩ R).card + ctx.d3 v) ≤ 38 := by
      rw [← add_sum_erase Finset.univ (fun v : Fin 13 => (ctx.S v ∩ R).card + ctx.d3 v) (mem_univ v0)]
      have hr : ∑ v ∈ Finset.univ.erase v0, ((ctx.S v ∩ R).card + ctx.d3 v) ≤ 36 := by
        calc ∑ v ∈ Finset.univ.erase v0, ((ctx.S v ∩ R).card + ctx.d3 v)
            ≤ ∑ _v ∈ Finset.univ.erase v0, 3 := sum_le_sum fun v _ => hpt v
          _ = 36 := by rw [sum_const, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]; decide
      omega
    rw [sum_add_distrib, ← hsum_eq, ctx.hsum_d3, hn8] at hs; omega
  · push Not at hex
    have hle1 : ∀ v : Fin 13, (ctx.S v ∩ R).card ≤ if v ∈ Finset.univ \ (ctx.bstar ∪ ctx.bother) then 1 else 0 := fun v => by
      by_cases h0 : (ctx.S v ∩ R).card = 0
      · split_ifs <;> omega
      · have hpos : 1 ≤ (ctx.S v ∩ R).card := by omega
        have hnot := hex v hpos
        rw [if_pos (mem_sdiff.mpr ⟨mem_univ v, hnot.1⟩)]
        have := hpt v; omega
    have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
      have hu := card_union_add_card_inter ctx.bstar ctx.bother
      have hi := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
      rw [ctx.hbstar4, ctx.hbother4] at hu; omega
    calc ∑ x ∈ R, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ R).card := hsum_eq
      _ ≤ ∑ v : Fin 13, (if v ∈ Finset.univ \ (ctx.bstar ∪ ctx.bother) then 1 else 0) := sum_le_sum fun v _ => hle1 v
      _ = (Finset.univ \ (ctx.bstar ∪ ctx.bother)).card := by
          rw [← card_filter]; congr 1; ext v; simp
      _ ≤ 6 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega

set_option maxHeartbeats 800000 in
/-- For `n3 = 8`, every `w = 3` color has `load c ≤ 5`. -/
lemma hload_u3_le5_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (c : Fin 6) (hw3 : ctx.w c = 3) : ctx.load c ≤ 5 := by
  by_contra hgt; push Not at hgt
  have hc_sm : c ∈ ctx.small := by rw [hsmall_iff]; omega
  have hsm3 : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
  have hsum14 := (ctx.hsum_load_n8 opt hn8).1
  obtain ⟨R, hcR, hR_L, hR_sb, hR_ss, hR_cut⟩ := opt.hcut_all c
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt (by omega) R hcR hR_cut
  have hR_loads : ∀ x ∈ R, (x ∈ ctx.small → 5 ≤ ctx.load x) ∧
      (ctx.w x = 6 → 3 ≤ ctx.load x) ∧ (ctx.w x = 7 → 2 ≤ ctx.load x) := fun x hx => by
    refine ⟨fun hxs => ?_, fun h6 => ?_, fun h7 => ?_⟩
    · have hL := hR_L x hx; dsimp only [Lval] at hL
      have hxs' := hxs; rw [hsmall_iff] at hxs'
      rcases ctx.hw_cases x with h | h | h | h
      · omega
      · by_cases hgap : ctx.load x + ctx.w x + 1 = ctx.load c + ctx.w c
        · have := hR_ss hc_sm x hx hxs hgap; omega
        · omega
      · omega
      · omega
    · have hL := hR_sb hc_sm x hx (by rw [hbig_iff]; omega); dsimp only [Lval] at hL; omega
    · have hL := hR_sb hc_sm x hx (by rw [hbig_iff]; omega); dsimp only [Lval] at hL; omega
  by_cases hRsm3 : (R ∩ ctx.small).card = 3
  · have hsm_sub : ctx.small ⊆ R := by
      have heq : R ∩ ctx.small = ctx.small := eq_of_subset_of_card_le inter_subset_right (by omega)
      intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
    have hge16 : 16 ≤ ∑ x ∈ ctx.small, ctx.load x := by
      rw [← add_sum_erase ctx.small ctx.load hc_sm]
      have h2 : (ctx.small.erase c).card = 2 := by rw [card_erase_of_mem hc_sm, hsm3]
      have hr : 10 ≤ ∑ x ∈ ctx.small.erase c, ctx.load x := by
        calc 10 = 5 * (ctx.small.erase c).card := by rw [h2]
          _ = ∑ _x ∈ ctx.small.erase c, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ ctx.small.erase c, ctx.load x := sum_le_sum fun x hx =>
              (hR_loads x (hsm_sub (mem_erase.mp hx).2)).1 (mem_erase.mp hx).2
      omega
    have := sum_le_sum_of_subset_of_nonneg (subset_univ ctx.small) (f := ctx.load) fun _ _ _ => Nat.zero_le _; omega
  have hRsm2 : (R ∩ ctx.small).card ≤ 2 := by
    have := card_le_card (inter_subset_right (s₁ := R) (s₂ := ctx.small)); omega
  by_cases hcond : (R.card ≤ 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)) ∨ R.card ≤ 2
  · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R hcond hRsm2 hR_cut ∅ (by simp)
    simp only [card_empty, add_zero] at hsum_ub
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hcR]; omega : 0 < (R.erase c).card)
    have hxne := (mem_erase.mp hx).1; have hxR := (mem_erase.mp hx).2
    have h2le : ctx.load c + ctx.load x ≤ ∑ z ∈ R, ctx.load z := by
      rw [← sum_pair hxne.symm]
      exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hxR)) fun _ _ _ => Nat.zero_le _
    by_cases hsm2 : (R ∩ ctx.small).card = 2
    · obtain ⟨s, hs⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hcR, hc_sm⟩), hsm2]; omega : 0 < ((R ∩ ctx.small).erase c).card)
      have hsne := (mem_erase.mp hs).1; have hsR := (mem_inter.mp (mem_erase.mp hs).2).1; have hssm := (mem_inter.mp (mem_erase.mp hs).2).2
      have h5 := (hR_loads s hsR).1 hssm
      have h2le' : ctx.load c + ctx.load s ≤ ∑ z ∈ R, ctx.load z := by
        rw [← sum_pair hsne.symm]
        exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hsR)) fun _ _ _ => Nat.zero_le _
      rw [if_pos hsm2] at hsum_ub; omega
    · rw [if_neg hsm2] at hsum_ub
      rcases ctx.hw_cases x with h | h | h | h
      · have := (hR_loads x hxR).1 (by rw [hsmall_iff]; omega); omega
      · have := (hR_loads x hxR).1 (by rw [hsmall_iff]; omega); omega
      · have := (hR_loads x hxR).2.1 h; omega
      · have := (hR_loads x hxR).2.2 h; omega
  · push Not at hcond
    by_cases hsm2 : (R ∩ ctx.small).card = 2
    · obtain ⟨s, hs⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨hcR, hc_sm⟩), hsm2]; omega : 0 < ((R ∩ ctx.small).erase c).card)
      have hsne := (mem_erase.mp hs).1; have hsR := (mem_inter.mp (mem_erase.mp hs).2).1; have hssm := (mem_inter.mp (mem_erase.mp hs).2).2
      have h5 := (hR_loads s hsR).1 hssm
      obtain ⟨s_out, hs_out⟩ := card_pos.mp (by have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega : 0 < (ctx.small \ R).card)
      have hsout_sm := (mem_sdiff.mp hs_out).1; have hsout_notR := (mem_sdiff.mp hs_out).2
      have hsum_R14 : 14 ≤ ∑ z ∈ R, ctx.load z := by
        by_cases hR3 : R.card = 3
        · have h07 := hcond.1 (le_of_eq hR3)
          have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            have hsub : ({c, s} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsR)
            have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsne.symm, hR3] at this; omega : 0 < (R \ {c, s}).card)
          have hb1R := (mem_sdiff.mp hb1).1
          have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h12 : b1 ≠ s := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have hb1_big : b1 ∈ ctx.big := (ctx.hsmall_or_big b1).resolve_left (fun hsm => by
            have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (insert_subset (mem_inter.mpr ⟨hsR, hssm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1R, hsm⟩))))
            rw [card_insert_of_notMem (by simp [hsne.symm, h11.symm]), card_pair h12.symm] at hc; omega)
          have hb16 : ctx.w b1 = 6 := by rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun h => h07.2 (h0bo ▸ h ▸ hb1R)) with h | h <;> change ctx.w b1 = _ at h <;> omega
          have hlb1 := (hR_loads b1 hb1R).2.1 hb16
          have hs' := sum_le_sum_of_subset_of_nonneg (insert_subset hcR (insert_subset hsR (singleton_subset_iff.mpr hb1R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hsne.symm, h11.symm]), sum_pair h12.symm] at hs'; omega
        · have hRb2 : 2 ≤ (R \ {c, s}).card := by
            have hsub : ({c, s} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsR)
            have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsne.symm] at this; omega
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (R \ {c, s}).card)
          have hb1R := (mem_sdiff.mp hb1).1; have hb2R := (mem_sdiff.mp hb2).1
          have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h12 : b1 ≠ s := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h21 : b2 ≠ c := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
          have h22 : b2 ≠ s := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
          have hge2 : ∀ x ∈ R, 2 ≤ ctx.load x := fun x hx => by
            rcases ctx.hw_cases x with h | h | h | h
            · have := (hR_loads x hx).1 (by rw [hsmall_iff]; omega); omega
            · have := (hR_loads x hx).1 (by rw [hsmall_iff]; omega); omega
            · have := (hR_loads x hx).2.1 h; omega
            · exact (hR_loads x hx).2.2 h
          have hs' := sum_le_sum_of_subset_of_nonneg (insert_subset hcR (insert_subset hsR (insert_subset hb1R (singleton_subset_iff.mpr hb2R)))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hsne.symm, h11.symm, h21.symm]), sum_insert (by simp [h12.symm, h22.symm]), sum_pair hb12] at hs'
          have := hge2 b1 hb1R; have := hge2 b2 hb2R; omega
      have hlout0 : ctx.load s_out = 0 := by
        have hs' := sum_le_sum_of_subset_of_nonneg (subset_univ (insert s_out R)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
        rw [sum_insert hsout_notR] at hs'; omega
      have hAc_sub_U : ctx.A c ⊆ ctx.U s_out := fun v hv =>
        (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsout_notR hsout_sm v (mem_filter.mp hv).2).resolve_left
          (fun h => by have : 1 ≤ ctx.load s_out := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega)
      have hle := card_le_card hAc_sub_U; rw [hsmall_iff] at hsout_sm; change ctx.load c ≤ ctx.w s_out at hle; omega
    · -- (R ∩ small).card = 1, R.card ≥ 3: ∑_R load ≥ 6 + 3 + 3 = 12, s_a, s_b ∈ small \ R have load sum ≤ 2 => 4 ≤ |U s_a ∩ U s_b| ≤ 1!
      have hRsm1 : (R ∩ ctx.small).card = 1 := by have : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hcR, hc_sm⟩⟩; omega
      have hsm_out2 : (ctx.small \ R).card = 2 := by have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
      have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
      have hbig_other : ∀ x ∈ R.erase c, x ∈ ctx.big := fun x hx =>
        (ctx.hsmall_or_big x).resolve_left (fun hsm => by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx).2, hsm⟩)))
          rw [card_pair (mem_erase.mp hx).1.symm] at hc; omega)
      have hsum_R12 : 12 ≤ ∑ z ∈ R, ctx.load z := by
        by_cases hR3 : R.card = 3
        · have h07 := hcond.1 (le_of_eq hR3)
          have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hcR, hR3]; omega : 1 < (R.erase c).card)
          have hb1R := (mem_erase.mp hb1).2; have hb2R := (mem_erase.mp hb2).2
          have hb16 : ctx.w b1 = 6 := by have hb := hbig_other b1 hb1; rw [hbig_iff] at hb; rcases ctx.hw_other b1 (fun h => h07.2 (h0bo ▸ h ▸ hb1R)) with h | h <;> change ctx.w b1 = _ at h <;> omega
          have hb26 : ctx.w b2 = 6 := by have hb := hbig_other b2 hb2; rw [hbig_iff] at hb; rcases ctx.hw_other b2 (fun h => h07.2 (h0bo ▸ h ▸ hb2R)) with h | h <;> change ctx.w b2 = _ at h <;> omega
          have hs' := sum_le_sum_of_subset_of_nonneg (insert_subset hcR (insert_subset hb1R (singleton_subset_iff.mpr hb2R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [(mem_erase.mp hb1).1.symm, (mem_erase.mp hb2).1.symm]), sum_pair hb12] at hs'
          have := (hR_loads b1 hb1R).2.1 hb16; have := (hR_loads b2 hb2R).2.1 hb26; omega
        · rw [← add_sum_erase R ctx.load hcR]
          have h3c : 3 ≤ (R.erase c).card := by rw [card_erase_of_mem hcR]; omega
          have hr : 6 ≤ ∑ z ∈ R.erase c, ctx.load z := by
            calc 6 ≤ 2 * (R.erase c).card := by omega
              _ = ∑ _z ∈ R.erase c, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ R.erase c, ctx.load z := sum_le_sum fun z hz => by
                  have hzb := hbig_other z hz; rw [hbig_iff] at hzb
                  rcases ctx.hw_cases z with h | h | h | h
                  · omega
                  · omega
                  · have := (hR_loads z (mem_erase.mp hz).2).2.1 h; omega
                  · exact (hR_loads z (mem_erase.mp hz).2).2.2 h
          omega
      have hab_le2 : ctx.load s_a + ctx.load s_b ≤ 2 := by
        have hs' := sum_le_sum_of_subset_of_nonneg (subset_univ (insert s_a (insert s_b R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
        rw [sum_insert (by simp [hsab, hsa_notR]), sum_insert hsb_notR] at hs'; omega
      have hsub : ctx.A c \ (ctx.A s_a ∪ ctx.A s_b) ⊆ ctx.U s_a ∩ ctx.U s_b := fun v hv => by
        have hvAc := (mem_sdiff.mp hv).1; have hnm := (mem_sdiff.mp hv).2; rw [mem_union, not_or] at hnm
        exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v (mem_filter.mp hvAc).2).resolve_left (fun h => hnm.1 (mem_filter.mpr ⟨mem_univ _, h⟩)),
          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v (mem_filter.mp hvAc).2).resolve_left (fun h => hnm.2 (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
      have h1 := card_sdiff_add_card_inter (ctx.A c) (ctx.A s_a ∪ ctx.A s_b)
      have h2 : (ctx.A c ∩ (ctx.A s_a ∪ ctx.A s_b)).card ≤ (ctx.A s_a).card + (ctx.A s_b).card :=
        (card_le_card inter_subset_right).trans (card_union_le _ _)
      have hle1 := (card_le_card hsub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab)
      change _ + _ = ctx.load c at h1; change _ ≤ ctx.load s_a + ctx.load s_b at h2; omega

set_option maxHeartbeats 800000 in
/-- For `n3 = 8`, if `w c_bo = 4`, then `load c_bo ≤ 4`. -/
lemma hload_u4_le4_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (hw4 : ctx.w ctx.c_bo = 4) : ctx.load ctx.c_bo ≤ 4 := by
  by_contra hgt; push Not at hgt
  have hbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
    have h0bo : (0 : Fin 6) = ctx.c_bo := by
      by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
    rw [h0bo] at h7; omega
  have hbig_w6 : ∀ b ∈ ctx.big, ctx.w b = 6 := fun b hb => by
    have hne : b ≠ ctx.c_bo := fun e => by rw [e, hbig_iff] at hb; omega
    rw [hbig_iff] at hb; rcases ctx.hw_other b hne with h | h <;> change ctx.w b = _ at h <;> omega
  have hsm_card : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
  have hbig_card : ctx.big.card = 3 := by have := ctx.hbig_card; rw [hn8] at this; exact this
  obtain ⟨R, hboR, hR_L, hR_sb, hR_ss, hR_cut⟩ := opt.hcut_all ctx.c_bo
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt (by omega) R hboR hR_cut
  have hload_in_R : ∀ x ∈ R, (x ∈ ctx.big → 3 ≤ ctx.load x) ∧ (x ∈ ctx.small → x ≠ ctx.c_bo → 5 ≤ ctx.load x) := fun x hx => by
    constructor
    · intro hxb; have hL := hR_sb hbo_sm x hx hxb; have h6 := hbig_w6 x hxb; dsimp only [Lval] at hL; omega
    · intro hxs hne
      have hw3 : ctx.w x = 3 := by
        rw [hsmall_iff] at hxs; rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
      have hL := hR_L x hx; dsimp only [Lval] at hL; omega
  have hsum14 := (ctx.hsum_load_n8 opt hn8).1
  by_cases hRsm3 : (R ∩ ctx.small).card = 3
  · have hsm_sub : ctx.small ⊆ R := by
      have heq : R ∩ ctx.small = ctx.small := eq_of_subset_of_card_le inter_subset_right (by omega)
      intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
    have hsum_sm : 15 ≤ ∑ x ∈ ctx.small, ctx.load x := by
      rw [← add_sum_erase ctx.small ctx.load hbo_sm]
      have h2 : (ctx.small.erase ctx.c_bo).card = 2 := by rw [card_erase_of_mem hbo_sm, hsm_card]
      have hr : 10 ≤ ∑ x ∈ ctx.small.erase ctx.c_bo, ctx.load x := by
        calc 10 = 5 * (ctx.small.erase ctx.c_bo).card := by rw [h2]
          _ = ∑ _x ∈ ctx.small.erase ctx.c_bo, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ ctx.small.erase ctx.c_bo, ctx.load x := sum_le_sum fun x hx =>
              (hload_in_R x (hsm_sub (mem_erase.mp hx).2)).2 (mem_erase.mp hx).2 (mem_erase.mp hx).1
      omega
    have := sum_le_sum_of_subset_of_nonneg (subset_univ ctx.small) (f := ctx.load) fun _ _ _ => Nat.zero_le _; omega
  · have hRsm2 : (R ∩ ctx.small).card ≤ 2 := by
      have := (card_le_card (inter_subset_right (s₁ := R) (s₂ := ctx.small))); omega
    by_cases hR3 : R.card ≤ 3
    · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inl ⟨hR3, fun h => absurd h hw0_ne7⟩) hRsm2 hR_cut ∅ (by simp)
      simp only [card_empty, add_zero] at hsum_ub
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hboR]; omega : 0 < (R.erase ctx.c_bo).card)
      have hxne := (mem_erase.mp hx).1; have hxR := (mem_erase.mp hx).2
      have h2le : ctx.load ctx.c_bo + ctx.load x ≤ ∑ z ∈ R, ctx.load z := by
        rw [← sum_pair hxne.symm]
        exact sum_le_sum_of_subset_of_nonneg (insert_subset hboR (singleton_subset_iff.mpr hxR)) fun _ _ _ => Nat.zero_le _
      rcases ctx.hsmall_or_big x with hxs | hxb
      · have h5 := (hload_in_R x hxR).2 hxs hxne; split_ifs at hsum_ub <;> omega
      · have h3 := (hload_in_R x hxR).1 hxb
        by_cases hsm2 : (R ∩ ctx.small).card = 2
        · obtain ⟨s, hs⟩ := card_pos.mp (by
            have hbo_in : ctx.c_bo ∈ R ∩ ctx.small := mem_inter.mpr ⟨hboR, hbo_sm⟩
            rw [card_erase_of_mem hbo_in]; omega : 0 < ((R ∩ ctx.small).erase ctx.c_bo).card)
          have hsne := (mem_erase.mp hs).1; have hsR := (mem_inter.mp (mem_erase.mp hs).2).1
          have hssm := (mem_inter.mp (mem_erase.mp hs).2).2
          have h5 := (hload_in_R s hsR).2 hssm hsne
          have h2le' : ctx.load ctx.c_bo + ctx.load s ≤ ∑ z ∈ R, ctx.load z := by
            rw [← sum_pair hsne.symm]
            exact sum_le_sum_of_subset_of_nonneg (insert_subset hboR (singleton_subset_iff.mpr hsR)) fun _ _ _ => Nat.zero_le _
          rw [if_pos hsm2] at hsum_ub; omega
        · rw [if_neg hsm2] at hsum_ub; omega
    · have hge14 : 14 ≤ ∑ z ∈ R, ctx.load z := by
        rw [← add_sum_erase R ctx.load hboR]
        have hr : 9 ≤ ∑ z ∈ R.erase ctx.c_bo, ctx.load z := by
          have h3c : 3 ≤ (R.erase ctx.c_bo).card := by rw [card_erase_of_mem hboR]; omega
          calc 9 ≤ 3 * (R.erase ctx.c_bo).card := by omega
            _ = ∑ _z ∈ R.erase ctx.c_bo, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ z ∈ R.erase ctx.c_bo, ctx.load z := sum_le_sum fun z hz => by
                have hzne := (mem_erase.mp hz).1; have hzR := (mem_erase.mp hz).2
                rcases ctx.hsmall_or_big z with hzs | hzb
                · have := (hload_in_R z hzR).2 hzs hzne; omega
                · exact (hload_in_R z hzR).1 hzb
        omega
      have hsum_all_eq14 : ∑ x : Fin 6, ctx.load x = 14 := by
        have := sum_le_sum_of_subset_of_nonneg (subset_univ R) (f := ctx.load) fun _ _ _ => Nat.zero_le _; omega
      have hsum_out0 : ∑ x ∈ Finset.univ \ R, ctx.load x = 0 := by
        have := sum_sdiff (subset_univ R) (f := ctx.load); omega
      have hRsm1 : (R ∩ ctx.small).card = 1 := by
        by_contra hne1
        have hbo_in : ctx.c_bo ∈ R ∩ ctx.small := mem_inter.mpr ⟨hboR, hbo_sm⟩
        have hge2 : 2 ≤ (R ∩ ctx.small).card := by
          have : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨ctx.c_bo, hbo_in⟩; omega
        obtain ⟨s, hs⟩ := card_pos.mp (by rw [card_erase_of_mem hbo_in]; omega : 0 < ((R ∩ ctx.small).erase ctx.c_bo).card)
        have hsne := (mem_erase.mp hs).1; have hsR := (mem_inter.mp (mem_erase.mp hs).2).1
        have hssm := (mem_inter.mp (mem_erase.mp hs).2).2
        have h5 := (hload_in_R s hsR).2 hssm hsne
        have hge16 : 16 ≤ ∑ z ∈ R, ctx.load z := by
          rw [← add_sum_erase R ctx.load hboR, ← add_sum_erase (R.erase ctx.c_bo) ctx.load (mem_erase.mpr ⟨hsne, hsR⟩)]
          have h2c : 2 ≤ ((R.erase ctx.c_bo).erase s).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hsne, hsR⟩), card_erase_of_mem hboR]; omega
          have hr : 6 ≤ ∑ z ∈ (R.erase ctx.c_bo).erase s, ctx.load z := by
            calc 6 ≤ 3 * ((R.erase ctx.c_bo).erase s).card := by omega
              _ = ∑ _z ∈ (R.erase ctx.c_bo).erase s, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ (R.erase ctx.c_bo).erase s, ctx.load z := sum_le_sum fun z hz => by
                  have hzne := (mem_erase.mp (mem_erase.mp hz).2).1; have hzR := (mem_erase.mp (mem_erase.mp hz).2).2
                  rcases ctx.hsmall_or_big z with hzs | hzb
                  · have := (hload_in_R z hzR).2 hzs hzne; omega
                  · exact (hload_in_R z hzR).1 hzb
          omega
        have := sum_le_sum_of_subset_of_nonneg (subset_univ R) (f := ctx.load) fun _ _ _ => Nat.zero_le _; omega
      have hsm_out2 : 2 ≤ (ctx.small \ R).card := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hs1_sm := (mem_sdiff.mp hs1).1; have hs1_notR := (mem_sdiff.mp hs1).2
      have hs2_sm := (mem_sdiff.mp hs2).1; have hs2_notR := (mem_sdiff.mp hs2).2
      have hl1 : ctx.load s1 = 0 := (sum_eq_zero_iff.mp hsum_out0) s1 (mem_sdiff.mpr ⟨mem_univ s1, hs1_notR⟩)
      have hl2 : ctx.load s2 = 0 := (sum_eq_zero_iff.mp hsum_out0) s2 (mem_sdiff.mpr ⟨mem_univ s2, hs2_notR⟩)
      have hsub : ctx.A ctx.c_bo ⊆ ctx.U s1 ∩ ctx.U s2 := fun v hv => by
        have hvS := (mem_filter.mp hv).2
        have hns1 : s1 ∉ ctx.S v := fun h => by have : 1 ≤ ctx.load s1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
        have hns2 : s2 ∉ ctx.S v := fun h => by have : 1 ≤ ctx.load s2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
        exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hs1_notR hs1_sm v hvS).resolve_left hns1,
          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hs2_notR hs2_sm v hvS).resolve_left hns2⟩
      have hle1 := (card_le_card hsub).trans (ctx.hsmall_lin hs1_sm hs2_sm hs12)
      change ctx.load ctx.c_bo ≤ 1 at hle1; omega

set_option maxHeartbeats 800000 in
/-- For `n3 = 8`, every `w = 6` color has `load c ≤ 3`. -/
lemma hload_u6_le3_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (c : Fin 6) (hw6 : ctx.w c = 6) : ctx.load c ≤ 3 := by
  by_contra hgt; push Not at hgt
  have hc_big : c ∈ ctx.big := by rw [hbig_iff]; omega
  obtain ⟨R, hcR, hR_L, _, _, hR_cut⟩ := opt.hcut_all c
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_big_load_ge2 opt hc_big (by omega) R hcR hR_cut
  have hR_big : ∀ x ∈ R, x ∈ ctx.big := fun x hx => by
    rcases ctx.hsmall_or_big x with hxs | hxb
    · exfalso; have hL := hR_L x hx; dsimp only [Lval] at hL
      rw [hsmall_iff] at hxs
      rcases ctx.hw_cases x with hw | hw | hw | hw
      · have := ctx.hload_u3_le5_n8 opt hn8 x hw; omega
      · have hxbo : x = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
        have := ctx.hload_u4_le4_n8 opt hn8 (hxbo ▸ hw); rw [hxbo] at hw hL; omega
      · omega
      · omega
    · exact hxb
  have hRsm0 : (R ∩ ctx.small).card = 0 := card_eq_zero.mpr (by
    ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro hxR hxs; exact disjoint_left.mp ctx.hdisj_sm_big hxs (hR_big x hxR))
  have hbig_card : ctx.big.card = 3 := by have := ctx.hbig_card; rw [hn8] at this; exact this
  have hR_le3 : R.card ≤ 3 := (card_le_card hR_big).trans (le_of_eq hbig_card)
  by_cases hR3 : R.card = 3
  · have hReq : R = ctx.big := eq_of_subset_of_card_le hR_big (by omega)
    have h0in : ctx.w 0 = 7 → (0 : Fin 6) ∈ R := fun hw07 => hReq ▸ (by rw [hbig_iff]; omega)
    have hsum7 := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inl ⟨hR_le3, h0in⟩) (by omega) hR_cut ∅ (by simp)
    simp only [card_empty, add_zero, hRsm0, show ¬ (0 = 2) by omega, ↓reduceIte] at hsum7
    have hge9 : 9 ≤ ∑ x ∈ R, ctx.load x := by
      rw [← add_sum_erase R ctx.load hcR]
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hcR, hR3]; omega : 1 < (R.erase c).card)
      have heq : R.erase c = {x1, x2} :=
        (eq_of_subset_of_card_le (insert_subset hx1 (singleton_subset_iff.mpr hx2)) (by rw [card_pair hx12, card_erase_of_mem hcR, hR3])).symm
      rw [heq, sum_pair hx12]
      have hLx1 := hR_L x1 (mem_erase.mp hx1).2; have hLx2 := hR_L x2 (mem_erase.mp hx2).2
      dsimp only [Lval] at hLx1 hLx2
      have hxb1 := hR_big x1 (mem_erase.mp hx1).2; have hxb2 := hR_big x2 (mem_erase.mp hx2).2
      rw [hbig_iff] at hxb1 hxb2
      by_cases h1 : ctx.w x1 = 7
      · have h1bo : x1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x1 hne with h | h <;> change ctx.w x1 = _ at h <;> omega
        have h2ne : x2 ≠ ctx.c_bo := fun h => hx12 (h1bo.trans h.symm)
        have h26 : ctx.w x2 = 6 := by rcases ctx.hw_other x2 h2ne with h | h <;> change ctx.w x2 = _ at h <;> omega
        omega
      · have h16 : ctx.w x1 = 6 := by rcases ctx.hw_cases x1 with h | h | h | h <;> omega
        rcases ctx.hw_cases x2 with h2 | h2 | h2 | h2 <;> omega
    omega
  · have hR2_eq : R.card = 2 := by omega
    by_cases h0out : ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R
    · have hsum6 := ctx.hsum_R_load_le6_of_R2_big_not0_n8 opt hn8 R hR2_eq hR_big h0out.1 h0out.2 hR_cut
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2_eq]; omega : 0 < (R.erase c).card)
      have hxne := (mem_erase.mp hx).1; have hxR := (mem_erase.mp hx).2
      have hxb := hR_big x hxR; rw [hbig_iff] at hxb
      have h0bo : (0 : Fin 6) = ctx.c_bo := by
        by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
      have hxne_bo : x ≠ ctx.c_bo := fun h => h0out.2 (h0bo ▸ h ▸ hxR)
      have hwx6 : ctx.w x = 6 := by rcases ctx.hw_other x hxne_bo with h | h <;> change ctx.w x = _ at h <;> omega
      have hLx := hR_L x hxR; dsimp only [Lval] at hLx
      have h2le : ctx.load c + ctx.load x ≤ ∑ z ∈ R, ctx.load z := by
        rw [← sum_pair hxne.symm]
        exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hxR)) fun _ _ _ => Nat.zero_le _
      omega
    · have h0ok : ctx.w 0 ≠ 7 ∨ (0 : Fin 6) ∈ R := by tauto
      have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inr (le_of_eq hR2_eq)) (by omega) hR_cut (ctx.A c)
        (fun v hv => ⟨⟨hR2_eq, h0ok⟩, ctx.hforbid_of_big_mem_S opt (mem_filter.mp hv).2 hc_big,
          c, mem_inter.mpr ⟨(mem_filter.mp hv).2, hcR⟩, ctx.hnot_forced_of_big hc_big v⟩)
      rw [hRsm0, if_neg (by omega)] at hsum_ub
      have hcle : ctx.load c ≤ ∑ z ∈ R, ctx.load z := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hcR
      change _ + ctx.load c ≤ _ at hsum_ub; omega

/-- Monster lemma for `n3 = 8`: for any `c = ord idx` with `w c = 6` and any `v ∈ A c ∩ bstarNoS0`,
    we have `3 ≤ score idx v` (so every low-score vertex `score idx v ≤ 2` is OUTSIDE `bstarNoS0`). -/
lemma hbstarNoS0_score_ge3_of_w6_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (idx : Fin 6) (hw6 : ctx.w (ctx.ord idx) = 6) {v : Fin 13}
    (hvAc : v ∈ ctx.A (ctx.ord idx)) (hvb0 : v ∈ ctx.bstarNoS0) :
    3 ≤ ctx.score idx v := by
  have hc_big : ctx.ord idx ∈ ctx.big := by rw [hbig_iff]; omega
  have hvSc : ctx.ord idx ∈ ctx.S v := (mem_filter.mp hvAc).2
  have hpos := ctx.hneed_pos_of_mem_S opt hvSc
  have hsm3 : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
  have hlt : (ctx.smFree v).card < ctx.need v := by
    by_contra hge; push Not at hge
    have hcf : ctx.ord idx ∈ ctx.forbid v := by
      dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hvb0, hge⟩]; exact mem_union_right _ hc_big
    exact disjoint_left.mp (opt.hS_disj v) hvSc hcf
  have hsmf_ge : 3 - ctx.uCnt v ≤ (ctx.smFree v).card := by
    have h1 := card_sdiff_add_card_inter ctx.small (ctx.forbid1 v)
    have hsub : ctx.small ∩ ctx.forbid1 v ⊆ ctx.forbid0 v := fun x hx => by
      have hxsm := (mem_inter.mp hx).1; have hxf := (mem_inter.mp hx).2
      dsimp only [forbid1] at hxf; split_ifs at hxf with h0
      · exact (mem_insert.mp hxf).resolve_left (fun e => by rw [e, hsmall_iff] at hxsm; omega)
      · exact hxf
    have hc := card_le_card hsub; change _ ≤ ctx.uCnt v at hc
    change (ctx.smFree v).card + _ = ctx.small.card at h1; omega
  have hu := ctx.hd3_eq_uCnt v; rw [if_pos (mem_erase.mp hvb0).2] at hu
  have hnd_eq : ctx.need v = 4 - 2 * ctx.uCnt v - (if v ∈ ctx.bother then 1 else 0) := by
    dsimp only [need, d2, base]
    simp only [(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; omega
  have hu0 : ctx.uCnt v = 0 := by split_ifs at hnd_eq <;> omega
  have hsmf_eq : ctx.smFree v = ctx.small := by
    ext x; simp only [smFree, mem_sdiff, and_iff_left_iff_imp]
    intro hxsm hxf1; dsimp only [forbid1] at hxf1; split_ifs at hxf1 with h0
    · rcases mem_insert.mp hxf1 with rfl | hf0
      · rw [hsmall_iff] at hxsm; omega
      · have : 0 < ctx.uCnt v := card_pos.mpr ⟨x, hf0⟩; omega
    · have : 0 < ctx.uCnt v := card_pos.mpr ⟨x, hxf1⟩; omega
  have hsm_sub_S : ctx.small ⊆ ctx.S v := by
    have hf : ctx.forced v = ctx.small := by
      dsimp only [forced]; rw [if_neg (by omega), if_pos ⟨hvb0, hlt⟩, hsmf_eq]
    rw [← hf]; exact opt.hS_forced v
  have hfut3 : 3 ≤ ctx.fut idx v := by
    have hsub : ctx.small.image ctx.ord.symm ⊆ Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v := by
      intro j hj
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _, ctx.hord_big_lt_small hc_big (by rw [Equiv.apply_symm_apply]; exact hs),
        by rw [Equiv.apply_symm_apply]; exact hsm_sub_S hs⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ ctx.ord.symm.injective, hsm3] at hc; exact hc
  dsimp only [score, base]
  rw [if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩, hw6]; omega

set_option maxHeartbeats 1200000 in
/-- Staircase bound for `n3 = 8` when `w (ord idx) = 3`. -/
lemma hstair_w3_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (idx : Fin 6) (hw3 : ctx.w (ctx.ord idx) = 3) (b : ℕ) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  let c := ctx.ord idx
  have hwc3 : ctx.w c = 3 := hw3
  have hload_le5 : ctx.load c ≤ 5 := ctx.hload_u3_le5_n8 opt hn8 c hwc3
  by_cases hb2 : b ≤ 2
  · have hemp : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ b) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hle; dsimp only [score, base] at hle; rw [hw3] at hle; split_ifs at hle <;> omega
    rw [hemp]; simp
  by_cases hb3 : b = 3
  · subst hb3
    have hsub : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 3) ⊆ ctx.bstarNoS0 := fun v hv => by
      have hsc := (mem_filter.mp hv).2; dsimp only [score, base] at hsc; rw [hw3] at hsc
      by_contra hnb
      have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hnb (mem_erase.mpr ⟨hb, ha⟩)
      rw [if_neg h1] at hsc; omega
    exact (card_le_card hsub).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
  by_cases hb5 : 5 ≤ b
  · exact (card_filter_le _ _).trans (by change ctx.load c ≤ b; omega)
  have hb4 : b = 4 := by omega
  subst hb4
  by_contra hgt; push Not at hgt
  change 4 < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ 4).card at hgt
  have hload_c5 : ctx.load c = 5 := by
    have hle := card_filter_le (ctx.A c) (fun v => ctx.score idx v ≤ 4)
    change _ ≤ ctx.load c at hle; omega
  have hF4_eq : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 4) = ctx.A c :=
    eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load c ≤ _; omega)
  have hidx_ne5 : idx ≠ 5 := fun h => by
    have h4 := ctx.hload_last_le4 opt; rw [← h] at h4; change ctx.load c ≤ 4 at h4; omega
  have hidx_lt5 : idx < 5 := lt_of_le_of_ne (Fin.le_last idx) hidx_ne5
  have hc_sm : c ∈ ctx.small := by rw [hsmall_iff]; omega
  have hsm3 : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
  have hbig3 : ctx.big.card = 3 := by have := ctx.hbig_card; rw [hn8] at this; exact this
  have hsum14 := (ctx.hsum_load_n8 opt hn8).1
  have hsum13 := (ctx.hsum_load_n8 opt hn8).2
  have hfut0_nb0 : ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 → ctx.fut idx v = 0 := fun v hv hnb => by
    have hvF : v ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 4 := hF4_eq.symm ▸ hv
    have hsc := (mem_filter.mp hvF).2; dsimp only [score, base] at hsc; rw [hw3] at hsc
    have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hnb (mem_erase.mpr ⟨hb, ha⟩)
    rw [if_neg h1] at hsc; omega
  have hfut1_b0 : ∀ v ∈ ctx.A c, v ∈ ctx.bstarNoS0 → ctx.fut idx v ≤ 1 := fun v hv hvb0 => by
    have hvF : v ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 4 := hF4_eq.symm ▸ hv
    have hsc := (mem_filter.mp hvF).2; dsimp only [score, base] at hsc; rw [hw3] at hsc
    rw [if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩] at hsc; omega
  have hmiss_later : ∀ (s : Fin 6), idx < ctx.ord.symm s → ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 → v ∉ ctx.A s := fun s hlt v hv hnb hvAs => by
    have hpos : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s,
      mem_filter.mpr ⟨mem_univ _, hlt, by rw [Equiv.apply_symm_apply]; exact (mem_filter.mp hvAs).2⟩⟩
    have := hfut0_nb0 v hv hnb; omega
  have hnb0_ge2 : 2 ≤ (ctx.A c \ ctx.bstarNoS0).card := by
    have h1 := card_sdiff_add_card_inter (ctx.A c) ctx.bstarNoS0
    have h2 : (ctx.A c ∩ ctx.bstarNoS0).card ≤ 3 :=
      (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
    change _ + _ = ctx.load c at h1; omega
  obtain ⟨R, hcR, hR_L, hR_sb, hR_ss, hR_cut⟩ := opt.hcut_all c
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt (by omega) R hcR hR_cut
  have hR_in_load : ∀ x ∈ R, (x ∈ ctx.small → 4 ≤ ctx.load x) ∧
      (ctx.w x = 6 → 2 ≤ ctx.load x) ∧ (ctx.w x = 7 → 1 ≤ ctx.load x) := fun x hx => by
    refine ⟨fun hxs => ?_, fun h6 => ?_, fun h7 => ?_⟩
    · have hL := hR_L x hx; dsimp only [Lval] at hL
      have hxs' := hxs; rw [hsmall_iff] at hxs'
      rcases ctx.hw_cases x with h | h | h | h
      · omega
      · by_cases hgap : ctx.load x + ctx.w x + 1 = ctx.load c + ctx.w c
        · have := hR_ss hc_sm x hx hxs hgap; omega
        · omega
      · omega
      · omega
    · have hxb : x ∈ ctx.big := by rw [hbig_iff]; omega
      have hL := hR_sb hc_sm x hx hxb; dsimp only [Lval] at hL; omega
    · have hxb : x ∈ ctx.big := by rw [hbig_iff]; omega
      have hL := hR_sb hc_sm x hx hxb; dsimp only [Lval] at hL; omega
  have hAc_not_b0_if_d3s0_3 : ctx.d3 ctx.s0 = 3 → ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 := fun hd3 v hv hvb0 => by
    have hpos := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2
    have := ctx.hneed0_of_d3s0_3 hd3 v (mem_erase.mp hvb0).2; omega
  by_cases hRsm3 : (R ∩ ctx.small).card = 3
  · have hsm_sub_R : ctx.small ⊆ R := by
      have heq : R ∩ ctx.small = ctx.small := eq_of_subset_of_card_le inter_subset_right (by omega)
      intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
    have hsum_sm_ge13 : 13 ≤ ∑ x ∈ ctx.small, ctx.load x := by
      rw [← add_sum_erase ctx.small ctx.load hc_sm]
      have h2 : (ctx.small.erase c).card = 2 := by rw [card_erase_of_mem hc_sm, hsm3]
      have hr : 8 ≤ ∑ x ∈ ctx.small.erase c, ctx.load x := by
        calc 8 = 4 * (ctx.small.erase c).card := by rw [h2]
          _ = ∑ _x ∈ ctx.small.erase c, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ ctx.small.erase c, ctx.load x := sum_le_sum fun x hx =>
              (hR_in_load x (hsm_sub_R (mem_erase.mp hx).2)).1 (mem_erase.mp hx).2
      omega
    by_cases hd3s0 : ctx.d3 ctx.s0 = 3
    · let c5 := ctx.ord 5
      have hc5_w3 : ctx.w c5 = 3 := ctx.hw_ord5_eq3
      have hc5_sm : c5 ∈ ctx.small := by rw [hsmall_iff]; omega
      have hlc5_4 : 4 ≤ ctx.load c5 := (hR_in_load c5 (hsm_sub_R hc5_sm)).1 hc5_sm
      have hdj : Disjoint (ctx.A c) (ctx.A c5) := disjoint_left.mpr fun v hv1 hv2 =>
        hmiss_later c5 (by rw [Equiv.symm_apply_apply]; exact hidx_lt5) v hv1 (hAc_not_b0_if_d3s0_3 hd3s0 v hv1) hv2
      have hsub : ctx.A c ∪ ctx.A c5 ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2 := fun v hv => by
        rcases mem_union.mp hv with h | h <;>
          exact mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp h).2)⟩
      have hc := (card_le_card hsub).trans (ctx.hcard_d3_le2_n8 hn8)
      rw [card_union_of_disjoint hdj] at hc; change ctx.load c + ctx.load c5 ≤ 7 at hc; omega
    · have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
      have hsum_le13 := hsum13 hd3s0_2
      have hsp : ∑ x : Fin 6, ctx.load x = (∑ x ∈ ctx.small, ctx.load x) + ∑ x ∈ ctx.big, ctx.load x := by
        rw [← sum_union ctx.hdisj_sm_big]
        congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
      have hbig_sum0 : ∑ x ∈ ctx.big, ctx.load x = 0 := by omega
      have hbig_l0 : ∀ b ∈ ctx.big, ctx.load b = 0 := fun b hb => (sum_eq_zero_iff.mp hbig_sum0) b hb
      have hbig_notR : ∀ b ∈ ctx.big, b ∉ R := fun b hb hbR => by
        have hl := hbig_l0 b hb; rw [hbig_iff] at hb
        rcases ctx.hw_cases b with h | h | h | h
        · omega
        · omega
        · have := (hR_in_load b hbR).2.1 h; omega
        · have := (hR_in_load b hbR).2.2 h; omega
      by_cases hw07 : ctx.w 0 = 7
      · have hsm_all3 : ∀ s ∈ ctx.small, ctx.w s = 3 := fun s hs => by
          have h0bo : (0 : Fin 6) = ctx.c_bo := by
            by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          have hsne : s ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hs; omega
          rw [hsmall_iff] at hs; rcases ctx.hw_other s hsne with h | h <;> change ctx.w s = _ at h <;> omega
        have hsm_other4 : ∀ s ∈ ctx.small.erase c, ctx.load s = 4 := fun s hs => by
          have h1 := (hR_in_load s (hsm_sub_R (mem_erase.mp hs).2)).1 (mem_erase.mp hs).2
          obtain ⟨t, ht⟩ := card_pos.mp (by rw [card_erase_of_mem hs, card_erase_of_mem hc_sm, hsm3]; omega : 0 < ((ctx.small.erase c).erase s).card)
          have hte := (mem_erase.mp ht).2; have htne := (mem_erase.mp ht).1
          have h2 := (hR_in_load t (hsm_sub_R (mem_erase.mp hte).2)).1 (mem_erase.mp hte).2
          have hsm_eq : ctx.small = {c, s, t} := by
            refine (eq_of_subset_of_card_le (insert_subset hc_sm (insert_subset (mem_erase.mp hs).2 (singleton_subset_iff.mpr (mem_erase.mp hte).2))) ?_).symm
            rw [card_insert_of_notMem (by simp [(mem_erase.mp hs).1.symm, (mem_erase.mp hte).1.symm]), card_pair htne.symm, hsm3]
          have hs13 : ∑ x ∈ ctx.small, ctx.load x = 13 := by omega
          rw [hsm_eq, sum_insert (by simp [(mem_erase.mp hs).1.symm, (mem_erase.mp hte).1.symm]), sum_pair htne.symm] at hs13; omega
        have hall_sm_after : ∀ s ∈ ctx.small.erase c, idx < ctx.ord.symm s := fun s hs => by
          by_contra hge; push Not at hge
          have h1 := ctx.hord_load_anti hge (by rw [Equiv.apply_symm_apply, hsm_all3 s (mem_erase.mp hs).2, hw3])
          rw [Equiv.apply_symm_apply] at h1; have := hsm_other4 s hs; change ctx.load c ≤ ctx.load s at h1; omega
        have hsum_sm_eq : ∑ x ∈ ctx.small, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ ctx.small).card := by
          calc ∑ x ∈ ctx.small, ctx.load x = ∑ x ∈ ctx.small, ∑ v : Fin 13, if x ∈ ctx.S v then 1 else 0 :=
                sum_congr rfl fun x _ => by rw [load, card_filter]
            _ = ∑ v : Fin 13, ∑ x ∈ ctx.small, if x ∈ ctx.S v then 1 else 0 := sum_comm
            _ = ∑ v : Fin 13, (ctx.S v ∩ ctx.small).card := sum_congr rfl fun v _ => by
                rw [← card_filter]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
        let D := Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2
        have hAcnb_sub_D : ctx.A c \ ctx.bstarNoS0 ⊆ D := fun v hv =>
          mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_sdiff.mp hv).1).2)⟩
        have hpt_sm : ∀ v : Fin 13, (ctx.S v ∩ ctx.small).card ≤
            if v ∈ ctx.A c \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0 := fun v => by
          by_cases hv1 : v ∈ ctx.A c \ ctx.bstarNoS0
          · rw [if_pos hv1]
            have hsub : ctx.S v ∩ ctx.small ⊆ {c} := fun s hs => by
              rw [mem_singleton]; by_contra hne
              exact hmiss_later s (hall_sm_after s (mem_erase.mpr ⟨hne, (mem_inter.mp hs).2⟩)) v
                (mem_sdiff.mp hv1).1 (mem_sdiff.mp hv1).2 (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hs).1⟩)
            exact (card_le_card hsub).trans (by simp)
          · rw [if_neg hv1]; by_cases hvD : v ∈ D
            · rw [if_pos hvD]
              by_cases hvAc : v ∈ ctx.A c
              · have hvb0 : v ∈ ctx.bstarNoS0 := by by_contra hn; exact hv1 (mem_sdiff.mpr ⟨hvAc, hn⟩)
                have hf1 := hfut1_b0 v hvAc hvb0
                have hsub : (ctx.S v ∩ ctx.small).erase c ⊆ (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v).image ctx.ord := fun s hs =>
                  mem_image.mpr ⟨ctx.ord.symm s, mem_filter.mpr ⟨mem_univ _, hall_sm_after s (mem_erase.mpr ⟨(mem_erase.mp hs).1, (mem_inter.mp (mem_erase.mp hs).2).2⟩),
                    by rw [Equiv.apply_symm_apply]; exact (mem_inter.mp (mem_erase.mp hs).2).1⟩, Equiv.apply_symm_apply _ _⟩
                have hc := (card_le_card hsub).trans card_image_le
                rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hvAc).2, hc_sm⟩)] at hc
                change _ ≤ ctx.fut idx v at hc; omega
              · have hsub : ctx.S v ∩ ctx.small ⊆ ctx.small.erase c := fun s hs =>
                  mem_erase.mpr ⟨fun e => hvAc (mem_filter.mpr ⟨mem_univ _, e ▸ (mem_inter.mp hs).1⟩), (mem_inter.mp hs).2⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hc_sm, hsm3])
            · rw [if_neg hvD]
              have h0 : ctx.S v ∩ ctx.small = ∅ := by
                ext s; simp only [mem_inter, notMem_empty, iff_false, not_and]
                intro hsS _; exact hvD (mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hsS)⟩)
              rw [h0, card_empty]
        have hsum_ub := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt_sm v
        have hrhs : ∑ v : Fin 13, (if v ∈ ctx.A c \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) =
            (ctx.A c \ ctx.bstarNoS0).card + 2 * (D \ (ctx.A c \ ctx.bstarNoS0)).card := by
          have h1 : ∀ v ∈ (ctx.A c \ ctx.bstarNoS0), (if v ∈ ctx.A c \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) = 1 :=
            fun v hv => if_pos hv
          have h2 : ∀ v ∈ D \ (ctx.A c \ ctx.bstarNoS0), (if v ∈ ctx.A c \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) = 2 :=
            fun v hv => by rw [if_neg (mem_sdiff.mp hv).2, if_pos (mem_sdiff.mp hv).1]
          have hrest : ∑ v ∈ Finset.univ \ ((ctx.A c \ ctx.bstarNoS0) ∪ (D \ (ctx.A c \ ctx.bstarNoS0))),
              (if v ∈ ctx.A c \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) = 0 :=
            sum_eq_zero fun v hv => by
              have hnv := (mem_sdiff.mp hv).2; rw [mem_union, not_or] at hnv
              rw [if_neg hnv.1, if_neg (fun hvD => hnv.2 (mem_sdiff.mpr ⟨hvD, hnv.1⟩))]
          have hsp' := sum_sdiff (subset_univ ((ctx.A c \ ctx.bstarNoS0) ∪ (D \ (ctx.A c \ ctx.bstarNoS0))))
            (f := fun v : Fin 13 => if v ∈ ctx.A c \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0)
          rw [hrest, zero_add, sum_union disjoint_sdiff_self_right, sum_congr rfl h1, sum_congr rfl h2,
              sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at hsp'
          exact hsp'.symm
        have hD_sp := card_sdiff_add_card_eq_card hAcnb_sub_D
        have hD_le7 : D.card ≤ 7 := ctx.hcard_d3_le2_n8 hn8
        rw [← hsum_sm_eq, hrhs] at hsum_ub; omega
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (ctx.A c \ ctx.bstarNoS0).card)
        have hvAc := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
        have hvSc := (mem_filter.mp hvAc).2
        have hbig_sub_f0 : ctx.big ⊆ ctx.forbid0 v := fun b hb => by
          have hnotS : b ∉ ctx.S v := fun h => by have : 1 ≤ ctx.load b := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; have := hbig_l0 b hb; omega
          have hfb := (hR_cut c hcR v hvSc (ctx.hnot_forced_of_not_bstarNoS0 hvnb0 c) b (hbig_notR b hb)).resolve_left hnotS
          rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S opt hvSc)] at hfb
          dsimp only [forbid1] at hfb; rw [if_neg (by tauto)] at hfb; exact hfb
        have hu3 : 3 ≤ ctx.uCnt v := (le_of_eq hbig3.symm).trans (card_le_card hbig_sub_f0)
        have hu := ctx.hd3_eq_uCnt v; have hd2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hvSc); omega
  · have hRsm2 : (R ∩ ctx.small).card ≤ 2 := by
      have := card_le_card (inter_subset_right (s₁ := R) (s₂ := ctx.small)); omega
    by_cases hRsm2_eq : (R ∩ ctx.small).card = 2
    · obtain ⟨s_in, hs_in⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hcR, hc_sm⟩), hRsm2_eq]; omega : 0 < ((R ∩ ctx.small).erase c).card)
      have hsin_ne := (mem_erase.mp hs_in).1
      have hsin_R := (mem_inter.mp (mem_erase.mp hs_in).2).1
      have hsin_sm := (mem_inter.mp (mem_erase.mp hs_in).2).2
      have hlsin_4 : 4 ≤ ctx.load s_in := (hR_in_load s_in hsin_R).1 hsin_sm
      obtain ⟨s_out, hs_out⟩ := card_pos.mp (by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega : 0 < (ctx.small \ R).card)
      have hsout_sm := (mem_sdiff.mp hs_out).1; have hsout_notR := (mem_sdiff.mp hs_out).2
      have hAc_sub_out : ctx.A c ⊆ ctx.A s_out ∪ ctx.U s_out := fun v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsout_notR hsout_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      have hAsin_sub_out : ctx.A s_in ⊆ ctx.A s_out ∪ ctx.U s_out := fun v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hsin_R hsout_notR hsout_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      have h2le : ctx.load c + ctx.load s_in ≤ ∑ z ∈ R, ctx.load z := by
        rw [← sum_pair hsin_ne.symm]
        exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hsin_R)) fun _ _ _ => Nat.zero_le _
      by_cases hcond : (R.card ≤ 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)) ∨ R.card ≤ 2
      · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R hcond hRsm2 hR_cut ∅ (by simp)
        simp only [card_empty, add_zero, hRsm2_eq, ↓reduceIte] at hsum_ub; omega
      · push Not at hcond
        have hbig_of_sdiff : ∀ b ∈ R \ {c, s_in}, b ∈ ctx.big := fun b hb => by
          rcases ctx.hsmall_or_big b with hsm | hbb
          · exfalso; have hsub : ({c, s_in, b} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (insert_subset (mem_inter.mpr ⟨hsin_R, hsin_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp hb).1, hsm⟩)))
            have h1 : b ≠ c := fun h => (mem_sdiff.mp hb).2 (by simp [h])
            have h2 : b ≠ s_in := fun h => (mem_sdiff.mp hb).2 (by simp [h])
            have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hsin_ne.symm, h1.symm]), card_pair h2.symm] at hc; omega
          · exact hbb
        have hsum_R_ge11 : 11 ≤ ∑ z ∈ R, ctx.load z := by
          by_cases hR3 : R.card = 3
          · have h07 := hcond.1 (le_of_eq hR3)
            have h0bo : (0 : Fin 6) = ctx.c_bo := by
              by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
            obtain ⟨b1, hb1⟩ := card_pos.mp (by
              have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
              have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega : 0 < (R \ {c, s_in}).card)
            have hb1R := (mem_sdiff.mp hb1).1; have hb1_big := hbig_of_sdiff b1 hb1
            have hb1_w6 : ctx.w b1 = 6 := by rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun h => h07.2 (h0bo ▸ h ▸ hb1R)) with h | h <;> change ctx.w b1 = _ at h <;> omega
            have hlb1_2 := (hR_in_load b1 hb1R).2.1 hb1_w6
            have hne11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have hne12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have h3le : ctx.load c + ctx.load s_in + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
              have hsub : ({c, s_in, b1} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hsin_R (singleton_subset_iff.mpr hb1R))
              have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
              rw [sum_insert (by simp [hsin_ne.symm, hne11.symm]), sum_pair hne12.symm] at hs; omega
            omega
          · have hRb2 : 2 ≤ (R \ {c, s_in}).card := by
              have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
              have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega
            obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (R \ {c, s_in}).card)
            have hb1R := (mem_sdiff.mp hb1).1; have hb2R := (mem_sdiff.mp hb2).1
            have hb1_big := hbig_of_sdiff b1 hb1; have hb2_big := hbig_of_sdiff b2 hb2
            have hlb12 : 3 ≤ ctx.load b1 + ctx.load b2 := by
              rw [hbig_iff] at hb1_big hb2_big
              by_cases h1 : ctx.w b1 = 7
              · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h | h <;> change ctx.w b1 = _ at h <;> omega
                have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun h => hb12 (h1bo.trans h.symm)) with h | h <;> change ctx.w b2 = _ at h <;> omega
                have := (hR_in_load b1 hb1R).2.2 h1; have := (hR_in_load b2 hb2R).2.1 h26; omega
              · have h16 : ctx.w b1 = 6 := by rcases ctx.hw_cases b1 with h | h | h | h <;> omega
                have := (hR_in_load b1 hb1R).2.1 h16
                rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
                · omega
                · omega
                · have := (hR_in_load b2 hb2R).2.1 h2; omega
                · have := (hR_in_load b2 hb2R).2.2 h2; omega
            have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have h21 : b2 ≠ c := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
            have h22 : b2 ≠ s_in := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
            have hsub : ({c, s_in, b1, b2} : Finset (Fin 6)) ⊆ R :=
              insert_subset hcR (insert_subset hsin_R (insert_subset hb1R (singleton_subset_iff.mpr hb2R)))
            have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [hsin_ne.symm, h11.symm, h21.symm]),
                sum_insert (by simp [h12.symm, h22.symm]), sum_pair hb12] at hs; omega
        have hRout_le : (∑ z ∈ R, ctx.load z) + ctx.load s_out ≤ ∑ x : Fin 6, ctx.load x := by
          have hs := sum_le_sum_of_subset_of_nonneg (insert_subset (mem_univ s_out) (subset_univ R)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert hsout_notR] at hs; omega
        by_cases hwsout3 : ctx.w s_out = 3
        · have hlout_le3 : ctx.load s_out ≤ 3 := by omega
          by_cases hd3s0 : ctx.d3 ctx.s0 = 3
          · have hlt_out : idx < ctx.ord.symm s_out := by
              by_contra hge; push Not at hge
              have h1 := ctx.hord_load_anti hge (by rw [Equiv.apply_symm_apply, hwsout3, hw3])
              rw [Equiv.apply_symm_apply] at h1; change ctx.load c ≤ ctx.load s_out at h1; omega
            have hAc_sub_U : ctx.A c ⊆ ctx.U s_out := fun v hv =>
              (mem_union.mp (hAc_sub_out hv)).resolve_left (hmiss_later s_out hlt_out v hv (hAc_not_b0_if_d3s0_3 hd3s0 v hv))
            have hle3 := card_le_card hAc_sub_U; change ctx.load c ≤ ctx.w s_out at hle3; omega
          · have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
            have hsum_le13 := hsum13 hd3s0_2
            have hlout_le2 : ctx.load s_out ≤ 2 := by omega
            by_cases hlout1 : ctx.load s_out ≤ 1
            · have hle4 := (card_le_card hAc_sub_out).trans (card_union_le _ _)
              change ctx.load c ≤ ctx.load s_out + ctx.w s_out at hle4; omega
            · -- load s_out = 2, ∑_R load = 11 => R.card = 3, w 0 = 7, load s_in = 4 < 5 = load c!
              have hR3eq : R.card = 3 := by
                by_contra hne3
                have hRb2 : 2 ≤ (R \ {c, s_in}).card := by
                  have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
                  have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega
                obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (R \ {c, s_in}).card)
                have hb1R := (mem_sdiff.mp hb1).1; have hb2R := (mem_sdiff.mp hb2).1
                have hb1_big := hbig_of_sdiff b1 hb1; have hb2_big := hbig_of_sdiff b2 hb2
                have hlb12 : 3 ≤ ctx.load b1 + ctx.load b2 := by
                  rw [hbig_iff] at hb1_big hb2_big
                  by_cases h1 : ctx.w b1 = 7
                  · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h | h <;> change ctx.w b1 = _ at h <;> omega
                    have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun h => hb12 (h1bo.trans h.symm)) with h | h <;> change ctx.w b2 = _ at h <;> omega
                    have := (hR_in_load b1 hb1R).2.2 h1; have := (hR_in_load b2 hb2R).2.1 h26; omega
                  · have h16 : ctx.w b1 = 6 := by rcases ctx.hw_cases b1 with h | h | h | h <;> omega
                    have := (hR_in_load b1 hb1R).2.1 h16
                    rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
                    · omega
                    · omega
                    · have := (hR_in_load b2 hb2R).2.1 h2; omega
                    · have := (hR_in_load b2 hb2R).2.2 h2; omega
                have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
                have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
                have h21 : b2 ≠ c := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
                have h22 : b2 ≠ s_in := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
                have hsub : ({c, s_in, b1, b2} : Finset (Fin 6)) ⊆ R :=
                  insert_subset hcR (insert_subset hsin_R (insert_subset hb1R (singleton_subset_iff.mpr hb2R)))
                have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
                rw [sum_insert (by simp [hsin_ne.symm, h11.symm, h21.symm]),
                    sum_insert (by simp [h12.symm, h22.symm]), sum_pair hb12] at hs; omega
              have h07 := hcond.1 (le_of_eq hR3eq)
              have h0bo : (0 : Fin 6) = ctx.c_bo := by
                by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
              have hsin_w3 : ctx.w s_in = 3 := by
                have hne : s_in ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hsin_sm; omega
                rw [hsmall_iff] at hsin_sm; rcases ctx.hw_other s_in hne with h | h <;> change ctx.w s_in = _ at h <;> omega
              have hlsin_4eq : ctx.load s_in = 4 := by
                obtain ⟨b1, hb1⟩ := card_pos.mp (by
                  have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
                  have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega : 0 < (R \ {c, s_in}).card)
                have hb1R := (mem_sdiff.mp hb1).1; have hb1_big := hbig_of_sdiff b1 hb1
                have hb1_w6 : ctx.w b1 = 6 := by rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun h => h07.2 (h0bo ▸ h ▸ hb1R)) with h | h <;> change ctx.w b1 = _ at h <;> omega
                have hlb1_2 := (hR_in_load b1 hb1R).2.1 hb1_w6
                have hne11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
                have hne12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
                have hsub : ({c, s_in, b1} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hsin_R (singleton_subset_iff.mpr hb1R))
                have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
                rw [sum_insert (by simp [hsin_ne.symm, hne11.symm]), sum_pair hne12.symm] at hs; omega
              have hlt_sin : idx < ctx.ord.symm s_in := by
                by_contra hge; push Not at hge
                have h1 := ctx.hord_load_anti hge (by rw [Equiv.apply_symm_apply, hsin_w3, hw3])
                rw [Equiv.apply_symm_apply] at h1; change ctx.load c ≤ ctx.load s_in at h1; omega
              have hint_sub : ctx.A c ∩ ctx.A s_in ⊆ ctx.bstarNoS0 := fun v hv => by
                by_contra hnb; exact hmiss_later s_in hlt_sin v (mem_inter.mp hv).1 hnb (mem_inter.mp hv).2
              have hint_le3 : (ctx.A c ∩ ctx.A s_in).card ≤ 3 :=
                (card_le_card hint_sub).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
              have hun_ge6 : 6 ≤ (ctx.A c ∪ ctx.A s_in).card := by
                have := card_union_add_card_inter (ctx.A c) (ctx.A s_in)
                change _ + _ = ctx.load c + ctx.load s_in at this; omega
              have hle5 := (card_le_card (union_subset hAc_sub_out hAsin_sub_out)).trans (card_union_le _ _)
              change _ ≤ ctx.load s_out + ctx.w s_out at hle5; omega
        · have hwsout4 : ctx.w s_out = 4 := by rw [hsmall_iff] at hsout_sm; rcases ctx.hw_cases s_out with h | h | h | h <;> omega
          have hsout_bo : s_out = ctx.c_bo := by
            by_contra hne; rcases ctx.hw_other s_out hne with h | h <;> change ctx.w s_out = _ at h <;> omega
          have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
            have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
            rw [h0bo, ← hsout_bo] at h7; omega
          have hR4 : 4 ≤ R.card := by by_contra hle3; exact hw0_ne7 (hcond.1 (by omega)).1
          have hRb2 : 2 ≤ (R \ {c, s_in}).card := by
            have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
            have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega
          have hbig6 : ∀ b ∈ R \ {c, s_in}, ctx.w b = 6 := fun b hb => by
            have hbR := (mem_sdiff.mp hb).1; have hbb := hbig_of_sdiff b hb
            rw [hbig_iff] at hbb; rcases ctx.hw_other b (fun h => hsout_notR (hsout_bo ▸ h ▸ hbR)) with h | h <;> change ctx.w b = _ at h <;> omega
          have hsum_R_ge13 : 13 ≤ ∑ z ∈ R, ctx.load z := by
            obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (R \ {c, s_in}).card)
            have hb1R := (mem_sdiff.mp hb1).1; have hb2R := (mem_sdiff.mp hb2).1
            have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have h21 : b2 ≠ c := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
            have h22 : b2 ≠ s_in := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
            have hsub : ({c, s_in, b1, b2} : Finset (Fin 6)) ⊆ R :=
              insert_subset hcR (insert_subset hsin_R (insert_subset hb1R (singleton_subset_iff.mpr hb2R)))
            have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [hsin_ne.symm, h11.symm, h21.symm]),
                sum_insert (by simp [h12.symm, h22.symm]), sum_pair hb12] at hs
            have := (hR_in_load b1 hb1R).2.1 (hbig6 b1 hb1); have := (hR_in_load b2 hb2R).2.1 (hbig6 b2 hb2); omega
          by_cases hlout0 : ctx.load s_out = 0
          · have hle4 := (card_le_card hAc_sub_out).trans (card_union_le _ _)
            change ctx.load c ≤ ctx.load s_out + ctx.w s_out at hle4; omega
          · have hlout1 : ctx.load s_out = 1 := by omega
            have hsum_all14 : ∑ x : Fin 6, ctx.load x = 14 := by omega
            have hd3s0_3 : ctx.d3 ctx.s0 = 3 := by
              by_contra hne; have hd2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
              have := hsum13 hd2; omega
            have hR4_eq : R.card = 4 := by
              by_contra hne4
              have hRb3 : 3 ≤ (R \ {c, s_in}).card := by
                have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
                have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega
              have hsp : R = {c, s_in} ∪ (R \ {c, s_in}) := (union_sdiff_of_subset (insert_subset hcR (singleton_subset_iff.mpr hsin_R))).symm
              have hs := congrArg (fun s => ∑ z ∈ s, ctx.load z) hsp
              rw [sum_union disjoint_sdiff_self_right, sum_pair hsin_ne.symm] at hs
              have hr : 6 ≤ ∑ z ∈ R \ {c, s_in}, ctx.load z := by
                calc 6 ≤ 2 * (R \ {c, s_in}).card := by omega
                  _ = ∑ _z ∈ R \ {c, s_in}, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ ∑ z ∈ R \ {c, s_in}, ctx.load z := sum_le_sum fun z hz => (hR_in_load z (mem_sdiff.mp hz).1).2.1 (hbig6 z hz)
              omega
            obtain ⟨b3, hb3⟩ := card_pos.mp (by
              have h1 := card_sdiff_add_card_inter ctx.big R
              have h2 : (ctx.big ∩ R).card = 2 := by
                have h3 : (R ∩ ctx.small).card + (R ∩ ctx.big).card = R.card := by
                  rw [← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
                  congr 1; ext x; simp only [mem_union, mem_inter]; constructor
                  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
                  · intro hx; rcases ctx.hsmall_or_big x with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
                rw [inter_comm R ctx.big] at h3; omega
              omega : 0 < (ctx.big \ R).card)
            have hb3_big := (mem_sdiff.mp hb3).1; have hb3_notR := (mem_sdiff.mp hb3).2
            have hb3_ne_sout : b3 ≠ s_out := fun h => disjoint_left.mp ctx.hdisj_sm_big hsout_sm (h ▸ hb3_big)
            have hlb3_0 : ctx.load b3 = 0 := by
              have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert b3 (insert s_out R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
              rw [sum_insert (by simp [hb3_ne_sout, hb3_notR]), sum_insert hsout_notR] at hs; omega
            have hb3_w6 : ctx.w b3 = 6 := by
              rw [hbig_iff] at hb3_big; rcases ctx.hw_other b3 (fun h => hb3_ne_sout (h.trans hsout_bo.symm)) with h | h <;> change ctx.w b3 = _ at h <;> omega
            have hsub_inter : ctx.A c \ ctx.A s_out ⊆ ctx.U s_out ∩ ctx.U b3 := fun v hv => by
              have hvAc := (mem_sdiff.mp hv).1; have hnv_out := (mem_sdiff.mp hv).2
              have hvSc := (mem_filter.mp hvAc).2
              have hvnb0 := hAc_not_b0_if_d3s0_3 hd3s0_3 v hvAc
              have hvUout := (mem_union.mp (hAc_sub_out hvAc)).resolve_left hnv_out
              have hnb3S : b3 ∉ ctx.S v := fun h => by have : 1 ≤ ctx.load b3 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
              have hf := (hR_cut c hcR v hvSc (ctx.hnot_forced_of_not_bstarNoS0 hvnb0 c) b3 hb3_notR).resolve_left hnb3S
              rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S opt hvSc)] at hf
              dsimp only [forbid1] at hf; rw [if_neg (by tauto)] at hf
              exact mem_inter.mpr ⟨hvUout, (mem_filter.mp hf).2⟩
            have hge4 : 4 ≤ (ctx.A c \ ctx.A s_out).card := by
              have h1 := card_sdiff_add_card_inter (ctx.A c) (ctx.A s_out)
              have h2 : (ctx.A c ∩ ctx.A s_out).card ≤ 1 := (card_le_card inter_subset_right).trans (le_of_eq hlout1)
              change _ + _ = ctx.load c at h1; omega
            have hle2 := (card_le_card hsub_inter).trans (hsout_bo.symm ▸ ctx.hU_inter_w4_w6_le2 (hsout_bo ▸ hwsout4) hb3_w6); omega
    · have hRsm1 : (R ∩ ctx.small).card = 1 := by
        have : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hcR, hc_sm⟩⟩; omega
      have hsm_out2 : (ctx.small \ R).card = 2 := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
      have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
      have hR_big_other : ∀ x ∈ R.erase c, x ∈ ctx.big := fun x hx => by
        rcases ctx.hsmall_or_big x with hsm | hbb
        · exfalso; have hsub : ({c, x} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
            insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx).2, hsm⟩))
          have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hx).1.symm] at hc; omega
        · exact hbb
      have hR_le4 : R.card ≤ 4 := by
        have := (card_le_card hR_big_other).trans (le_of_eq hbig3); rw [card_erase_of_mem hcR] at this; omega
      by_cases hR23_ok : (R.card = 2 ∧ (ctx.w 0 ≠ 7 ∨ (0 : Fin 6) ∈ R)) ∨ (R.card = 3 ∧ (ctx.w 0 ≠ 7 ∨ (0 : Fin 6) ∈ R))
      · rcases hR23_ok with ⟨hR2eq, h0ok⟩ | ⟨hR3eq, h0ok⟩
        · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inr (le_of_eq hR2eq)) hRsm2 hR_cut (ctx.A c \ ctx.bstarNoS0)
            (fun v hv => ⟨⟨hR2eq, h0ok⟩, ctx.hforbid_of_not_bstarNoS0 (mem_sdiff.mp hv).2 (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_sdiff.mp hv).1).2),
              c, mem_inter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).2, hcR⟩, ctx.hnot_forced_of_not_bstarNoS0 (mem_sdiff.mp hv).2 c⟩)
          rw [if_neg (by omega)] at hsum_ub
          obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2eq]; omega : 0 < (R.erase c).card)
          have hb1R := (mem_erase.mp hb1).2; have hb1_big := hR_big_other b1 hb1
          have hlb1 : 1 ≤ ctx.load b1 := by
            rw [hbig_iff] at hb1_big; rcases ctx.hw_cases b1 with h | h | h | h
            · omega
            · omega
            · have := (hR_in_load b1 hb1R).2.1 h; omega
            · exact (hR_in_load b1 hb1R).2.2 h
          have h2le : ctx.load c + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
            rw [← sum_pair (mem_erase.mp hb1).1.symm]
            exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hb1R)) fun _ _ _ => Nat.zero_le _
          omega
        · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inl ⟨le_of_eq hR3eq, fun h7 => h0ok.resolve_left (fun hn => hn h7)⟩) hRsm2 hR_cut ∅ (by simp)
          simp only [card_empty, add_zero, show ¬ ((R ∩ ctx.small).card = 2) by omega, ↓reduceIte] at hsum_ub
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hcR, hR3eq]; omega : 1 < (R.erase c).card)
          have hb1R := (mem_erase.mp hb1).2; have hb2R := (mem_erase.mp hb2).2
          have hb1_big := hR_big_other b1 hb1; have hb2_big := hR_big_other b2 hb2
          have hlb12 : 3 ≤ ctx.load b1 + ctx.load b2 := by
            rw [hbig_iff] at hb1_big hb2_big
            by_cases h1 : ctx.w b1 = 7
            · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h | h <;> change ctx.w b1 = _ at h <;> omega
              have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun h => hb12 (h1bo.trans h.symm)) with h | h <;> change ctx.w b2 = _ at h <;> omega
              have := (hR_in_load b1 hb1R).2.2 h1; have := (hR_in_load b2 hb2R).2.1 h26; omega
            · have h16 : ctx.w b1 = 6 := by rcases ctx.hw_cases b1 with h | h | h | h <;> omega
              have := (hR_in_load b1 hb1R).2.1 h16
              rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
              · omega
              · omega
              · have := (hR_in_load b2 hb2R).2.1 h2; omega
              · have := (hR_in_load b2 hb2R).2.2 h2; omega
          have h3le : ctx.load c + ctx.load b1 + ctx.load b2 ≤ ∑ z ∈ R, ctx.load z := by
            have hsub : ({c, b1, b2} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hb1R (singleton_subset_iff.mpr hb2R))
            have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [(mem_erase.mp hb1).1.symm, (mem_erase.mp hb2).1.symm]), sum_pair hb12] at hs; omega
          omega
      · by_cases hw07 : ctx.w 0 = 7
        · have h0bo : (0 : Fin 6) = ctx.c_bo := by
            by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          have hsm_all3 : ∀ s ∈ ctx.small, ctx.w s = 3 := fun s hs => by
            have hsne : s ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hs; omega
            rw [hsmall_iff] at hs; rcases ctx.hw_other s hsne with h | h <;> change ctx.w s = _ at h <;> omega
          have hsm_idx_ge3 : ∀ s ∈ ctx.small, 3 ≤ (ctx.ord.symm s).1 := fun s hs => by
            have hsub : ctx.big.image ctx.ord.symm ⊆ Finset.univ.filter fun j : Fin 6 => j < ctx.ord.symm s := fun j hj => by
              obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
              exact mem_filter.mpr ⟨mem_univ _, ctx.hord_big_lt_small (by rw [Equiv.apply_symm_apply]; exact hb) (by rw [Equiv.apply_symm_apply]; exact hs)⟩
            have hc := card_le_card hsub
            rw [card_image_of_injective _ ctx.ord.symm.injective, hbig3] at hc
            have hlt_c : (Finset.univ.filter fun j : Fin 6 => j < ctx.ord.symm s).card = (ctx.ord.symm s).1 := by
              have : (Finset.univ.filter fun j : Fin 6 => j < ctx.ord.symm s).card = (Finset.range (ctx.ord.symm s).1).card := by
                refine card_nbij (fun j => j.1) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
                  (fun a _ b _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := (ctx.ord.symm s).2; have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
              rw [this, card_range]
            omega
          have hidx_ge3 : 3 ≤ idx.1 := by
            have := hsm_idx_ge3 c hc_sm; rwa [Equiv.symm_apply_apply] at this
          by_cases hidx3 : idx.1 = 3
          · have hlta : idx < ctx.ord.symm s_a := Fin.lt_def.mpr (by
              have hne : ctx.ord.symm s_a ≠ idx := fun h => hsa_notR (by rw [← Equiv.apply_symm_apply ctx.ord s_a, h]; exact hcR)
              have := hsm_idx_ge3 s_a hsa_sm; omega)
            have hltb : idx < ctx.ord.symm s_b := Fin.lt_def.mpr (by
              have hne : ctx.ord.symm s_b ≠ idx := fun h => hsb_notR (by rw [← Equiv.apply_symm_apply ctx.ord s_b, h]; exact hcR)
              have := hsm_idx_ge3 s_b hsb_sm; omega)
            have hsub : ctx.A c \ ctx.bstarNoS0 ⊆ ctx.U s_a ∩ ctx.U s_b := fun v hv => by
              have hvAc := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
              have hvSc := (mem_filter.mp hvAc).2
              have hna : s_a ∉ ctx.S v := fun h => hmiss_later s_a hlta v hvAc hvnb0 (mem_filter.mpr ⟨mem_univ _, h⟩)
              have hnb : s_b ∉ ctx.S v := fun h => hmiss_later s_b hltb v hvAc hvnb0 (mem_filter.mpr ⟨mem_univ _, h⟩)
              exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v hvSc).resolve_left hna,
                (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v hvSc).resolve_left hnb⟩
            have hle1 := (card_le_card hsub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab); omega
          · have hidx4 : idx = 4 := Fin.ext (by omega)
            let c3 := ctx.ord 3; let c5 := ctx.ord 5
            have hc3_sm : c3 ∈ ctx.small := by
              rcases ctx.hsmall_or_big c3 with h | h
              · exact h
              · exfalso
                have hsub : ({0, 1, 2, 3} : Finset (Fin 6)).image ctx.ord ⊆ ctx.big := fun x hx => by
                  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
                  have hj3 : j ≤ 3 := by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> decide
                  have hord := ctx.hord_anti j 3 hj3
                  rw [hbig_iff] at h ⊢; have hlb := ctx.hload_u3_le5_n8 opt hn8 (ctx.ord j)
                  rcases ctx.hw_cases (ctx.ord j) with hw | hw | hw | hw
                  · have := hlb hw; change 100 * ctx.w c3 + ctx.load c3 ≤ 100 * ctx.w (ctx.ord j) + ctx.load (ctx.ord j) at hord; omega
                  · exfalso; rcases ctx.hw_other (ctx.ord j) (fun e => by rw [e, ← h0bo] at hw; omega) with h' | h' <;> change ctx.w (ctx.ord j) = _ at h' <;> omega
                  · omega
                  · omega
                have hc := card_le_card hsub
                rw [card_image_of_injective _ ctx.ord.injective] at hc
                have h4 : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
                omega
            have hc5_w3 : ctx.w c5 = 3 := ctx.hw_ord5_eq3
            have hc5_sm : c5 ∈ ctx.small := by rw [hsmall_iff]; omega
            have hc3_ne : c3 ≠ c := fun h => by have := ctx.ord.injective h; rw [hidx4] at this; exact absurd this (by decide)
            have hc5_ne : c5 ≠ c := fun h => by have := ctx.ord.injective h; rw [hidx4] at this; exact absurd this (by decide)
            have hc35_ne : c3 ≠ c5 := fun h => absurd (ctx.ord.injective h) (by decide)
            have hc3_notR : c3 ∉ R := fun h => by
              have hsub : ({c, c3} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
                insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hc3_sm⟩))
              have hc := card_le_card hsub; rw [card_pair hc3_ne.symm] at hc; omega
            have hc5_notR : c5 ∉ R := fun h => by
              have hsub : ({c, c5} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
                insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hc5_sm⟩))
              have hc := card_le_card hsub; rw [card_pair hc5_ne.symm] at hc; omega
            have hlc3_5 : ctx.load c3 = 5 := by
              have h1 := ctx.hord_load_anti (show (3 : Fin 6) ≤ idx by rw [hidx4]; decide) (by rw [hsm_all3 c3 hc3_sm, hw3])
              have h2 := ctx.hload_u3_le5_n8 opt hn8 c3 (hsm_all3 c3 hc3_sm)
              change ctx.load c ≤ ctx.load c3 at h1; omega
            have hsum_R_ge7 : 7 ≤ ∑ z ∈ R, ctx.load z := by
              by_cases hR2eq : R.card = 2
              · have h0notR : (0 : Fin 6) ∉ R := fun h0 => hR23_ok (Or.inl ⟨hR2eq, Or.inr h0⟩)
                obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2eq]; omega : 0 < (R.erase c).card)
                have hb1R := (mem_erase.mp hb1).2; have hb1_big := hR_big_other b1 hb1
                have hb1_w6 : ctx.w b1 = 6 := by rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun h => h0notR (h0bo ▸ h ▸ hb1R)) with h | h <;> change ctx.w b1 = _ at h <;> omega
                have hlb1 := (hR_in_load b1 hb1R).2.1 hb1_w6
                have h2le : ctx.load c + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
                  rw [← sum_pair (mem_erase.mp hb1).1.symm]
                  exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hb1R)) fun _ _ _ => Nat.zero_le _
                omega
              · obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hcR]; omega : 1 < (R.erase c).card)
                have hb1R := (mem_erase.mp hb1).2; have hb2R := (mem_erase.mp hb2).2
                have hb1_big := hR_big_other b1 hb1; have hb2_big := hR_big_other b2 hb2
                have hlb12 : 3 ≤ ctx.load b1 + ctx.load b2 := by
                  rw [hbig_iff] at hb1_big hb2_big
                  by_cases h1 : ctx.w b1 = 7
                  · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h | h <;> change ctx.w b1 = _ at h <;> omega
                    have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun h => hb12 (h1bo.trans h.symm)) with h | h <;> change ctx.w b2 = _ at h <;> omega
                    have := (hR_in_load b1 hb1R).2.2 h1; have := (hR_in_load b2 hb2R).2.1 h26; omega
                  · have h16 : ctx.w b1 = 6 := by rcases ctx.hw_cases b1 with h | h | h | h <;> omega
                    have := (hR_in_load b1 hb1R).2.1 h16
                    rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
                    · omega
                    · omega
                    · have := (hR_in_load b2 hb2R).2.1 h2; omega
                    · have := (hR_in_load b2 hb2R).2.2 h2; omega
                have hsub : ({c, b1, b2} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hb1R (singleton_subset_iff.mpr hb2R))
                have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
                rw [sum_insert (by simp [(mem_erase.mp hb1).1.symm, (mem_erase.mp hb2).1.symm]), sum_pair hb12] at hs; omega
            have htot_le : (∑ z ∈ R, ctx.load z) + ctx.load c3 + ctx.load c5 ≤ ∑ x : Fin 6, ctx.load x := by
              have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert c3 (insert c5 R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
              rw [sum_insert (by simp [hc35_ne, hc3_notR]), sum_insert hc5_notR] at hs; omega
            have hAc_sub_c5 : ctx.A c ⊆ ctx.A c5 ∪ ctx.U c5 := fun v hv => by
              rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hc5_notR hc5_sm v (mem_filter.mp hv).2 with hS | hU
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
              · exact mem_union_right _ hU
            by_cases hd3s0 : ctx.d3 ctx.s0 = 3
            · have hAc_U5 : ctx.A c ⊆ ctx.U c5 := fun v hv =>
                (mem_union.mp (hAc_sub_c5 hv)).resolve_left (hmiss_later c5 (by rw [Equiv.symm_apply_apply]; exact hidx_lt5) v hv (hAc_not_b0_if_d3s0_3 hd3s0 v hv))
              have hle3 := card_le_card hAc_U5; change ctx.load c ≤ ctx.w c5 at hle3; omega
            · have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
              have hsum_le13 := hsum13 hd3s0_2
              have hle4 := (card_le_card hAc_sub_c5).trans (card_union_le _ _)
              change ctx.load c ≤ ctx.load c5 + ctx.w c5 at hle4; omega
        · -- Profile B (w 0 ≠ 7), R.card = 4, R.erase c = big, ∑_R load ≥ 5 + 2 + 2 + 2 = 11!
          have hR4_eq : R.card = 4 := by
            by_contra hne4
            have : R.card = 2 ∨ R.card = 3 := by omega
            rcases this with h2 | h3
            · exact hR23_ok (Or.inl ⟨h2, Or.inl hw07⟩)
            · exact hR23_ok (Or.inr ⟨h3, Or.inl hw07⟩)
          have hbo_w4 : ctx.w ctx.c_bo = 4 := by
            rcases ctx.hw_bo with h4 | h7
            · exact h4
            · exfalso; change ctx.w ctx.c_bo = 7 at h7; have h0ge := ctx.hw_anti 0 ctx.c_bo (Fin.zero_le _); change ctx.w ctx.c_bo ≤ ctx.w 0 at h0ge
              rcases ctx.hw_cases 0 with h | h | h | h <;> omega
          have hbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
          have hbo_ne_c : ctx.c_bo ≠ c := fun h => by rw [h] at hbo_w4; omega
          have hbo_notR : ctx.c_bo ∉ R := fun h => by
            have hsub : ({c, ctx.c_bo} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hbo_sm⟩))
            have hc := card_le_card hsub; rw [card_pair hbo_ne_c.symm] at hc; omega
          let c5 := ctx.ord 5
          have hc5_w3 : ctx.w c5 = 3 := ctx.hw_ord5_eq3
          have hc5_sm : c5 ∈ ctx.small := by rw [hsmall_iff]; omega
          have hc5_ne_c : c5 ≠ c := fun h => hidx_ne5 (ctx.ord.injective h).symm
          have hc5_ne_bo : c5 ≠ ctx.c_bo := fun h => by rw [h] at hc5_w3; omega
          have hc5_notR : c5 ∉ R := fun h => by
            have hsub : ({c, c5} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hcR, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hc5_sm⟩))
            have hc := card_le_card hsub; rw [card_pair hc5_ne_c.symm] at hc; omega
          have hsum_R_ge11 : 11 ≤ ∑ z ∈ R, ctx.load z := by
            rw [← add_sum_erase R ctx.load hcR]
            have h3c : (R.erase c).card = 3 := by rw [card_erase_of_mem hcR, hR4_eq]
            have hr : 6 ≤ ∑ z ∈ R.erase c, ctx.load z := by
              calc 6 = 2 * (R.erase c).card := by rw [h3c]
                _ = ∑ _z ∈ R.erase c, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ z ∈ R.erase c, ctx.load z := sum_le_sum fun z hz => by
                    have hzb := hR_big_other z hz; rw [hbig_iff] at hzb
                    have hzne : z ≠ ctx.c_bo := fun h => hbo_notR (h ▸ (mem_erase.mp hz).2)
                    have hw6 : ctx.w z = 6 := by rcases ctx.hw_other z hzne with h | h <;> change ctx.w z = _ at h <;> omega
                    exact (hR_in_load z (mem_erase.mp hz).2).2.1 hw6
            omega
          have hnb0_sub_U5 : ctx.A c \ ctx.bstarNoS0 ⊆ ctx.U c5 := fun v hv => by
            have hvAc := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
            have hn5 : c5 ∉ ctx.S v := fun h => hmiss_later c5 (by rw [Equiv.symm_apply_apply]; exact hidx_lt5) v hvAc hvnb0 (mem_filter.mpr ⟨mem_univ _, h⟩)
            exact (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hc5_notR hc5_sm v (mem_filter.mp hvAc).2).resolve_left hn5
          have hnb0_le3 : (ctx.A c \ ctx.bstarNoS0).card ≤ 3 := (card_le_card hnb0_sub_U5).trans (by change ctx.w c5 ≤ 3; omega)
          have hk_ge2 : 2 ≤ (ctx.A c ∩ ctx.bstarNoS0).card := by
            have := card_sdiff_add_card_inter (ctx.A c) ctx.bstarNoS0; change _ + _ = ctx.load c at this; omega
          obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (ctx.A c ∩ ctx.bstarNoS0).card)
          have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := ctx.hd3_s0_le2_of_bstarNoS0_pos (mem_inter.mp hu0).2
            (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_inter.mp hu0).1).2)
          have hsum_le13 := hsum13 hd3s0_2
          have hbo5_le2 : ctx.load ctx.c_bo + ctx.load c5 ≤ 2 := by
            have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert ctx.c_bo (insert c5 R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [hc5_ne_bo.symm, hbo_notR]), sum_insert hc5_notR] at hs; omega
          have hb0_sub_5 : (ctx.A c ∩ ctx.bstarNoS0) \ ctx.U c5 ⊆ ctx.A c5 := fun u hu => by
            have huAc := (mem_inter.mp (mem_sdiff.mp hu).1).1; have hunU := (mem_sdiff.mp hu).2
            exact mem_filter.mpr ⟨mem_univ _, (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hc5_notR hc5_sm u (mem_filter.mp huAc).2).resolve_right hunU⟩
          have hb0_sub_bo : (ctx.A c ∩ ctx.bstarNoS0) \ ctx.U ctx.c_bo ⊆ ctx.A ctx.c_bo := fun u hu => by
            have huAc := (mem_inter.mp (mem_sdiff.mp hu).1).1; have hunU := (mem_sdiff.mp hu).2
            exact mem_filter.mpr ⟨mem_univ _, (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hbo_notR hbo_sm u (mem_filter.mp huAc).2).resolve_right hunU⟩
          have hcard_5 : (ctx.A c ∩ ctx.bstarNoS0).card - 1 ≤ ((ctx.A c ∩ ctx.bstarNoS0) \ ctx.U c5).card := by
            have h1 := card_sdiff_add_card_inter (ctx.A c ∩ ctx.bstarNoS0) (ctx.U c5)
            have h2 : ((ctx.A c ∩ ctx.bstarNoS0) ∩ ctx.U c5).card ≤ 1 :=
              (card_le_card (fun v hv => mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp (mem_inter.mp hv).1).2).2, (mem_inter.mp hv).2⟩)).trans (ctx.hbstar_lin hc5_sm)
            omega
          have hcard_bo : (ctx.A c ∩ ctx.bstarNoS0).card - 1 ≤ ((ctx.A c ∩ ctx.bstarNoS0) \ ctx.U ctx.c_bo).card := by
            have h1 := card_sdiff_add_card_inter (ctx.A c ∩ ctx.bstarNoS0) (ctx.U ctx.c_bo)
            have h2 : ((ctx.A c ∩ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo).card ≤ 1 :=
              (card_le_card (fun v hv => mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp (mem_inter.mp hv).1).2).2, (mem_inter.mp hv).2⟩)).trans (ctx.hbstar_lin hbo_sm)
            omega
          have h5_le := card_le_card hb0_sub_5; have hbo_le := card_le_card hb0_sub_bo
          change _ ≤ ctx.load c5 at h5_le; change _ ≤ ctx.load ctx.c_bo at hbo_le
          have hk_eq2 : (ctx.A c ∩ ctx.bstarNoS0).card = 2 := by omega
          have hlbo1 : ctx.load ctx.c_bo = 1 := by omega
          have hAbo_eq : (ctx.A c ∩ ctx.bstarNoS0) \ ctx.U ctx.c_bo = ctx.A ctx.c_bo :=
            eq_of_subset_of_card_le hb0_sub_bo (by change ctx.load ctx.c_bo ≤ _; omega)
          have hnb0_sub_inter : ctx.A c \ ctx.bstarNoS0 ⊆ ctx.U ctx.c_bo ∩ ctx.U c5 := fun v hv => by
            have hvAc := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
            have hnv_bo : ctx.c_bo ∉ ctx.S v := fun h => by
              have hm : v ∈ (ctx.A c ∩ ctx.bstarNoS0) \ ctx.U ctx.c_bo := hAbo_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, h⟩
              exact hvnb0 (mem_inter.mp (mem_sdiff.mp hm).1).2
            exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hbo_notR hbo_sm v (mem_filter.mp hvAc).2).resolve_left hnv_bo,
              hnb0_sub_U5 hv⟩
          have hnb0_eq3 : (ctx.A c \ ctx.bstarNoS0).card = 3 := by
            have := card_sdiff_add_card_inter (ctx.A c) ctx.bstarNoS0; change _ + _ = ctx.load c at this; omega
          have hle1 := (card_le_card hnb0_sub_inter).trans (ctx.hsmall_lin hbo_sm hc5_sm hc5_ne_bo.symm); omega

set_option maxHeartbeats 1200000 in
/-- Staircase bound for `n3 = 8` when `w (ord idx) = 4`. -/
lemma hstair_w4_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (idx : Fin 6) (hw4 : ctx.w (ctx.ord idx) = 4) (b : ℕ) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  have hbo_eq : ctx.ord idx = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other (ctx.ord idx) hne with h | h <;> change ctx.w (ctx.ord idx) = _ at h <;> omega
  have hw4_bo : ctx.w ctx.c_bo = 4 := hbo_eq ▸ hw4
  have hload_le4 : ctx.load ctx.c_bo ≤ 4 := ctx.hload_u4_le4_n8 opt hn8 hw4_bo
  have hbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  have hU_bo : ctx.U ctx.c_bo = ctx.bother := ctx.hbo_eq_U hw4_bo
  have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
    have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
    rw [h0bo] at h7; omega
  have hsm3 : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
  have hbig3 : ctx.big.card = 3 := by have := ctx.hbig_card; rw [hn8] at this; exact this
  have hbig_w6 : ∀ x ∈ ctx.big, ctx.w x = 6 := fun x hx => by
    have hne : x ≠ ctx.c_bo := fun h => by rw [h, hbig_iff] at hx; omega
    rw [hbig_iff] at hx; rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
  have hsm_other_w3 : ∀ s ∈ ctx.small.erase ctx.c_bo, ctx.w s = 3 := fun s hs => by
    have hss := (mem_erase.mp hs).2; rw [hsmall_iff] at hss
    rcases ctx.hw_other s (mem_erase.mp hs).1 with h | h <;> change ctx.w s = _ at h <;> omega
  have hsm_other_after : ∀ s ∈ ctx.small.erase ctx.c_bo, idx < ctx.ord.symm s := fun s hs => by
    by_contra hge; push Not at hge
    have hord := ctx.hord_anti (ctx.ord.symm s) idx hge
    rw [Equiv.apply_symm_apply] at hord
    have hw3 := hsm_other_w3 s hs; have hl5 := ctx.hload_u3_le5_n8 opt hn8 s hw3
    change 100 * ctx.w (ctx.ord idx) + ctx.load (ctx.ord idx) ≤ 100 * ctx.w s + ctx.load s at hord; omega
  obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hbo_sm, hsm3]; omega : 1 < (ctx.small.erase ctx.c_bo).card)
  have hs1_ne := (mem_erase.mp hs1).1; have hs1_sm := (mem_erase.mp hs1).2
  have hs2_ne := (mem_erase.mp hs2).1; have hs2_sm := (mem_erase.mp hs2).2
  have hsm_eq : ctx.small = {ctx.c_bo, s1, s2} := by
    refine (eq_of_subset_of_card_le (insert_subset hbo_sm (insert_subset hs1_sm (singleton_subset_iff.mpr hs2_sm))) ?_).symm
    rw [card_insert_of_notMem (by simp [hs1_ne.symm, hs2_ne.symm]), card_pair hs12, hsm3]
  have hforb1_eq : ∀ v : Fin 13, ctx.forbid1 v = ctx.forbid0 v := fun v => by
    dsimp only [forbid1]; rw [if_neg (by tauto)]
  by_cases hb1 : b ≤ 1
  · have hemp : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ b) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hle; dsimp only [score, base] at hle; rw [hw4] at hle; split_ifs at hle <;> omega
    rw [hemp]; simp
  by_cases hb4 : 4 ≤ b
  · exact (card_filter_le _ _).trans (by rw [hbo_eq]; change ctx.load ctx.c_bo ≤ b; omega)
  by_cases hb2 : b = 2
  · subst hb2
    -- Every v ∈ A c_bo ∩ bstarNoS0 has fut idx v ≥ 1, so score idx v ≥ 3!
    have hemp : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 2) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hv hsc
      rw [hbo_eq] at hv; have hvS := (mem_filter.mp hv).2
      have hpos := ctx.hneed_pos_of_mem_S opt hvS
      dsimp only [score, base] at hsc; rw [hw4] at hsc
      have hvb0 : v ∈ ctx.bstarNoS0 := by
        by_contra hnb
        have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hnb (mem_erase.mpr ⟨hb, ha⟩)
        rw [if_neg h1] at hsc; omega
      have hfut0 : ctx.fut idx v = 0 := by rw [if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩] at hsc; omega
      have hnot_s1 : s1 ∉ ctx.S v := fun h => by
        have : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s1,
          mem_filter.mpr ⟨mem_univ _, hsm_other_after s1 hs1, by rw [Equiv.apply_symm_apply]; exact h⟩⟩; omega
      have hnot_s2 : s2 ∉ ctx.S v := fun h => by
        have : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s2,
          mem_filter.mpr ⟨mem_univ _, hsm_other_after s2 hs2, by rw [Equiv.apply_symm_apply]; exact h⟩⟩; omega
      have hvnb : v ∉ ctx.bother := hU_bo ▸ ctx.hnot_U_of_mem_S opt hvS
      have hvp := ctx.hbstarNoS0_not_bother_props hvb0 hvnb hpos
      have hsmf_ge : 3 - ctx.uCnt v ≤ (ctx.smFree v).card := by
        have h1 := card_sdiff_add_card_inter ctx.small (ctx.forbid1 v)
        have h2 : (ctx.small ∩ ctx.forbid1 v).card ≤ ctx.uCnt v := by
          rw [hforb1_eq v]; exact card_le_card inter_subset_right
        change (ctx.smFree v).card + _ = ctx.small.card at h1; omega
      by_cases hu0 : ctx.uCnt v = 0
      · have hsmf3 : (ctx.smFree v).card = 3 := by
          have := card_le_card (sdiff_subset (s := ctx.small) (t := ctx.forbid1 v))
          change (ctx.smFree v).card ≤ ctx.small.card at this; omega
        have hf_eq : ctx.forced v = ctx.smFree v := by dsimp only [forced]; rw [if_neg (by omega), if_pos ⟨hvb0, by omega⟩]
        have hsmf_eq : ctx.smFree v = ctx.small := eq_of_subset_of_card_le sdiff_subset (by omega)
        exact hnot_s1 (opt.hS_forced v (hf_eq.symm ▸ hsmf_eq.symm ▸ hs1_sm))
      · have hu1 : ctx.uCnt v = 1 := by omega
        have hnd2 : ctx.need v = 2 := by omega
        have hS_sub_sm : ctx.S v ⊆ ctx.small := fun x hx => by
          have hnf := disjoint_left.mp (opt.hS_disj v) hx
          have hbig_f : ctx.big ⊆ ctx.forbid v := fun b' hb' => by
            dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hvb0, by omega⟩]; exact mem_union_right _ hb'
          exact (ctx.hsmall_or_big x).resolve_right (fun hb' => hnf (hbig_f hb'))
        have hS_sub1 : ctx.S v ⊆ {ctx.c_bo} := fun x hx => by
          have hxsm := hS_sub_sm hx; rw [hsm_eq] at hxsm
          simp only [mem_insert, mem_singleton] at hxsm ⊢
          rcases hxsm with rfl | rfl | rfl
          · rfl
          · exact absurd hx hnot_s1
          · exact absurd hx hnot_s2
        have hc := card_le_card hS_sub1; rw [opt.hS_card v, card_singleton] at hc; omega
    rw [hemp]; simp
  · have hb3 : b = 3 := by omega
    subst hb3
    by_contra hgt; push Not at hgt
    rw [hbo_eq] at hgt
    have hload_bo4 : ctx.load ctx.c_bo = 4 := by
      have hle := card_filter_le (ctx.A ctx.c_bo) (fun v => ctx.score idx v ≤ 3)
      change _ ≤ ctx.load ctx.c_bo at hle; omega
    have hF3_eq : (ctx.A ctx.c_bo).filter (fun v : Fin 13 => ctx.score idx v ≤ 3) = ctx.A ctx.c_bo :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load ctx.c_bo ≤ _; omega)
    have hmiss_nb0 : ∀ v ∈ ctx.A ctx.c_bo, v ∉ ctx.bstarNoS0 → s1 ∉ ctx.S v ∧ s2 ∉ ctx.S v := fun v hv hnb => by
      have hvF : v ∈ (ctx.A ctx.c_bo).filter fun x : Fin 13 => ctx.score idx x ≤ 3 := hF3_eq.symm ▸ hv
      have hsc := (mem_filter.mp hvF).2; dsimp only [score, base] at hsc; rw [hw4] at hsc
      have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hnb (mem_erase.mpr ⟨hb, ha⟩)
      rw [if_neg h1] at hsc
      exact ⟨fun h => by have : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s1, mem_filter.mpr ⟨mem_univ _, hsm_other_after s1 hs1, by rw [Equiv.apply_symm_apply]; exact h⟩⟩; omega,
             fun h => by have : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s2, mem_filter.mpr ⟨mem_univ _, hsm_other_after s2 hs2, by rw [Equiv.apply_symm_apply]; exact h⟩⟩; omega⟩
    have hmiss_b0 : ∀ v ∈ ctx.A ctx.c_bo, v ∈ ctx.bstarNoS0 → s1 ∉ ctx.S v ∨ s2 ∉ ctx.S v := fun v hv hvb0 => by
      have hvF : v ∈ (ctx.A ctx.c_bo).filter fun x : Fin 13 => ctx.score idx x ≤ 3 := hF3_eq.symm ▸ hv
      have hsc := (mem_filter.mp hvF).2; dsimp only [score, base] at hsc; rw [hw4] at hsc
      rw [if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩] at hsc
      by_contra hboth; push Not at hboth
      have hsub : ({ctx.ord.symm s1, ctx.ord.symm s2} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hsm_other_after s1 hs1, by rw [Equiv.apply_symm_apply]; exact hboth.1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hsm_other_after s2 hs2, by rw [Equiv.apply_symm_apply]; exact hboth.2⟩))
      have hc := card_le_card hsub; rw [card_pair (fun h => hs12 (ctx.ord.symm.injective h))] at hc
      change 2 ≤ ctx.fut idx v at hc; omega
    obtain ⟨R, hboR, hR_L, hR_sb, _, hR_cut⟩ := opt.hcut_all ctx.c_bo
    have hR_in_load : ∀ x ∈ R, (x ∈ ctx.big → 2 ≤ ctx.load x) ∧ (x ∈ ctx.small → 4 ≤ ctx.load x) := fun x hx => by
      constructor
      · intro hxb; have hL := hR_sb hbo_sm x hx hxb; have h6 := hbig_w6 x hxb; dsimp only [Lval] at hL; omega
      · intro hxs; by_cases hbo : x = ctx.c_bo
        · rw [hbo]; omega
        · have hw3 := hsm_other_w3 x (mem_erase.mpr ⟨hbo, hxs⟩); have hL := hR_L x hx; dsimp only [Lval] at hL; omega
    have hsum14 := (ctx.hsum_load_n8 opt hn8).1
    have hsum13 := (ctx.hsum_load_n8 opt hn8).2
    -- First show at least one of s1, s2 is in R!
    have hnot_both_out : ¬ (s1 ∉ R ∧ s2 ∉ R) := fun ⟨hn1, hn2⟩ => by
      have hnb_sub : ctx.A ctx.c_bo \ ctx.bstarNoS0 ⊆ ctx.U s1 ∩ ctx.U s2 := fun v hv => by
        have hvA := (mem_sdiff.mp hv).1; have hvnb := (mem_sdiff.mp hv).2
        have hms := hmiss_nb0 v hvA hvnb
        exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hn1 hs1_sm v (mem_filter.mp hvA).2).resolve_left hms.1,
          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hn2 hs2_sm v (mem_filter.mp hvA).2).resolve_left hms.2⟩
      have hnb_le1 := (card_le_card hnb_sub).trans (ctx.hsmall_lin hs1_sm hs2_sm hs12)
      have hb0_ge3 : 3 ≤ (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := by
        have := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0; change _ + _ = ctx.load ctx.c_bo at this; omega
      have hb0_sub : ctx.A ctx.c_bo ∩ ctx.bstarNoS0 ⊆ (ctx.bstar ∩ ctx.U s1) ∪ (ctx.bstar ∩ ctx.U s2) := fun v hv => by
        have hvA := (mem_inter.mp hv).1; have hvb0 := (mem_inter.mp hv).2
        rcases hmiss_b0 v hvA hvb0 with hm1 | hm2
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hvb0).2, (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hn1 hs1_sm v (mem_filter.mp hvA).2).resolve_left hm1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp hvb0).2, (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hn2 hs2_sm v (mem_filter.mp hvA).2).resolve_left hm2⟩)
      have hle2 := (card_le_card hb0_sub).trans ((card_union_le _ _).trans (Nat.add_le_add (ctx.hbstar_lin hs1_sm) (ctx.hbstar_lin hs2_sm)))
      omega
    by_cases hRsm3 : (R ∩ ctx.small).card = 3
    · have hsm_sub_R : ctx.small ⊆ R := by
        have heq : R ∩ ctx.small = ctx.small := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
      have hls1_4 := (hR_in_load s1 (hsm_sub_R hs1_sm)).2 hs1_sm
      have hls2_4 := (hR_in_load s2 (hsm_sub_R hs2_sm)).2 hs2_sm
      have hsum_sm_ge12 : 12 ≤ ∑ x ∈ ctx.small, ctx.load x := by
        rw [hsm_eq, sum_insert (by simp [hs1_ne.symm, hs2_ne.symm]), sum_pair hs12]; omega
      -- Count ∑_v |S v ∩ small| ≤ 10 + |A c_bo ∩ bstarNoS0| => k ≥ 2 => d3 s0 ≤ 2 => ∑_all load ≤ 13 => ∑_big load ≤ 1!
      have hsum_sm_eq : ∑ x ∈ ctx.small, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ ctx.small).card := by
        calc ∑ x ∈ ctx.small, ctx.load x = ∑ x ∈ ctx.small, ∑ v : Fin 13, if x ∈ ctx.S v then 1 else 0 :=
              sum_congr rfl fun x _ => by rw [load, card_filter]
          _ = ∑ v : Fin 13, ∑ x ∈ ctx.small, if x ∈ ctx.S v then 1 else 0 := sum_comm
          _ = ∑ v : Fin 13, (ctx.S v ∩ ctx.small).card := sum_congr rfl fun v _ => by
              rw [← card_filter]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
      let D := Finset.univ.filter fun v : Fin 13 => ctx.d3 v ≤ 2
      have hAbnb_sub_D : ctx.A ctx.c_bo \ ctx.bstarNoS0 ⊆ D := fun v hv =>
        mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_sdiff.mp hv).1).2)⟩
      have hpt_sm : ∀ v : Fin 13, (ctx.S v ∩ ctx.small).card ≤
          if v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0 := fun v => by
        by_cases hv1 : v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0
        · rw [if_pos hv1]
          have hms := hmiss_nb0 v (mem_sdiff.mp hv1).1 (mem_sdiff.mp hv1).2
          have hsub : ctx.S v ∩ ctx.small ⊆ {ctx.c_bo} := fun x hx => by
            have hxsm := (mem_inter.mp hx).2; rw [hsm_eq] at hxsm; simp only [mem_insert, mem_singleton] at hxsm ⊢
            rcases hxsm with rfl | rfl | rfl
            · rfl
            · exact absurd (mem_inter.mp hx).1 hms.1
            · exact absurd (mem_inter.mp hx).1 hms.2
          exact (card_le_card hsub).trans (by simp)
        · rw [if_neg hv1]; by_cases hvD : v ∈ D
          · rw [if_pos hvD]
            by_cases hvA : v ∈ ctx.A ctx.c_bo
            · have hvb0 : v ∈ ctx.bstarNoS0 := by by_contra hn; exact hv1 (mem_sdiff.mpr ⟨hvA, hn⟩)
              rcases hmiss_b0 v hvA hvb0 with hm1 | hm2
              · have hsub : ctx.S v ∩ ctx.small ⊆ {ctx.c_bo, s2} := fun x hx => by
                  have hxsm := (mem_inter.mp hx).2; rw [hsm_eq] at hxsm; simp only [mem_insert, mem_singleton] at hxsm ⊢
                  rcases hxsm with rfl | rfl | rfl; exact Or.inl rfl; exact absurd (mem_inter.mp hx).1 hm1; exact Or.inr rfl
                exact (card_le_card hsub).trans (by rw [card_pair hs2_ne.symm])
              · have hsub : ctx.S v ∩ ctx.small ⊆ {ctx.c_bo, s1} := fun x hx => by
                  have hxsm := (mem_inter.mp hx).2; rw [hsm_eq] at hxsm; simp only [mem_insert, mem_singleton] at hxsm ⊢
                  rcases hxsm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd (mem_inter.mp hx).1 hm2
                exact (card_le_card hsub).trans (by rw [card_pair hs1_ne.symm])
            · have hsub : ctx.S v ∩ ctx.small ⊆ ctx.small.erase ctx.c_bo := fun x hx =>
                mem_erase.mpr ⟨fun e => hvA (mem_filter.mpr ⟨mem_univ _, e ▸ (mem_inter.mp hx).1⟩), (mem_inter.mp hx).2⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbo_sm, hsm3])
          · rw [if_neg hvD]
            have h0 : ctx.S v ∩ ctx.small = ∅ := by
              ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
              intro hxS _; exact hvD (mem_filter.mpr ⟨mem_univ _, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hxS)⟩)
            rw [h0, card_empty]
      have hsum_ub := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt_sm v
      have hrhs : ∑ v : Fin 13, (if v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) =
          (ctx.A ctx.c_bo \ ctx.bstarNoS0).card + 2 * (D \ (ctx.A ctx.c_bo \ ctx.bstarNoS0)).card := by
        have h1 : ∀ v ∈ (ctx.A ctx.c_bo \ ctx.bstarNoS0), (if v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) = 1 :=
          fun v hv => if_pos hv
        have h2 : ∀ v ∈ D \ (ctx.A ctx.c_bo \ ctx.bstarNoS0), (if v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) = 2 :=
          fun v hv => by rw [if_neg (mem_sdiff.mp hv).2, if_pos (mem_sdiff.mp hv).1]
        have hrest : ∑ v ∈ Finset.univ \ ((ctx.A ctx.c_bo \ ctx.bstarNoS0) ∪ (D \ (ctx.A ctx.c_bo \ ctx.bstarNoS0))),
            (if v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0) = 0 :=
          sum_eq_zero fun v hv => by
            have hnv := (mem_sdiff.mp hv).2; rw [mem_union, not_or] at hnv
            rw [if_neg hnv.1, if_neg (fun hvD => hnv.2 (mem_sdiff.mpr ⟨hvD, hnv.1⟩))]
        have hsp' := sum_sdiff (subset_univ ((ctx.A ctx.c_bo \ ctx.bstarNoS0) ∪ (D \ (ctx.A ctx.c_bo \ ctx.bstarNoS0))))
          (f := fun v : Fin 13 => if v ∈ ctx.A ctx.c_bo \ ctx.bstarNoS0 then 1 else if v ∈ D then 2 else 0)
        rw [hrest, zero_add, sum_union disjoint_sdiff_self_right, sum_congr rfl h1, sum_congr rfl h2,
            sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at hsp'
        exact hsp'.symm
      have hD_sp := card_sdiff_add_card_eq_card hAbnb_sub_D
      have hD_le7 : D.card ≤ 7 := ctx.hcard_d3_le2_n8 hn8
      rw [← hsum_sm_eq, hrhs] at hsum_ub
      have hnb_le2 : (ctx.A ctx.c_bo \ ctx.bstarNoS0).card ≤ 2 := by omega
      have hk_ge2 : 2 ≤ (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := by
        have := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0; change _ + _ = ctx.load ctx.c_bo at this; omega
      obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card)
      have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := ctx.hd3_s0_le2_of_bstarNoS0_pos (mem_inter.mp hu0).2
        (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_inter.mp hu0).1).2)
      have hsum_le13 := hsum13 hd3s0_2
      have hsp : ∑ x : Fin 6, ctx.load x = (∑ x ∈ ctx.small, ctx.load x) + ∑ x ∈ ctx.big, ctx.load x := by
        rw [← sum_union ctx.hdisj_sm_big]
        congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
      have hbig_sum_le1 : ∑ x ∈ ctx.big, ctx.load x ≤ 1 := by omega
      have hbig_notR : ∀ x ∈ ctx.big, x ∉ R := fun x hx hxR => by
        have h2 := (hR_in_load x hxR).1 hx
        have hle := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hx; omega
      -- For every v ∉ bstarNoS0 in A c_bo ∪ A s1, v can't be in U b for all 3 big colors (else uCnt v ≥ 3 -> d3 v ≥ 3),
      -- so v MUST lie in some A b (b ∈ big)!
      have hhit_big : ∀ (s : Fin 6), s ∈ ctx.small → ∀ v ∈ ctx.A s, v ∉ ctx.bstarNoS0 → ∃ b ∈ ctx.big, v ∈ ctx.A b := fun s hs v hv hvnb0 => by
        by_contra hnone; push Not at hnone
        have hvS := (mem_filter.mp hv).2
        have hsub : ctx.big ⊆ ctx.forbid0 v := fun b hb => by
          have hnS : b ∉ ctx.S v := fun h => hnone b hb (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hf := (hR_cut s (hsm_sub_R hs) v hvS (ctx.hnot_forced_of_not_bstarNoS0 hvnb0 s) b (hbig_notR b hb)).resolve_left hnS
          rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S opt hvS), hforb1_eq v] at hf; exact hf
        have hu3 : 3 ≤ ctx.uCnt v := (le_of_eq hbig3.symm).trans (card_le_card hsub)
        have hu := ctx.hd3_eq_uCnt v; have hd2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hvS); omega
      -- Pick v1 ∈ A c_bo \ bstarNoS0 (card ≥ 4 - 3 = 1) and v2 ∈ A s1 \ bstarNoS0 (card ≥ 4 - 3 = 1)!
      obtain ⟨v1, hv1⟩ := card_pos.mp (by
        have h1 := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0
        have h2 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 3 :=
          (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
        change _ + _ = ctx.load ctx.c_bo at h1; omega : 0 < (ctx.A ctx.c_bo \ ctx.bstarNoS0).card)
      obtain ⟨v2, hv2⟩ := card_pos.mp (by
        have h1 := card_sdiff_add_card_inter (ctx.A s1) ctx.bstarNoS0
        have h2 : (ctx.A s1 ∩ ctx.bstarNoS0).card ≤ 3 :=
          (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
        change _ + _ = ctx.load s1 at h1; omega : 0 < (ctx.A s1 \ ctx.bstarNoS0).card)
      have hv12 : v1 ≠ v2 := fun h => (hmiss_nb0 v1 (mem_sdiff.mp hv1).1 (mem_sdiff.mp hv1).2).1 (h ▸ (mem_filter.mp (mem_sdiff.mp hv2).1).2)
      obtain ⟨b1, hb1, hv1b1⟩ := hhit_big ctx.c_bo hbo_sm v1 (mem_sdiff.mp hv1).1 (mem_sdiff.mp hv1).2
      obtain ⟨b2, hb2, hv2b2⟩ := hhit_big s1 hs1_sm v2 (mem_sdiff.mp hv2).1 (mem_sdiff.mp hv2).2
      by_cases hb12 : b1 = b2
      · subst hb12
        have h2 : 2 ≤ ctx.load b1 := by
          have hc := card_le_card (insert_subset hv1b1 (singleton_subset_iff.mpr hv2b2)); rw [card_pair hv12] at hc; exact hc
        have hle := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hb1; omega
      · have h1 : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v1, hv1b1⟩
        have h2 : 1 ≤ ctx.load b2 := card_pos.mpr ⟨v2, hv2b2⟩
        have hle : ctx.load b1 + ctx.load b2 ≤ ∑ x ∈ ctx.big, ctx.load x := by
          rw [← sum_pair hb12]
          exact sum_le_sum_of_subset_of_nonneg (insert_subset hb1 (singleton_subset_iff.mpr hb2)) fun _ _ _ => Nat.zero_le _
        omega
    · -- (R ∩ small).card = 2: one of s1, s2 is in R (s_in) and the other is outside R (s_out)!
      have hex_io : ∃ s_in s_out : Fin 6, s_in ∈ ctx.small.erase ctx.c_bo ∧ s_out ∈ ctx.small.erase ctx.c_bo ∧
          s_in ≠ s_out ∧ s_in ∈ R ∧ s_out ∉ R := by
        by_cases h1R : s1 ∈ R
        · have h2n : s2 ∉ R := fun h2R => hRsm3 (by
            have heq : R ∩ ctx.small = ctx.small := eq_of_subset_of_card_le inter_subset_right (by
              have hsub : ({ctx.c_bo, s1, s2} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
                insert_subset (mem_inter.mpr ⟨hboR, hbo_sm⟩) (insert_subset (mem_inter.mpr ⟨h1R, hs1_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2R, hs2_sm⟩)))
              have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hs1_ne.symm, hs2_ne.symm]), card_pair hs12] at hc; omega)
            rw [heq, hsm3])
          exact ⟨s1, s2, hs1, hs2, hs12, h1R, h2n⟩
        · have h2R : s2 ∈ R := by by_contra h2n; exact hnot_both_out ⟨h1R, h2n⟩
          exact ⟨s2, s1, hs2, hs1, hs12.symm, h2R, h1R⟩
      obtain ⟨s_in, s_out, hsin_e, hsout_e, hsio, hsin_R, hsout_notR⟩ := hex_io
      have hsin_ne := (mem_erase.mp hsin_e).1; have hsin_sm := (mem_erase.mp hsin_e).2
      have hsout_ne := (mem_erase.mp hsout_e).1; have hsout_sm := (mem_erase.mp hsout_e).2
      have hlsin_4 := (hR_in_load s_in hsin_R).2 hsin_sm
      have hRsm2 : (R ∩ ctx.small).card = 2 := by
        have heq : R ∩ ctx.small = {ctx.c_bo, s_in} := by
          ext x; simp only [mem_inter, mem_insert, mem_singleton]; constructor
          · rintro ⟨hxR, hxsm⟩; rw [hsm_eq] at hxsm; simp only [mem_insert, mem_singleton] at hxsm
            have hio_eq : ({s1, s2} : Finset (Fin 6)) = {s_in, s_out} := by
              refine eq_of_subset_of_card_le ?_ (by rw [card_pair hs12, card_pair hsio])
              intro y hy
              have hy_in : y ∈ ctx.small.erase ctx.c_bo := by
                rcases mem_insert.mp hy with rfl | h'; exact hs1; exact (mem_singleton.mp h') ▸ hs2
              have heq_e : ctx.small.erase ctx.c_bo = {s_in, s_out} :=
                (eq_of_subset_of_card_le (insert_subset hsin_e (singleton_subset_iff.mpr hsout_e)) (by rw [card_pair hsio, card_erase_of_mem hbo_sm, hsm3])).symm
              exact heq_e ▸ hy_in
            rcases hxsm with rfl | h1 | h2
            · exact Or.inl rfl
            · have hm : x ∈ ({s_in, s_out} : Finset (Fin 6)) := hio_eq ▸ by simp [h1]
              rcases mem_insert.mp hm with rfl | h'; exact Or.inr rfl; exact absurd (mem_singleton.mp h' ▸ hxR) hsout_notR
            · have hm : x ∈ ({s_in, s_out} : Finset (Fin 6)) := hio_eq ▸ by simp [h2]
              rcases mem_insert.mp hm with rfl | h'; exact Or.inr rfl; exact absurd (mem_singleton.mp h' ▸ hxR) hsout_notR
          · rintro (rfl | rfl); exact ⟨hboR, hbo_sm⟩; exact ⟨hsin_R, hsin_sm⟩
        rw [heq, card_pair hsin_ne.symm]
      by_cases hR2 : R.card = 2
      · let T := (ctx.A ctx.c_bo ∪ ctx.A s_in) \ ctx.bstarNoS0
        have hT_ge2 : 2 ≤ T.card := by
          have h1 : 1 ≤ (ctx.A ctx.c_bo \ ctx.bstarNoS0).card := by
            have := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0
            have h3 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 3 :=
              (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
            change _ + _ = ctx.load ctx.c_bo at this; omega
          have h2 : 1 ≤ (ctx.A s_in \ ctx.bstarNoS0).card := by
            have := card_sdiff_add_card_inter (ctx.A s_in) ctx.bstarNoS0
            have h3 : (ctx.A s_in ∩ ctx.bstarNoS0).card ≤ 3 :=
              (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
            change _ + _ = ctx.load s_in at this; omega
          have hdj : Disjoint (ctx.A ctx.c_bo \ ctx.bstarNoS0) (ctx.A s_in \ ctx.bstarNoS0) := disjoint_left.mpr fun v hv1 hv2 => by
            have hms := hmiss_nb0 v (mem_sdiff.mp hv1).1 (mem_sdiff.mp hv1).2
            have hvS := (mem_filter.mp (mem_sdiff.mp hv2).1).2
            have hsin_in : s_in = s1 ∨ s_in = s2 := by
              have h1' : s_in ∈ ctx.small := hsin_sm; rw [hsm_eq] at h1'; simp only [mem_insert, mem_singleton] at h1'
              exact h1'.resolve_left hsin_ne
            rcases hsin_in with rfl | rfl; exact hms.1 hvS; exact hms.2 hvS
          have hTeq : T = (ctx.A ctx.c_bo \ ctx.bstarNoS0) ∪ (ctx.A s_in \ ctx.bstarNoS0) := union_sdiff_distrib _ _ _
          rw [hTeq, card_union_of_disjoint hdj]; omega
        have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inr (le_of_eq hR2)) (by omega) hR_cut T (fun v hv => by
          have hvU := (mem_sdiff.mp hv).1; have hvnb := (mem_sdiff.mp hv).2
          rcases mem_union.mp hvU with hboA | hsinA
          · exact ⟨⟨hR2, Or.inl hw0_ne7⟩, ctx.hforbid_of_not_bstarNoS0 hvnb (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hboA).2),
              ctx.c_bo, mem_inter.mpr ⟨(mem_filter.mp hboA).2, hboR⟩, ctx.hnot_forced_of_not_bstarNoS0 hvnb ctx.c_bo⟩
          · exact ⟨⟨hR2, Or.inl hw0_ne7⟩, ctx.hforbid_of_not_bstarNoS0 hvnb (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hsinA).2),
              s_in, mem_inter.mpr ⟨(mem_filter.mp hsinA).2, hsin_R⟩, ctx.hnot_forced_of_not_bstarNoS0 hvnb s_in⟩)
        rw [hRsm2, if_pos rfl] at hsum_ub
        have h2le : ctx.load ctx.c_bo + ctx.load s_in ≤ ∑ z ∈ R, ctx.load z := by
          rw [← sum_pair hsin_ne.symm]
          exact sum_le_sum_of_subset_of_nonneg (insert_subset hboR (singleton_subset_iff.mpr hsin_R)) fun _ _ _ => Nat.zero_le _
        omega
      by_cases hR3 : R.card = 3
      · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inl ⟨le_of_eq hR3, fun h => absurd h hw0_ne7⟩) (by omega) hR_cut ∅ (by simp)
        simp only [card_empty, add_zero, hRsm2, ↓reduceIte] at hsum_ub
        obtain ⟨b1, hb1⟩ := card_pos.mp (by
          have hsub : ({ctx.c_bo, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hboR (singleton_subset_iff.mpr hsin_R)
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega : 0 < (R \ {ctx.c_bo, s_in}).card)
        have hb1R := (mem_sdiff.mp hb1).1
        have hb1_big : b1 ∈ ctx.big := by
          rcases ctx.hsmall_or_big b1 with hsm | hb
          · exfalso; have hsub : ({ctx.c_bo, s_in, b1} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hboR, hbo_sm⟩) (insert_subset (mem_inter.mpr ⟨hsin_R, hsin_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1R, hsm⟩)))
            have h1 : b1 ≠ ctx.c_bo := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have h2 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
            have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hsin_ne.symm, h1.symm]), card_pair h2.symm] at hc; omega
          · exact hb
        have hlb1_2 := (hR_in_load b1 hb1R).1 hb1_big
        have h1 : b1 ≠ ctx.c_bo := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
        have h2 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
        have h3le : ctx.load ctx.c_bo + ctx.load s_in + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
          have hsub : ({ctx.c_bo, s_in, b1} : Finset (Fin 6)) ⊆ R := insert_subset hboR (insert_subset hsin_R (singleton_subset_iff.mpr hb1R))
          have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hsin_ne.symm, h1.symm]), sum_pair h2.symm] at hs; omega
        omega
      · -- R.card ≥ 4 => ∑_R load ≥ 4 + 4 + 2 + 2 = 12, A c_bo ∪ A s_in ⊆ A s_out ∪ U s_out!
        have hR4 : 4 ≤ R.card := by
          have h2 : 2 ≤ R.card := by
            have hc := card_le_card (insert_subset hboR (singleton_subset_iff.mpr hsin_R)); rw [card_pair hsin_ne.symm] at hc; exact hc
          omega
        have hsum_R_ge12 : 12 ≤ ∑ z ∈ R, ctx.load z := by
          have hRb2 : 2 ≤ (R \ {ctx.c_bo, s_in}).card := by
            have hsub : ({ctx.c_bo, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hboR (singleton_subset_iff.mpr hsin_R)
            have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsin_ne.symm] at this; omega
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (R \ {ctx.c_bo, s_in}).card)
          have hb1R := (mem_sdiff.mp hb1).1; have hb2R := (mem_sdiff.mp hb2).1
          have hbig_of : ∀ x ∈ R \ {ctx.c_bo, s_in}, x ∈ ctx.big := fun x hx => by
            rcases ctx.hsmall_or_big x with hsm | hb
            · exfalso; have hsub : ({ctx.c_bo, s_in, x} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
                insert_subset (mem_inter.mpr ⟨hboR, hbo_sm⟩) (insert_subset (mem_inter.mpr ⟨hsin_R, hsin_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, hsm⟩)))
              have h1 : x ≠ ctx.c_bo := fun h => (mem_sdiff.mp hx).2 (by simp [h])
              have h2 : x ≠ s_in := fun h => (mem_sdiff.mp hx).2 (by simp [h])
              have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hsin_ne.symm, h1.symm]), card_pair h2.symm] at hc; omega
            · exact hb
          have h11 : b1 ≠ ctx.c_bo := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h21 : b2 ≠ ctx.c_bo := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
          have h22 : b2 ≠ s_in := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
          have hsub : ({ctx.c_bo, s_in, b1, b2} : Finset (Fin 6)) ⊆ R :=
            insert_subset hboR (insert_subset hsin_R (insert_subset hb1R (singleton_subset_iff.mpr hb2R)))
          have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hsin_ne.symm, h11.symm, h21.symm]),
              sum_insert (by simp [h12.symm, h22.symm]), sum_pair hb12] at hs
          have := (hR_in_load b1 hb1R).1 (hbig_of b1 hb1); have := (hR_in_load b2 hb2R).1 (hbig_of b2 hb2); omega
        have hRout_le : (∑ z ∈ R, ctx.load z) + ctx.load s_out ≤ ∑ x : Fin 6, ctx.load x := by
          have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert s_out R)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert hsout_notR] at hs; omega
        have hun_sub : ctx.A ctx.c_bo ∪ ctx.A s_in ⊆ ctx.A s_out ∪ ctx.U s_out := fun v hv => by
          rcases mem_union.mp hv with h1 | h2
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hsout_notR hsout_sm v (mem_filter.mp h1).2 with hS | hU
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact mem_union_right _ hU
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hsin_R hsout_notR hsout_sm v (mem_filter.mp h2).2 with hS | hU
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact mem_union_right _ hU
        have hint_sub : ctx.A ctx.c_bo ∩ ctx.A s_in ⊆ ctx.bstarNoS0 := fun v hv => by
          by_contra hnb
          have hms := hmiss_nb0 v (mem_inter.mp hv).1 hnb
          have hvS := (mem_filter.mp (mem_inter.mp hv).2).2
          have hsin_in : s_in = s1 ∨ s_in = s2 := by
            have h1' : s_in ∈ ctx.small := hsin_sm; rw [hsm_eq] at h1'; simp only [mem_insert, mem_singleton] at h1'
            exact h1'.resolve_left hsin_ne
          rcases hsin_in with rfl | rfl; exact hms.1 hvS; exact hms.2 hvS
        have hwsout3 : ctx.w s_out = 3 := hsm_other_w3 s_out hsout_e
        have hle_out := (card_le_card hun_sub).trans (card_union_le _ _)
        change (ctx.A ctx.c_bo ∪ ctx.A s_in).card ≤ ctx.load s_out + ctx.w s_out at hle_out
        have hcard_un := card_union_add_card_inter (ctx.A ctx.c_bo) (ctx.A s_in)
        change _ + _ = ctx.load ctx.c_bo + ctx.load s_in at hcard_un
        by_cases hd3s0 : ctx.d3 ctx.s0 = 3
        · have hint0 : (ctx.A ctx.c_bo ∩ ctx.A s_in).card = 0 := card_eq_zero.mpr (by
            ext v; simp only [notMem_empty, iff_false]; intro hv
            have hvb0 := hint_sub hv
            have hpos := ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_inter.mp hv).1).2
            have := ctx.hneed0_of_d3s0_3 hd3s0 v (mem_erase.mp hvb0).2; omega)
          omega
        · have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
          have hsum_le13 := hsum13 hd3s0_2
          have hint_le3 : (ctx.A ctx.c_bo ∩ ctx.A s_in).card ≤ 3 :=
            (card_le_card hint_sub).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
          omega

set_option maxHeartbeats 1200000 in
/-- Staircase bound for `n3 = 8` when `w (ord idx) = 6`. -/
lemma hstair_w6_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (idx : Fin 6) (hw6 : ctx.w (ctx.ord idx) = 6) (b : ℕ) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  let c := ctx.ord idx
  have hwc6 : ctx.w c = 6 := hw6
  have hload_le3 : ctx.load c ≤ 3 := ctx.hload_u6_le3_n8 opt hn8 c hwc6
  have hc_big : c ∈ ctx.big := by rw [hbig_iff]; omega
  have hsm3 : ctx.small.card = 3 := by have := ctx.hsmall_card; rw [hn8] at this; exact this
  have hbig3 : ctx.big.card = 3 := by have := ctx.hbig_card; rw [hn8] at this; exact this
  have hsum14 := (ctx.hsum_load_n8 opt hn8).1
  by_cases hb0 : b = 0
  · subst hb0
    have hemp : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 0) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hv h0; have := ctx.hscore_pos opt.hS_card opt.hS_forced opt.hS_disj idx v (mem_filter.mp hv).2; omega
    rw [hemp]; simp
  by_cases hb3 : 3 ≤ b
  · exact (card_filter_le _ _).trans (by change ctx.load c ≤ b; omega)
  by_cases hb1 : b = 1
  · subst hb1
    by_contra hgt; push Not at hgt
    change 1 < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ 1).card at hgt
    obtain ⟨v1, hv1F, v2, hv2F, hv12⟩ := one_lt_card.mp hgt
    have hv1Ac := (mem_filter.mp hv1F).1; have hv1sc := (mem_filter.mp hv1F).2
    have hv2Ac := (mem_filter.mp hv2F).1; have hv2sc := (mem_filter.mp hv2F).2
    have hload_ge2 : 2 ≤ ctx.load c := by
      have hc := card_le_card (insert_subset hv1Ac (singleton_subset_iff.mpr hv2Ac)); rw [card_pair hv12] at hc; exact hc
    have hv1nb0 : v1 ∉ ctx.bstarNoS0 := fun h => by have := ctx.hbstarNoS0_score_ge3_of_w6_n8 opt hn8 idx hw6 hv1Ac h; omega
    have hv2nb0 : v2 ∉ ctx.bstarNoS0 := fun h => by have := ctx.hbstarNoS0_score_ge3_of_w6_n8 opt hn8 idx hw6 hv2Ac h; omega
    have hdj_sm : ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 → ctx.score idx v ≤ 1 → Disjoint (ctx.S v) ctx.small := fun v _ hnb hsc => by
      dsimp only [score, base] at hsc; rw [hw6] at hsc
      have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hnb (mem_erase.mpr ⟨hb, ha⟩)
      rw [if_neg h1] at hsc
      refine disjoint_left.mpr fun s hsS hssm => ?_
      have hpos : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨ctx.ord.symm s,
        mem_filter.mpr ⟨mem_univ _, ctx.hord_big_lt_small hc_big (by rw [Equiv.apply_symm_apply]; exact hssm),
          by rw [Equiv.apply_symm_apply]; exact hsS⟩⟩
      omega
    have hv1dj := hdj_sm v1 hv1Ac hv1nb0 hv1sc
    have hv2dj := hdj_sm v2 hv2Ac hv2nb0 hv2sc
    obtain ⟨R, hcR, hR_L, _, _, hR_cut⟩ := opt.hcut_all c
    have hR_sm_load : ∀ s ∈ R, s ∈ ctx.small → (ctx.w s = 3 → 4 ≤ ctx.load s) ∧ (ctx.w s = 4 → 3 ≤ ctx.load s) := fun s hs _ => by
      have hL := hR_L s hs; dsimp only [Lval] at hL; constructor <;> intro hw <;> omega
    -- Case 1: ≥ 2 small colors outside R => v1, v2 ∈ U s_a ∩ U s_b, contradicting hsmall_lin!
    by_cases hout2 : 2 ≤ (ctx.small \ R).card
    · obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
      have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
      have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U s_a ∩ ctx.U s_b :=
        insert_subset
          (mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v1 (mem_filter.mp hv1Ac).2).resolve_left (fun h => disjoint_left.mp hv1dj h hsa_sm),
                          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v1 (mem_filter.mp hv1Ac).2).resolve_left (fun h => disjoint_left.mp hv1dj h hsb_sm)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v2 (mem_filter.mp hv2Ac).2).resolve_left (fun h => disjoint_left.mp hv2dj h hsa_sm),
                          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v2 (mem_filter.mp hv2Ac).2).resolve_left (fun h => disjoint_left.mp hv2dj h hsb_sm)⟩))
      have hc := (card_le_card hsub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab); rw [card_pair hv12] at hc; omega
    -- Helper: sum of |S x ∩ small| over Fin 13 = ∑_{s ∈ small} load s
    have hsum_sm_eq : ∑ s ∈ ctx.small, ctx.load s = ∑ x : Fin 13, (ctx.S x ∩ ctx.small).card := by
      calc ∑ s ∈ ctx.small, ctx.load s = ∑ s ∈ ctx.small, ∑ x : Fin 13, if s ∈ ctx.S x then 1 else 0 :=
            sum_congr rfl fun s _ => by rw [load, card_filter]
        _ = ∑ x : Fin 13, ∑ s ∈ ctx.small, if s ∈ ctx.S x then 1 else 0 := sum_comm
        _ = ∑ x : Fin 13, (ctx.S x ∩ ctx.small).card := sum_congr rfl fun x _ => by
            rw [← card_filter]; congr 1; ext s; simp [mem_filter, mem_inter, and_comm]
    have hv1d : ctx.d3 v1 ≤ 2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1Ac).2)
    have hv2d : ctx.d3 v2 ≤ 2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv2Ac).2)
    by_cases hout1 : (ctx.small \ R).card = 1
    · -- Case 2: small \ R = {s_out}, s1, s2 ∈ R ∩ small => load s1 + load s2 ≤ w s_out + 3!
      obtain ⟨s_out, hs_out⟩ := card_pos.mp (by omega : 0 < (ctx.small \ R).card)
      have hsout_sm := (mem_sdiff.mp hs_out).1; have hsout_notR := (mem_sdiff.mp hs_out).2
      have hRsm2 : (R ∩ ctx.small).card = 2 := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < (R ∩ ctx.small).card)
      have hs1R := (mem_inter.mp hs1).1; have hs1sm := (mem_inter.mp hs1).2
      have hs2R := (mem_inter.mp hs2).1; have hs2sm := (mem_inter.mp hs2).2
      have hsm_eq : ctx.small = {s_out, s1, s2} := by
        have hne1 : s_out ≠ s1 := fun h => hsout_notR (h ▸ hs1R)
        have hne2 : s_out ≠ s2 := fun h => hsout_notR (h ▸ hs2R)
        refine (eq_of_subset_of_card_le (insert_subset hsout_sm (insert_subset hs1sm (singleton_subset_iff.mpr hs2sm))) ?_).symm
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hs12, hsm3]
      have hv1U : v1 ∈ ctx.U s_out :=
        (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsout_notR hsout_sm v1 (mem_filter.mp hv1Ac).2).resolve_left (fun h => disjoint_left.mp hv1dj h hsout_sm)
      have hv2U : v2 ∈ ctx.U s_out :=
        (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsout_notR hsout_sm v2 (mem_filter.mp hv2Ac).2).resolve_left (fun h => disjoint_left.mp hv2dj h hsout_sm)
      let K : Finset (Fin 13) := ctx.A s_out ∪ (ctx.U s_out \ {v1, v2})
      have hv1_notK : v1 ∉ K := fun h => by
        rcases mem_union.mp h with hA | hU
        · exact disjoint_left.mp hv1dj (mem_filter.mp hA).2 hsout_sm
        · exact (mem_sdiff.mp hU).2 (by simp)
      have hv2_notK : v2 ∉ K := fun h => by
        rcases mem_union.mp h with hA | hU
        · exact disjoint_left.mp hv2dj (mem_filter.mp hA).2 hsout_sm
        · exact (mem_sdiff.mp hU).2 (by simp)
      have hK_card : K.card ≤ ctx.load s_out + ctx.w s_out - 2 := by
        have hws2 : 2 ≤ ctx.w s_out := by rcases ctx.hw_cases s_out with h | h | h | h <;> omega
        have h1 := card_union_le (ctx.A s_out) (ctx.U s_out \ {v1, v2})
        have h2 : (ctx.U s_out \ {v1, v2}).card = ctx.w s_out - 2 := by
          have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U s_out := insert_subset hv1U (singleton_subset_iff.mpr hv2U)
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair hv12] at this; change _ + 2 = ctx.w s_out at this; omega
        change K.card ≤ ctx.load s_out + _ at h1; omega
      have hpt_K : ∀ x : Fin 13, (ctx.S x ∩ ctx.small).card ≤ if x ∈ K then 1 + (3 - ctx.d3 x) else 0 := fun x => by
        by_cases hxK : x ∈ K
        · rw [if_pos hxK]
          have hle3 : (ctx.S x ∩ ctx.small).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hsm3)
          by_cases h0 : (ctx.S x ∩ ctx.small).card = 0
          · omega
          · by_cases h3 : (ctx.S x ∩ ctx.small).card = 3
            · have hnd3 : 3 ≤ ctx.need x := by rw [← opt.hS_card x]; exact (le_of_eq h3.symm).trans (card_le_card inter_subset_left)
              have := ctx.hd3_le1_of_need_ge3 hnd3; omega
            · obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S x ∩ ctx.small).card)
              have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_inter.mp hs).1); omega
        · rw [if_neg hxK]
          have hemp : ctx.S x ∩ ctx.small = ∅ := by
            ext s; simp only [mem_inter, notMem_empty, iff_false, not_and]; intro hsS hssm
            have hne1 : x ≠ v1 := fun e => disjoint_left.mp hv1dj (e ▸ hsS) hssm
            have hne2 : x ≠ v2 := fun e => disjoint_left.mp hv2dj (e ▸ hsS) hssm
            rw [hsm_eq] at hssm; simp only [mem_insert, mem_singleton] at hssm
            rcases hssm with rfl | rfl | rfl
            · exact hxK (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsS⟩))
            · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hs1R hsout_notR hsout_sm x hsS with hS | hU
              · exact hxK (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩))
              · exact hxK (mem_union_right _ (mem_sdiff.mpr ⟨hU, by simp [hne1, hne2]⟩))
            · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hs2R hsout_notR hsout_sm x hsS with hS | hU
              · exact hxK (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩))
              · exact hxK (mem_union_right _ (mem_sdiff.mpr ⟨hU, by simp [hne1, hne2]⟩))
          rw [hemp, card_empty]
      have hsum_def_K : ∑ x ∈ K, (3 - ctx.d3 x) ≤ 5 := by
        have hsub : insert v1 (insert v2 K) ⊆ Finset.univ := subset_univ _
        have hs := (sum_le_sum_of_subset_of_nonneg hsub (f := fun x => 3 - ctx.d3 x) fun _ _ _ => Nat.zero_le _).trans (le_of_eq (ctx.hsum_def_n8 hn8))
        rw [sum_insert (by simp [hv12, hv1_notK]), sum_insert hv2_notK] at hs; omega
      have hsum_ub : ∑ s ∈ ctx.small, ctx.load s ≤ K.card + ∑ x ∈ K, (3 - ctx.d3 x) := by
        rw [hsum_sm_eq]
        calc ∑ x : Fin 13, (ctx.S x ∩ ctx.small).card
            ≤ ∑ x : Fin 13, (if x ∈ K then 1 + (3 - ctx.d3 x) else 0) := sum_le_sum fun x _ => hpt_K x
          _ = ∑ x ∈ K, (1 + (3 - ctx.d3 x)) := by rw [← sum_filter]; congr 1; ext x; simp
          _ = K.card + ∑ x ∈ K, (3 - ctx.d3 x) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      have hsm_sum : ∑ s ∈ ctx.small, ctx.load s = ctx.load s_out + ctx.load s1 + ctx.load s2 := by
        have hne1 : s_out ≠ s1 := fun h => hsout_notR (h ▸ hs1R)
        have hne2 : s_out ≠ s2 := fun h => hsout_notR (h ▸ hs2R)
        rw [hsm_eq, sum_insert (by simp [hne1, hne2]), sum_pair hs12]; omega
      rw [hsmall_iff] at hsout_sm hs1sm hs2sm
      rcases ctx.hw_cases s_out with ho | ho | ho | ho
      · rcases ctx.hw_cases s1 with h1 | h1 | h1 | h1 <;> rcases ctx.hw_cases s2 with h2 | h2 | h2 | h2
        all_goals try omega
        · have := (hR_sm_load s1 hs1R (by rw [hsmall_iff]; omega)).1 h1; have := (hR_sm_load s2 hs2R (by rw [hsmall_iff]; omega)).1 h2; omega
        · have := (hR_sm_load s1 hs1R (by rw [hsmall_iff]; omega)).1 h1; have := (hR_sm_load s2 hs2R (by rw [hsmall_iff]; omega)).2 h2; omega
        · have := (hR_sm_load s1 hs1R (by rw [hsmall_iff]; omega)).2 h1; have := (hR_sm_load s2 hs2R (by rw [hsmall_iff]; omega)).1 h2; omega
        · exfalso
          have h1bo : s1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s1 hne with h | h <;> change ctx.w s1 = _ at h <;> omega
          have h2bo : s2 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s2 hne with h | h <;> change ctx.w s2 = _ at h <;> omega
          exact hs12 (h1bo.trans h2bo.symm)
      · have hobo : s_out = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s_out hne with h | h <;> change ctx.w s_out = _ at h <;> omega
        have h1ne : s1 ≠ ctx.c_bo := fun h => hsout_notR (hobo ▸ h ▸ hs1R)
        have h2ne : s2 ≠ ctx.c_bo := fun h => hsout_notR (hobo ▸ h ▸ hs2R)
        have h13 : ctx.w s1 = 3 := by rcases ctx.hw_other s1 h1ne with h | h <;> change ctx.w s1 = _ at h <;> omega
        have h23 : ctx.w s2 = 3 := by rcases ctx.hw_other s2 h2ne with h | h <;> change ctx.w s2 = _ at h <;> omega
        have := (hR_sm_load s1 hs1R (by rw [hsmall_iff]; omega)).1 h13
        have := (hR_sm_load s2 hs2R (by rw [hsmall_iff]; omega)).1 h23; omega
      · omega
      · omega
    · -- Case 3: small ⊆ R => ∑_{small} load ≥ 11, while ∑_{univ \ {v1, v2}} |S x ∩ small| ≤ 2*(7 - 2) = 10!
      have hsm_sub_R : ctx.small ⊆ R := by
        have h0 : ctx.small \ R = ∅ := card_eq_zero.mp (by omega)
        exact sdiff_eq_empty_iff_subset.mp h0
      have hsm_ge11 : 11 ≤ ∑ s ∈ ctx.small, ctx.load s := by
        obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < ctx.small.card)
        obtain ⟨s3, hs3⟩ := card_pos.mp (by
          have hsub : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs1 (singleton_subset_iff.mpr hs2)
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair hs12, hsm3] at this; omega : 0 < (ctx.small \ {s1, s2}).card)
        have hs3sm := (mem_sdiff.mp hs3).1
        have h31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
        have h32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
        have hsm_eq : ctx.small = {s1, s2, s3} := by
          refine (eq_of_subset_of_card_le (insert_subset hs1 (insert_subset hs2 (singleton_subset_iff.mpr hs3sm))) ?_).symm
          rw [card_insert_of_notMem (by simp [hs12, h31.symm]), card_pair h32.symm, hsm3]
        rw [hsm_eq, sum_insert (by simp [hs12, h31.symm]), sum_pair h32.symm]
        have h1 := hR_sm_load s1 (hsm_sub_R hs1) hs1
        have h2 := hR_sm_load s2 (hsm_sub_R hs2) hs2
        have h3 := hR_sm_load s3 (hsm_sub_R hs3sm) hs3sm
        rw [hsmall_iff] at hs1 hs2 hs3sm
        have huniq4 : ∀ a b : Fin 6, ctx.w a = 4 → ctx.w b = 4 → a = b := fun a b ha hb => by
          have ha' : a = ctx.c_bo := by by_contra hne; rcases ctx.hw_other a hne with h | h <;> change ctx.w a = _ at h <;> omega
          have hb' : b = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b hne with h | h <;> change ctx.w b = _ at h <;> omega
          exact ha'.trans hb'.symm
        rcases ctx.hw_cases s1 with w1 | w1 | w1 | w1 <;> rcases ctx.hw_cases s2 with w2 | w2 | w2 | w2 <;> rcases ctx.hw_cases s3 with w3 | w3 | w3 | w3
        all_goals try omega
        all_goals try (exact absurd (huniq4 s1 s2 w1 w2) hs12)
        all_goals try (exact absurd (huniq4 s3 s1 w3 w1) h31)
        all_goals try (exact absurd (huniq4 s3 s2 w3 w2) h32)
      have hpt : ∀ x : Fin 13, (ctx.S x ∩ ctx.small).card ≤ if x ∈ ({v1, v2} : Finset (Fin 13)) then 0 else 2 * (3 - ctx.d3 x) := fun x => by
        by_cases hx : x ∈ ({v1, v2} : Finset (Fin 13))
        · rw [if_pos hx]; rcases mem_insert.mp hx with rfl | h'
          · exact le_of_eq (card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hv1dj))
          · rw [mem_singleton.mp h']; exact le_of_eq (card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hv2dj))
        · rw [if_neg hx]
          have hle3 : (ctx.S x ∩ ctx.small).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hsm3)
          by_cases hd3 : ctx.d3 x = 3
          · have hnd0 : ctx.need x = 0 := by
              dsimp only [need, d2, base]
              by_cases h3 : x = ctx.s0
              · subst h3; by_cases h2 : ctx.s0 ∈ ctx.bother <;>
                  simp only [ctx.hs0_mem, h2, hd3, ne_eq, not_true_eq_false, and_false, ↓reduceIte] <;> omega
              · by_cases h1 : x ∈ ctx.bstar <;> by_cases h2 : x ∈ ctx.bother <;>
                  simp only [h1, h2, h3, hd3, ne_eq, not_false_eq_true, and_true, ↓reduceIte] <;> omega
            have : (ctx.S x).card = 0 := by rw [opt.hS_card x, hnd0]
            have : (ctx.S x ∩ ctx.small).card ≤ (ctx.S x).card := card_le_card inter_subset_left; omega
          · by_cases hd2 : ctx.d3 x = 2
            · have hnd2 : ctx.need x ≤ 2 := by
                dsimp only [need, d2, base]
                by_cases h3 : x = ctx.s0
                · subst h3; by_cases h2 : ctx.s0 ∈ ctx.bother <;>
                    simp only [ctx.hs0_mem, h2, hd2, ne_eq, not_true_eq_false, and_false, ↓reduceIte] <;> omega
                · by_cases h1 : x ∈ ctx.bstar <;> by_cases h2 : x ∈ ctx.bother <;>
                    simp only [h1, h2, h3, hd2, ne_eq, not_false_eq_true, and_true, ↓reduceIte] <;> omega
              have : (ctx.S x ∩ ctx.small).card ≤ (ctx.S x).card := card_le_card inter_subset_left
              rw [opt.hS_card x] at this; omega
            · have := ctx.hdeg x; change ctx.d3 x ≤ 3 at this; omega
      have hsum_ub : ∑ s ∈ ctx.small, ctx.load s ≤ 2 * (7 - ((3 - ctx.d3 v1) + (3 - ctx.d3 v2))) := by
        rw [hsum_sm_eq]
        have h1 : ∑ x : Fin 13, (ctx.S x ∩ ctx.small).card ≤ ∑ x ∈ Finset.univ \ ({v1, v2} : Finset (Fin 13)), 2 * (3 - ctx.d3 x) := by
          calc ∑ x : Fin 13, (ctx.S x ∩ ctx.small).card
              ≤ ∑ x : Fin 13, (if x ∈ ({v1, v2} : Finset (Fin 13)) then 0 else 2 * (3 - ctx.d3 x)) := sum_le_sum fun x _ => hpt x
            _ = ∑ x ∈ Finset.univ \ ({v1, v2} : Finset (Fin 13)), 2 * (3 - ctx.d3 x) := by
                rw [← sum_filter_not_add_sum_filter Finset.univ (fun x => x ∈ ({v1, v2} : Finset (Fin 13)))]
                have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 13 => x ∈ ({v1, v2} : Finset (Fin 13))),
                    (if x ∈ ({v1, v2} : Finset (Fin 13)) then 0 else 2 * (3 - ctx.d3 x)) = 0 :=
                  sum_eq_zero fun x hx => if_pos (mem_filter.mp hx).2
                rw [hz, add_zero]
                have heq : Finset.univ.filter (fun x : Fin 13 => x ∉ ({v1, v2} : Finset (Fin 13))) = Finset.univ \ ({v1, v2} : Finset (Fin 13)) := by
                  ext x; simp
                rw [heq]; exact sum_congr rfl fun x hx => if_neg (mem_sdiff.mp hx).2
        rw [← mul_sum] at h1
        have h2 := sum_sdiff (subset_univ ({v1, v2} : Finset (Fin 13))) (f := fun x => 3 - ctx.d3 x)
        rw [sum_pair hv12, ctx.hsum_def_n8 hn8] at h2; omega
      omega
  · -- b = 2: load c = 3, all 3 vertices of A c have v ∉ bstarNoS0 and |S v ∩ small| ≤ 1!
    have hb2 : b = 2 := by omega
    subst hb2
    by_contra hgt; push Not at hgt
    change 2 < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ 2).card at hgt
    have hload_c3 : ctx.load c = 3 := by
      have hle := card_filter_le (ctx.A c) (fun v => ctx.score idx v ≤ 2)
      change _ ≤ ctx.load c at hle; omega
    have hF2_eq : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 2) = ctx.A c :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load c ≤ _; omega)
    have hAc_props : ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 ∧ (ctx.S v ∩ ctx.small).card ≤ 1 := fun v hv => by
      have hvF : v ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 2 := hF2_eq.symm ▸ hv
      have hsc := (mem_filter.mp hvF).2
      have hnb0 : v ∉ ctx.bstarNoS0 := fun h => by have := ctx.hbstarNoS0_score_ge3_of_w6_n8 opt hn8 idx hw6 hv h; omega
      refine ⟨hnb0, ?_⟩
      dsimp only [score, base] at hsc; rw [hw6] at hsc
      have h1 : ¬ (v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun ⟨ha, hb⟩ => hnb0 (mem_erase.mpr ⟨hb, ha⟩)
      rw [if_neg h1] at hsc
      have hsub : (ctx.S v ∩ ctx.small).image ctx.ord.symm ⊆ Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v := fun j hj => by
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_univ _, ctx.hord_big_lt_small hc_big (by rw [Equiv.apply_symm_apply]; exact (mem_inter.mp hs).2),
          by rw [Equiv.apply_symm_apply]; exact (mem_inter.mp hs).1⟩
      have hc := card_le_card hsub; rw [card_image_of_injective _ ctx.ord.symm.injective] at hc
      change _ ≤ ctx.fut idx v at hc; omega
    obtain ⟨R, hcR, hR_L, _, _, hR_cut⟩ := opt.hcut_all c
    have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_big_load_ge2 opt hc_big (by omega) R hcR hR_cut
    have hR_loads : ∀ x ∈ R, (ctx.w x = 6 → 2 ≤ ctx.load x) ∧ (ctx.w x = 7 → 1 ≤ ctx.load x) ∧
        (ctx.w x = 4 → ctx.load x = 4) ∧ (ctx.w x = 3 → ctx.load x = 5) := fun x hx => by
      have hL := hR_L x hx; dsimp only [Lval] at hL
      refine ⟨fun h => by omega, fun h => by omega, fun h => ?_, fun h => ?_⟩
      · have hxbo : x = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x hne with h' | h' <;> change ctx.w x = _ at h' <;> omega
        have := ctx.hload_u4_le4_n8 opt hn8 (hxbo ▸ h); rw [hxbo] at h hL ⊢; omega
      · have := ctx.hload_u3_le5_n8 opt hn8 x h; omega
    by_cases hRsm3 : (R ∩ ctx.small).card = 3
    · have hsm_sub_R : ctx.small ⊆ R := by
        have heq : R ∩ ctx.small = ctx.small := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
      have hsum_sm_ge14 : 14 ≤ ∑ s ∈ ctx.small, ctx.load s := by
        obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < ctx.small.card)
        obtain ⟨s3, hs3⟩ := card_pos.mp (by
          have hsub : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs1 (singleton_subset_iff.mpr hs2)
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair hs12, hsm3] at this; omega : 0 < (ctx.small \ {s1, s2}).card)
        have hs3sm := (mem_sdiff.mp hs3).1
        have h31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
        have h32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
        have hsm_eq : ctx.small = {s1, s2, s3} := by
          refine (eq_of_subset_of_card_le (insert_subset hs1 (insert_subset hs2 (singleton_subset_iff.mpr hs3sm))) ?_).symm
          rw [card_insert_of_notMem (by simp [hs12, h31.symm]), card_pair h32.symm, hsm3]
        rw [hsm_eq, sum_insert (by simp [hs12, h31.symm]), sum_pair h32.symm]
        have h1 := hR_loads s1 (hsm_sub_R hs1); have h2 := hR_loads s2 (hsm_sub_R hs2); have h3 := hR_loads s3 (hsm_sub_R hs3sm)
        rw [hsmall_iff] at hs1 hs2 hs3sm
        have huniq4 : ∀ a b : Fin 6, ctx.w a = 4 → ctx.w b = 4 → a = b := fun a b ha hb => by
          have ha' : a = ctx.c_bo := by by_contra hne; rcases ctx.hw_other a hne with h | h <;> change ctx.w a = _ at h <;> omega
          have hb' : b = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b hne with h | h <;> change ctx.w b = _ at h <;> omega
          exact ha'.trans hb'.symm
        rcases ctx.hw_cases s1 with w1 | w1 | w1 | w1 <;> rcases ctx.hw_cases s2 with w2 | w2 | w2 | w2 <;> rcases ctx.hw_cases s3 with w3 | w3 | w3 | w3
        all_goals try omega
        all_goals try (exact absurd (huniq4 s1 s2 w1 w2) hs12)
        all_goals try (exact absurd (huniq4 s3 s1 w3 w1) h31)
        all_goals try (exact absurd (huniq4 s3 s2 w3 w2) h32)
      have hc_not_sm : c ∉ ctx.small := fun h => disjoint_left.mp ctx.hdisj_sm_big h hc_big
      have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert c ctx.small)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
      rw [sum_insert hc_not_sm] at hs; omega
    have hRsm2 : (R ∩ ctx.small).card ≤ 2 := by
      have := card_le_card (inter_subset_right (s₁ := R) (s₂ := ctx.small)); omega
    by_cases hRsm2_eq : (R ∩ ctx.small).card = 2
    · obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < (R ∩ ctx.small).card)
      have hs1R := (mem_inter.mp hs1).1; have hs1sm := (mem_inter.mp hs1).2
      have hs2R := (mem_inter.mp hs2).1; have hs2sm := (mem_inter.mp hs2).2
      have hc1 : c ≠ s1 := fun h => disjoint_left.mp ctx.hdisj_sm_big hs1sm (h ▸ hc_big)
      have hc2 : c ≠ s2 := fun h => disjoint_left.mp ctx.hdisj_sm_big hs2sm (h ▸ hc_big)
      obtain ⟨s_out, hs_out⟩ := card_pos.mp (by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega : 0 < (ctx.small \ R).card)
      have hsout_sm := (mem_sdiff.mp hs_out).1; have hsout_notR := (mem_sdiff.mp hs_out).2
      have huniq4 : ∀ a b : Fin 6, ctx.w a = 4 → ctx.w b = 4 → a = b := fun a b ha hb => by
        have ha' : a = ctx.c_bo := by by_contra hne; rcases ctx.hw_other a hne with h | h <;> change ctx.w a = _ at h <;> omega
        have hb' : b = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b hne with h | h <;> change ctx.w b = _ at h <;> omega
        exact ha'.trans hb'.symm
      have hex_w3 : ∃ sw ∈ ({s1, s2} : Finset (Fin 6)), ctx.w sw = 3 ∧ ctx.load sw = 5 := by
        rw [hsmall_iff] at hs1sm hs2sm
        rcases ctx.hw_cases s1 with w1 | w1 | w1 | w1
        · exact ⟨s1, by simp, w1, (hR_loads s1 hs1R).2.2.2 w1⟩
        · rcases ctx.hw_cases s2 with w2 | w2 | w2 | w2
          · exact ⟨s2, by simp, w2, (hR_loads s2 hs2R).2.2.2 w2⟩
          · exact absurd (huniq4 s1 s2 w1 w2) hs12
          · omega
          · omega
        · omega
        · omega
      obtain ⟨sw, hsw_in, hsw3, hlsw5⟩ := hex_w3
      have hswR : sw ∈ R := by rcases mem_insert.mp hsw_in with rfl | h'; exact hs1R; exact (mem_singleton.mp h') ▸ hs2R
      have hs12_ge9 : 9 ≤ ctx.load s1 + ctx.load s2 := by
        rw [hsmall_iff] at hs1sm hs2sm
        rcases ctx.hw_cases s1 with w1 | w1 | w1 | w1 <;> rcases ctx.hw_cases s2 with w2 | w2 | w2 | w2
        all_goals try omega
        · have := (hR_loads s1 hs1R).2.2.2 w1; have := (hR_loads s2 hs2R).2.2.2 w2; omega
        · have := (hR_loads s1 hs1R).2.2.2 w1; have := (hR_loads s2 hs2R).2.2.1 w2; omega
        · have := (hR_loads s1 hs1R).2.2.1 w1; have := (hR_loads s2 hs2R).2.2.2 w2; omega
        · exact absurd (huniq4 s1 s2 w1 w2) hs12
      have h3le : ctx.load c + ctx.load s1 + ctx.load s2 ≤ ∑ z ∈ R, ctx.load z := by
        have hsub : ({c, s1, s2} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hs1R (singleton_subset_iff.mpr hs2R))
        have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
        rw [sum_insert (by simp [hc1, hc2]), sum_pair hs12] at hs; omega
      by_cases hcond : R.card ≤ 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)
      · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inl hcond) hRsm2 hR_cut ∅ (by simp)
        simp only [card_empty, add_zero, hRsm2_eq, ↓reduceIte] at hsum_ub; omega
      · push Not at hcond
        have hAsw_sub : ctx.A sw ⊆ ctx.A s_out ∪ ctx.U s_out := fun v hv => by
          rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hswR hsout_notR hsout_sm v (mem_filter.mp hv).2 with hS | hU
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
          · exact mem_union_right _ hU
        have h5_le := (card_le_card hAsw_sub).trans (card_union_le _ _)
        change ctx.load sw ≤ ctx.load s_out + ctx.w s_out at h5_le
        have hRout_le : (∑ z ∈ R, ctx.load z) + ctx.load s_out ≤ ∑ x : Fin 6, ctx.load x := by
          have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert s_out R)) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert hsout_notR] at hs; omega
        by_cases hR3 : R.card ≤ 3
        · have h07 := hcond hR3
          have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          have hall3 : ∀ s ∈ ctx.small, ctx.w s = 3 := fun s hs => by
            have hne : s ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hs; omega
            rw [hsmall_iff] at hs; rcases ctx.hw_other s hne with h | h <;> change ctx.w s = _ at h <;> omega
          have := (hR_loads s1 hs1R).2.2.2 (hall3 s1 hs1sm); have := (hR_loads s2 hs2R).2.2.2 (hall3 s2 hs2sm)
          have := hall3 s_out hsout_sm; omega
        · -- R.card ≥ 4: R has c, s1, s2, plus a big color b1 (load ≥ 1 if w 0 = 7, load ≥ 2 if w 0 ≠ 7)!
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            have hsub : ({c, s1, s2} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hs1R (singleton_subset_iff.mpr hs2R))
            have := card_sdiff_add_card_eq_card hsub
            rw [card_insert_of_notMem (by simp [hc1, hc2]), card_pair hs12] at this; omega : 0 < (R \ {c, s1, s2}).card)
          have hb1R := (mem_sdiff.mp hb1).1
          have hb1_ne1 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have hb1_ne2 : b1 ≠ s1 := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have hb1_ne3 : b1 ≠ s2 := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have hb1_big : b1 ∈ ctx.big := by
            rcases ctx.hsmall_or_big b1 with hsm | hb
            · exfalso; have hsub : ({s1, s2, b1} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
                insert_subset hs1 (insert_subset hs2 (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1R, hsm⟩)))
              have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hs12, hb1_ne2.symm]), card_pair hb1_ne3.symm] at hc; omega
            · exact hb
          have h4le : ctx.load c + ctx.load s1 + ctx.load s2 + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
            have hsub : ({c, s1, s2, b1} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hs1R (insert_subset hs2R (singleton_subset_iff.mpr hb1R)))
            have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [hc1, hc2, hb1_ne1.symm]), sum_insert (by simp [hs12, hb1_ne2.symm]), sum_pair hb1_ne3.symm] at hs; omega
          rw [hbig_iff] at hb1_big; rw [hsmall_iff] at hsout_sm hs1sm hs2sm
          rcases ctx.hw_cases b1 with wb1 | wb1 | wb1 | wb1
          · omega
          · omega
          · have hlb1_2 := (hR_loads b1 hb1R).1 wb1
            rcases ctx.hw_cases s_out with wo | wo | wo | wo
            · omega
            · have hobo : s_out = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s_out hne with h | h <;> change ctx.w s_out = _ at h <;> omega
              have h13 : ctx.w s1 = 3 := by rcases ctx.hw_other s1 (fun h => hsout_notR (hobo ▸ h ▸ hs1R)) with h | h <;> change ctx.w s1 = _ at h <;> omega
              have h23 : ctx.w s2 = 3 := by rcases ctx.hw_other s2 (fun h => hsout_notR (hobo ▸ h ▸ hs2R)) with h | h <;> change ctx.w s2 = _ at h <;> omega
              have := (hR_loads s1 hs1R).2.2.2 h13; have := (hR_loads s2 hs2R).2.2.2 h23; omega
            · omega
            · omega
          · have hb1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h | h <;> change ctx.w b1 = _ at h <;> omega
            have hlb1_1 := (hR_loads b1 hb1R).2.1 wb1
            have h13 : ctx.w s1 = 3 := by rcases ctx.hw_other s1 (fun h => hb1_ne2 (hb1bo.trans h.symm)) with h | h <;> change ctx.w s1 = _ at h <;> omega
            have h23 : ctx.w s2 = 3 := by rcases ctx.hw_other s2 (fun h => hb1_ne3 (hb1bo.trans h.symm)) with h | h <;> change ctx.w s2 = _ at h <;> omega
            have ho3 : ctx.w s_out = 3 := by rcases ctx.hw_other s_out (fun h => hsout_notR (by rw [h, ← hb1bo]; exact hb1R)) with h | h <;> change ctx.w s_out = _ at h <;> omega
            have := (hR_loads s1 hs1R).2.2.2 h13; have := (hR_loads s2 hs2R).2.2.2 h23; omega
    by_cases hRsm1 : (R ∩ ctx.small).card = 1
    · obtain ⟨s_in, hs_in⟩ := card_pos.mp (by omega : 0 < (R ∩ ctx.small).card)
      have hsin_R := (mem_inter.mp hs_in).1; have hsin_sm := (mem_inter.mp hs_in).2
      have hne_csin : c ≠ s_in := fun h => disjoint_left.mp ctx.hdisj_sm_big hsin_sm (h ▸ hc_big)
      have hsm_out2 : (ctx.small \ R).card = 2 := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
      have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
      have hlsin_ge4 : 4 ≤ ctx.load s_in := by
        rw [hsmall_iff] at hsin_sm; rcases ctx.hw_cases s_in with h | h | h | h
        · have := (hR_loads s_in hsin_R).2.2.2 h; omega
        · have := (hR_loads s_in hsin_R).2.2.1 h; omega
        · omega
        · omega
      by_cases hR2eq : R.card = 2
      · rw [hsmall_iff] at hsin_sm
        rcases ctx.hw_cases s_in with h | h | h | h
        · have hlsin5 := (hR_loads s_in hsin_R).2.2.2 h
          have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inr (le_of_eq hR2eq)) hRsm2 hR_cut ∅ (by simp)
          simp only [card_empty, add_zero, show ¬ ((R ∩ ctx.small).card = 2) by omega, ↓reduceIte] at hsum_ub
          have h2le : ctx.load c + ctx.load s_in ≤ ∑ z ∈ R, ctx.load z := by
            rw [← sum_pair hne_csin]
            exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hsin_R)) fun _ _ _ => Nat.zero_le _
          omega
        · have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
            have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h' | h' <;> change ctx.w 0 = _ at h' <;> omega
            have hsbo : s_in = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s_in hne with h' | h' <;> change ctx.w s_in = _ at h' <;> omega
            rw [h0bo, ← hsbo] at h7; omega
          have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inr (le_of_eq hR2eq)) hRsm2 hR_cut (ctx.A c)
            (fun v hv => ⟨⟨hR2eq, Or.inl hw0_ne7⟩, ctx.hforbid_of_big_mem_S opt (mem_filter.mp hv).2 hc_big,
              c, mem_inter.mpr ⟨(mem_filter.mp hv).2, hcR⟩, ctx.hnot_forced_of_big hc_big v⟩)
          rw [if_neg (by omega)] at hsum_ub
          have h2le : ctx.load c + ctx.load s_in ≤ ∑ z ∈ R, ctx.load z := by
            rw [← sum_pair hne_csin]
            exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hsin_R)) fun _ _ _ => Nat.zero_le _
          change _ + ctx.load c ≤ _ at hsum_ub; omega
        · omega
        · omega
      by_cases hR3ok : R.card = 3 ∧ (ctx.w 0 = 7 → (0 : Fin 6) ∈ R)
      · have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inl ⟨le_of_eq hR3ok.1, hR3ok.2⟩) hRsm2 hR_cut ∅ (by simp)
        simp only [card_empty, add_zero, show ¬ ((R ∩ ctx.small).card = 2) by omega, ↓reduceIte] at hsum_ub
        obtain ⟨b1, hb1⟩ := card_pos.mp (by
          have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair hne_csin, hR3ok.1] at this; omega : 0 < (R \ {c, s_in}).card)
        have hb1R := (mem_sdiff.mp hb1).1
        have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
        have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
        have hb1_big : b1 ∈ ctx.big := by
          rcases ctx.hsmall_or_big b1 with hsm | hb
          · exfalso; have hsub : ({s_in, b1} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
              insert_subset hs_in (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1R, hsm⟩))
            have hc := card_le_card hsub; rw [card_pair h12.symm] at hc; omega
          · exact hb
        have hlb1_1 : 1 ≤ ctx.load b1 := by
          rw [hbig_iff] at hb1_big; rcases ctx.hw_cases b1 with h | h | h | h
          · omega
          · omega
          · have := (hR_loads b1 hb1R).1 h; omega
          · exact (hR_loads b1 hb1R).2.1 h
        have h3le : ctx.load c + ctx.load s_in + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
          have hsub : ({c, s_in, b1} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hsin_R (singleton_subset_iff.mpr hb1R))
          have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hne_csin, h11.symm]), sum_pair h12.symm] at hs; omega
        omega
      · -- Remaining: (R.card = 3 ∧ w 0 = 7 ∧ 0 ∉ R) or R.card ≥ 4.
        -- Disjoint subsets A c ∩ (A s_a ∪ A s_b) (≥ 2) and A s_in ∩ (A s_a ∪ A s_b) (≥ load s_in - 1) inside A s_a ∪ A s_b!
        have hAc_miss_le1 : (ctx.A c \ (ctx.A s_a ∪ ctx.A s_b)).card ≤ 1 := by
          have hsub : ctx.A c \ (ctx.A s_a ∪ ctx.A s_b) ⊆ ctx.U s_a ∩ ctx.U s_b := fun v hv => by
            have hvAc := (mem_sdiff.mp hv).1; have hnm := (mem_sdiff.mp hv).2; rw [mem_union, not_or] at hnm
            exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v (mem_filter.mp hvAc).2).resolve_left (fun h => hnm.1 (mem_filter.mpr ⟨mem_univ _, h⟩)),
              (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v (mem_filter.mp hvAc).2).resolve_left (fun h => hnm.2 (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
          exact (card_le_card hsub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab)
        have hAsin_miss_le1 : (ctx.A s_in \ (ctx.A s_a ∪ ctx.A s_b)).card ≤ 1 := by
          have hsub : ctx.A s_in \ (ctx.A s_a ∪ ctx.A s_b) ⊆ ctx.U s_a ∩ ctx.U s_b := fun v hv => by
            have hvA := (mem_sdiff.mp hv).1; have hnm := (mem_sdiff.mp hv).2; rw [mem_union, not_or] at hnm
            exact mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hsin_R hsa_notR hsa_sm v (mem_filter.mp hvA).2).resolve_left (fun h => hnm.1 (mem_filter.mpr ⟨mem_univ _, h⟩)),
              (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hsin_R hsb_notR hsb_sm v (mem_filter.mp hvA).2).resolve_left (fun h => hnm.2 (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
          exact (card_le_card hsub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab)
        have hdj_ab : Disjoint (ctx.A c ∩ (ctx.A s_a ∪ ctx.A s_b)) (ctx.A s_in ∩ (ctx.A s_a ∪ ctx.A s_b)) := disjoint_left.mpr fun v h1 h2 => by
          have hvAc := (mem_inter.mp h1).1; have hvab := (mem_inter.mp h1).2; have hvsin := (mem_inter.mp h2).1
          have hle1 := (hAc_props v hvAc).2
          have hsinS : s_in ∈ ctx.S v := (mem_filter.mp hvsin).2
          rcases mem_union.mp hvab with ha | hb
          · have hsub : ({s_in, s_a} : Finset (Fin 6)) ⊆ ctx.S v ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hsinS, hsin_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ha).2, hsa_sm⟩))
            have hc := card_le_card hsub; rw [card_pair (fun e => hsa_notR (by rw [← e]; exact hsin_R))] at hc; omega
          · have hsub : ({s_in, s_b} : Finset (Fin 6)) ⊆ ctx.S v ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hsinS, hsin_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hb).2, hsb_sm⟩))
            have hc := card_le_card hsub; rw [card_pair (fun e => hsb_notR (by rw [← e]; exact hsin_R))] at hc; omega
        have hab_ge : 2 + (ctx.load s_in - 1) ≤ ctx.load s_a + ctx.load s_b := by
          have h1 := card_sdiff_add_card_inter (ctx.A c) (ctx.A s_a ∪ ctx.A s_b)
          have h2 := card_sdiff_add_card_inter (ctx.A s_in) (ctx.A s_a ∪ ctx.A s_b)
          have h3 : (ctx.A c ∩ (ctx.A s_a ∪ ctx.A s_b)).card + (ctx.A s_in ∩ (ctx.A s_a ∪ ctx.A s_b)).card ≤ (ctx.A s_a ∪ ctx.A s_b).card := by
            rw [← card_union_of_disjoint hdj_ab]; exact card_le_card (union_subset inter_subset_right inter_subset_right)
          have h4 := card_union_le (ctx.A s_a) (ctx.A s_b)
          change _ + _ = ctx.load c at h1; change _ + _ = ctx.load s_in at h2
          change _ ≤ ctx.load s_a + ctx.load s_b at h4; omega
        have hRab_le : (∑ z ∈ R, ctx.load z) + ctx.load s_a + ctx.load s_b ≤ ∑ x : Fin 6, ctx.load x := by
          have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (insert s_a (insert s_b R))) (f := ctx.load) fun _ _ _ => Nat.zero_le _
          rw [sum_insert (by simp [hsab, hsa_notR]), sum_insert hsb_notR] at hs; omega
        have hbig_of_sdiff : ∀ b ∈ R \ {c, s_in}, b ∈ ctx.big := fun b hb => by
          rcases ctx.hsmall_or_big b with hsm | hbb
          · exfalso; have hsub : ({s_in, b} : Finset (Fin 6)) ⊆ R ∩ ctx.small :=
              insert_subset hs_in (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp hb).1, hsm⟩))
            have hne : b ≠ s_in := fun h => (mem_sdiff.mp hb).2 (by simp [h])
            have hc := card_le_card hsub; rw [card_pair hne.symm] at hc; omega
          · exact hbb
        by_cases hR3 : R.card = 3
        · have h07 : ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R := by by_contra h; exact hR3ok ⟨hR3, fun h7 => by tauto⟩
          have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          have hsin3 : ctx.w s_in = 3 := by
            rw [hsmall_iff] at hsin_sm; rcases ctx.hw_other s_in (fun h => by rw [h, ← h0bo] at hsin_sm; omega) with h | h <;> change ctx.w s_in = _ at h <;> omega
          have hlsin5 := (hR_loads s_in hsin_R).2.2.2 hsin3
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
            have := card_sdiff_add_card_eq_card hsub; rw [card_pair hne_csin, hR3] at this; omega : 0 < (R \ {c, s_in}).card)
          have hb1R := (mem_sdiff.mp hb1).1; have hb1_big := hbig_of_sdiff b1 hb1
          have hb1_w6 : ctx.w b1 = 6 := by rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun h => h07.2 (h0bo ▸ h ▸ hb1R)) with h | h <;> change ctx.w b1 = _ at h <;> omega
          have hlb1_2 := (hR_loads b1 hb1R).1 hb1_w6
          have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h3le : ctx.load c + ctx.load s_in + ctx.load b1 ≤ ∑ z ∈ R, ctx.load z := by
            have hsub : ({c, s_in, b1} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hsin_R (singleton_subset_iff.mpr hb1R))
            have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [hne_csin, h11.symm]), sum_pair h12.symm] at hs; omega
          omega
        · -- R.card ≥ 4: R has c, s_in, b1, b2!
          have hRb2 : 2 ≤ (R \ {c, s_in}).card := by
            have hsub : ({c, s_in} : Finset (Fin 6)) ⊆ R := insert_subset hcR (singleton_subset_iff.mpr hsin_R)
            have := card_sdiff_add_card_eq_card hsub; rw [card_pair hne_csin] at this; omega
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (R \ {c, s_in}).card)
          have hb1R := (mem_sdiff.mp hb1).1; have hb2R := (mem_sdiff.mp hb2).1
          have hb1_big := hbig_of_sdiff b1 hb1; have hb2_big := hbig_of_sdiff b2 hb2
          have h11 : b1 ≠ c := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h12 : b1 ≠ s_in := fun h => (mem_sdiff.mp hb1).2 (by simp [h])
          have h21 : b2 ≠ c := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
          have h22 : b2 ≠ s_in := fun h => (mem_sdiff.mp hb2).2 (by simp [h])
          have h4le : ctx.load c + ctx.load s_in + ctx.load b1 + ctx.load b2 ≤ ∑ z ∈ R, ctx.load z := by
            have hsub : ({c, s_in, b1, b2} : Finset (Fin 6)) ⊆ R := insert_subset hcR (insert_subset hsin_R (insert_subset hb1R (singleton_subset_iff.mpr hb2R)))
            have hs := sum_le_sum_of_subset_of_nonneg hsub (f := ctx.load) fun _ _ _ => Nat.zero_le _
            rw [sum_insert (by simp [hne_csin, h11.symm, h21.symm]), sum_insert (by simp [h12.symm, h22.symm]), sum_pair hb12] at hs; omega
          have hlb12 : 3 ≤ ctx.load b1 + ctx.load b2 := by
            rw [hbig_iff] at hb1_big hb2_big
            by_cases h1 : ctx.w b1 = 7
            · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h | h <;> change ctx.w b1 = _ at h <;> omega
              have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun h => hb12 (h1bo.trans h.symm)) with h | h <;> change ctx.w b2 = _ at h <;> omega
              have := (hR_loads b1 hb1R).2.1 h1; have := (hR_loads b2 hb2R).1 h26; omega
            · have h16 : ctx.w b1 = 6 := by rcases ctx.hw_cases b1 with h | h | h | h <;> omega
              have := (hR_loads b1 hb1R).1 h16
              rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
              · omega
              · omega
              · have := (hR_loads b2 hb2R).1 h2; omega
              · have := (hR_loads b2 hb2R).2.1 h2; omega
          omega
    · -- (R ∩ small).card = 0 => R ⊆ big!
      have hRsm0 : (R ∩ ctx.small).card = 0 := by omega
      have hR_big : ∀ x ∈ R, x ∈ ctx.big := fun x hx =>
        (ctx.hsmall_or_big x).resolve_left (fun hsm => by have : 0 < (R ∩ ctx.small).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hsm⟩⟩; omega)
      have hsm_notR : ∀ s ∈ ctx.small, s ∉ R := fun s hs hR => disjoint_left.mp ctx.hdisj_sm_big hs (hR_big s hR)
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < ctx.small.card)
      obtain ⟨s3, hs3⟩ := card_pos.mp (by
        have hsub : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs1 (singleton_subset_iff.mpr hs2)
        have := card_sdiff_add_card_eq_card hsub; rw [card_pair hs12, hsm3] at this; omega : 0 < (ctx.small \ {s1, s2}).card)
      have hs3sm := (mem_sdiff.mp hs3).1
      have h31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
      have h32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
      have hsm_eq : ctx.small = {s1, s2, s3} := by
        refine (eq_of_subset_of_card_le (insert_subset hs1 (insert_subset hs2 (singleton_subset_iff.mpr hs3sm))) ?_).symm
        rw [card_insert_of_notMem (by simp [hs12, h31.symm]), card_pair h32.symm, hsm3]
      let U2 : Finset (Fin 13) := (ctx.U s1 ∩ ctx.U s2) ∪ (ctx.U s1 ∩ ctx.U s3) ∪ (ctx.U s2 ∩ ctx.U s3)
      have hU2_le3 : U2.card ≤ 3 :=
        (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add (ctx.hsmall_lin hs1 hs2 hs12) (ctx.hsmall_lin hs1 hs3sm h31.symm))) (ctx.hsmall_lin hs2 hs3sm h32.symm))
      have hAc_sub_U2 : ctx.A c ⊆ U2 := fun v hv => by
        have hle1 := (hAc_props v hv).2; have hvSc := (mem_filter.mp hv).2
        have h1 := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (hsm_notR s1 hs1) hs1 v hvSc
        have h2 := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (hsm_notR s2 hs2) hs2 v hvSc
        have h3 := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (hsm_notR s3 hs3sm) hs3sm v hvSc
        rcases h1 with h1S | h1U <;> rcases h2 with h2S | h2U <;> rcases h3 with h3S | h3U
        · exfalso; have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1S, hs1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2S, hs2⟩))); rw [card_pair hs12] at hc; omega
        · exfalso; have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1S, hs1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2S, hs2⟩))); rw [card_pair hs12] at hc; omega
        · exfalso; have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1S, hs1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h3S, hs3sm⟩))); rw [card_pair h31.symm] at hc; omega
        · exact mem_union_right _ (mem_inter.mpr ⟨h2U, h3U⟩)
        · exfalso; have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h2S, hs2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h3S, hs3sm⟩))); rw [card_pair h32.symm] at hc; omega
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h1U, h3U⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1U, h2U⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1U, h2U⟩))
      have hAc_eq_U2 : ctx.A c = U2 := eq_of_subset_of_card_le hAc_sub_U2 (by change _ ≤ ctx.load c; omega)
      -- Every v ∈ A c has uCnt v = 2 (from two small colors), need v = 2, S v = {c, s_i}, so b ∉ S v and b ∉ forbid v (for w b = 6)!
      have hAc_exact : ∀ v ∈ ctx.A c, (∃ s ∈ ctx.small, ctx.S v = {c, s}) ∧
          (∀ b ∈ ctx.big, b ≠ c → b ∉ ctx.S v) ∧ (∀ b ∈ ctx.big, ctx.w b = 6 → b ∉ ctx.forbid v) := fun v hv => by
        have hvSc := (mem_filter.mp hv).2; have hnb0 := (hAc_props v hv).1
        have hpos := ctx.hneed_pos_of_mem_S opt hvSc
        have hvU2 : v ∈ U2 := hAc_eq_U2 ▸ hv
        have hex_pair : ∃ sa sb : Fin 6, sa ∈ ctx.small ∧ sb ∈ ctx.small ∧ sa ≠ sb ∧ v ∈ ctx.U sa ∧ v ∈ ctx.U sb := by
          rcases mem_union.mp hvU2 with h12 | h23
          · rcases mem_union.mp h12 with h1 | h2
            · exact ⟨s1, s2, hs1, hs2, hs12, (mem_inter.mp h1).1, (mem_inter.mp h1).2⟩
            · exact ⟨s1, s3, hs1, hs3sm, h31.symm, (mem_inter.mp h2).1, (mem_inter.mp h2).2⟩
          · exact ⟨s2, s3, hs2, hs3sm, h32.symm, (mem_inter.mp h23).1, (mem_inter.mp h23).2⟩
        obtain ⟨sa, sb, hsa, hsb, hsab, hvUa, hvUb⟩ := hex_pair
        have hu_ge2 : 2 ≤ ctx.uCnt v := by
          have hc := card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ sa, hvUa⟩ : sa ∈ ctx.forbid0 v)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ sb, hvUb⟩ : sb ∈ ctx.forbid0 v)))
          rw [card_pair hsab] at hc; exact hc
        have hu_eq := ctx.hd3_eq_uCnt v; have hd2 := ctx.hd3_le2_of_need_pos hpos
        have hnbs : v ∉ ctx.bstar := fun h => by rw [if_pos h] at hu_eq; omega
        have hu2 : ctx.uCnt v = 2 := by rw [if_neg hnbs] at hu_eq; omega
        have hd2eq : ctx.d3 v = 2 := by rw [if_neg hnbs] at hu_eq; omega
        have hf0_eq : ctx.forbid0 v = {sa, sb} :=
          (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mem_univ sa, hvUa⟩ : sa ∈ ctx.forbid0 v)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ sb, hvUb⟩ : sb ∈ ctx.forbid0 v)))
            (by rw [card_pair hsab]; change ctx.uCnt v ≤ 2; omega)).symm
        obtain ⟨sc, hsc⟩ := card_pos.mp (by
          have hsub : ({sa, sb} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hsa (singleton_subset_iff.mpr hsb)
          have := card_sdiff_add_card_eq_card hsub; rw [card_pair hsab, hsm3] at this; omega : 0 < (ctx.small \ {sa, sb}).card)
        have hsc_sm := (mem_sdiff.mp hsc).1
        have hsc_nU : v ∉ ctx.U sc := fun h => by
          have hm : sc ∈ ctx.forbid0 v := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hf0_eq] at hm; exact (mem_sdiff.mp hsc).2 hm
        have hsc_S : sc ∈ ctx.S v := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (hsm_notR sc hsc_sm) hsc_sm v hvSc).resolve_right hsc_nU
        have hne_csc : c ≠ sc := fun h => disjoint_left.mp ctx.hdisj_sm_big hsc_sm (h ▸ hc_big)
        have hnd2 : ctx.need v = 2 := by
          have hge2 : 2 ≤ ctx.need v := by
            rw [← opt.hS_card v]
            have hc := card_le_card (insert_subset hvSc (singleton_subset_iff.mpr hsc_S)); rw [card_pair hne_csc] at hc; exact hc
          dsimp only [need, d2, base] at hge2 ⊢; by_cases hbo : v ∈ ctx.bother <;>
            simp only [hnbs, hbo, hd2eq, false_and, ↓reduceIte] at hge2 ⊢ <;> omega
        have hSv_eq : ctx.S v = {c, sc} :=
          (eq_of_subset_of_card_le (insert_subset hvSc (singleton_subset_iff.mpr hsc_S)) (by rw [card_pair hne_csc, opt.hS_card v, hnd2])).symm
        refine ⟨⟨sc, hsc_sm, hSv_eq⟩, fun b hbb hbc hS => ?_, fun b hbb hwb6 hf => ?_⟩
        · rw [hSv_eq] at hS; rcases mem_insert.mp hS with rfl | h'
          · exact hbc rfl
          · exact disjoint_left.mp ctx.hdisj_sm_big hsc_sm (mem_singleton.mp h' ▸ hbb)
        · rw [ctx.hforbid_of_big_mem_S opt hvSc hc_big] at hf; dsimp only [forbid1] at hf
          have hnot0 : b ∉ ctx.forbid0 v := by
            rw [hf0_eq]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => disjoint_left.mp ctx.hdisj_sm_big hsa (h ▸ hbb), fun h => disjoint_left.mp ctx.hdisj_sm_big hsb (h ▸ hbb)⟩
          split_ifs at hf with h0
          · rcases mem_insert.mp hf with rfl | hf0
            · omega
            · exact hnot0 hf0
          · exact hnot0 hf
      by_cases hR2ok : R.card = 2 ∧ (ctx.w 0 ≠ 7 ∨ (0 : Fin 6) ∈ R)
      · obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2ok.1]; omega : 0 < (R.erase c).card)
        have hxne := (mem_erase.mp hx).1; have hxR := (mem_erase.mp hx).2; have hxb := hR_big x hxR
        have hsum_ub := ctx.hsum_R_load_le_n8_gen opt hn8 R (Or.inr (le_of_eq hR2ok.1)) hRsm2 hR_cut (ctx.A c ∪ ctx.A x) (fun v hv => by
          rcases mem_union.mp hv with h1 | h2
          · exact ⟨hR2ok, ctx.hforbid_of_big_mem_S opt (mem_filter.mp h1).2 hc_big,
              c, mem_inter.mpr ⟨(mem_filter.mp h1).2, hcR⟩, ctx.hnot_forced_of_big hc_big v⟩
          · exact ⟨hR2ok, ctx.hforbid_of_big_mem_S opt (mem_filter.mp h2).2 hxb,
              x, mem_inter.mpr ⟨(mem_filter.mp h2).2, hxR⟩, ctx.hnot_forced_of_big hxb v⟩)
        rw [if_neg (by omega)] at hsum_ub
        have h2le : ctx.load c + ctx.load x ≤ ∑ z ∈ R, ctx.load z := by
          rw [← sum_pair hxne.symm]
          exact sum_le_sum_of_subset_of_nonneg (insert_subset hcR (singleton_subset_iff.mpr hxR)) fun _ _ _ => Nat.zero_le _
        have hdj : Disjoint (ctx.A c) (ctx.A x) := disjoint_left.mpr fun v hv1 hv2 =>
          (hAc_exact v hv1).2.1 x hxb hxne (mem_filter.mp hv2).2
        rw [card_union_of_disjoint hdj] at hsum_ub
        have hlx1 : 1 ≤ ctx.load x := by
          rw [hbig_iff] at hxb; rcases ctx.hw_cases x with h | h | h | h
          · omega
          · omega
          · have := (hR_loads x hxR).1 h; omega
          · exact (hR_loads x hxR).2.1 h
        change _ + (ctx.load c + ctx.load x) ≤ _ at hsum_ub; omega
      · -- Either R.card = 3 OR (R.card = 2 ∧ w 0 = 7 ∧ 0 ∉ R): in BOTH cases ∃ b1 ∈ R.erase c with w b1 = 6!
        have hex_b1 : ∃ b1 ∈ R.erase c, ctx.w b1 = 6 := by
          by_cases hR2eq : R.card = 2
          · have h07 : ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R := by by_contra h; exact hR2ok ⟨hR2eq, by tauto⟩
            have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
            obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2eq]; omega : 0 < (R.erase c).card)
            have hb1b := hR_big b1 (mem_erase.mp hb1).2; rw [hbig_iff] at hb1b
            have hb1_w6 : ctx.w b1 = 6 := by rcases ctx.hw_other b1 (fun h => h07.2 (h0bo ▸ h ▸ (mem_erase.mp hb1).2)) with h | h <;> change ctx.w b1 = _ at h <;> omega
            exact ⟨b1, hb1, hb1_w6⟩
          · obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by rw [card_erase_of_mem hcR]; omega : 1 < (R.erase c).card)
            have hx1b := hR_big x1 (mem_erase.mp hx1).2; have hx2b := hR_big x2 (mem_erase.mp hx2).2
            rw [hbig_iff] at hx1b hx2b
            by_cases h1 : ctx.w x1 = 6
            · exact ⟨x1, hx1, h1⟩
            · have h17 : ctx.w x1 = 7 := by rcases ctx.hw_cases x1 with h | h | h | h <;> omega
              have h1bo : x1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x1 hne with h | h <;> change ctx.w x1 = _ at h <;> omega
              have h26 : ctx.w x2 = 6 := by rcases ctx.hw_other x2 (fun h => hx12 (h1bo.trans h.symm)) with h | h <;> change ctx.w x2 = _ at h <;> omega
              exact ⟨x2, hx2, h26⟩
        obtain ⟨b1, hb1e, hb1_w6⟩ := hex_b1
        have hb1_ne := (mem_erase.mp hb1e).1; have hb1R := (mem_erase.mp hb1e).2; have hb1_big := hR_big b1 hb1R
        have hlb1_ge2 := (hR_loads b1 hb1R).1 hb1_w6
        have hlb1_le3 := ctx.hload_u6_le3_n8 opt hn8 b1 hb1_w6
        have hdj_cb1 : Disjoint (ctx.A c) (ctx.A b1) := disjoint_left.mpr fun v hv1 hv2 =>
          (hAc_exact v hv1).2.1 b1 hb1_big hb1_ne (mem_filter.mp hv2).2
        have hb1_sm_ge2 : ∀ x ∈ ctx.A b1, 2 ≤ (ctx.S x ∩ ctx.small).card := fun x hx => by
          have hx_notU2 : x ∉ U2 := fun h => disjoint_left.mp hdj_cb1 (hAc_eq_U2.symm ▸ h) hx
          have hxSb1 := (mem_filter.mp hx).2
          have h1 := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hb1R (hsm_notR s1 hs1) hs1 x hxSb1
          have h2 := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hb1R (hsm_notR s2 hs2) hs2 x hxSb1
          have h3 := ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hb1R (hsm_notR s3 hs3sm) hs3sm x hxSb1
          rcases h1 with h1S | h1U <;> rcases h2 with h2S | h2U <;> rcases h3 with h3S | h3U
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1S, hs1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2S, hs2⟩))); rw [card_pair hs12] at hc; exact hc
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1S, hs1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2S, hs2⟩))); rw [card_pair hs12] at hc; exact hc
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1S, hs1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h3S, hs3sm⟩))); rw [card_pair h31.symm] at hc; exact hc
          · exact absurd (mem_union_right _ (mem_inter.mpr ⟨h2U, h3U⟩)) hx_notU2
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h2S, hs2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h3S, hs3sm⟩))); rw [card_pair h32.symm] at hc; exact hc
          · exact absurd (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h1U, h3U⟩))) hx_notU2
          · exact absurd (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1U, h2U⟩))) hx_notU2
          · exact absurd (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1U, h2U⟩))) hx_notU2
        by_cases hlb1_2 : ctx.load b1 = 2
        · -- Apply move1_big_E4_E5 (c -> b1): low2Cnt c = 3 ≤ low2Cnt b1 + 1 = 1!
          obtain ⟨v0, hv0⟩ := card_pos.mp (by change 0 < ctx.load c; omega : 0 < (ctx.A c).card)
          have hv0_ex := hAc_exact v0 hv0
          obtain ⟨sv0, hsv0_sm, hSv0_eq⟩ := hv0_ex.1
          have hv0_not_bad : ¬ ((v0 ∈ ctx.bstarNoS0 ∧ ctx.need v0 ≤ 2) ∨ Disjoint (ctx.S v0) ctx.small) := by
            rw [not_or]; refine ⟨fun h => (hAc_props v0 hv0).1 h.1, fun hdj => disjoint_left.mp hdj (hSv0_eq.symm ▸ by simp) hsv0_sm⟩
          have hE5 := (move1_big_E4_E5 ctx.w ctx.small ctx.big ctx.hdisj_sm_big ctx.forbid ctx.forced ctx.need ctx.bstarNoS0 ctx.S
            ⟨opt.hS_card, opt.hS_forced, opt.hS_disj⟩ opt.hminE4 opt.hminE5
            v0 c b1 hc_big hb1_big (by change ctx.load b1 + ctx.w b1 + 1 = ctx.load c + ctx.w c; omega)
            (mem_filter.mp hv0).2 (ctx.hnot_forced_of_big hc_big v0) (hv0_ex.2.1 b1 hb1_big hb1_ne) (hv0_ex.2.2 b1 hb1_big hb1_w6)).2
            hv0_not_bad (hAc_props v0 hv0).2
          have hc3 : 3 ≤ (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card := by
            have hsub : ctx.A c ⊆ Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1 := fun x hx =>
              mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2, (hAc_props x hx).2⟩
            have hc := card_le_card hsub; change ctx.load c ≤ _ at hc; omega
          have hb0 : (Finset.univ.filter fun x : Fin 13 => b1 ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card = 0 :=
            card_eq_zero.mpr (by ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]; intro hS hle; have := hb1_sm_ge2 x (mem_filter.mpr ⟨mem_univ _, hS⟩); omega)
          omega
        · -- load b1 = 3: every x ∈ A b1 has need x ≥ 3 => d3 x ≤ 1 => ∑_{A c ∪ A b1} (3 - d3) ≥ 3*1 + 3*2 = 9 > 7!
          have hlb1_3 : ctx.load b1 = 3 := by omega
          have hsum_Ac : 3 ≤ ∑ v ∈ ctx.A c, (3 - ctx.d3 v) := by
            calc 3 = ∑ _v ∈ ctx.A c, 1 := by rw [sum_const, smul_eq_mul, mul_one]; change 3 = ctx.load c; omega
              _ ≤ ∑ v ∈ ctx.A c, (3 - ctx.d3 v) := sum_le_sum fun v hv => by
                  have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2); omega
          have hsum_Ab1 : 6 ≤ ∑ x ∈ ctx.A b1, (3 - ctx.d3 x) := by
            calc 6 = ∑ _x ∈ ctx.A b1, 2 := by rw [sum_const, smul_eq_mul]; change 6 = ctx.load b1 * 2; omega
              _ ≤ ∑ x ∈ ctx.A b1, (3 - ctx.d3 x) := sum_le_sum fun x hx => by
                  have hsm2 := hb1_sm_ge2 x hx
                  have hb1_not_sm : b1 ∉ ctx.S x ∩ ctx.small := fun h => disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h).2 hb1_big
                  have hnd3 : 3 ≤ ctx.need x := by
                    rw [← opt.hS_card x]
                    have hsub : insert b1 (ctx.S x ∩ ctx.small) ⊆ ctx.S x := insert_subset (mem_filter.mp hx).2 inter_subset_left
                    have hc := card_le_card hsub; rw [card_insert_of_notMem hb1_not_sm] at hc; omega
                  have := ctx.hd3_le1_of_need_ge3 hnd3; omega
          have hs := (sum_le_sum_of_subset_of_nonneg (subset_univ (ctx.A c ∪ ctx.A b1)) (f := fun v => 3 - ctx.d3 v) fun _ _ _ => Nat.zero_le _).trans (le_of_eq (ctx.hsum_def_n8 hn8))
          rw [sum_union hdj_cb1] at hs; omega

/-- Complete staircase closure for `n3 = 8` (`|L_3| = 10`). -/
lemma hstair_n8 (ctx : H4Ctx) (opt : H4Opt ctx) (hn8 : ctx.n3 = 8)
    (idx : Fin 6) (b : ℕ) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  rcases ctx.hw_cases (ctx.ord idx) with hw | hw | hw | hw
  · exact ctx.hstair_w3_n8 opt hn8 idx hw b
  · exact ctx.hstair_w4_n8 opt hn8 idx hw b
  · exact ctx.hstair_w6_n8 opt hn8 idx hw b
  · exact ctx.hstair_w7 opt idx hw b

end H4Ctx


end E19H42TwoFoursH4Ctx

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main E19H42TwoFoursH4Ctx in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  classical
  intro L L3 hsize hlin hcov hMcore hcard10 _hLlo _hLhi hW12 hex4 hdeg
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hb3⟩ := hex4
  have hge9 : 9 ≤ (L.filter fun b => 3 ≤ b.card).card := by change 9 ≤ L3.card; omega
  have hle11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11 := by change L3.card ≤ 11; omega
  have hW12' : 12 ≤ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b).card := by
    have heq : (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L.filter fun b => 3 ≤ b.card, v ∈ b) = L3.biUnion id := by
      ext v; simp [L3, mem_biUnion]
    rw [heq]; exact hW12
  obtain ⟨ctx, ⟨opt⟩, hL_eq, hL3_eq⟩ := build_H4Ctx_opt L hsize hlin hcov hge9 hle11 hW12'
    b₁ b₂ hb₁L hb₂L hb12 hb₁4 hb₂4 hb3 hdeg
  have hn8 : ctx.n3 = 8 := by
    have h1 := ctx.hL3_card
    rw [hL3_eq] at h1
    change L3.card = ctx.n3 + 2 at h1
    omega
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
    ctx.s0 ctx.S ctx.ord opt.hS_card (fun v c hc => ctx.hnot_U_of_mem_S opt hc)
    (fun idx b => ctx.hstair_n8 opt hn8 idx b))
