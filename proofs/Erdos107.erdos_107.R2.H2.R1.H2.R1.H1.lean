import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R2.H2.R1.H2.R1.H1` (8-point 4-cap-free signotope pentagon theorem)

Every 8-element rank-3 signotope `o : Fin 8 → Fin 8 → Fin 8 → Bool` with no 4-cap (all `false`)
and no 5-cup (all `true`) contains a 5-element subset with no opposite cup and cap chords.

We convert the signotope packet disjunction into the three monotonicity implications, establish
the 2-triple 4-cap obstruction and the four parameterized 3-triple convex-5-gon forcing lemmas,
and derive a contradiction via a direct kernel-checked term-mode RUP refutation.
-/

namespace ES5Fin8

open Finset

private def IsSignotope (σ : Fin 8 → Fin 8 → Fin 8 → Bool) : Prop :=
  ∀ a b c d : Fin 8, a < b → b < c → c < d →
    (σ a b c = σ a c d → σ a b d = σ a b c) ∧
    (σ a b d = σ b c d → σ a c d = σ a b d) ∧
    (σ a b c = σ b c d → σ a b d = σ a b c)

private def IsConv (σ : Fin 8 → Fin 8 → Fin 8 → Bool) (S : Finset (Fin 8)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    σ a b c = σ a b d ∧ σ a c d = σ b c d

private def NoConv5 (σ : Fin 8 → Fin 8 → Fin 8 → Bool) : Prop :=
  ∀ S : Finset (Fin 8), S.card = 5 → ¬ IsConv σ S

private def NoCap4 (σ : Fin 8 → Fin 8 → Fin 8 → Bool) : Prop :=
  ¬ ∃ D : Finset (Fin 8), D.card = 4 ∧
    ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → σ i j k = false

private structure Ctx where
  σ : Fin 8 → Fin 8 → Fin 8 → Bool
  hmono : IsSignotope σ
  hcap : NoCap4 σ
  hno : NoConv5 σ

private lemma isSignotope_of_packet {σ : Fin 8 → Fin 8 → Fin 8 → Bool}
    (hp : ∀ a b c d : Fin 8, a < b → b < c → c < d →
      (σ a b c = σ a b d ∧ σ a b d = σ a c d) ∨
      (σ a b c = σ a b d ∧ σ a c d = σ b c d) ∨
      (σ a b d = σ a c d ∧ σ a c d = σ b c d)) : IsSignotope σ := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun h => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun h => h2.trans h.symm, fun _ => h1.symm⟩
  · exact ⟨fun h => h1.trans h.symm, fun _ => h1.symm, fun h => (h1.trans h2).trans h.symm⟩

private lemma m1F (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = false) (h2 : ctx.σ a c d = false) (h1 : ctx.σ a b d = true) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m1T (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = true) (h2 : ctx.σ a c d = true) (h1 : ctx.σ a b d = false) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m2F (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : ctx.σ a b d = false) (h3 : ctx.σ b c d = false) (h2 : ctx.σ a c d = true) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m2T (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : ctx.σ a b d = true) (h3 : ctx.σ b c d = true) (h2 : ctx.σ a c d = false) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m3F (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = false) (h3 : ctx.σ b c d = false) (h1 : ctx.σ a b d = true) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m3T (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = true) (h3 : ctx.σ b c d = true) (h1 : ctx.σ a b d = false) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma mono_step1 {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h0 : σ a b c = s) (h2 : σ a c d = s) : σ a b d = s := by
  rw [(hmono a b c d hab hbc hcd).1 (h0.trans h2.symm), h0]

private lemma mono_step2 {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h1 : σ a b d = s) (h3 : σ b c d = s) : σ a c d = s := by
  rw [(hmono a b c d hab hbc hcd).2.1 (h1.trans h3.symm), h1]

private lemma mono_step3 {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h0 : σ a b c = s) (h3 : σ b c d = s) : σ a b d = s := by
  rw [(hmono a b c d hab hbc hcd).2.2 (h0.trans h3.symm), h0]

private lemma mono_rev1 {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h1 : σ a b d = s) (h2 : σ a c d = !s) : σ a b c = s := by
  cases h : σ a b c
  · cases s
    · rfl
    · exfalso; have := mono_step1 hmono hab hbc hcd h (by simpa using h2); rw [h1] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step1 hmono hab hbc hcd h (by simpa using h2); rw [h1] at this; exact Bool.noConfusion this
    · rfl

private lemma mono_rev2 {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h1 : σ a b d = !s) (h2 : σ a c d = s) : σ b c d = s := by
  cases h : σ b c d
  · cases s
    · rfl
    · exfalso; have := mono_step2 hmono hab hbc hcd (by simpa using h1) h; rw [h2] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step2 hmono hab hbc hcd (by simpa using h1) h; rw [h2] at this; exact Bool.noConfusion this
    · rfl

private lemma cap4 (ctx : Ctx) (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = false) (h3 : ctx.σ b c d = false) : False := by
  have h1 : ctx.σ a b d = false := mono_step3 ctx.hmono hab hbc hcd h0 h3
  have h2 : ctx.σ a c d = false := mono_step2 ctx.hmono hab hbc hcd h1 h3
  apply ctx.hcap
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · have h1' : a ∉ ({b, c, d} : Finset (Fin 8)) := by simp; omega
    have h2' : b ∉ ({c, d} : Finset (Fin 8)) := by simp; omega
    have h3' : c ∉ ({d} : Finset (Fin 8)) := by simp; omega
    rw [card_insert_of_notMem h1', card_insert_of_notMem h2', card_insert_of_notMem h3', card_singleton]
  · intro i hi j hj k hk hij hjk
    simp only [mem_insert, mem_singleton] at hi hj hk
    rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    first | exact absurd hij (by omega) | exact absurd hjk (by omega) | exact h0 | exact h1 | exact h2 | exact h3

private lemma isConv_five {σ : Fin 8 → Fin 8 → Fin 8 → Bool} {a b c d e : Fin 8}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (s1 s2 s3 : Bool)
    (h012 : σ a b c = s1) (h013 : σ a b d = s1) (h014 : σ a b e = s1)
    (h023 : σ a c d = s2) (h123 : σ b c d = s2) (h024 : σ a c e = s2) (h124 : σ b c e = s2)
    (h034 : σ a d e = s3) (h134 : σ b d e = s3) (h234 : σ c d e = s3) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 8)) := by
  intro w hw x hx y hy z hz hwx hxy hyz
  simp only [mem_insert, mem_singleton] at hw hx hy hz
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd (lt_trans hab hbc) (by omega)
  | exact absurd hwx (by omega)
  | exact absurd hxy (by omega)
  | exact absurd hyz (by omega)
  | exact ⟨by rw [h012, h013], by rw [h023, h123]⟩
  | exact ⟨by rw [h012, h014], by rw [h024, h124]⟩
  | exact ⟨by rw [h013, h014], by rw [h034, h134]⟩
  | exact ⟨by rw [h023, h024], by rw [h034, h234]⟩
  | exact ⟨by rw [h123, h124], by rw [h134, h234]⟩

private lemma card_five {a b c d e : Fin 8}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ({a, b, c, d, e} : Finset (Fin 8)).card = 5 := by
  have h1 : a ∉ ({b, c, d, e} : Finset (Fin 8)) := by simp; omega
  have h2 : b ∉ ({c, d, e} : Finset (Fin 8)) := by simp; omega
  have h3 : c ∉ ({d, e} : Finset (Fin 8)) := by simp; omega
  have h4 : d ∉ ({e} : Finset (Fin 8)) := by simp; omega
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2,
      card_insert_of_notMem h3, card_insert_of_notMem h4, card_singleton]

private lemma conv_sss {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h012 : σ a b c = s) (h123 : σ b c d = s) (h234 : σ c d e = s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 8)) := by
  have h013 : σ a b d = s := mono_step3 hmono hab hbc hcd h012 h123
  have h023 : σ a c d = s := mono_step2 hmono hab hbc hcd h013 h123
  have h124 : σ b c e = s := mono_step3 hmono hbc hcd hde h123 h234
  have h134 : σ b d e = s := mono_step2 hmono hbc hcd hde h124 h234
  have h014 : σ a b e = s := mono_step3 hmono hab hbc (lt_trans hcd hde) h012 h124
  have h024 : σ a c e = s := mono_step2 hmono hab hbc (lt_trans hcd hde) h014 h124
  have h034 : σ a d e = s := mono_step2 hmono hab (lt_trans hbc hcd) hde h014 h134
  exact isConv_five hab hbc hcd hde s s s h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

private lemma conv_ssn {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h012 : σ a b c = s) (h034 : σ a d e = !s) (h124 : σ b c e = s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 8)) := by
  have h014 : σ a b e = s := mono_step3 hmono hab hbc (lt_trans hcd hde) h012 h124
  have h024 : σ a c e = s := mono_step2 hmono hab hbc (lt_trans hcd hde) h014 h124
  have h134 : σ b d e = !s := mono_rev2 hmono hab (lt_trans hbc hcd) hde (by simpa using h014) h034
  have h234 : σ c d e = !s := mono_rev2 hmono (lt_trans hab hbc) hcd hde (by simpa using h024) h034
  have h123 : σ b c d = s := mono_rev1 hmono hbc hcd hde h124 h134
  have h013 : σ a b d = s := mono_step3 hmono hab hbc hcd h012 h123
  have h023 : σ a c d = s := mono_step2 hmono hab hbc hcd h013 h123
  exact isConv_five hab hbc hcd hde s s (!s) h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

private lemma conv_sns {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h013 : σ a b d = s) (h024 : σ a c e = !s) (h134 : σ b d e = s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 8)) := by
  have h014 : σ a b e = s := mono_step3 hmono hab (lt_trans hbc hcd) hde h013 h134
  have h034 : σ a d e = s := mono_step2 hmono hab (lt_trans hbc hcd) hde h014 h134
  have h023 : σ a c d = !s := mono_rev1 hmono (lt_trans hab hbc) hcd hde h024 (by simpa using h034)
  have h234 : σ c d e = s := mono_rev2 hmono (lt_trans hab hbc) hcd hde (by simpa using h024) h034
  have h012 : σ a b c = s := mono_rev1 hmono hab hbc hcd h013 h023
  have h123 : σ b c d = !s := mono_rev2 hmono hab hbc hcd (by simpa using h013) h023
  have h124 : σ b c e = !s := mono_rev2 hmono hab hbc (lt_trans hcd hde) (by simpa using h014) h024
  exact isConv_five hab hbc hcd hde s (!s) s h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

private lemma conv_snn {σ : Fin 8 → Fin 8 → Fin 8 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h014 : σ a b e = s) (h023 : σ a c d = !s) (h234 : σ c d e = !s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 8)) := by
  have h024 : σ a c e = !s := mono_step3 hmono (lt_trans hab hbc) hcd hde h023 h234
  have h034 : σ a d e = !s := mono_step2 hmono (lt_trans hab hbc) hcd hde h024 h234
  have h012 : σ a b c = s := mono_rev1 hmono hab hbc (lt_trans hcd hde) h014 h024
  have h124 : σ b c e = !s := mono_rev2 hmono hab hbc (lt_trans hcd hde) (by simpa using h014) h024
  have h013 : σ a b d = s := mono_rev1 hmono hab (lt_trans hbc hcd) hde h014 h034
  have h134 : σ b d e = !s := mono_rev2 hmono hab (lt_trans hbc hcd) hde (by simpa using h014) h034
  have h123 : σ b c d = !s := mono_rev2 hmono hab hbc hcd (by simpa using h013) h023
  exact isConv_five hab hbc hcd hde s (!s) (!s) h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

private lemma c000 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = false) (h2 : ctx.σ b c d = false) (h3 : ctx.σ c d e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sss ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c111 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = true) (h2 : ctx.σ b c d = true) (h3 : ctx.σ c d e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sss ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma c001 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = false) (h2 : ctx.σ a d e = true) (h3 : ctx.σ b c e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_ssn ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c110 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = true) (h2 : ctx.σ a d e = false) (h3 : ctx.σ b c e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_ssn ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma c010 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b d = false) (h2 : ctx.σ a c e = true) (h3 : ctx.σ b d e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sns ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c101 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b d = true) (h2 : ctx.σ a c e = false) (h3 : ctx.σ b d e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sns ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma c011 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b e = false) (h2 : ctx.σ a c d = true) (h3 : ctx.σ c d e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_snn ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c100 (ctx : Ctx) (a b c d e : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b e = true) (h2 : ctx.σ a c d = false) (h3 : ctx.σ c d e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_snn ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma lt01 : (0 : Fin 8) < 1 := by omega
private lemma lt02 : (0 : Fin 8) < 2 := by omega
private lemma lt03 : (0 : Fin 8) < 3 := by omega
private lemma lt04 : (0 : Fin 8) < 4 := by omega
private lemma lt05 : (0 : Fin 8) < 5 := by omega
private lemma lt06 : (0 : Fin 8) < 6 := by omega
private lemma lt07 : (0 : Fin 8) < 7 := by omega
private lemma lt12 : (1 : Fin 8) < 2 := by omega
private lemma lt13 : (1 : Fin 8) < 3 := by omega
private lemma lt14 : (1 : Fin 8) < 4 := by omega
private lemma lt15 : (1 : Fin 8) < 5 := by omega
private lemma lt16 : (1 : Fin 8) < 6 := by omega
private lemma lt17 : (1 : Fin 8) < 7 := by omega
private lemma lt23 : (2 : Fin 8) < 3 := by omega
private lemma lt24 : (2 : Fin 8) < 4 := by omega
private lemma lt25 : (2 : Fin 8) < 5 := by omega
private lemma lt26 : (2 : Fin 8) < 6 := by omega
private lemma lt27 : (2 : Fin 8) < 7 := by omega
private lemma lt34 : (3 : Fin 8) < 4 := by omega
private lemma lt35 : (3 : Fin 8) < 5 := by omega
private lemma lt36 : (3 : Fin 8) < 6 := by omega
private lemma lt37 : (3 : Fin 8) < 7 := by omega
private lemma lt45 : (4 : Fin 8) < 5 := by omega
private lemma lt46 : (4 : Fin 8) < 6 := by omega
private lemma lt47 : (4 : Fin 8) < 7 := by omega
private lemma lt56 : (5 : Fin 8) < 6 := by omega
private lemma lt57 : (5 : Fin 8) < 7 := by omega
private lemma lt67 : (6 : Fin 8) < 7 := by omega
private lemma r0 (ctx : Ctx) : ctx.σ 4 5 7 = false → ctx.σ 4 5 6 = true → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 4 5 7 lt14 lt45 lt57 hp a0)
  have u1 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 4 5 7 lt24 lt45 lt57 hp a0)
  have u2 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 4 5 6 lt24 lt45 lt56 u1 a1 hp)
  have u3 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 4 5 6 lt24 lt45 lt56 u2 a1 hp)
  have u4 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 3 4 5 7 lt34 lt45 lt57 hp a0)
  have u5 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp u1 a1)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 2 4 lt01 lt12 lt24 hp u5)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u6 hp u3)
  have u8 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u7 hp u4)
  have u9 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 3 4 lt01 lt13 lt34 hp u8)
  have u10 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u0 a1)
  have u11 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 6 7 lt01 lt13 lt36 lt67 u9 u10 hp)
  have u12 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 6 7 lt23 lt36 lt67 hp u11)
  have u13 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u6 hp u12)
  have u14 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 3 4 lt12 lt23 lt34 u13 hp)
  c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u14 u4 a1
private lemma r1 (ctx : Ctx) : ctx.σ 0 1 2 = true → ctx.σ 1 2 3 = true → ctx.σ 4 5 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a0 a1 hp)
  have u1 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 4 5 lt23 lt34 lt45 u0 hp)
  have u2 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 a0 a1 hp)
  have u3 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 6 lt03 lt34 lt45 lt56 hp u1 a2)
  have u4 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a0 u3 hp)
  have u5 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 4 5 lt12 lt24 lt45 u4 hp)
  c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u2 u5 a2
private lemma r2 (ctx : Ctx) : ctx.σ 2 3 6 = false → ctx.σ 1 4 6 = true → ctx.σ 1 3 6 = true → ctx.σ 4 5 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 2 3 6 lt02 lt23 lt36 hp a0)
  have u1 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 6 7 lt23 lt36 lt67 a0 hp)
  have u2 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 6 7 lt01 lt13 lt36 lt67 hp a2 u1)
  have u3 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 3 4 lt01 lt13 lt34 u2 hp)
  have u4 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 u3 hp a3)
  have u5 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 4 5 lt23 lt34 lt45 hp u4)
  have u6 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 2 3 4 6 lt23 lt34 lt46 u5 hp a0)
  have u7 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 4 6 7 lt24 lt46 lt67 u6 hp)
  have u8 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u0 u5)
  c111 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u8 a1 u7
private lemma r3 (ctx : Ctx) : ctx.σ 1 2 3 = true → ctx.σ 4 5 6 = true → ctx.σ 2 5 6 = true → ctx.σ 3 5 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 a0 hp a3)
  have u1 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 2 3 5 lt02 lt23 lt35 hp u0)
  have u2 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r0 ctx hp a1)
  have u3 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => r1 ctx hp a0 a1)
  have u4 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 2 5 lt01 lt12 lt25 u3 hp)
  have u5 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u4 hp a2)
  have u6 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u4 hp a2)
  have u7 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r2 ctx hp u6 u5 a1)
  have u8 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 6 7 lt02 lt23 lt36 lt67 u1 u7 hp)
  have u9 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u8 u2)
  have u10 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 4 5 lt23 lt34 lt45 hp u9)
  have u11 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u1 u10)
  have u12 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u11 u6 hp)
  have u13 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 3 4 6 7 lt34 lt46 lt67 hp u12)
  c111 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u1 u10 u13
private lemma r4 (ctx : Ctx) : ctx.σ 5 6 7 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 5 6 7 lt25 lt56 lt67 hp a0)
  have u1 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 3 5 6 7 lt35 lt56 lt67 hp a0)
  have u2 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 4 5 6 7 lt45 lt56 lt67 hp a0)
  have u3 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r0 ctx hp u2)
  have u4 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r3 ctx hp u2 u0 u1)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 2 3 lt01 lt12 lt23 hp u4)
  have u6 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 3 4 lt12 lt23 lt34 u4 hp)
  have u7 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 3 5 lt12 lt23 lt35 u4 hp)
  have u8 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u7 hp u1)
  have u9 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u5 hp u8)
  have u10 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 4 5 lt12 lt24 lt45 u9 hp)
  have u11 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 6 lt02 lt24 lt45 lt56 hp u10 u2)
  have u12 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u6 hp u2)
  have u13 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 3 4 5 lt13 lt34 lt45 hp u12)
  have u14 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u11 u13)
  have u15 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 3 5 lt01 lt13 lt35 u14 hp)
  have u16 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp u15 u1)
  have u17 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 7 lt01 lt12 lt26 lt67 u5 u16 hp)
  c110 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u10 u17 u3
private lemma r5 (ctx : Ctx) : ctx.σ 0 1 2 = true → ctx.σ 1 2 4 = true → ctx.σ 0 4 5 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 4 5 6 lt04 lt45 lt56 a2 hp)
  have u1 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a0 hp a1)
  have u2 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 a0 a2 hp)
  have u3 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 5 6 lt12 lt25 lt56 u2 hp)
  have u4 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 a0 a1 hp)
  have u5 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 a0 a1 hp)
  have u6 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 6 lt03 lt34 lt45 lt56 u1 hp u0)
  have u7 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 4 5 lt23 lt34 lt45 hp u6)
  have u8 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a0 hp u7)
  have u9 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 3 5 lt12 lt23 lt35 u8 hp)
  have u10 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u9 u4 hp)
  have u11 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 3 5 6 7 lt35 lt56 lt67 u10 hp)
  c011 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u5 u3 u11
private lemma r6 (ctx : Ctx) : ctx.σ 3 4 5 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 4 5 lt23 lt34 lt45 hp a0)
  have u1 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 3 4 5 6 lt34 lt45 lt56 a0 hp)
  have u2 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r4 ctx hp)
  have u3 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 hp u1 u2)
  have u4 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp u1 u2)
  have u5 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp u1 u2)
  have u6 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 4 5 lt12 lt24 lt45 hp u5)
  have u7 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => r5 ctx hp u6 u3)
  have u8 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 2 3 lt01 lt12 lt23 u7 hp)
  have u9 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u8 u4 hp)
  have u10 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 2 3 5 lt02 lt23 lt35 hp u9)
  have u11 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 5 6 lt23 lt35 lt56 u9 hp)
  have u12 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 7 lt02 lt23 lt34 lt47 u10 u0 hp)
  c011 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u12 u11 u2
private lemma r7 (ctx : Ctx) : ctx.σ 0 1 2 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 2 3 lt01 lt12 lt23 a0 hp)
  have u1 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 2 4 lt01 lt12 lt24 a0 hp)
  have u2 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r4 ctx hp)
  have u3 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r6 ctx hp)
  have u4 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u0 hp u3)
  have u5 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 2 3 4 lt02 lt23 lt34 hp u4)
  have u6 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 4 6 lt23 lt34 lt46 u4 hp)
  have u7 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u3 hp u2)
  have u8 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 4 5 6 lt24 lt45 lt56 hp u7)
  have u9 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u1 hp u8)
  have u10 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u9 hp u2)
  have u11 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 5 6 lt23 lt35 lt56 hp u10)
  have u12 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u5 u11)
  have u13 : ctx.σ 1 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 5 6 7 lt01 lt15 lt56 lt67 u12 hp u2)
  have u14 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 7 lt02 lt23 lt35 lt57 u5 u11 hp)
  have u15 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u1 u13 hp)
  have u16 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 4 6 7 lt24 lt46 lt67 u15 hp)
  c101 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u6 u14 u16
private lemma r8 (ctx : Ctx) : ctx.σ 1 2 3 = true → False :=
  fun a0 =>
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r4 ctx hp)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => r7 ctx hp)
  have u2 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u1 a0 hp)
  have u3 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 5 6 lt23 lt35 lt56 u2 hp)
  have u4 : ctx.σ 2 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u1 a0 hp)
  have u5 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 6 7 lt03 lt35 lt56 lt67 hp u3 u0)
  have u6 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u1 u5 hp)
  have u7 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 5 6 lt12 lt25 lt56 u6 hp)
  c011 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u4 u7 u0
private lemma r9 (ctx : Ctx) : ctx.σ 2 5 6 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 5 6 lt12 lt25 lt56 hp a0)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 5 6 7 lt25 lt56 lt67 a0 hp)
  have u2 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r6 ctx hp)
  have u3 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u2 hp u1)
  have u4 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 4 5 6 lt24 lt45 lt56 hp u3)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => r7 ctx hp)
  have u6 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u5 hp u0)
  have u7 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u5 hp u4)
  have u8 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 4 6 lt12 lt24 lt46 u7 hp)
  have u9 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 7 lt01 lt12 lt25 lt57 u5 u0 hp)
  have u10 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 6 7 lt03 lt35 lt56 lt67 u6 hp u1)
  have u11 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 2 3 5 6 lt23 lt35 lt56 hp u10)
  have u12 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u5 hp u11)
  have u13 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 3 4 lt12 lt23 lt34 u12 hp)
  have u14 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u13 a0 hp)
  have u15 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 3 4 6 7 lt34 lt46 lt67 u14 hp)
  c101 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u8 u9 u15
private lemma r10 (ctx : Ctx) : False :=
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r4 ctx hp)
  have u1 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r6 ctx hp)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => r7 ctx hp)
  have u3 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r8 ctx hp)
  have u4 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 2 3 5 lt12 lt23 lt35 u3 hp)
  have u5 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u4 hp u0)
  have u6 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 1 3 5 6 lt13 lt35 lt56 hp u5)
  have u7 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r9 ctx hp)
  have u8 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u2 hp u7)
  have u9 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 6 7 lt02 lt25 lt56 lt67 hp u7 u0)
  have u10 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u9 u6)
  have u11 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => cap4 ctx 0 1 3 4 lt01 lt13 lt34 u10 hp)
  c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u8 u11 u1

private lemma conv_const_at_mid {σ : Fin 8 → Fin 8 → Fin 8 → Bool} {S : Finset (Fin 8)}
    (hconv : IsConv σ S) {a₁ a₂ b c₁ c₂ : Fin 8}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hb : b ∈ S) (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S)
    (h1 : a₁ < b) (h2 : a₂ < b) (h3 : b < c₁) (h4 : b < c₂) :
    σ a₁ b c₁ = σ a₂ b c₂ := by
  have stepR : ∀ {x y z : Fin 8}, x ∈ S → y ∈ S → z ∈ S → x < b → b < y → b < z →
      σ x b y = σ x b z := by
    intro x y z hx hy hz hxb hby hbz
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · exact (hconv x hx b hb y hy z hz hxb hby hlt).1
    · rfl
    · exact (hconv x hx b hb z hz y hy hxb hbz hgt).1.symm
  have stepL : ∀ {x y z : Fin 8}, x ∈ S → y ∈ S → z ∈ S → x < b → y < b → b < z →
      σ x b z = σ y b z := by
    intro x y z hx hy hz hxb hyb hbz
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact (hconv x hx y hy b hb z hz hlt hyb hbz).2
    · rfl
    · exact (hconv y hy x hx b hb z hz hgt hxb hbz).2.symm
  exact (stepR ha₁ hc₁ hc₂ h1 h3 h4).trans (stepL ha₁ ha₂ hc₂ h1 h2 h4)

theorem main : OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1.H1 := by
  intro o hp hcap _hcup
  have hmono : IsSignotope o := isSignotope_of_packet hp
  have hex : ∃ S : Finset (Fin 8), S.card = 5 ∧ IsConv o S := by
    by_contra h
    have hno : NoConv5 o := fun S hcard hconv => h ⟨S, hcard, hconv⟩
    exact r10 ⟨o, hmono, hcap, hno⟩
  obtain ⟨S, hSc, hSconv⟩ := hex
  refine ⟨S, hSc, fun j hj => ?_⟩
  rintro ⟨⟨i, hi, k, hk, hij, hjk, hF⟩, ⟨a, ha, c, hc, haj, hjc, hT⟩⟩
  have heq : o i j k = o a j c := conv_const_at_mid hSconv hi ha hj hk hc hij haj hjk hjc
  rw [hF, hT] at heq
  exact Bool.noConfusion heq

end ES5Fin8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1.H1 :=
  ES5Fin8.main
