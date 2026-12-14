import OMAReductions.R_Erdos107_erdos_107_R2_H2_R2

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R2.H2.R2.H1` (`ES(5) = 9` for integer planar configurations)

Every x-ordered general-position configuration `Q : Fin 9 → ℤ × ℤ` contains a 5-element
subset with no opposite cup and cap chords. We establish the three positive-coefficient
Vandermonde–Plücker four-point syzygies over `ℤ` to show that the triple orientation sign
table `σ a b c := decide (0 < det(Q a, Q b, Q c))` forms a rank-3 signotope, apply the
abstract 9-point rank-3 signotope convex-pentagon theorem (`ES5Signotope.es5_signotope`),
and deduce absence of opposite chords at every point of the resulting 5-subset.
-/

namespace ES5Signotope

open Finset

def IsSignotope (σ : Fin 9 → Fin 9 → Fin 9 → Bool) : Prop :=
  ∀ a b c d : Fin 9, a < b → b < c → c < d →
    (σ a b c = σ a c d → σ a b d = σ a b c) ∧
    (σ a b d = σ b c d → σ a c d = σ a b d) ∧
    (σ a b c = σ b c d → σ a b d = σ a b c)

def IsConv (σ : Fin 9 → Fin 9 → Fin 9 → Bool) (S : Finset (Fin 9)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    σ a b c = σ a b d ∧ σ a c d = σ b c d

def NoConv5 (σ : Fin 9 → Fin 9 → Fin 9 → Bool) : Prop :=
  ∀ S : Finset (Fin 9), S.card = 5 → ¬ IsConv σ S

private structure Ctx where
  σ : Fin 9 → Fin 9 → Fin 9 → Bool
  hmono : IsSignotope σ
  hno : NoConv5 σ
  h012 : σ 0 1 2 = true

private lemma m1F (ctx : Ctx) (a b c d : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = false) (h2 : ctx.σ a c d = false) (h1 : ctx.σ a b d = true) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m1T (ctx : Ctx) (a b c d : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = true) (h2 : ctx.σ a c d = true) (h1 : ctx.σ a b d = false) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m2F (ctx : Ctx) (a b c d : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : ctx.σ a b d = false) (h3 : ctx.σ b c d = false) (h2 : ctx.σ a c d = true) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m2T (ctx : Ctx) (a b c d : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : ctx.σ a b d = true) (h3 : ctx.σ b c d = true) (h2 : ctx.σ a c d = false) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m3F (ctx : Ctx) (a b c d : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = false) (h3 : ctx.σ b c d = false) (h1 : ctx.σ a b d = true) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m3T (ctx : Ctx) (a b c d : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : ctx.σ a b c = true) (h3 : ctx.σ b c d = true) (h1 : ctx.σ a b d = false) : False := by
  have := (ctx.hmono a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma hsym (ctx : Ctx) (h : ctx.σ 0 1 2 = false) : False := by
  rw [ctx.h012] at h; exact Bool.noConfusion h

private lemma isConv_five {σ : Fin 9 → Fin 9 → Fin 9 → Bool} {a b c d e : Fin 9}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (s1 s2 s3 : Bool)
    (h012 : σ a b c = s1) (h013 : σ a b d = s1) (h014 : σ a b e = s1)
    (h023 : σ a c d = s2) (h123 : σ b c d = s2) (h024 : σ a c e = s2) (h124 : σ b c e = s2)
    (h034 : σ a d e = s3) (h134 : σ b d e = s3) (h234 : σ c d e = s3) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 9)) := by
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

private lemma card_five {a b c d e : Fin 9}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ({a, b, c, d, e} : Finset (Fin 9)).card = 5 := by
  have h1 : a ∉ ({b, c, d, e} : Finset (Fin 9)) := by simp; omega
  have h2 : b ∉ ({c, d, e} : Finset (Fin 9)) := by simp; omega
  have h3 : c ∉ ({d, e} : Finset (Fin 9)) := by simp; omega
  have h4 : d ∉ ({e} : Finset (Fin 9)) := by simp; omega
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2,
      card_insert_of_notMem h3, card_insert_of_notMem h4, card_singleton]

private lemma mono_step1 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h0 : σ a b c = s) (h2 : σ a c d = s) : σ a b d = s := by
  rw [(hmono a b c d hab hbc hcd).1 (h0.trans h2.symm), h0]

private lemma mono_step2 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h1 : σ a b d = s) (h3 : σ b c d = s) : σ a c d = s := by
  rw [(hmono a b c d hab hbc hcd).2.1 (h1.trans h3.symm), h1]

private lemma mono_step3 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h0 : σ a b c = s) (h3 : σ b c d = s) : σ a b d = s := by
  rw [(hmono a b c d hab hbc hcd).2.2 (h0.trans h3.symm), h0]

private lemma mono_rev1 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h1 : σ a b d = s) (h2 : σ a c d = !s) : σ a b c = s := by
  cases h : σ a b c
  · cases s
    · rfl
    · exfalso; have := mono_step1 hmono hab hbc hcd h (by simpa using h2); rw [h1] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step1 hmono hab hbc hcd h (by simpa using h2); rw [h1] at this; exact Bool.noConfusion this
    · rfl

private lemma mono_rev2 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h1 : σ a b d = !s) (h2 : σ a c d = s) : σ b c d = s := by
  cases h : σ b c d
  · cases s
    · rfl
    · exfalso; have := mono_step2 hmono hab hbc hcd (by simpa using h1) h; rw [h2] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step2 hmono hab hbc hcd (by simpa using h1) h; rw [h2] at this; exact Bool.noConfusion this
    · rfl

private lemma mono_rev3 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h0 : σ a b c = !s) (h1 : σ a b d = s) : σ a c d = s := by
  cases h : σ a c d
  · cases s
    · rfl
    · exfalso; have := mono_step1 hmono hab hbc hcd (by simpa using h0) h; rw [h1] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step1 hmono hab hbc hcd (by simpa using h0) h; rw [h1] at this; exact Bool.noConfusion this
    · rfl

private lemma mono_rev4 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h0 : σ a b c = !s) (h1 : σ a b d = s) : σ b c d = s := by
  cases h : σ b c d
  · cases s
    · rfl
    · exfalso; have := mono_step3 hmono hab hbc hcd (by simpa using h0) h; rw [h1] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step3 hmono hab hbc hcd (by simpa using h0) h; rw [h1] at this; exact Bool.noConfusion this
    · rfl

private lemma mono_rev5 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h2 : σ a c d = s) (h3 : σ b c d = !s) : σ a b d = s := by
  cases h : σ a b d
  · cases s
    · rfl
    · exfalso; have := mono_step2 hmono hab hbc hcd h (by simpa using h3); rw [h2] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step2 hmono hab hbc hcd h (by simpa using h3); rw [h2] at this; exact Bool.noConfusion this
    · rfl

private lemma mono_rev6 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) {s : Bool}
    (h2 : σ a c d = s) (h3 : σ b c d = !s) : σ a b c = s := by
  have h1 := mono_rev5 hmono hab hbc hcd h2 h3
  cases h : σ a b c
  · cases s
    · rfl
    · exfalso; have := mono_step3 hmono hab hbc hcd h (by simpa using h3); rw [h1] at this; exact Bool.noConfusion this
  · cases s
    · exfalso; have := mono_step3 hmono hab hbc hcd h (by simpa using h3); rw [h1] at this; exact Bool.noConfusion this
    · rfl

-- Four parameterized convex-5-gon forcing lemmas (covering all 8 convex types via s : Bool)!
-- Type (s, s, s): (a,b,c)=s, (b,c,d)=s, (c,d,e)=s
private lemma conv_sss {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h012 : σ a b c = s) (h123 : σ b c d = s) (h234 : σ c d e = s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 9)) := by
  have h013 : σ a b d = s := mono_step3 hmono hab hbc hcd h012 h123
  have h023 : σ a c d = s := mono_step2 hmono hab hbc hcd h013 h123
  have h124 : σ b c e = s := mono_step3 hmono hbc hcd hde h123 h234
  have h134 : σ b d e = s := mono_step2 hmono hbc hcd hde h124 h234
  have h014 : σ a b e = s := mono_step3 hmono hab hbc (lt_trans hcd hde) h012 h124
  have h024 : σ a c e = s := mono_step2 hmono hab hbc (lt_trans hcd hde) h014 h124
  have h034 : σ a d e = s := mono_step2 hmono hab (lt_trans hbc hcd) hde h014 h134
  exact isConv_five hab hbc hcd hde s s s h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

-- Type (s, s, !s): (a,b,c)=s, (a,d,e)=!s, (b,c,e)=s
private lemma conv_ssn {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h012 : σ a b c = s) (h034 : σ a d e = !s) (h124 : σ b c e = s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 9)) := by
  have h014 : σ a b e = s := mono_step3 hmono hab hbc (lt_trans hcd hde) h012 h124
  have h024 : σ a c e = s := mono_step2 hmono hab hbc (lt_trans hcd hde) h014 h124
  have h134 : σ b d e = !s := mono_rev2 hmono hab (lt_trans hbc hcd) hde (by simpa using h014) h034
  have h234 : σ c d e = !s := mono_rev2 hmono (lt_trans hab hbc) hcd hde (by simpa using h024) h034
  have h123 : σ b c d = s := mono_rev1 hmono hbc hcd hde h124 h134
  have h013 : σ a b d = s := mono_step3 hmono hab hbc hcd h012 h123
  have h023 : σ a c d = s := mono_step2 hmono hab hbc hcd h013 h123
  exact isConv_five hab hbc hcd hde s s (!s) h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

-- Type (s, !s, s): (a,b,d)=s, (a,c,e)=!s, (b,d,e)=s
private lemma conv_sns {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h013 : σ a b d = s) (h024 : σ a c e = !s) (h134 : σ b d e = s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 9)) := by
  -- From quad (a,b,d,e): (a,b,d)=s, (b,d,e)=s => (a,b,e)=s, (a,d,e)=s
  have h014 : σ a b e = s := mono_step3 hmono hab (lt_trans hbc hcd) hde h013 h134
  have h034 : σ a d e = s := mono_step2 hmono hab (lt_trans hbc hcd) hde h014 h134
  -- From quad (a,c,d,e): (a,c,e)=!s, (a,d,e)=s => (a,c,d)=!s and (c,d,e)=s
  have h023 : σ a c d = !s := mono_rev1 hmono (lt_trans hab hbc) hcd hde h024 (by simpa using h034)
  have h234 : σ c d e = s := mono_rev2 hmono (lt_trans hab hbc) hcd hde (by simpa using h024) h034
  -- From quad (a,b,c,d): (a,b,d)=s, (a,c,d)=!s => (a,b,c)=s and (b,c,d)=!s
  have h012 : σ a b c = s := mono_rev1 hmono hab hbc hcd h013 h023
  have h123 : σ b c d = !s := mono_rev2 hmono hab hbc hcd (by simpa using h013) h023
  -- From quad (a,b,c,e): (a,b,e)=s, (a,c,e)=!s => (b,c,e)=!s
  have h124 : σ b c e = !s := mono_rev2 hmono hab hbc (lt_trans hcd hde) (by simpa using h014) h024
  exact isConv_five hab hbc hcd hde s (!s) s h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

-- Type (s, !s, !s): (a,b,e)=s, (a,c,d)=!s, (c,d,e)=!s
private lemma conv_snn {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hmono : IsSignotope σ)
    {a b c d e : Fin 9} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (s : Bool)
    (h014 : σ a b e = s) (h023 : σ a c d = !s) (h234 : σ c d e = !s) :
    IsConv σ ({a, b, c, d, e} : Finset (Fin 9)) := by
  -- From quad (a,c,d,e): (a,c,d)=!s, (c,d,e)=!s => (a,c,e)=!s, (a,d,e)=!s
  have h024 : σ a c e = !s := mono_step3 hmono (lt_trans hab hbc) hcd hde h023 h234
  have h034 : σ a d e = !s := mono_step2 hmono (lt_trans hab hbc) hcd hde h024 h234
  -- From quad (a,b,c,e): (a,b,e)=s, (a,c,e)=!s => (a,b,c)=s, (b,c,e)=!s
  have h012 : σ a b c = s := mono_rev1 hmono hab hbc (lt_trans hcd hde) h014 h024
  have h124 : σ b c e = !s := mono_rev2 hmono hab hbc (lt_trans hcd hde) (by simpa using h014) h024
  -- From quad (a,b,d,e): (a,b,e)=s, (a,d,e)=!s => (a,b,d)=s, (b,d,e)=!s
  have h013 : σ a b d = s := mono_rev1 hmono hab (lt_trans hbc hcd) hde h014 h034
  have h134 : σ b d e = !s := mono_rev2 hmono hab (lt_trans hbc hcd) hde (by simpa using h014) h034
  -- From quad (a,b,c,d): (a,b,d)=s, (a,c,d)=!s => (b,c,d)=!s
  have h123 : σ b c d = !s := mono_rev2 hmono hab hbc hcd (by simpa using h013) h023
  exact isConv_five hab hbc hcd hde s (!s) (!s) h012 h013 h014 h023 h123 h024 h124 h034 h134 h234

private lemma c000 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = false) (h2 : ctx.σ b c d = false) (h3 : ctx.σ c d e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sss ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c111 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = true) (h2 : ctx.σ b c d = true) (h3 : ctx.σ c d e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sss ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma c001 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = false) (h2 : ctx.σ a d e = true) (h3 : ctx.σ b c e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_ssn ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c110 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b c = true) (h2 : ctx.σ a d e = false) (h3 : ctx.σ b c e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_ssn ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma c010 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b d = false) (h2 : ctx.σ a c e = true) (h3 : ctx.σ b d e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sns ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c101 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b d = true) (h2 : ctx.σ a c e = false) (h3 : ctx.σ b d e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_sns ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma c011 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b e = false) (h2 : ctx.σ a c d = true) (h3 : ctx.σ c d e = true) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_snn ctx.hmono hab hbc hcd hde false h1 h2 h3)

private lemma c100 (ctx : Ctx) (a b c d e : Fin 9) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : ctx.σ a b e = true) (h2 : ctx.σ a c d = false) (h3 : ctx.σ c d e = false) : False :=
  ctx.hno _ (card_five hab hbc hcd hde) (conv_snn ctx.hmono hab hbc hcd hde true h1 h2 h3)

private lemma lt01 : (0 : Fin 9) < 1 := by omega
private lemma lt02 : (0 : Fin 9) < 2 := by omega
private lemma lt03 : (0 : Fin 9) < 3 := by omega
private lemma lt04 : (0 : Fin 9) < 4 := by omega
private lemma lt05 : (0 : Fin 9) < 5 := by omega
private lemma lt06 : (0 : Fin 9) < 6 := by omega
private lemma lt07 : (0 : Fin 9) < 7 := by omega
private lemma lt08 : (0 : Fin 9) < 8 := by omega
private lemma lt12 : (1 : Fin 9) < 2 := by omega
private lemma lt13 : (1 : Fin 9) < 3 := by omega
private lemma lt14 : (1 : Fin 9) < 4 := by omega
private lemma lt15 : (1 : Fin 9) < 5 := by omega
private lemma lt16 : (1 : Fin 9) < 6 := by omega
private lemma lt17 : (1 : Fin 9) < 7 := by omega
private lemma lt18 : (1 : Fin 9) < 8 := by omega
private lemma lt23 : (2 : Fin 9) < 3 := by omega
private lemma lt24 : (2 : Fin 9) < 4 := by omega
private lemma lt25 : (2 : Fin 9) < 5 := by omega
private lemma lt26 : (2 : Fin 9) < 6 := by omega
private lemma lt27 : (2 : Fin 9) < 7 := by omega
private lemma lt28 : (2 : Fin 9) < 8 := by omega
private lemma lt34 : (3 : Fin 9) < 4 := by omega
private lemma lt35 : (3 : Fin 9) < 5 := by omega
private lemma lt36 : (3 : Fin 9) < 6 := by omega
private lemma lt37 : (3 : Fin 9) < 7 := by omega
private lemma lt38 : (3 : Fin 9) < 8 := by omega
private lemma lt45 : (4 : Fin 9) < 5 := by omega
private lemma lt46 : (4 : Fin 9) < 6 := by omega
private lemma lt47 : (4 : Fin 9) < 7 := by omega
private lemma lt48 : (4 : Fin 9) < 8 := by omega
private lemma lt56 : (5 : Fin 9) < 6 := by omega
private lemma lt57 : (5 : Fin 9) < 7 := by omega
private lemma lt58 : (5 : Fin 9) < 8 := by omega
private lemma lt67 : (6 : Fin 9) < 7 := by omega
private lemma lt68 : (6 : Fin 9) < 8 := by omega
private lemma lt78 : (7 : Fin 9) < 8 := by omega
private lemma r0 (ctx : Ctx) : ctx.σ 4 5 7 = false → ctx.σ 1 2 3 = false → ctx.σ 5 7 8 = false → ctx.σ 4 5 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 7 8 lt14 lt45 lt57 lt78 hp a0 a2)
  have u1 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a1 u0 hp)
  have u2 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp u0 a3)
  have u3 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 hp a0 a2)
  have u4 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 3 4 5 6 lt34 lt45 lt56 u3 a3 hp)
  have u5 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 3 4 5 6 lt34 lt45 lt56 u4 a3 hp)
  have u6 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 hp u1 u5)
  have u7 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u3 a3)
  have u8 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 4 8 lt02 lt23 lt34 lt48 u6 u7 hp)
  have u9 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u8 hp a2)
  have u10 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u1 hp u9)
  have u11 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 7 lt01 lt12 lt26 lt67 hp u2 u10)
  hsym ctx u11
private lemma r1 (ctx : Ctx) : ctx.σ 4 6 7 = false → ctx.σ 4 5 6 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 hp a0 a3)
  have u1 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 hp a0 a3)
  have u2 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp a0 a3)
  have u3 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u4 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u3 hp u0)
  have u5 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 8 lt12 lt24 lt45 lt58 u4 hp u2)
  have u6 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u5 a1)
  have u7 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u3 hp u6)
  have u8 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r0 ctx hp u7 a2 a1)
  have u9 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u5 hp u8)
  have u10 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 7 lt01 lt12 lt26 lt67 u3 hp u9)
  have u11 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u10 hp u1)
  have u12 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u10 hp a1)
  have u13 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 8 lt01 lt14 lt45 lt58 hp u12 u2)
  have u14 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 8 lt13 lt34 lt45 lt58 u11 hp u2)
  have u15 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u14 a1)
  have u16 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u13 hp u15)
  have u17 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 6 7 lt02 lt23 lt36 lt67 u16 u6 hp)
  c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u14 u17 u8
private lemma r2 (ctx : Ctx) : ctx.σ 2 3 4 = false → ctx.σ 4 6 7 = true → ctx.σ 0 5 6 = true → ctx.σ 4 5 6 = true → ctx.σ 1 5 6 = true → ctx.σ 2 5 7 = true → ctx.σ 2 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 _a5 a6 =>
  have u0 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a0 a6 hp)
  have u1 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 3 4 6 7 lt34 lt46 lt67 u0 a1 hp)
  have u2 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 3 4 6 7 lt34 lt46 lt67 u1 a1 hp)
  have u3 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 6 7 lt03 lt34 lt46 lt67 hp u0 a1)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u4 u3 hp)
  have u6 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u5 a4 hp)
  have u7 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 4 6 7 lt24 lt46 lt67 u6 a1 hp)
  have u8 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 4 6 7 lt24 lt46 lt67 u7 a1 hp)
  have u9 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 7 lt01 lt12 lt26 lt67 u4 hp u8)
  have u10 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u9 hp a3)
  have u11 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp u6 a1)
  have u12 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u4 hp u11)
  have u13 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u12 a0 hp)
  have u14 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u12 a4 hp)
  have u15 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 6 7 lt02 lt23 lt36 lt67 hp u14 u2)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u15 a0)
  have u17 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 u16 a2 hp)
  have u18 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 8 lt01 lt14 lt45 lt58 u16 u10 hp)
  have u19 : ctx.σ 1 2 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 hp u17 a1)
  have u20 : ctx.σ 2 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u4 u19 hp)
  have u21 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u14 u20 hp)
  c110 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 u13 u21 u18
private lemma r3 (ctx : Ctx) : ctx.σ 3 6 7 = true → ctx.σ 1 3 5 = false → ctx.σ 3 4 6 = false → ctx.σ 0 5 6 = true → ctx.σ 4 6 7 = true → ctx.σ 1 5 6 = true → ctx.σ 2 3 6 = true → False :=
  fun a0 a1 a2 a3 a4 a5 a6 =>
  have u0 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp a5 a2)
  have u1 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a6 hp a0)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u2 hp u1)
  have u4 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u3 a5 hp)
  have u5 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 6 7 lt02 lt24 lt46 lt67 hp u4 a4)
  have u6 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u5 u0)
  have u7 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 u6 a3 hp)
  have u8 : ctx.σ 3 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 8 lt01 lt13 lt35 lt58 u6 a1 hp)
  have u9 : ctx.σ 1 2 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 hp u7 a0)
  have u10 : ctx.σ 2 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u2 u9 hp)
  have u11 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u4 u10 hp)
  c010 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 a2 u8 u11
private lemma r4 (ctx : Ctx) : ctx.σ 1 3 5 = false → ctx.σ 4 6 7 = true → ctx.σ 3 5 6 = true → ctx.σ 1 2 3 = false → ctx.σ 6 7 8 = false → ctx.σ 3 4 6 = false → ctx.σ 0 5 6 = true → ctx.σ 1 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  have u0 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 a3 a7 hp)
  have u1 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp a7 a5)
  have u2 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r3 ctx hp a0 a5 a6 a1 a7 u0)
  have u3 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp u2 a4)
  have u4 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 8 lt01 lt13 lt35 lt58 hp a0 u3)
  have u5 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u4 hp u1)
  have u6 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 6 7 lt02 lt24 lt46 lt67 u5 hp a1)
  have u7 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 8 lt12 lt23 lt35 lt58 a3 hp u3)
  c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u7 u6 a2
private lemma r5 (ctx : Ctx) : ctx.σ 5 6 7 = false → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 5 6 7 8 lt05 lt56 lt67 lt78 hp a0 a2)
  have u1 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 5 6 7 8 lt15 lt56 lt67 lt78 hp a0 a2)
  have u2 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 hp a0 a2)
  have u3 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp a0 a2)
  have u4 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp a0 a2)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u6 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u5 hp u2)
  have u7 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 7 8 lt12 lt25 lt57 lt78 u6 hp a1)
  have u8 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r1 ctx hp u4 a1 a2)
  have u9 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r2 ctx hp u8 u0 u4 u1 u7 u2)
  have u10 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u5 hp u9)
  have u11 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u9 hp u8)
  have u12 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r4 ctx hp u8 u3 u10 a2 u11 u0 u1)
  have u13 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 1 2 3 5 lt12 lt23 lt35 u6 hp u12)
  have u14 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp u12 u3)
  have u15 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 7 lt01 lt12 lt26 lt67 u5 u14 hp)
  have u16 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 2 4 6 7 lt24 lt46 lt67 hp u8 u15)
  have u17 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 6 7 lt24 lt46 lt67 hp u8 u16)
  c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u13 u17 u3
private lemma r6 (ctx : Ctx) : ctx.σ 1 3 4 = false → ctx.σ 4 5 6 = false → ctx.σ 5 7 8 = false → ctx.σ 2 3 4 = true → ctx.σ 3 4 6 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 a0 hp a1)
  have u1 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 8 lt13 lt34 lt46 lt68 a0 a4 hp)
  have u2 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 a3 u0 hp)
  c010 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u2 u1 a2
private lemma r7 (ctx : Ctx) : ctx.σ 1 2 7 = false → ctx.σ 0 1 3 = false → ctx.σ 4 5 6 = false → ctx.σ 5 7 8 = false → ctx.σ 4 5 7 = true → ctx.σ 1 3 5 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 a0 a5 hp)
  have u1 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 a0 hp a4)
  have u2 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u1 a2)
  have u3 : ctx.σ 3 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 6 8 lt01 lt13 lt36 lt68 a1 u2 hp)
  c010 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u0 u3 a3
private lemma r8 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 1 2 5 = false → ctx.σ 2 3 6 = true → ctx.σ 5 7 8 = false → ctx.σ 0 2 4 = false → ctx.σ 3 4 6 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 3 4 6 lt23 lt34 lt46 hp a5 a2)
  have u1 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 5 6 lt34 lt45 lt56 a5 a0 hp)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r6 ctx hp a0 a3 u0 a5)
  have u4 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp a4 u3)
  have u5 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 u4 hp u1)
  have u6 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a1 u3 hp)
  have u7 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 u6 a0 hp)
  have u8 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u6 hp a3)
  have u9 : ctx.σ 1 2 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r7 ctx hp u4 a0 a3 u8 u5)
  have u10 : ctx.σ 2 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u2 u9 hp)
  have u11 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 a2 u10 hp)
  have u12 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 6 8 lt01 lt13 lt36 lt68 u4 hp u11)
  have u13 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 a1 u12 hp)
  c110 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u13 u10 u7
private lemma r9 (ctx : Ctx) : ctx.σ 1 3 4 = true → ctx.σ 3 4 6 = false → ctx.σ 2 4 6 = true → ctx.σ 5 6 7 = true → ctx.σ 1 3 5 = false → ctx.σ 0 2 4 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp a5 a0)
  have u1 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 u0 a4 hp)
  have u2 : ctx.σ 3 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 8 lt01 lt13 lt35 lt58 u0 a4 hp)
  have u3 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u1 a3)
  have u4 : ctx.σ 1 2 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 hp a0 u3)
  have u5 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 a1 u2 hp)
  have u6 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 a2 hp u5)
  have u7 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 hp u4 u6)
  hsym ctx u7
private lemma r10 (ctx : Ctx) : ctx.σ 3 4 6 = false → ctx.σ 2 4 6 = true → ctx.σ 6 7 8 = false → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 2 3 4 6 lt23 lt34 lt46 hp a0 a1)
  have u1 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 3 4 6 lt23 lt34 lt46 hp a0 u0)
  have u2 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 a0 hp a2)
  have u3 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 6 7 lt02 lt24 lt46 lt67 hp a1 u2)
  have u4 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 hp a1 u2)
  have u5 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 a1 hp u2)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 7 lt01 lt12 lt25 lt57 u6 hp u5)
  have u8 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a3 a2)
  have u9 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r8 ctx hp u7 u0 a3 u3 a0)
  have u10 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp u9 u8)
  have u11 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u3 u10)
  have u12 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u11 hp a3)
  have u13 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u4 hp u10)
  have u14 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r9 ctx hp a0 a1 u8 u13 u3)
  have u15 : ctx.σ 1 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 u14 hp a0)
  have u16 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 8 lt01 lt15 lt56 lt68 u11 u15 hp)
  have u17 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u14 u12 hp)
  have u18 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u1 u17 hp)
  c110 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u9 u18 u16
private lemma r11 (ctx : Ctx) : ctx.σ 4 5 6 = true → ctx.σ 2 4 6 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r1 ctx hp a0 a2 a3)
  have u2 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp a1 u1)
  have u3 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u0 hp u2)
  have u4 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a2 a3)
  have u5 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp a0 u4)
  have u6 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u3 hp u5)
  have u7 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u6 hp u1)
  r10 ctx u7 a1 a3 a2
private lemma r12 (ctx : Ctx) : ctx.σ 5 6 8 = true → ctx.σ 3 7 8 = false → ctx.σ 3 5 7 = true → ctx.σ 2 4 6 = true → ctx.σ 1 2 5 = false → ctx.σ 2 3 4 = false → ctx.σ 2 7 8 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 =>
  have u0 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 a3 a6 hp)
  have u1 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 hp a6 a0)
  have u2 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 a4 hp u1)
  have u3 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 8 lt01 lt14 lt46 lt68 hp u2 u0)
  have u4 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u3 hp a5)
  have u5 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 7 lt02 lt23 lt35 lt57 u4 hp a2)
  have u6 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u5 a3 hp)
  c110 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u6 a1 a0
private lemma r13 (ctx : Ctx) : ctx.σ 3 5 6 = true → ctx.σ 2 3 7 = true → ctx.σ 4 5 6 = false → ctx.σ 2 3 4 = false → ctx.σ 5 6 8 = true → ctx.σ 5 6 7 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 hp a0 a5)
  have u1 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 a0 hp a4)
  have u2 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 7 8 lt02 lt23 lt37 lt78 hp a1 u1)
  have u3 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u2 a3)
  have u4 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 u3 hp a2)
  have u5 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u4 u0)
  c111 ctx 1 2 3 7 8 lt12 lt23 lt37 lt78 u5 a1 u1
private lemma r14 (ctx : Ctx) : ctx.σ 3 5 6 = false → ctx.σ 1 3 5 = false → ctx.σ 5 7 8 = false → ctx.σ 4 5 6 = false → ctx.σ 2 3 4 = false → ctx.σ 2 4 6 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 hp a1 a0)
  have u1 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 a1 hp a0)
  have u2 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 7 8 lt13 lt35 lt57 lt78 a1 hp a2)
  have u3 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a5 a0)
  have u4 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 1 2 3 5 lt12 lt23 lt35 hp u3 a1)
  have u5 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 2 3 5 lt12 lt23 lt35 hp u3 u4)
  have u6 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 7 lt02 lt23 lt35 lt57 hp u3 u2)
  have u7 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u6 a4)
  have u8 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 u7 hp a3)
  have u9 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 8 lt01 lt14 lt46 lt68 u7 u1 hp)
  have u10 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u6 a4 hp)
  have u11 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u10 hp u9)
  have u12 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u0 hp u11)
  have u13 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 2 3 7 lt12 lt23 lt37 u5 u12 hp)
  have u14 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u13 u8 hp)
  c010 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u14 u9 a2
private lemma r15 (ctx : Ctx) : ctx.σ 2 3 7 = false → ctx.σ 1 2 5 = false → ctx.σ 6 7 8 = false → ctx.σ 5 6 7 = true → ctx.σ 2 4 6 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a0 a4 hp)
  have u1 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 6 7 8 lt14 lt46 lt67 lt78 hp u0 a2)
  have u2 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 a1 u1 hp)
  c011 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 a0 u2 a3
private lemma r16 (ctx : Ctx) : ctx.σ 1 3 5 = false → ctx.σ 2 3 4 = false → ctx.σ 6 7 8 = false → ctx.σ 2 4 6 = true → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a4 a2)
  have u2 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r11 ctx hp a3 a4 a2)
  have u3 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r14 ctx hp a0 a4 u2 a1 a3)
  have u4 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 6 7 lt03 lt35 lt56 lt67 hp u3 u1)
  have u5 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 u4 hp)
  have u6 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 hp u3 u1)
  have u7 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r15 ctx hp u5 a2 u1 a3)
  have u8 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u0 hp u7)
  have u9 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u8 hp u6)
  have u10 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 hp u9 u2)
  have u11 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u10 hp a1)
  have u12 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 7 8 lt02 lt23 lt37 lt78 u11 u7 hp)
  have u13 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 8 lt14 lt45 lt56 lt68 u9 u2 hp)
  c110 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u3 u12 u13
private lemma r17 (ctx : Ctx) : ctx.σ 2 3 4 = false → ctx.σ 1 3 4 = false → ctx.σ 2 4 6 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 _a1 a2 a3 a4 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a3 a4)
  have u2 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r16 ctx hp a0 a4 a2 a3)
  have u3 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u2 hp u1)
  have u4 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a2 u3)
  have u5 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 hp u4)
  have u6 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 8 lt12 lt23 lt34 lt48 u5 a0 hp)
  have u7 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 u6 u3 hp)
  have u8 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u6 hp a3)
  have u9 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 5 7 lt23 lt35 lt57 u4 u8 hp)
  have u10 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 5 7 lt23 lt35 lt57 u9 u8 hp)
  have u11 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 7 lt01 lt12 lt25 lt57 u0 hp u10)
  have u12 : ctx.σ 1 2 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 hp u2 u8)
  have u13 : ctx.σ 2 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u0 u12 hp)
  have u14 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u4 u13 hp)
  have u15 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 3 5 7 8 lt35 lt57 lt78 u8 hp u14)
  r12 ctx u7 u15 u8 a2 u11 a0 u13
private lemma r18 (ctx : Ctx) : ctx.σ 1 3 4 = false → ctx.σ 2 4 6 = true → ctx.σ 6 7 8 = false → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a3 a2)
  have u2 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r10 ctx hp a1 a2 a3)
  have u3 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r11 ctx hp a1 a3 a2)
  have u4 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 5 6 lt24 lt45 lt56 hp u3 a1)
  have u5 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 3 4 5 6 lt34 lt45 lt56 hp u3 u2)
  have u6 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r17 ctx hp a0 a1 a3 a2)
  have u7 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 5 lt23 lt34 lt45 u6 u4 hp)
  have u8 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u6 hp u2)
  have u9 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 6 7 lt02 lt25 lt56 lt67 hp u8 u1)
  have u10 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u6 u5 hp)
  have u11 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 4 5 7 8 lt45 lt57 lt78 u10 a3 hp)
  have u12 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 7 8 lt45 lt57 lt78 u11 a3 hp)
  have u13 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 7 8 lt14 lt45 lt57 lt78 hp u10 a3)
  have u14 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u9 u13)
  have u15 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u14 hp u12)
  have u16 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u6 u2 hp)
  have u17 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 1 4 6 7 lt14 lt46 lt67 hp u16 u15)
  have u18 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u7 hp u1)
  have u19 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u17 u18)
  have u20 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u9 u19)
  have u21 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 8 lt01 lt13 lt34 lt48 u20 a0 hp)
  have u22 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u6 hp u21)
  have u23 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u0 hp u22)
  have u24 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 u23 u19 hp)
  c100 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u21 u24 a3
private lemma r19 (ctx : Ctx) : ctx.σ 2 4 6 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u0 hp a0)
  have u2 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r10 ctx hp a0 a2 a1)
  have u3 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r11 ctx hp a0 a1 a2)
  have u4 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 3 4 5 6 lt34 lt45 lt56 hp u3 u2)
  have u5 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r18 ctx hp a0 a2 a1)
  have u6 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 1 2 3 4 lt12 lt23 lt34 u1 hp u5)
  have u7 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u5 u4)
  have u8 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u0 u7 hp)
  c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u6 u8 u2
private lemma r20 (ctx : Ctx) : ctx.σ 1 2 5 = true → ctx.σ 2 3 5 = true → ctx.σ 1 2 3 = false → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 _a1 a2 a3 a4 =>
  have u0 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 1 2 3 5 lt12 lt23 lt35 a2 hp a0)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 hp a0)
  have u3 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u1 a0 hp)
  have u4 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 7 lt01 lt12 lt25 lt57 u1 a0 hp)
  have u5 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 hp u4 a3)
  have u6 : ctx.σ 1 2 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 1 2 3 8 lt12 lt23 lt38 a2 u5 hp)
  have u7 : ctx.σ 1 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 1 2 3 8 lt12 lt23 lt38 u6 u5 hp)
  have u8 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 3 5 8 lt13 lt35 lt58 u0 hp u7)
  have u9 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 5 7 8 lt35 lt57 lt78 u8 a3 hp)
  have u10 : ctx.σ 1 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 3 4 8 lt12 lt23 lt34 lt48 a2 hp u5)
  have u11 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 7 8 lt12 lt23 lt37 lt78 a2 hp u9)
  have u12 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 2 3 5 7 lt23 lt35 lt57 u11 hp u4)
  have u13 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u11 u3 hp)
  have u14 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 u2 hp u13)
  have u15 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 hp u12 a3)
  have u16 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 8 lt12 lt23 lt34 lt48 a2 hp u15)
  have u17 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u16 u3 hp)
  have u18 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u16 u4 hp)
  have u19 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u17 hp a4)
  have u20 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp u4 u19)
  have u21 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u12 hp a3)
  have u22 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 8 lt12 lt23 lt36 lt68 a2 hp u21)
  have u23 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u22 hp u14)
  have u24 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 1 2 4 5 lt12 lt24 lt45 a0 u23 hp)
  have u25 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 4 5 8 lt14 lt45 lt58 u24 hp u10)
  have u26 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 7 8 lt45 lt57 lt78 u25 a3 hp)
  have u27 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 hp u23)
  have u28 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 4 7 8 lt03 lt34 lt47 lt78 hp u18 u26)
  have u29 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u27 hp u20)
  have u30 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 6 8 lt01 lt13 lt36 lt68 hp u29 u21)
  have u31 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 0 1 3 4 lt01 lt13 lt34 u30 u28 hp)
  have u32 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 4 5 7 lt01 lt14 lt45 lt57 u31 u24 hp)
  have u33 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 8 lt12 lt24 lt46 lt68 u27 u20 hp)
  c010 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u32 u33 a3
private lemma r21 (ctx : Ctx) : ctx.σ 2 3 6 = true → ctx.σ 4 5 7 = true → ctx.σ 3 4 6 = false → ctx.σ 5 7 8 = false → ctx.σ 1 2 5 = false → ctx.σ 4 5 6 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a0 hp a5)
  have u1 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 7 lt02 lt24 lt45 lt57 hp u0 a1)
  r8 ctx a5 a4 a0 a3 u1 a2
private lemma r22 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 3 5 6 = false → ctx.σ 5 7 8 = false → ctx.σ 3 4 6 = false → ctx.σ 1 2 5 = false → ctx.σ 2 3 4 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp a5)
  have u2 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u1 hp a1)
  have u3 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r6 ctx hp a0 a2 a5 a3)
  have u4 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a4 u3 hp)
  have u5 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u4 hp a2)
  have u6 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r21 ctx hp u5 a3 a2 a4 a0)
  have u7 : ctx.σ 3 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 8 lt12 lt23 lt36 lt68 u1 u6 hp)
  have u8 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 u4 u7 hp)
  have u9 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp u7 a2)
  have u10 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u2 hp u9)
  have u11 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 hp u10)
  have u12 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u11 hp a0)
  have u13 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 7 lt02 lt24 lt45 lt57 hp u12 u5)
  have u14 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u13 u3)
  have u15 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 u14 hp a1)
  have u16 : ctx.σ 1 2 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 hp u15 u9)
  have u17 : ctx.σ 2 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u0 u16 hp)
  c110 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 u12 u17 u8
private lemma r23 (ctx : Ctx) : ctx.σ 0 2 4 = false → ctx.σ 3 5 6 = false → ctx.σ 2 3 4 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 3 4 lt02 lt23 lt34 hp a2 a0)
  have u1 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 u0 hp a1)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u2 hp a2)
  have u4 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r19 ctx hp a3 a4)
  have u5 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 4 6 7 lt02 lt24 lt46 lt67 a0 u4 hp)
  have u6 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a2 hp u5)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r20 ctx hp u1 u3 a3 a4)
  have u8 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r22 ctx hp a1 a3 u6 u7 a2)
  have u9 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 5 6 lt24 lt45 lt56 hp u8 u4)
  have u10 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp a0 u9)
  have u11 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u10 hp a3)
  have u12 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 a0 hp u9)
  have u13 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 6 8 lt03 lt35 lt56 lt68 u12 a1 hp)
  have u14 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u12 hp a3)
  have u15 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u1 hp u14)
  have u16 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u2 hp u15)
  have u17 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u16 hp u9)
  have u18 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 hp u17 a1)
  have u19 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u18 a0 hp)
  have u20 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u19 u11 hp)
  have u21 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 a2 u20 hp)
  c110 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u8 u21 u13
private lemma r24 (ctx : Ctx) : ctx.σ 1 3 5 = false → ctx.σ 0 2 4 = true → ctx.σ 4 5 6 = true → ctx.σ 2 3 5 = true → ctx.σ 3 5 6 = false → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 8 lt13 lt35 lt56 lt68 a0 a4 hp)
  have u1 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 7 8 lt13 lt35 lt57 lt78 a0 hp a5)
  have u2 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 a3 hp u1)
  have u3 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 a1 u2 hp)
  c110 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a2 u3 u0
private lemma r25 (ctx : Ctx) : ctx.σ 3 5 6 = false → ctx.σ 2 3 4 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 a0 hp a3)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a1)
  have u3 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u2 hp a0)
  have u4 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r19 ctx hp a2 a3)
  have u5 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u4 hp a3)
  have u6 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a1 hp u5)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r20 ctx hp u3 u2 a2 a3)
  have u8 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r22 ctx hp a0 a2 u6 u7 a1)
  have u9 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 5 6 lt24 lt45 lt56 hp u8 u4)
  have u10 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 hp u8 u0)
  have u11 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r23 ctx hp a0 a1 a2 a3)
  have u12 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r24 ctx hp u11 u8 u3 a0 a2)
  have u13 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u10 u12)
  have u14 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u12 u9)
  have u15 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u1 u14 hp)
  have u16 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u3 u15 hp)
  have u17 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u15 hp u0)
  have u18 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u7 hp u17)
  have u19 : ctx.σ 3 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 6 8 lt01 lt13 lt36 lt68 u13 u18 hp)
  c010 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u16 u19 a2
private lemma r26 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a1 a2)
  have u2 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r19 ctx hp a1 a2)
  have u3 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u2 hp a2)
  have u4 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a0 hp u3)
  have u5 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r25 ctx hp a0 a1 a2)
  have u6 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 3 4 5 6 lt34 lt45 lt56 u4 hp u5)
  have u7 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u2 u5)
  have u8 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u5 u1)
  have u9 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 4 7 lt23 lt34 lt47 a0 u8 hp)
  have u10 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 4 7 lt23 lt34 lt47 u9 u8 hp)
  have u11 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 hp u10)
  have u12 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 7 lt02 lt23 lt34 lt47 hp a0 u8)
  have u13 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u12 u7)
  have u14 : ctx.σ 1 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u11 hp u2)
  have u15 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 8 lt01 lt15 lt56 lt68 u13 u14 hp)
  have u16 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 a0 u8 hp)
  c110 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u6 u16 u15
private lemma r27 (ctx : Ctx) : ctx.σ 4 5 6 = true → ctx.σ 5 7 8 = false → ctx.σ 5 6 7 = true → ctx.σ 2 3 4 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 hp a0 a2)
  have u1 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp a0 a2)
  have u2 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp a3 u1)
  have u3 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u4 : ctx.σ 2 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u3 u2 hp)
  have u5 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u3 u2 hp)
  have u6 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u3 u0 hp)
  have u7 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 7 8 lt12 lt25 lt57 lt78 u6 hp a1)
  have u8 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 a3 u7 hp)
  have u9 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u4 hp a2)
  have u10 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 8 lt12 lt25 lt56 lt68 u6 u9 hp)
  have u11 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a0 hp u10)
  have u12 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 7 8 lt03 lt34 lt47 lt78 hp u8 u11)
  have u13 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u3 u12 hp)
  have u14 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u12 u1)
  have u15 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u14 hp a1)
  have u16 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u13 u15 hp)
  c011 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u5 u16 u11
private lemma r28 (ctx : Ctx) : ctx.σ 1 2 4 = true → ctx.σ 3 4 5 = true → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp a0)
  have u2 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 a0 hp)
  have u3 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 7 lt03 lt34 lt45 lt57 u1 a1 hp)
  c000 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 u2 u3 a2
private lemma r29 (ctx : Ctx) : ctx.σ 5 7 8 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r5 ctx hp a0 a1)
  have u2 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r19 ctx hp a0 a1)
  have u3 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r26 ctx hp a0 a1)
  have u4 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r27 ctx hp a0 u1 u3)
  have u5 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u3 hp u4)
  have u6 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r28 ctx hp u5 a0)
  have u7 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u6 hp u4)
  have u8 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 8 lt12 lt24 lt46 lt68 u6 u2 hp)
  have u9 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u8 a0)
  have u10 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 hp u7 u9)
  have u11 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u0 hp u10)
  have u12 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u11 u3 hp)
  have u13 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u12 hp u8)
  have u14 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 7 8 lt23 lt37 lt78 u10 u13 hp)
  have u15 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 7 8 lt23 lt37 lt78 u14 u13 hp)
  have u16 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u0 hp u15)
  have u17 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 7 8 lt02 lt23 lt37 lt78 hp u10 u13)
  have u18 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u17 u3)
  have u19 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 u18 hp u4)
  c011 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u16 u19 u9
private lemma r30 (ctx : Ctx) : ctx.σ 2 3 5 = false → ctx.σ 3 5 6 = false → ctx.σ 6 7 8 = false → ctx.σ 2 4 7 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp a0 a1)
  have u1 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a0 hp a1)
  have u2 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 a0 a3 hp)
  have u3 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 a0 a1 hp)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 2 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 7 lt01 lt12 lt23 lt37 u4 u0 hp)
  have u6 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u4 u0 hp)
  have u7 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u4 hp a3)
  have u8 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 8 lt12 lt24 lt46 lt68 u7 u1 hp)
  have u9 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u6 a3 hp)
  have u10 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u9 u3)
  have u11 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u7 hp u10)
  have u12 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u5 u11 hp)
  have u13 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u12 u8 hp)
  have u14 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 hp u2 u13)
  have u15 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u4 u14 hp)
  have u16 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 hp u14 a1)
  have u17 : ctx.σ 1 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 u16 hp a2)
  have u18 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u15 u17 hp)
  c011 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u6 u18 u13
private lemma r31 (ctx : Ctx) : ctx.σ 2 3 4 = false → ctx.σ 3 5 6 = false → ctx.σ 6 7 8 = false → ctx.σ 2 3 5 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 hp a3)
  have u2 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u1 a0 hp)
  have u3 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 8 lt12 lt23 lt34 lt48 u1 a0 hp)
  have u4 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u3 hp a2)
  have u5 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a2)
  have u6 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 a3 hp u5)
  have u7 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u2 u6 hp)
  have u8 : ctx.σ 0 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 4 6 7 8 lt04 lt46 lt67 lt78 hp u7 a2)
  have u9 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 6 7 8 lt14 lt46 lt67 lt78 hp u7 a2)
  have u10 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u1 u9 hp)
  have u11 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u9 a1)
  have u12 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u10 hp u4)
  have u13 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 5 7 8 lt25 lt57 lt78 u12 u5 hp)
  have u14 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 5 7 8 lt25 lt57 lt78 u13 u5 hp)
  have u15 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u0 hp u14)
  have u16 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 7 8 lt02 lt25 lt57 lt78 hp u12 u5)
  have u17 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u16 u11)
  have u18 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 u17 u8 hp)
  c011 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u15 u18 u4
private lemma r32 (ctx : Ctx) : ctx.σ 4 6 7 = false → ctx.σ 1 2 7 = false → ctx.σ 6 7 8 = false → ctx.σ 0 2 5 = false → ctx.σ 3 5 6 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 4 6 7 8 lt46 lt67 lt78 a0 a2 hp)
  have u1 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 6 7 8 lt46 lt67 lt78 u0 a2 hp)
  have u2 : ctx.σ 0 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 4 6 7 8 lt04 lt46 lt67 lt78 hp a0 a2)
  have u3 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 6 7 8 lt14 lt46 lt67 lt78 hp a0 a2)
  have u4 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u3 a4)
  have u5 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp a3 u4)
  have u6 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 u5 u2 hp)
  have u7 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 a1 u6 hp)
  have u8 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 hp a0 a2)
  have u9 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 3 4 5 6 lt34 lt45 lt56 hp a4 u8)
  have u10 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 a3 hp u9)
  have u11 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 4 7 8 lt03 lt34 lt47 lt78 u10 hp u1)
  have u12 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 a1 hp u11)
  have u13 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 8 lt01 lt13 lt34 lt48 u5 u12 hp)
  c100 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u13 u7 a2
private lemma r33 (ctx : Ctx) : ctx.σ 3 6 7 = false → ctx.σ 0 2 5 = false → ctx.σ 4 5 6 = false → ctx.σ 1 4 6 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 0 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 6 7 8 lt03 lt36 lt67 lt78 hp a0 a4)
  have u1 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 hp u0 a3)
  have u2 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 a1 hp)
  have u3 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u2 a2)
  c000 ctx 1 3 6 7 8 lt13 lt36 lt67 lt78 u3 a0 a4
private lemma r34 (ctx : Ctx) : ctx.σ 2 5 7 = true → ctx.σ 3 5 7 = false → ctx.σ 6 7 8 = false → ctx.σ 4 5 7 = false → ctx.σ 4 5 6 = false → ctx.σ 3 5 6 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 2 3 5 7 lt23 lt35 lt57 hp a1 a0)
  have u1 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 3 5 7 lt23 lt35 lt57 hp a1 u0)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 7 lt01 lt12 lt25 lt57 u2 hp a0)
  have u4 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a2)
  have u5 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 5 7 8 lt25 lt57 lt78 a0 u4 hp)
  have u6 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 5 7 8 lt25 lt57 lt78 u5 u4 hp)
  have u7 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u2 hp u6)
  have u8 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 7 8 lt02 lt25 lt57 lt78 hp a0 u4)
  have u9 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r31 ctx hp a5 a2 u1)
  have u10 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r32 ctx hp u7 a2 u8 a5)
  have u11 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u7 hp u10)
  have u12 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u9 hp u10)
  have u13 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r33 ctx hp u8 a4 u11 a2)
  have u14 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u13 a3)
  have u15 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u8 hp u14)
  have u16 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 hp u15 u12)
  have u17 : ctx.σ 1 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 u16 hp a2)
  have u18 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u3 hp u14)
  have u19 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 hp u18 u12)
  have u20 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u19 u8 hp)
  c001 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u20 u17 a1
private lemma r35 (ctx : Ctx) : ctx.σ 3 5 6 = false → ctx.σ 4 5 6 = false → ctx.σ 6 7 8 = false → ctx.σ 2 4 7 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 a0 hp a2)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u1 hp a3)
  have u3 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u2 hp a1)
  have u4 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a2)
  have u5 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 u3 hp u4)
  have u6 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r30 ctx hp a0 a2 a3)
  have u7 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u1 hp u6)
  have u8 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u6 hp u4)
  have u9 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r31 ctx hp a0 a2 u6)
  have u10 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r34 ctx hp u8 a2 u5 a1 a0)
  have u11 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 5 6 7 lt25 lt56 lt67 hp u0 u10)
  have u12 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u9 u11 hp)
  have u13 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u9 u10 hp)
  have u14 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u12 hp a2)
  have u15 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp u10 u14)
  have u16 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u2 hp u15)
  have u17 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 6 7 8 lt13 lt36 lt67 lt78 u16 hp a2)
  have u18 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 hp u10 u17)
  have u19 : ctx.σ 3 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 8 lt12 lt23 lt36 lt68 u7 u18 hp)
  have u20 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u17 u5)
  have u21 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 hp u9 u20)
  have u22 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 hp u21 u18)
  have u23 : ctx.σ 1 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 u22 hp a2)
  have u24 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 hp u23 u10)
  have u25 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u1 u24 hp)
  have u26 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 a3 u25 hp)
  c010 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u13 u19 u26
private lemma r36 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 2 4 7 = true → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a0 hp a2)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u1 hp a1)
  have u3 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u2 hp a0)
  have u4 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a2)
  have u5 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 5 6 7 8 lt56 lt67 lt78 u0 u4 hp)
  have u6 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r35 ctx hp a0 a2 a1)
  have u7 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 6 7 lt03 lt35 lt56 lt67 hp u6 u0)
  have u8 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u1 u7 hp)
  have u9 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 hp u7 u3)
  have u10 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 hp u6 u0)
  have u11 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 2 3 4 5 lt23 lt34 lt45 hp u3 u10)
  have u12 : ctx.σ 2 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r13 ctx u6 hp a0 u11 u5 u0)
  have u13 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u12 hp u0)
  have u14 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u8 hp u13)
  have u15 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 6 7 8 lt14 lt46 lt67 lt78 u14 hp a2)
  have u16 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u12 hp u15)
  have u17 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 hp u9 u16)
  have u18 : ctx.σ 1 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 u17 hp a2)
  have u19 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 hp u18 u12)
  have u20 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u1 u19 hp)
  have u21 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u8 u18 hp)
  c011 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u20 u21 u4
private lemma r37 (ctx : Ctx) : ctx.σ 2 4 7 = true → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 hp a0)
  have u2 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a1)
  have u3 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 5 6 7 8 lt56 lt67 lt78 hp a1 u2)
  have u4 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 5 6 7 8 lt56 lt67 lt78 hp a1 u3)
  have u5 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r36 ctx hp a0 a1)
  have u6 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 4 5 6 7 lt45 lt56 lt67 u5 u4 hp)
  have u7 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 4 5 7 lt24 lt45 lt57 a0 u6 hp)
  have u8 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 5 7 8 lt25 lt57 lt78 u7 u2 hp)
  have u9 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 5 7 8 lt25 lt57 lt78 u8 u2 hp)
  have u10 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 4 5 6 8 lt45 lt56 lt68 u5 u3 hp)
  have u11 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 4 5 7 8 lt45 lt57 lt78 u10 u2 hp)
  have u12 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 7 8 lt01 lt12 lt27 lt78 u0 hp u9)
  have u13 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 hp a0 u11)
  have u14 : ctx.σ 1 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u12 hp u4)
  have u15 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 hp a0 u11)
  have u16 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u0 hp u15)
  have u17 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp u5 u4)
  have u18 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u13 u17)
  have u19 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 0 1 5 6 lt01 lt15 lt56 u18 u14 hp)
  have u20 : ctx.σ 1 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 u19 hp a1)
  have u21 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u1 hp u17)
  have u22 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u16 u20 hp)
  have u23 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u21 u20 hp)
  have u24 : ctx.σ 3 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 3 5 7 8 lt35 lt57 lt78 u23 u2 hp)
  have u25 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 3 5 7 8 lt35 lt57 lt78 u24 u2 hp)
  have u26 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 7 8 lt02 lt23 lt37 lt78 hp u22 u25)
  have u27 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 hp u23 u2)
  have u28 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 u26 u27 hp)
  have u29 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u28 u4)
  have u30 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 hp u29 u11)
  have u31 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u26 u30 hp)
  c111 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u31 u5 u4
private lemma r38 (ctx : Ctx) : ctx.σ 1 6 7 = true → ctx.σ 1 2 5 = false → ctx.σ 5 7 8 = true → ctx.σ 2 4 7 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 hp a0 a3)
  have u1 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 a1 a0 hp)
  have u2 : ctx.σ 2 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 hp u1 a2)
  have u3 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 hp u0 u2)
  hsym ctx u3
private lemma r39 (ctx : Ctx) : ctx.σ 0 4 5 = false → ctx.σ 3 5 6 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 a1 hp a2)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 a0 hp)
  have u3 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a2)
  have u4 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r37 ctx hp a2)
  have u5 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u4 hp u0)
  have u6 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 1 2 5 6 lt12 lt25 lt56 u2 u5 hp)
  have u7 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u2 hp u5)
  have u8 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 6 7 8 lt12 lt26 lt67 lt78 u6 hp a2)
  have u9 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 6 7 8 lt13 lt36 lt67 lt78 u7 hp a2)
  have u10 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp u4 u9)
  have u11 : ctx.σ 1 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r38 ctx hp u2 u3 u4)
  have u12 : ctx.σ 0 1 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 hp u11 a2)
  have u13 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u12 hp u10)
  have u14 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 u12 hp a1)
  have u15 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u13 a0 hp)
  have u16 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u14 hp u3)
  c001 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u15 u8 u16
private lemma r40 (ctx : Ctx) : ctx.σ 3 6 7 = true → ctx.σ 2 3 4 = true → ctx.σ 0 1 6 = true → ctx.σ 2 4 7 = false → ctx.σ 4 5 7 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp a3 a0)
  have u1 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 a2 hp u0)
  have u2 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u1 a1 hp)
  c001 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u2 a0 a4
private lemma r41 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 0 1 6 = true → ctx.σ 6 7 8 = false → ctx.σ 4 5 6 = false → ctx.σ 4 5 7 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a3 hp a2)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a0)
  have u3 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r36 ctx a3 hp a2)
  have u4 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 2 4 5 7 lt24 lt45 lt57 u3 a4 hp)
  have u5 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 5 6 7 lt25 lt56 lt67 hp u0 u4)
  have u6 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a0 u5 hp)
  have u7 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u6 hp a2)
  have u8 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 6 7 lt24 lt46 lt67 hp u7 u3)
  have u9 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r40 ctx hp a0 a1 u3 a4)
  have u10 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u2 hp u9)
  have u11 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 6 7 8 lt13 lt36 lt67 lt78 hp u9 a2)
  have u12 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 hp u11 u8)
  have u13 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 u12 hp)
  c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u10 u13 a3
private lemma r42 (ctx : Ctx) : ctx.σ 0 1 6 = true → ctx.σ 3 5 6 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 a0 hp a1)
  have u1 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 a1 hp a2)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a2)
  have u4 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u0 hp u3)
  have u5 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r37 ctx hp a2)
  have u6 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u5 hp u1)
  have u7 : ctx.σ 0 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 a0 hp u6)
  have u8 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r39 ctx hp a1 a2)
  have u9 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 u8 hp u1)
  have u10 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 7 8 lt04 lt45 lt57 lt78 u8 hp u3)
  have u11 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r41 ctx hp a0 a2 u9 u10)
  have u12 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u11 hp u9)
  have u13 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r31 ctx u11 a1 a2 hp)
  have u14 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 2 3 5 lt02 lt23 lt35 hp u13 u7)
  have u15 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 0 1 2 3 lt01 lt12 lt23 u2 u14 hp)
  have u16 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u15 hp u12)
  have u17 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u13 hp a1)
  have u18 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u13 hp u4)
  have u19 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 6 7 8 lt12 lt26 lt67 lt78 hp u18 a2)
  have u20 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 1 2 4 6 lt12 lt24 lt46 hp u17 u19)
  have u21 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u2 hp u20)
  have u22 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u19 u16 hp)
  have u23 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 6 7 lt03 lt34 lt46 lt67 u21 u22 hp)
  c000 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u17 u23 a2
private lemma r43 (ctx : Ctx) : ctx.σ 3 5 6 = false → ctx.σ 6 7 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a1)
  have u2 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r37 ctx hp a1)
  have u3 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r39 ctx hp a0 a1)
  have u4 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 7 8 lt04 lt45 lt57 lt78 u3 hp u1)
  have u5 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r42 ctx hp a0 a1)
  have u6 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u5)
  have u7 : ctx.σ 1 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 u5 hp a1)
  have u8 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 6 7 8 lt02 lt26 lt67 lt78 u6 hp a1)
  have u9 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 hp u7 u2)
  have u10 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 u9 hp)
  c001 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u10 u8 u4
private lemma r44 (ctx : Ctx) : ctx.σ 6 7 8 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx hp a0)
  have u2 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 5 6 7 8 lt56 lt67 lt78 hp a0 u1)
  have u3 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 5 6 7 8 lt56 lt67 lt78 hp a0 u2)
  have u4 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r37 ctx hp a0)
  have u5 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u4 hp u3)
  have u6 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r43 ctx hp a0)
  have u7 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 6 7 lt03 lt35 lt56 lt67 hp u6 u3)
  have u8 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 u7 hp)
  have u9 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 1 2 5 6 lt12 lt25 lt56 u8 u5 hp)
  have u10 : ctx.σ 1 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 1 2 5 6 lt12 lt25 lt56 u9 u5 hp)
  have u11 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 6 7 8 lt12 lt26 lt67 lt78 u9 hp a0)
  have u12 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 2 4 6 7 lt24 lt46 lt67 hp u11 u4)
  have u13 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u6 u3)
  have u14 : ctx.σ 1 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r38 ctx hp u8 u1 u4)
  have u15 : ctx.σ 0 1 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 hp u14 a0)
  have u16 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 1 5 6 lt01 lt15 lt56 hp u10 u15)
  have u17 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u15 hp u12)
  have u18 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u17 u7 hp)
  have u19 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u18 u11 hp)
  have u20 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 4 5 7 8 lt45 lt57 lt78 u19 u1 hp)
  have u21 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 4 5 7 8 lt45 lt57 lt78 u20 u1 hp)
  have u22 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 7 8 lt03 lt34 lt47 lt78 hp u13 u21)
  have u23 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u16 u22 hp)
  c111 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u23 u19 u1
private lemma r45 (ctx : Ctx) : ctx.σ 2 4 6 = false → ctx.σ 2 3 4 = true → ctx.σ 5 6 7 = false → ctx.σ 5 7 8 = true → ctx.σ 3 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a0 a4)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a1)
  have u3 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 u2 u0 hp)
  have u4 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 hp u3 a3)
  have u5 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 4 8 lt23 lt34 lt48 a1 u4 hp)
  have u6 : ctx.σ 2 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 4 8 lt23 lt34 lt48 u5 u4 hp)
  have u7 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 u1 hp u6)
  have u8 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 8 lt02 lt23 lt34 lt48 hp a1 u4)
  have u9 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u8 u0)
  have u10 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 7 lt01 lt15 lt56 lt67 u9 hp a2)
  c001 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u7 u10 a0
private lemma r46 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 3 5 6 = true → ctx.σ 4 6 8 = true → ctx.σ 5 6 7 = false → ctx.σ 5 7 8 = true → ctx.σ 2 4 5 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 8 lt23 lt34 lt46 lt68 a0 hp a2)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r45 ctx hp a0 a3 a4 a1)
  have u4 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u1 hp u3)
  have u5 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 6 8 lt02 lt24 lt46 lt68 hp u3 a2)
  have u6 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u5 a5)
  have u7 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 7 lt01 lt15 lt56 lt67 u6 hp a3)
  have u8 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u4 hp a5)
  have u9 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 hp u7 u0)
  have u10 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u5 u9)
  have u11 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 7 lt01 lt13 lt35 lt57 u10 u8 hp)
  have u12 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u3 hp u2)
  c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u0 u11 u12
private lemma r47 (ctx : Ctx) : ctx.σ 2 3 4 = false → ctx.σ 4 6 8 = true → ctx.σ 3 4 5 = false → ctx.σ 2 5 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 hp a0 a2)
  have u1 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp a0 a2)
  have u2 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a0 a3 hp)
  have u3 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 6 8 lt03 lt34 lt46 lt68 hp u2 a1)
  have u4 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u3 a2)
  have u5 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u2 hp a1)
  have u6 : ctx.σ 2 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 7 8 lt02 lt23 lt37 lt78 u0 hp u5)
  have u7 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u6 a3 hp)
  have u8 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 7 lt01 lt15 lt56 lt67 u4 hp u7)
  have u9 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u10 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u9 u3 hp)
  have u11 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u9 u1 hp)
  have u12 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u10 u8 hp)
  c011 ctx 2 3 4 6 8 lt23 lt34 lt46 lt68 u11 u12 a1
private lemma r48 (ctx : Ctx) : ctx.σ 5 7 8 = true → ctx.σ 2 4 5 = false → ctx.σ 0 1 6 = true → ctx.σ 4 5 7 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 7 8 lt04 lt45 lt57 lt78 hp a3 a0)
  have u1 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 a2 u0 hp)
  have u2 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 hp a3 a0)
  have u3 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a3 hp a0)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u4 u0 hp)
  have u6 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u7 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u1 hp u6)
  have u8 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u5 hp u7)
  have u9 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r47 ctx hp u3 u2 u8)
  have u10 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r46 ctx u9 hp u3 u7 a0 a1)
  have u11 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 hp u10 u7)
  have u12 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u0 u11)
  have u13 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u11 a1)
  have u14 : ctx.σ 2 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 u4 u13 hp)
  have u15 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 u14 u8 hp)
  have u16 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 u14 hp a0)
  have u17 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 u5 hp u16)
  have u18 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u12 u17 hp)
  c001 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u10 u18 u15
private lemma r49 (ctx : Ctx) : ctx.σ 3 5 6 = false → ctx.σ 1 2 3 = false → ctx.σ 2 4 5 = false → ctx.σ 5 6 8 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 5 6 8 lt35 lt56 lt68 a0 a3 hp)
  have u1 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 5 6 8 lt35 lt56 lt68 u0 a3 hp)
  have u2 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 8 lt12 lt23 lt36 lt68 a1 hp u1)
  have u3 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 8 lt13 lt35 lt56 lt68 hp a0 a3)
  have u4 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u3 a2)
  have u5 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u2 a2 hp)
  have u6 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 a0 hp a3)
  have u7 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 7 8 lt12 lt23 lt37 lt78 a1 hp u6)
  have u8 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u9 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u8 u4 hp)
  have u10 : ctx.σ 2 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 u8 u4 hp)
  have u11 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u7 u9 hp)
  have u12 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r43 ctx a0 hp)
  have u13 : ctx.σ 0 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 6 7 8 lt04 lt46 lt67 lt78 hp u11 u12)
  have u14 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 4 5 6 lt04 lt45 lt56 hp u5 u13)
  have u15 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u8 u13 hp)
  have u16 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u14 u3)
  have u17 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u16 hp u6)
  have u18 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u15 u17 hp)
  c011 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u10 u18 u12
private lemma r50 (ctx : Ctx) : ctx.σ 1 2 4 = true → ctx.σ 1 2 3 = false → ctx.σ 5 7 8 = false → ctx.σ 3 5 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 1 2 3 4 lt12 lt23 lt34 a1 hp a0)
  have u1 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 1 2 3 4 lt12 lt23 lt34 a1 hp a0)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u2 a0 hp)
  have u4 : ctx.σ 2 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 u2 a0 hp)
  have u5 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u3 a3)
  have u6 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 1 2 3 5 lt12 lt23 lt35 a1 u5 hp)
  have u7 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 1 2 3 5 lt12 lt23 lt35 u6 u5 hp)
  have u8 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 7 8 lt12 lt25 lt57 lt78 u6 hp a2)
  have u9 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u3 u8 hp)
  have u10 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r26 ctx u1 a2 hp)
  have u11 : ctx.σ 0 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 6 7 8 lt04 lt46 lt67 lt78 hp u9 u10)
  have u12 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u2 u11 hp)
  have u13 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u4 hp u10)
  have u14 : ctx.σ 1 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u12 hp u13)
  have u15 : ctx.σ 1 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 1 5 7 8 lt15 lt57 lt78 u14 a2 hp)
  have u16 : ctx.σ 1 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 3 5 8 lt13 lt35 lt58 u7 u15 hp)
  have u17 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 3 4 8 lt13 lt34 lt48 u0 hp u16)
  have u18 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 hp u14 a2)
  have u19 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u18 hp u5)
  have u20 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u19 u11 hp)
  have u21 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 a1 u20 hp)
  c011 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u17 u21 u10
private lemma r51 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 5 7 8 = false → ctx.σ 2 4 7 = false → ctx.σ 2 4 5 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp a0)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r26 ctx a0 a1 hp)
  have u3 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 a1)
  have u4 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r49 ctx hp u1 a3 u3)
  have u5 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r50 ctx hp u1 a1 u4)
  have u6 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u5 hp a3)
  have u7 : ctx.σ 1 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u5 hp a2)
  have u8 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 hp u7 a1)
  have u9 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 7 8 lt13 lt35 lt57 lt78 u6 hp a1)
  have u10 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 hp a2 u9)
  have u11 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u8 hp u10)
  have u12 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u11 a0 hp)
  have u13 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 8 lt02 lt23 lt34 lt48 u11 a0 hp)
  have u14 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u12 u9 hp)
  have u15 : ctx.σ 0 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 6 7 8 lt04 lt46 lt67 lt78 hp u14 u2)
  have u16 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u11 u15 hp)
  have u17 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u1 u16 hp)
  c011 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u13 u17 u2
private lemma r52 (ctx : Ctx) : ctx.σ 1 2 4 = false → ctx.σ 2 4 5 = false → ctx.σ 5 7 8 = false → ctx.σ 1 4 5 = false → ctx.σ 2 4 7 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 2 4 5 lt12 lt24 lt45 a0 a3 hp)
  have u1 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 a0 a1 hp)
  have u2 : ctx.σ 1 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 a0 hp a4)
  have u3 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 hp u2 a2)
  have u4 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u3 hp a1)
  have u5 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 a0 a4 hp)
  have u6 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 7 8 lt12 lt25 lt57 lt78 u0 hp a2)
  have u7 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx a2 hp)
  have u8 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u7 a2)
  have u9 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u7 u8)
  have u10 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 5 6 7 lt25 lt56 lt67 hp u9 u6)
  have u11 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r51 ctx hp a2 a4 a1)
  have u12 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u11 u10 hp)
  have u13 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u11 u6 hp)
  have u14 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 7 8 lt03 lt34 lt47 lt78 hp u13 u5)
  have u15 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u3 u14 hp)
  have u16 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u15 hp u1)
  have u17 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 6 7 8 lt03 lt36 lt67 lt78 hp u16 u7)
  have u18 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u4 u17 hp)
  have u19 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a0 u18 hp)
  c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u12 u19 u7
private lemma r53 (ctx : Ctx) : ctx.σ 4 6 7 = false → ctx.σ 3 4 5 = false → ctx.σ 5 7 8 = false → ctx.σ 0 1 3 = true → ctx.σ 2 4 6 = false → ctx.σ 2 3 4 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a5 hp a0)
  have u1 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 a3 hp u0)
  have u2 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u1 a1)
  have u3 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 7 8 lt12 lt25 lt57 lt78 u2 hp a2)
  c010 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 a4 u3 a0
private lemma r54 (ctx : Ctx) : ctx.σ 4 5 7 = true → ctx.σ 2 4 7 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 5 7 lt24 lt45 lt57 hp a0 a1)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 1 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 a2 hp u2)
  have u4 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp u3 a0)
  have u5 : ctx.σ 5 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r48 ctx hp u0 a2 a0)
  have u6 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 u5)
  have u7 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 u6)
  have u8 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 4 5 6 7 lt45 lt56 lt67 hp u7 a0)
  have u9 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r51 ctx hp u5 a1 u0)
  have u10 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r52 ctx hp u0 u5 u4 a1)
  have u11 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 4 lt01 lt12 lt24 u1 u10 hp)
  have u12 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 0 1 2 4 lt01 lt12 lt24 u11 u10 hp)
  have u13 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 2 3 4 lt02 lt23 lt34 hp u9 u12)
  have u14 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 0 1 2 3 lt01 lt12 lt23 u1 u13 hp)
  have u15 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp u10)
  have u16 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u1 u10 hp)
  have u17 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 6 lt03 lt34 lt45 lt56 u15 hp u8)
  have u18 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r53 ctx hp u17 u5 u14 u16 u9)
  have u19 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 6 7 lt03 lt34 lt46 lt67 u15 hp u18)
  have u20 : ctx.σ 0 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 6 7 8 lt04 lt46 lt67 lt78 hp u18 u2)
  have u21 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 4 5 6 lt04 lt45 lt56 hp u8 u20)
  have u22 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 u21 hp)
  have u23 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u22 hp u7)
  c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u9 u23 u19
private lemma r55 (ctx : Ctx) : ctx.σ 4 6 7 = true → ctx.σ 2 4 7 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 6 7 lt24 lt46 lt67 hp a0 a1)
  have u1 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 a2 hp u0)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u4 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 hp a0 u3)
  have u5 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 a2 hp u4)
  have u6 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp a0 u3)
  have u7 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 8 lt02 lt24 lt45 lt58 u1 hp u6)
  have u8 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 8 lt03 lt34 lt45 lt58 u5 hp u6)
  have u9 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r54 ctx hp a1 a2)
  have u10 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 4 5 6 7 lt45 lt56 lt67 hp a0 u9)
  have u11 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u8 u10)
  have u12 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u2 hp u11)
  have u13 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u7 u10)
  have u14 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u12 u13 hp)
  c001 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u8 u14 u9
private lemma r56 (ctx : Ctx) : ctx.σ 2 4 6 = false → ctx.σ 2 3 6 = true → ctx.σ 1 2 3 = false → ctx.σ 2 3 5 = true → ctx.σ 4 6 7 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 hp a0 a4)
  have u1 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a3 a0 hp)
  have u2 : ctx.σ 2 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp a0 a4)
  have u3 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 7 8 lt12 lt23 lt37 lt78 a2 u2 hp)
  have u4 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 a0 a4 hp)
  have u5 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u1 u3 hp)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u7 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u6 u0 hp)
  have u8 : ctx.σ 2 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 u6 u0 hp)
  have u9 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a1 u7 hp)
  have u10 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 6 8 lt04 lt45 lt56 lt68 hp u9 u5)
  have u11 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u6 u10 hp)
  have u12 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 u8 hp u5)
  have u13 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u11 u12 hp)
  c111 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u9 u13 u4
private lemma r57 (ctx : Ctx) : ctx.σ 3 7 8 = false → ctx.σ 1 3 4 = true → ctx.σ 2 4 6 = true → ctx.σ 2 5 6 = false → ctx.σ 1 3 7 = false → ctx.σ 1 2 3 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 2 4 5 6 lt24 lt45 lt56 hp a3 a2)
  have u1 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 hp a4 a0)
  have u2 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a1)
  have u3 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u1 a1 hp)
  have u4 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 2 3 4 5 lt23 lt34 lt45 hp u3 u0)
  have u5 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 3 4 5 lt23 lt34 lt45 hp u3 u4)
  have u6 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 6 lt23 lt34 lt46 u5 a2 hp)
  have u7 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 2 3 5 6 lt23 lt35 lt56 u6 hp a3)
  have u8 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 3 4 5 6 lt34 lt45 lt56 u3 u7 hp)
  have u9 : ctx.σ 0 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 2 4 5 6 lt02 lt24 lt45 lt56 u2 hp a2)
  have u10 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 6 7 lt02 lt24 lt46 lt67 u2 a2 hp)
  have u11 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 7 8 lt12 lt23 lt37 lt78 a5 hp a0)
  have u12 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u11 a3 hp)
  have u13 : ctx.σ 6 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 5 6 7 8 lt05 lt56 lt67 lt78 u9 u12 hp)
  c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u8 u10 u13
private lemma r58 (ctx : Ctx) : ctx.σ 2 5 6 = false → ctx.σ 2 4 6 = true → ctx.σ 0 1 6 = true → ctx.σ 1 3 7 = false → ctx.σ 4 6 7 = false → ctx.σ 2 3 4 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a5 a0 hp)
  have u1 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 hp u0 a4)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u2 hp a5)
  have u4 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r57 ctx hp u1 a1 a0 a3 u3)
  have u5 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u0 u4 hp)
  have u6 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 6 8 lt02 lt24 lt46 lt68 hp a1 u5)
  have u7 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u6 u1)
  have u8 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 1 3 6 lt01 lt13 lt36 u7 hp a2)
  have u9 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp u8 a0)
  have u10 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u2 u9 hp)
  c101 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 a1 u10 u5
private lemma r59 (ctx : Ctx) : ctx.σ 0 1 3 = false → ctx.σ 3 7 8 = true → ctx.σ 2 4 5 = true → ctx.σ 5 6 7 = false → ctx.σ 1 2 5 = false → ctx.σ 3 4 7 = false → ctx.σ 3 5 7 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 =>
  have u0 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 7 lt01 lt13 lt34 lt47 a0 hp a5)
  have u1 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 7 lt01 lt13 lt35 lt57 a0 hp a6)
  have u2 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a4 u0 hp)
  have u3 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u2 hp a3)
  have u4 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 a2 u3 hp)
  have u5 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u2 a1 hp)
  have u6 : ctx.σ 2 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 a2 hp u5)
  have u7 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp a1 u4)
  have u8 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp u1 u7)
  have u9 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 hp u8 u6)
  hsym ctx u9
private lemma r60 (ctx : Ctx) : ctx.σ 1 3 4 = true → ctx.σ 3 7 8 = true → ctx.σ 2 4 5 = true → ctx.σ 0 1 3 = true → ctx.σ 1 2 5 = false → False :=
  fun a0 a1 a2 a3 _a4 =>
  have u0 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a3 hp a0)
  have u1 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 a3 a0 hp)
  have u2 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 8 lt02 lt24 lt45 lt58 u0 a2 hp)
  c001 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u1 a1 u2
private lemma r61 (ctx : Ctx) : ctx.σ 3 7 8 = true → ctx.σ 2 5 6 = true → ctx.σ 4 7 8 = true → ctx.σ 2 3 4 = true → ctx.σ 4 5 7 = false → ctx.σ 2 4 5 = true → ctx.σ 3 4 7 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 =>
  have u0 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 5 lt23 lt34 lt45 a3 a5 hp)
  have u1 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 4 5 6 lt24 lt45 lt56 a5 a1 hp)
  have u2 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 5 7 lt34 lt45 lt57 a6 a4 hp)
  have u3 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u4 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u3 hp a1)
  have u5 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u6 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u1 hp u5)
  have u7 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 a1 hp u5)
  have u8 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r59 ctx hp a0 a5 u7 u4 a6 u2)
  have u9 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r60 ctx hp a0 a5 u8 u4)
  have u10 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u9 hp a4)
  have u11 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a3 u10 hp)
  have u12 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp u11 u7)
  have u13 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u11 a2 hp)
  have u14 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 6 8 lt02 lt25 lt56 lt68 hp a1 u13)
  have u15 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u8 u14 hp)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u14 u12)
  have u17 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u16 hp u6)
  have u18 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 u15 u17 hp)
  c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u0 u18 u13
private lemma r62 (ctx : Ctx) : ctx.σ 5 6 8 = true → ctx.σ 0 1 3 = true → ctx.σ 2 5 6 = true → ctx.σ 2 3 5 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 6 8 lt02 lt25 lt56 lt68 hp a2 a0)
  have u1 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 a1 u0 hp)
  have u2 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 a3 hp a0)
  have u3 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u1 u2 hp)
  have u4 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp a2 u3)
  have u5 : ctx.σ 6 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 a2 u3 hp)
  r37 ctx u4 u5
private lemma r63 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 2 4 7 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp a0)
  have u2 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r54 ctx hp a1 a2)
  have u3 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 2 4 5 7 lt24 lt45 lt57 a1 u2 hp)
  have u4 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 a0 u3 hp)
  have u5 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 5 7 lt34 lt45 lt57 u4 u2 hp)
  have u6 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 u1 hp u5)
  have u7 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r40 ctx hp a0 a2 a1 u2)
  have u8 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u1 hp u7)
  have u9 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r55 ctx hp a1 a2)
  have u10 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r56 ctx hp u8 u1 u6 u9)
  have u11 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u0 hp u10)
  have u12 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 u11 hp a1)
  have u13 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u11 hp u2)
  have u14 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 u11 a1 hp)
  have u15 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r58 ctx hp u10 a2 u12 u9 a0)
  have u16 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r61 ctx hp u15 u14 a0 u2 u13 u4)
  have u17 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 hp u12 u16)
  have u18 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r62 ctx hp u17 u15 u6)
  have u19 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u14 u18)
  have u20 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 6 lt02 lt24 lt45 lt56 hp u13 u19)
  have u21 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u17 u20 hp)
  have u22 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u21 hp u2)
  c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a0 u22 u19
private lemma r64 (ctx : Ctx) : ctx.σ 2 4 5 = false → ctx.σ 5 6 7 = false → ctx.σ 3 4 5 = true → ctx.σ 4 5 7 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 hp a0 a3)
  have u1 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 a0 hp a1)
  have u2 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 6 lt03 lt34 lt45 lt56 hp a2 u1)
  have u3 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u2 u0)
  hsym ctx u3
private lemma r65 (ctx : Ctx) : ctx.σ 5 6 8 = false → ctx.σ 4 5 7 = false → ctx.σ 2 3 4 = false → ctx.σ 2 4 7 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 a2 hp a1)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 a0)
  have u4 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r64 ctx hp u3 u0 a1)
  have u5 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 hp u4)
  have u6 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 u5 a3 hp)
  have u7 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u6 a0)
  have u8 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u4 u7)
  have u9 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u1 hp u8)
  have u10 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 u9 a2 hp)
  have u11 : ctx.σ 3 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u10 hp u6)
  have u12 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 6 8 lt23 lt36 lt68 u8 u11 hp)
  have u13 : ctx.σ 2 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 6 8 lt23 lt36 lt68 u12 u11 hp)
  have u14 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 u1 hp u13)
  have u15 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 6 8 lt02 lt23 lt36 lt68 hp u8 u11)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u15 a2)
  have u17 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 7 lt01 lt14 lt45 lt57 u16 hp a1)
  c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u14 u17 u7
private lemma r66 (ctx : Ctx) : ctx.σ 1 2 3 = false → ctx.σ 5 6 7 = false → ctx.σ 5 6 8 = true → ctx.σ 1 4 5 = true → ctx.σ 2 3 4 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a0 a3 hp)
  have u1 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 a0 a4 hp)
  have u2 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u0 hp a2)
  c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u1 u2 a1
private lemma r67 (ctx : Ctx) : ctx.σ 5 6 7 = false → ctx.σ 5 6 8 = true → ctx.σ 2 3 4 = false → ctx.σ 4 5 6 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 4 5 6 7 lt45 lt56 lt67 a3 a0 hp)
  have u1 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 6 7 lt45 lt56 lt67 u0 a0 hp)
  have u2 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp a3 a0)
  have u3 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp a3 a0)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u4 hp u3)
  have u6 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u5 hp u1)
  have u7 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r66 ctx hp a0 a1 u2 a2)
  have u8 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u4 u7 hp)
  have u9 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u4 u7 hp)
  have u10 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u8 u6 hp)
  have u11 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 6 8 lt03 lt35 lt56 lt68 hp u10 a1)
  have u12 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u4 u11 hp)
  have u13 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u11 u2)
  have u14 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u13 hp u1)
  have u15 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u12 u14 hp)
  c011 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u9 u15 a1
private lemma r68 (ctx : Ctx) : ctx.σ 2 4 7 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r54 ctx hp a0 a1)
  have u3 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 2 4 5 7 lt24 lt45 lt57 a0 u2 hp)
  have u4 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r55 ctx hp a0 a1)
  have u5 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r63 ctx hp a0 a1)
  have u6 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u5 hp u2)
  have u7 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u5 hp u4)
  have u8 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r65 ctx hp u2 u5 a0)
  have u9 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 u6 hp u8)
  have u10 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r67 ctx hp u8 u5 u9)
  have u11 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 5 6 7 lt25 lt56 lt67 hp u10 u3)
  have u12 : ctx.σ 0 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 5 6 7 8 lt05 lt56 lt67 lt78 hp u10 u1)
  have u13 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 3 4 5 6 lt03 lt34 lt45 lt56 hp u12 u7)
  have u14 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 u13 hp)
  have u15 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u14 hp u4)
  have u16 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 2 4 5 6 lt02 lt24 lt45 lt56 hp u12 u15)
  have u17 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 u16 a0 hp)
  have u18 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp u10 u1)
  have u19 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u15 u18)
  have u20 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 hp u19)
  have u21 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 u20 u5 hp)
  have u22 : ctx.σ 3 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u21 hp u17)
  have u23 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 5 8 lt23 lt35 lt58 u19 u22 hp)
  have u24 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 5 8 lt23 lt35 lt58 u23 u22 hp)
  have u25 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u0 hp u24)
  have u26 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 8 lt02 lt23 lt35 lt58 hp u19 u22)
  have u27 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u26 u5)
  have u28 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 1 4 6 lt01 lt14 lt46 u27 hp a1)
  c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u25 u28 u11
private lemma r69 (ctx : Ctx) : ctx.σ 0 2 3 = true → ctx.σ 0 5 6 = false → ctx.σ 2 3 5 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 a0 hp a2)
  have u1 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 a0 a1 hp)
  have u2 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 7 lt02 lt23 lt35 lt57 a0 a2 hp)
  have u3 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 8 lt02 lt23 lt35 lt58 a0 a2 hp)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u4 hp a2)
  have u6 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u5 hp u1)
  have u7 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u5 u1 hp)
  have u8 : ctx.σ 3 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 8 lt12 lt23 lt36 lt68 u5 u1 hp)
  have u9 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u2 u8 hp)
  have u10 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 4 5 7 8 lt04 lt45 lt57 lt78 u0 hp u9)
  have u11 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u7 u10)
  have u12 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 a0 hp u11)
  have u13 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u5 u12 hp)
  have u14 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u13 u2 hp)
  have u15 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 6 7 8 lt14 lt46 lt67 lt78 u6 u14 hp)
  c011 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u3 u7 u15
private lemma r70 (ctx : Ctx) : ctx.σ 0 1 4 = false → ctx.σ 1 2 6 = false → ctx.σ 2 5 6 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 1 4 6 lt01 lt14 lt46 a0 hp a3)
  have u1 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp u0 a2)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u2 u1 hp)
  have u4 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u5 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u3 hp u4)
  have u6 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a1 hp u5)
  have u7 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 a0 u6 hp)
  have u8 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 hp u3 u7)
  r68 ctx u8 a3
private lemma r71 (ctx : Ctx) : ctx.σ 2 6 7 = false → ctx.σ 2 5 6 = false → ctx.σ 0 1 6 = true → ctx.σ 2 3 4 = true → ctx.σ 1 2 6 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 a4 hp a0)
  have u1 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r63 ctx a3 hp a2)
  have u2 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 2 4 6 7 lt24 lt46 lt67 hp a0 u1)
  have u3 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 2 4 6 7 lt24 lt46 lt67 u1 hp a0)
  r58 ctx a1 u2 a2 u0 u3 a3
private lemma r72 (ctx : Ctx) : ctx.σ 4 7 8 = false → ctx.σ 2 5 6 = false → ctx.σ 1 2 4 = false → ctx.σ 1 3 7 = false → ctx.σ 1 2 3 = false → ctx.σ 3 4 7 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 4 7 8 lt34 lt47 lt78 a5 a0 hp)
  have u1 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 7 8 lt34 lt47 lt78 u0 a0 hp)
  have u2 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 a2 hp a0)
  have u3 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 7 8 lt13 lt34 lt47 lt78 hp a5 a0)
  have u4 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r37 ctx u2 hp)
  have u5 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 6 7 8 lt46 lt67 lt78 hp u4 a0)
  have u6 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 6 7 8 lt46 lt67 lt78 hp u4 u5)
  have u7 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 6 7 lt24 lt46 lt67 hp u6 u2)
  r57 ctx u1 u3 u7 a1 a3 a4
private lemma r73 (ctx : Ctx) : ctx.σ 5 6 7 = true → ctx.σ 5 7 8 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 1 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 a2 hp u1)
  have u3 : ctx.σ 0 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 5 6 7 8 lt05 lt56 lt67 lt78 hp a0 u1)
  have u4 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u0 u3 hp)
  have u5 : ctx.σ 1 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 2 6 7 lt12 lt26 lt67 u4 u2 hp)
  have u6 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 hp a0 u1)
  have u7 : ctx.σ 0 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 a2 hp u6)
  have u8 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 7 8 lt02 lt25 lt57 lt78 u7 hp a1)
  have u9 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp a0 u1)
  have u10 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 a2 hp u9)
  have u11 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u10 hp a1)
  have u12 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a2)
  have u13 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 2 4 7 lt12 lt24 lt47 hp u12 u5)
  have u14 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 hp u12 u11)
  have u15 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 hp u14)
  have u16 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r69 ctx hp u3 u14)
  have u17 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 a2 u16 hp)
  have u18 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u17 u8 hp)
  have u19 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r70 ctx hp u4 u6 a2)
  have u20 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u19 u16 hp)
  have u21 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u20 u6 hp)
  have u22 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 3 4 6 7 lt34 lt46 lt67 u21 u18 hp)
  have u23 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r71 ctx hp u6 a2 u20 u4)
  have u24 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 hp u23 u1)
  have u25 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u0 hp u24)
  have u26 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u25 hp u6)
  have u27 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 1 3 6 lt01 lt13 lt36 hp u26 a2)
  have u28 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 3 6 7 lt13 lt36 lt67 u26 u2 hp)
  have u29 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r72 ctx hp u6 u13 u28 u15 u22)
  have u30 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 hp u12 u29)
  have u31 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u27 u30 hp)
  have u32 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 a2 u30 hp)
  have u33 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u31 u21 hp)
  c101 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u32 u8 u33
private lemma r74 (ctx : Ctx) : ctx.σ 2 3 5 = false → ctx.σ 3 4 7 = false → ctx.σ 5 7 8 = true → ctx.σ 0 1 6 = true → ctx.σ 2 3 4 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 2 3 4 5 lt23 lt34 lt45 a4 hp a0)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a4)
  have u3 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 u2 a0 hp)
  have u4 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 3 4 5 7 lt34 lt45 lt57 a1 hp u3)
  r48 ctx a2 u0 a3 u4
private lemma r75 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 4 7 8 = true → ctx.σ 0 1 6 = true → ctx.σ 5 6 8 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 a0 hp a1)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 a3 u2 hp)
  have u4 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r63 ctx a0 hp a2)
  have u5 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 hp u4 a1)
  have u6 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 u4 hp a1)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u1 hp u6)
  have u8 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r73 ctx hp u3 a2)
  have u9 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u7 hp u8)
  have u10 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 6 8 lt02 lt25 lt56 lt68 hp u9 a3)
  have u11 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r74 ctx hp u0 u3 a2 a0)
  have u12 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u11 hp a3)
  have u13 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 a2 hp u12)
  have u14 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u5 u13 hp)
  have u15 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 hp u12 u8)
  have u16 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 hp u10 u15)
  have u17 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 7 lt01 lt13 lt34 lt47 u16 hp u0)
  have u18 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u7 u17 hp)
  have u19 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 u14 hp a3)
  c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u18 u19 u8
private lemma r76 (ctx : Ctx) : ctx.σ 2 3 4 = false → ctx.σ 5 6 8 = true → ctx.σ 1 2 3 = false → ctx.σ 5 6 7 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a2 a0 hp)
  have u1 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 a2 a0 hp)
  have u2 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u1 hp a3)
  have u3 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 hp u2 a1)
  have u4 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a2 hp u3)
  have u5 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 u4 hp a3)
  c111 ctx 3 4 5 6 8 lt34 lt45 lt56 lt68 u0 u5 a1
private lemma r77 (ctx : Ctx) : ctx.σ 5 6 8 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 a0 u1 hp)
  have u3 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a1)
  have u4 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r73 ctx hp u2 a1)
  have u5 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u3 hp u4)
  have u6 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 5 6 8 lt25 lt56 lt68 u5 a0 hp)
  have u7 : ctx.σ 2 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 5 6 8 lt25 lt56 lt68 u6 a0 hp)
  have u8 : ctx.σ 2 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 5 7 8 lt25 lt57 lt78 u6 u2 hp)
  have u9 : ctx.σ 2 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 4 7 8 lt24 lt47 lt78 u3 u8 hp)
  have u10 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 u0 hp u7)
  have u11 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 5 6 8 lt02 lt25 lt56 lt68 hp u5 a0)
  have u12 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 hp u5 a0)
  have u13 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u0 hp u12)
  have u14 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r76 ctx hp a0 u13 u4)
  have u15 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r75 ctx u14 hp a1 a0)
  have u16 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 5 7 8 lt45 lt57 lt78 hp u2 u15)
  have u17 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 5 8 lt24 lt45 lt58 hp u16 u9)
  have u18 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 5 lt02 lt24 lt45 hp u17 u11)
  have u19 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 3 4 lt02 lt23 lt34 hp u14 u18)
  have u20 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 5 lt23 lt34 lt45 u14 u17 hp)
  have u21 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 5 6 8 lt45 lt56 lt68 hp a0 u16)
  have u22 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp u21 u4)
  have u23 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u11 u22)
  have u24 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u23 hp u15)
  have u25 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u10 u24 hp)
  have u26 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 6 7 8 lt02 lt26 lt67 lt78 hp u25 u1)
  have u27 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 u24 hp u4)
  have u28 : ctx.σ 1 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 1 5 6 8 lt15 lt56 lt68 u27 a0 hp)
  have u29 : ctx.σ 1 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 1 5 6 8 lt15 lt56 lt68 u28 a0 hp)
  have u30 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 hp u26 u27)
  have u31 : ctx.σ 0 2 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 a1 hp u29)
  have u32 : ctx.σ 0 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 0 2 3 8 lt02 lt23 lt38 u19 hp u31)
  have u33 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u20 hp a0)
  have u34 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u21 u4)
  have u35 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u30 hp u34)
  have u36 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 3 4 8 lt03 lt34 lt48 u35 hp u32)
  have u37 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 3 4 7 8 lt34 lt47 lt78 hp u15 u36)
  c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u37 u33 u4
private lemma r78 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 3 6 7 = false → ctx.σ 4 7 8 = false → ctx.σ 0 2 6 = false → ctx.σ 1 3 5 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 a5 hp a0)
  have u1 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u0 a4)
  have u2 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u1 a3 hp)
  have u3 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u2 hp a1)
  have u4 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 hp u3 a2)
  have u5 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 6 7 8 lt13 lt36 lt67 lt78 u2 a1 hp)
  have u6 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 6 7 8 lt46 lt67 lt78 hp u5 a2)
  have u7 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 6 7 8 lt46 lt67 lt78 hp u5 u6)
  have u8 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a5)
  have u9 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 6 7 lt24 lt46 lt67 hp u7 u8)
  have u10 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u9 a3)
  have u11 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 u10 hp)
  have u12 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u11 hp u7)
  have u13 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp u8 a1)
  have u14 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 3 6 lt02 lt23 lt36 hp u13 a3)
  have u15 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u4 u14 hp)
  have u16 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u15 hp u12)
  have u17 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp u16 a3)
  have u18 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u4 u17 hp)
  have u19 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 u18 a0 hp)
  c111 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u16 u19 u5
private lemma r79 (ctx : Ctx) : ctx.σ 3 4 7 = true → ctx.σ 2 3 4 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 2 3 4 7 lt23 lt34 lt47 a1 a0 hp)
  have u1 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 3 4 7 lt23 lt34 lt47 u0 a0 hp)
  have u2 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 4 7 lt02 lt23 lt34 lt47 hp a1 a0)
  have u3 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 a2 u2 hp)
  have u4 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a1 hp a0)
  have u5 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 a1 a0 hp)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u7 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 7 lt01 lt12 lt26 lt67 u6 hp u4)
  have u8 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r37 ctx u1 hp)
  have u9 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 6 7 8 lt46 lt67 lt78 hp u8 u5)
  have u10 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 6 7 8 lt46 lt67 lt78 hp u8 u9)
  have u11 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 3 4 6 7 lt34 lt46 lt67 hp u10 a0)
  have u12 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 6 7 8 lt02 lt26 lt67 lt78 hp u4 u8)
  have u13 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u12 hp u11)
  have u14 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u7 hp u11)
  have u15 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a1 hp u11)
  have u16 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u3 hp u8)
  have u17 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u15 hp u8)
  have u18 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 a0 hp u17)
  have u19 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u7 hp u18)
  have u20 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r78 ctx hp u16 u5 u12 u19 a2)
  have u21 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a1 hp u20)
  have u22 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u14 u21)
  have u23 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u22 u12 hp)
  have u24 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u13 u21)
  have u25 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 4 5 8 lt03 lt34 lt45 lt58 u13 u21 hp)
  have u26 : ctx.σ 5 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 5 7 8 lt45 lt57 lt78 u25 hp u5)
  have u27 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u24 hp u26)
  c010 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u23 u27 u16
private lemma r80 (ctx : Ctx) : ctx.σ 0 1 3 = true → ctx.σ 5 7 8 = false → ctx.σ 1 2 4 = false → ctx.σ 4 6 7 = false → ctx.σ 4 5 6 = true → ctx.σ 1 3 4 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a0 hp a5)
  have u1 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 a0 a5 hp)
  have u2 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 6 lt02 lt24 lt45 lt56 u0 hp a4)
  have u3 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a2 hp u2)
  have u4 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 7 8 lt13 lt35 lt57 lt78 u3 hp a1)
  c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u1 u4 a3
private lemma r81 (ctx : Ctx) : ctx.σ 5 7 8 = false → ctx.σ 4 6 7 = false → ctx.σ 1 2 4 = false → ctx.σ 1 6 7 = false → ctx.σ 3 7 8 = false → ctx.σ 3 5 8 = false → ctx.σ 4 5 6 = true → ctx.σ 1 3 4 = true → ctx.σ 1 2 3 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 _a8 =>
  have u0 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 a7 hp a6)
  have u1 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u0 hp a0)
  have u2 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp a3 u1)
  have u3 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r1 ctx a1 a6 a0 hp)
  have u4 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r80 ctx hp a0 a2 a1 a6 a7)
  have u5 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 8 lt01 lt13 lt35 lt58 u4 hp a5)
  have u6 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u4 hp a4)
  have u7 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a2 u5 hp)
  have u8 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u6 hp a1)
  have u9 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u5 a3 hp)
  have u10 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 hp u9 a0)
  have u11 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u10 u2)
  have u12 : ctx.σ 0 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u11 hp u8)
  have u13 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 6 7 8 lt02 lt26 lt67 lt78 u12 hp u3)
  c110 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u7 u13 u1
private lemma r82 (ctx : Ctx) : ctx.σ 4 7 8 = false → ctx.σ 4 5 6 = true → ctx.σ 1 2 5 = false → ctx.σ 1 2 4 = false → ctx.σ 1 6 7 = false → ctx.σ 1 2 3 = false → ctx.σ 3 4 7 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 =>
  have u0 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 4 7 8 lt34 lt47 lt78 a6 a0 hp)
  have u1 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 7 8 lt34 lt47 lt78 u0 a0 hp)
  have u2 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 a3 hp a0)
  have u3 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 7 8 lt13 lt34 lt47 lt78 hp a6 a0)
  have u4 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 a6 hp a0)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u6 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r37 ctx u2 hp)
  have u7 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 6 7 8 lt46 lt67 lt78 hp u6 a0)
  have u8 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 6 7 8 lt46 lt67 lt78 hp u6 u7)
  have u9 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r81 ctx hp u8 a3 a4 u1 u4 a1 u3 a5)
  have u10 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 5 7 8 lt45 lt57 lt78 hp u9 a0)
  have u11 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 5 7 8 lt45 lt57 lt78 hp u9 u10)
  have u12 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 5 7 lt24 lt45 lt57 hp u11 u2)
  have u13 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 6 lt02 lt24 lt45 lt56 hp u12 a1)
  have u14 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u13 u3)
  have u15 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u14 hp u1)
  have u16 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 5 7 lt12 lt23 lt35 lt57 a2 u15 hp)
  have u17 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u15 hp u11)
  have u18 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp u17 a1)
  have u19 : ctx.σ 2 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 u5 u18 hp)
  c101 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u16 u19 u9
private lemma r83 (ctx : Ctx) : ctx.σ 0 1 3 = false → ctx.σ 5 7 8 = true → ctx.σ 1 4 5 = false → ctx.σ 5 6 7 = false → ctx.σ 3 4 7 = false → ctx.σ 1 2 5 = false → ctx.σ 3 5 7 = false → ctx.σ 1 2 4 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 =>
  have u0 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 7 lt01 lt13 lt35 lt57 a0 hp a6)
  have u1 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a7 u0 hp)
  have u2 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 u1 hp a1)
  have u3 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 hp a2 u2)
  have u4 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 a0 u3 hp)
  r59 ctx a0 u4 u1 a3 a5 a4 a6
private lemma r84 (ctx : Ctx) : ctx.σ 5 7 8 = true → ctx.σ 3 4 5 = false → ctx.σ 0 1 6 = true → ctx.σ 0 2 4 = false → ctx.σ 1 4 5 = false → ctx.σ 2 3 4 = true → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 a2 a3 hp)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 u1 hp u0)
  have u3 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 2 4 5 lt12 lt24 lt45 u2 a4 hp)
  have u4 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u5 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u0 hp u4)
  have u6 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r73 ctx hp a0 a2)
  have u7 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r79 ctx hp a5 a2)
  have u8 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r74 ctx hp u7 a0 a2 a5)
  have u9 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u8 hp a0)
  have u10 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r83 ctx hp a0 a4 u6 u7 u3 u9 u2)
  have u11 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u10 a3 hp)
  have u12 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u11 a1 hp)
  have u13 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u11 hp u5)
  have u14 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 6 8 lt23 lt34 lt46 lt68 a5 u13 hp)
  c101 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u12 u14 a0
private lemma r85 (ctx : Ctx) : ctx.σ 1 3 4 = false → ctx.σ 0 2 6 = false → ctx.σ 3 4 5 = false → ctx.σ 5 7 8 = false → ctx.σ 4 6 7 = false → ctx.σ 3 4 7 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 1 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 a0 hp a5)
  have u1 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 hp u0 a3)
  have u2 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u1 hp a2)
  have u3 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 a1 u2 hp)
  c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 a0 u3 a4
private lemma r86 (ctx : Ctx) : ctx.σ 2 4 5 = true → ctx.σ 4 6 7 = false → ctx.σ 1 6 7 = false → ctx.σ 1 2 4 = false → ctx.σ 5 7 8 = false → ctx.σ 4 5 6 = true → ctx.σ 1 2 3 = false → ctx.σ 5 6 7 = false → ctx.σ 3 4 7 = false → ctx.σ 1 2 5 = false → ctx.σ 1 2 6 = false → ctx.σ 0 2 4 = false → ctx.σ 3 4 5 = false → False :=
  fun a0 a1 a2 a3 a4 a5 a6 _a7 a8 _a9 a10 _a11 a12 =>
  have u0 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 a10 hp a5)
  have u1 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 7 8 lt14 lt45 lt57 lt78 u0 hp a4)
  have u2 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 a0 hp u1)
  have u3 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r1 ctx a1 a5 a4 hp)
  have u4 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 6 7 8 lt02 lt26 lt67 lt78 hp u2 u3)
  have u5 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r85 ctx hp u4 a12 a4 a1 a8)
  have u6 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 a10 u5 hp)
  have u7 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u6 hp a1)
  have u8 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 5 7 8 lt35 lt57 lt78 u7 a4 hp)
  have u9 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 5 7 8 lt35 lt57 lt78 u8 a4 hp)
  r81 ctx a4 a1 a3 a2 u9 u8 a5 u5 a6
private lemma r87 (ctx : Ctx) : ctx.σ 4 5 6 = true → ctx.σ 2 3 4 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a1 hp a0)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a1)
  have u3 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u4 : ctx.σ 1 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 a2 hp u3)
  have u5 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a0 hp u3)
  have u6 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r63 ctx a1 hp a2)
  have u7 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 7 lt23 lt34 lt47 a1 u6 hp)
  have u8 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u1 hp u6)
  have u9 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u7 hp u5)
  have u10 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u1 hp u9)
  have u11 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r79 ctx hp a1 a2)
  have u12 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r82 ctx hp a0 u10 u8 u4 u2 u11)
  have u13 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 hp u6 u12)
  have u14 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 6 lt01 lt12 lt24 lt46 a2 u13 hp)
  have u15 : ctx.σ 2 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u6 hp u12)
  have u16 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 u1 hp u15)
  have u17 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u16 hp a0)
  have u18 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u14 hp u3)
  have u19 : ctx.σ 5 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r84 ctx hp u0 a2 u13 u17 a1)
  have u20 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r86 ctx hp u18 u4 u8 u19 a0 u2 u5 u11 u10 u16 u13 u0)
  have u21 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u13 u20)
  have u22 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u21 hp u19)
  have u23 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u13 hp u20)
  have u24 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u23 hp u19)
  have u25 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 hp u22 u11)
  have u26 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u16 u25 hp)
  c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u26 u24 u18
private lemma r88 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r63 ctx a0 hp a1)
  have u3 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 7 lt23 lt34 lt47 a0 u2 hp)
  have u4 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r77 ctx hp a1)
  have u5 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u1 u4)
  have u6 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u3 hp u5)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u0 hp u6)
  have u8 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r79 ctx hp a0 a1)
  have u9 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r87 ctx hp a0 a1)
  have u10 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u9 u5)
  have u11 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u7 hp u10)
  have u12 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 7 8 lt13 lt34 lt47 lt78 u11 u8 hp)
  c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u9 u12 u4
private lemma r89 (ctx : Ctx) : ctx.σ 3 4 7 = false → ctx.σ 2 3 4 = false → ctx.σ 2 4 7 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 2 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 2 3 4 7 lt23 lt34 lt47 hp a0 a2)
  m3F ctx 2 3 4 7 lt23 lt34 lt47 a1 a0 u0
private lemma r90 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 1 2 3 = false → ctx.σ 3 5 7 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 a3 hp a0)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 1 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 6 7 8 lt01 lt16 lt67 lt78 a3 hp u1)
  have u3 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 hp u2 a2)
  have u4 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 2 3 5 lt12 lt23 lt35 a1 u3 hp)
  have u5 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u0 u3)
  have u6 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r77 ctx hp a3)
  have u7 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 4 5 6 8 lt45 lt56 lt68 a0 u6 hp)
  have u8 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u1 u6)
  have u9 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u4 hp u8)
  have u10 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp a0 u8)
  have u11 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a1 u10 hp)
  have u12 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 5 6 lt23 lt35 lt56 u11 u9 hp)
  have u13 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 2 3 5 6 7 lt23 lt35 lt56 lt67 u11 hp a2)
  have u14 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 6 7 8 lt02 lt26 lt67 lt78 hp u13 u1)
  have u15 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp u9 u14)
  have u16 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u5 u14 hp)
  have u17 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u15 u10)
  have u18 : ctx.σ 5 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u11 a2 hp)
  have u19 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 7 8 lt45 lt57 lt78 u7 u18 hp)
  have u20 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u17 hp u19)
  have u21 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u16 u20 hp)
  c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u12 u21 u1
private lemma r91 (ctx : Ctx) : ctx.σ 1 2 3 = false → ctx.σ 5 7 8 = false → ctx.σ 3 4 5 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx a1 hp)
  have u1 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a3)
  have u2 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r88 ctx hp a3)
  have u3 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 a0 u2 hp)
  have u4 : ctx.σ 3 4 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 8 lt12 lt23 lt34 lt48 a0 u2 hp)
  have u5 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u4 hp a1)
  have u6 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u3 hp u0)
  have u7 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 6 7 lt24 lt46 lt67 hp u6 u1)
  have u8 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r90 ctx hp a0 u5 a3)
  have u9 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r0 ctx hp a0 a1 u8)
  have u10 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 a2 hp u9)
  have u11 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 6 7 8 lt03 lt36 lt67 lt78 hp u10 u0)
  have u12 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 hp u11 u7)
  have u13 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 hp u10 u0)
  have u14 : ctx.σ 1 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 a0 hp u13)
  have u15 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 0 1 5 6 lt01 lt15 lt56 hp u14 a3)
  have u16 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u15 u12 hp)
  c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u13 u16 u8
private lemma r92 (ctx : Ctx) : ctx.σ 5 7 8 = false → ctx.σ 3 4 5 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx a0 hp)
  have u2 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u1 a0)
  have u3 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u1 u2)
  have u4 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a2)
  have u5 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u4 hp u3)
  have u6 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r88 ctx hp a2)
  have u7 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u6 u5 hp)
  have u8 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u7 hp u1)
  have u9 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 6 7 lt24 lt46 lt67 hp u8 u4)
  have u10 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r91 ctx hp a0 a1 a2)
  have u11 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u0 u10 hp)
  have u12 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u0 u10 hp)
  have u13 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u11 u4 hp)
  have u14 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 6 7 8 lt03 lt36 lt67 lt78 hp u13 u1)
  have u15 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u0 u14 hp)
  have u16 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 hp u14 u9)
  have u17 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 hp u14 u5)
  have u18 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u12 u4 hp)
  have u19 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u12 hp u1)
  have u20 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u15 hp u19)
  have u21 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 hp u20 u18)
  have u22 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u21 u17 hp)
  have u23 : ctx.σ 1 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u15 hp u19)
  have u24 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 hp u23 a0)
  have u25 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u24 u16 hp)
  have u26 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 u22 hp u3)
  c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u11 u25 u26
private lemma r93 (ctx : Ctx) : ctx.σ 1 2 3 = true → ctx.σ 5 7 8 = true → ctx.σ 2 4 7 = true → ctx.σ 5 6 7 = false → ctx.σ 2 4 5 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 a2 hp a3)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u1 a0 hp)
  have u3 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u1 a0 hp)
  have u4 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u1 a0 hp)
  have u5 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u1 hp u0)
  have u6 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u3 a4 hp)
  have u7 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp u6 a3)
  have u8 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u2 a2 hp)
  have u9 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 hp u8 a1)
  have u10 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u9 u7)
  have u11 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u4 a2 hp)
  have u12 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u10 hp u11)
  have u13 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u5 u12 hp)
  c011 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u4 u13 a1
private lemma r94 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 5 7 8 = true → ctx.σ 1 2 3 = false → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a3)
  have u2 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r73 ctx hp a1 a3)
  have u3 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp a0 u2)
  have u4 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a2 u3 hp)
  have u5 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u4 hp a1)
  have u6 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u1 hp u2)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u0 hp u6)
  have u8 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp a0 u2)
  have u9 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u7 hp u8)
  have u10 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r77 ctx hp a3)
  have u11 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a0 hp u10)
  have u12 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 7 8 lt13 lt34 lt47 lt78 u9 hp u11)
  have u13 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u12 hp u2)
  have u14 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 hp u4 u13)
  have u15 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r79 ctx u12 hp a3)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u14 u15)
  have u17 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u16 hp u11)
  have u18 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 u7 u17 hp)
  have u19 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 hp u17 u5)
  have u20 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp u19 u13)
  have u21 : ctx.σ 2 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 u0 u20 hp)
  c101 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u18 u21 a1
private lemma r95 (ctx : Ctx) : ctx.σ 1 4 5 = true → ctx.σ 4 7 8 = false → ctx.σ 5 7 8 = true → ctx.σ 1 2 5 = false → ctx.σ 4 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 hp a0 a4)
  have u1 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u0 hp a1)
  have u2 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp a0 a4)
  have u3 : ctx.σ 2 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 a3 u1 hp)
  have u4 : ctx.σ 2 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u3 hp a2)
  have u5 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 hp u2 u4)
  hsym ctx u5
private lemma r96 (ctx : Ctx) : ctx.σ 0 2 3 = true → ctx.σ 5 7 8 = true → ctx.σ 2 4 7 = true → ctx.σ 2 3 6 = true → ctx.σ 3 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 5 6 lt02 lt23 lt35 lt56 a0 hp a4)
  have u1 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 3 6 8 lt02 lt23 lt36 lt68 a0 a3 hp)
  have u2 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 7 lt23 lt34 lt45 lt57 u0 a2 hp)
  c101 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u2 u1 a1
private lemma r97 (ctx : Ctx) : ctx.σ 3 4 5 = true → ctx.σ 0 1 6 = true → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a1)
  have u3 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r77 ctx hp a1)
  have u4 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u1 u3)
  have u5 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u2 hp u4)
  have u6 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u0 hp u5)
  have u7 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r88 ctx hp a1)
  have u8 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r89 ctx hp u7 u2)
  have u9 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u8 hp u4)
  have u10 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r92 ctx hp a0 a1)
  have u11 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 a0 hp u10)
  have u12 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 5 7 lt24 lt45 lt57 hp u11 u2)
  have u13 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r93 ctx hp u10 u2 u4 u12)
  have u14 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r94 ctx hp u10 u13 a1)
  have u15 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u12 u14)
  have u16 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r96 ctx hp u10 u2 u15 u9)
  have u17 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u16 u7)
  have u18 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 7 lt01 lt14 lt45 lt57 u17 hp u11)
  have u19 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp u18 u14)
  have u20 : ctx.σ 2 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 6 8 lt01 lt12 lt26 lt68 u0 u19 hp)
  have u21 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u2 u20 hp)
  r95 ctx u18 u21 u10 u6 u14
private lemma r98 (ctx : Ctx) : ctx.σ 0 1 6 = true → False :=
  fun a0 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u2 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r68 ctx hp a0)
  have u3 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 hp u2)
  have u4 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => r77 ctx hp a0)
  have u5 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u1 u4)
  have u6 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u2 hp u5)
  have u7 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r88 ctx hp a0)
  have u8 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u7 u6 hp)
  have u9 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r97 ctx hp a0)
  have u10 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 2 3 4 5 lt23 lt34 lt45 u7 u9 hp)
  have u11 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 2 3 4 5 lt23 lt34 lt45 u10 u9 hp)
  have u12 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u7 u9)
  have u13 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u0 u12 hp)
  have u14 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u0 u12 hp)
  have u15 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 8 lt12 lt24 lt45 lt58 u3 u11 hp)
  have u16 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 u13 u2 hp)
  have u17 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 6 7 8 lt03 lt36 lt67 lt78 hp u16 u1)
  have u18 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 3 4 6 lt03 lt34 lt46 hp u8 u17)
  have u19 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u0 u17 hp)
  have u20 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u18 u9)
  have u21 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u14 u2 hp)
  have u22 : ctx.σ 5 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 5 7 8 lt45 lt57 lt78 u15 hp u21)
  have u23 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u20 hp u22)
  have u24 : ctx.σ 2 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u19 u23 hp)
  c011 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u14 u24 u1
private lemma r99 (ctx : Ctx) : ctx.σ 1 2 3 = true → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 3 lt01 lt12 lt23 u0 a0 hp)
  have u2 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 a0 hp)
  have u3 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 a0 hp)
  have u4 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 6 lt01 lt12 lt23 lt36 u0 a0 hp)
  have u5 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u0 a0 hp)
  have u6 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u3 hp a1)
  have u7 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx a1 hp)
  have u8 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u7 a1)
  have u9 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u7 u8)
  have u10 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 3 5 6 7 lt35 lt56 lt67 hp u9 u6)
  have u11 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u5 hp u7)
  have u12 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u13 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u12)
  have u14 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u12)
  have u15 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 3 6 lt01 lt13 lt36 u1 hp u12)
  have u16 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 3 5 6 lt03 lt35 lt56 hp u10 u15)
  have u17 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 u16 hp)
  have u18 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u14 hp u11)
  have u19 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u17 hp u9)
  have u20 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp u19 u13)
  have u21 : ctx.σ 1 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u14 hp u11)
  have u22 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 hp u21 a1)
  have u23 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u2 u19 hp)
  have u24 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 3 4 6 lt03 lt34 lt46 hp u23 u15)
  have u25 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 u24 hp)
  have u26 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u23 hp u7)
  have u27 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u25 hp u26)
  have u28 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u27 u13)
  have u29 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u22 u28 hp)
  have u30 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u4 u29 hp)
  have u31 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 4 5 6 8 lt45 lt56 lt68 u30 u8 hp)
  have u32 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 7 8 lt45 lt57 lt78 u31 a1 hp)
  have u33 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 hp u18 u32)
  have u34 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u33 u20 hp)
  c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 u34 u30 u9
private lemma r100 (ctx : Ctx) : ctx.σ 1 4 5 = true → ctx.σ 1 3 5 = false → ctx.σ 4 7 8 = false → ctx.σ 5 6 7 = false → ctx.σ 2 5 6 = true → ctx.σ 1 2 3 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 1 2 3 5 lt12 lt23 lt35 a5 a1 hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 1 2 4 5 lt12 lt24 lt45 hp a0 u0)
  have u2 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 1 3 4 5 lt13 lt34 lt45 a1 hp a0)
  have u3 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a5 a0 hp)
  have u4 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 5 6 lt23 lt35 lt56 u3 a4 hp)
  have u5 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 u1 hp a2)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u7 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r37 ctx u5 hp)
  have u8 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u4 hp u7)
  have u9 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r97 ctx u2 hp)
  have u10 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u6 hp u9)
  have u11 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u6 hp u9)
  have u12 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp a4 u10)
  have u13 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u12 a0)
  have u14 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u13 hp a2)
  have u15 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u11 a0 hp)
  have u16 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 hp u15 a3)
  have u17 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u16 a1)
  have u18 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 3 6 lt01 lt13 lt36 u17 hp u9)
  c010 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u18 u14 u8
private lemma r101 (ctx : Ctx) : ctx.σ 2 3 4 = false → ctx.σ 4 7 8 = false → ctx.σ 5 7 8 = false → ctx.σ 2 4 5 = true → ctx.σ 2 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 4 5 6 lt24 lt45 lt56 a3 a4 hp)
  have u1 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 a0 hp a1)
  have u2 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u3 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u2 hp a3)
  have u4 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 1 2 3 4 lt12 lt23 lt34 u3 a0 hp)
  have u5 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r17 ctx a0 u4 u0 a2 hp)
  have u6 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u5 a2)
  have u7 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u5 u6)
  have u8 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u1 hp u7)
  have u9 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u10 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u2 hp u9)
  have u11 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u10 hp u8)
  have u12 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r99 ctx hp a2)
  have u13 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u12 a0 hp)
  have u14 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r100 ctx hp u11 a1 u7 a4 u12)
  have u15 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 u14 hp u7)
  have u16 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 u9 hp u15)
  have u17 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 4 5 7 8 lt04 lt45 lt57 lt78 u16 hp a2)
  have u18 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a3 u15)
  have u19 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u18 hp u5)
  c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u13 u19 u17
private lemma r102 (ctx : Ctx) : ctx.σ 3 4 6 = true → ctx.σ 3 4 5 = false → ctx.σ 5 7 8 = false → ctx.σ 3 6 7 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u2 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u1)
  have u3 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 u1 hp a0)
  have u4 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u3 a1)
  have u5 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u4 hp a2)
  have u6 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u2 hp a0)
  have u7 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u6 a1)
  have u8 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 3 6 lt01 lt13 lt36 u7 hp u1)
  c010 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u8 u5 a3
private lemma r103 (ctx : Ctx) : ctx.σ 1 4 5 = false → ctx.σ 4 7 8 = false → ctx.σ 1 2 4 = false → ctx.σ 1 2 5 = false → ctx.σ 5 7 8 = false → ctx.σ 4 6 7 = false → ctx.σ 3 6 7 = false → ctx.σ 2 3 4 = true → False :=
  fun a0 a1 a2 _a3 a4 a5 a6 a7 =>
  have u0 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 4 6 7 8 lt46 lt67 lt78 a5 a1 hp)
  have u1 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a2 hp a5)
  have u2 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 7 8 lt14 lt45 lt57 lt78 a0 hp a4)
  have u3 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 4 5 6 7 lt45 lt56 lt67 hp a5 u2)
  have u4 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 a7 hp u3)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u6 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r87 ctx u3 a7 hp)
  have u7 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u5 hp u6)
  have u8 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u1 u7)
  have u9 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r102 ctx hp u4 a4 a6)
  have u10 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 4 6 8 lt34 lt46 lt68 u9 u0 hp)
  have u11 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 7 8 lt34 lt47 lt78 u10 a1 hp)
  have u12 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 hp u9 a5)
  have u13 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u8 u12)
  have u14 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u13 hp u11)
  have u15 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u14 hp a5)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 4 6 lt01 lt14 lt46 hp u15 u6)
  have u17 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u16 hp a0)
  have u18 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u17 hp a4)
  c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u9 u18 a5
private lemma r104 (ctx : Ctx) : ctx.σ 4 7 8 = false → ctx.σ 2 4 5 = true → ctx.σ 1 2 4 = false → ctx.σ 5 7 8 = false → ctx.σ 2 5 6 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 4 5 6 lt24 lt45 lt56 a1 a4 hp)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 6 lt01 lt12 lt25 lt56 u1 hp a4)
  have u3 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r19 ctx u0 a3 hp)
  have u4 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 6 7 8 lt46 lt67 lt78 hp u3 a0)
  have u5 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 6 7 8 lt46 lt67 lt78 hp u3 u4)
  have u6 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u3 a3)
  have u7 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u3 u6)
  have u8 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u9 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u8)
  have u10 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u8)
  have u11 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp a4 u9)
  have u12 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r101 ctx hp a0 a3 a1 a4)
  have u13 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 3 4 6 lt23 lt34 lt46 u12 u0 hp)
  have u14 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u13 hp u3)
  have u15 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r103 ctx hp a0 a2 u2 a3 u5 u14 u12)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u11 u15)
  have u17 : ctx.σ 1 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u16 hp a0)
  have u18 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u10 u15 hp)
  have u19 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 hp u18 u7)
  have u20 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 hp u17 u14)
  have u21 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 3 6 lt01 lt13 lt36 hp u20 u8)
  have u22 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u21 u19 hp)
  have u23 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u10 u22 hp)
  have u24 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 5 6 8 lt35 lt56 lt68 u23 u6 hp)
  have u25 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 5 7 8 lt35 lt57 lt78 u24 a3 hp)
  have u26 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u21 hp u25)
  have u27 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u26 hp u7)
  have u28 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 5 6 lt01 lt15 lt56 hp u27 u8)
  have u29 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u18 u7)
  have u30 : ctx.σ 0 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u28 hp u29)
  have u31 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 4 7 8 lt03 lt34 lt47 lt78 u30 hp a0)
  c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u31 u23 u7
private lemma r105 (ctx : Ctx) : ctx.σ 2 4 5 = true → ctx.σ 1 2 4 = false → ctx.σ 5 7 8 = false → ctx.σ 2 5 6 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 2 4 5 6 lt24 lt45 lt56 a0 a3 hp)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r19 ctx u0 a2 hp)
  have u3 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 a2)
  have u4 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u0 hp u2)
  have u5 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u6 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u5)
  have u7 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u5)
  have u8 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u0 u6)
  have u9 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r104 ctx hp a0 a1 a2 a3)
  have u10 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 4 5 7 8 lt45 lt57 lt78 hp a2 u9)
  have u11 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 4 5 6 8 lt45 lt56 lt68 hp u3 u10)
  have u12 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 4 5 7 8 lt45 lt57 lt78 hp a2 u10)
  have u13 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u7 hp u11)
  have u14 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a0 u11)
  have u15 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u14 hp u2)
  have u16 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u15 u12)
  have u17 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 2 3 4 5 lt23 lt34 lt45 hp u16 a0)
  have u18 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 3 4 5 lt23 lt34 lt45 hp u16 u17)
  have u19 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 7 8 lt23 lt34 lt47 lt78 u18 hp u9)
  have u20 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r85 ctx hp u6 u16 a2 u4 u19)
  have u21 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u8 u20)
  have u22 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u7 u20 hp)
  have u23 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u22 hp u4)
  have u24 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 5 7 8 lt35 lt57 lt78 u23 a2 hp)
  have u25 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 5 7 8 lt35 lt57 lt78 u24 a2 hp)
  have u26 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u21 hp u25)
  have u27 : ctx.σ 0 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 hp u23 a2)
  have u28 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u27 u13)
  have u29 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 4 6 lt01 lt14 lt46 u28 hp u5)
  c100 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u26 u29 u4
private lemma r106 (ctx : Ctx) : ctx.σ 4 6 7 = true → ctx.σ 2 4 5 = false → ctx.σ 5 6 7 = false → ctx.σ 2 4 7 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 hp a3)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r37 ctx a3 hp)
  have u3 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 4 6 7 8 lt46 lt67 lt78 a0 u2 hp)
  have u4 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 4 6 7 8 lt46 lt67 lt78 u3 u2 hp)
  have u5 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 7 8 lt02 lt24 lt47 lt78 hp a3 u4)
  have u6 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u5 a1)
  have u7 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 7 lt01 lt15 lt56 lt67 u6 hp a2)
  have u8 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u1 u7 hp)
  c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 u8 a0 u2
private lemma r107 (ctx : Ctx) : ctx.σ 2 4 7 = true → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 hp a0)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx a1 hp)
  have u3 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 a1)
  have u4 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 u3)
  have u5 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 a0 hp u4)
  have u6 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u7 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u6)
  have u8 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u6)
  have u9 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r99 ctx hp a1)
  have u10 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r105 ctx hp u1 a1 u5)
  have u11 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 5 7 lt24 lt45 lt57 u10 hp a0)
  have u12 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u1 hp u10)
  have u13 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u12 hp u4)
  have u14 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 u6 hp u13)
  have u15 : ctx.σ 3 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 7 8 lt03 lt35 lt57 lt78 u14 hp a1)
  have u16 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r106 ctx hp u10 u4 a0)
  have u17 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 4 6 7 lt24 lt46 lt67 hp u16 a0)
  have u18 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u17 u7)
  have u19 : ctx.σ 0 1 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u18 u10)
  have u20 : ctx.σ 1 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 6 7 lt01 lt15 lt56 lt67 u19 hp u4)
  have u21 : ctx.σ 1 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 5 7 8 lt01 lt15 lt57 lt78 u19 hp a1)
  have u22 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u9 u20 hp)
  have u23 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u22 hp u2)
  have u24 : ctx.σ 1 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 hp u21 u23)
  have u25 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 3 6 lt01 lt13 lt36 hp u24 u6)
  have u26 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u15 u16)
  have u27 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u8 hp u26)
  have u28 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 u25 u27 hp)
  c110 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u28 u23 u11
private lemma r108 (ctx : Ctx) : ctx.σ 2 4 5 = false → ctx.σ 5 7 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 a0 hp a1)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r29 ctx a1 hp)
  have u3 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 a1)
  have u4 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u2 u3)
  have u5 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 4 5 6 7 lt45 lt56 lt67 hp u4 u0)
  have u6 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u7 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 4 5 6 lt01 lt14 lt45 lt56 u6 hp u5)
  have u8 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u1 u7 hp)
  have u9 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 1 2 4 5 lt12 lt24 lt45 u8 a0 hp)
  have u10 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r99 ctx hp a1)
  have u11 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r49 ctx hp u10 a0 u3)
  have u12 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r50 ctx hp u10 a1 u11)
  have u13 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r52 ctx u12 a0 a1 u9 hp)
  r107 ctx u13 a1
private lemma r109 (ctx : Ctx) : ctx.σ 5 7 8 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => r107 ctx hp a0)
  have u2 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => r108 ctx hp a0)
  have u3 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 2 4 5 7 lt24 lt45 lt57 u2 hp u1)
  have u4 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 2 5 7 8 lt25 lt57 lt78 u3 a0 hp)
  have u5 : ctx.σ 2 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 2 5 7 8 lt25 lt57 lt78 u4 a0 hp)
  have u6 : ctx.σ 2 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 2 4 7 8 lt24 lt47 lt78 u1 u5 hp)
  have u7 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 5 8 lt24 lt45 lt58 u2 hp u6)
  have u8 : ctx.σ 4 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 7 8 lt45 lt57 lt78 u7 a0 hp)
  have u9 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 hp u2)
  c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 u9 u1 u8
private lemma r110 (ctx : Ctx) : ctx.σ 3 4 6 = false → ctx.σ 1 3 7 = false → ctx.σ 2 4 6 = true → ctx.σ 3 4 5 = true → ctx.σ 4 6 7 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 hp a0 a4)
  have u1 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 hp u0 a3)
  have u2 : ctx.σ 3 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 u1 a1 hp)
  have u3 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 hp u0 a3)
  have u4 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 a0 u2 hp)
  have u5 : ctx.σ 2 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 a2 hp u4)
  have u6 : ctx.σ 0 1 2 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 hp u3 u5)
  hsym ctx u6
private lemma r111 (ctx : Ctx) : ctx.σ 2 4 7 = false → ctx.σ 4 5 6 = false → ctx.σ 5 6 7 = false → ctx.σ 1 2 3 = false → ctx.σ 2 4 5 = true → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 5 7 lt24 lt45 lt57 a4 hp a0)
  have u1 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 6 7 lt45 lt56 lt67 u0 a2 hp)
  have u2 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp a1 a2)
  have u3 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a3 u2 hp)
  have u4 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp a1 a2)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u6 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u5 hp a4)
  have u7 : ctx.σ 1 3 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 u6 hp a0)
  have u8 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u6 hp u1)
  have u9 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 7 8 lt12 lt24 lt47 lt78 u6 a0 hp)
  have u10 : ctx.σ 5 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a1 u9 hp)
  have u11 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u3 hp u10)
  have u12 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 hp u11 a2)
  have u13 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u11 a2)
  have u14 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 7 lt12 lt23 lt34 lt47 a3 hp u13)
  have u15 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r63 ctx u14 a0 hp)
  have u16 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u5 hp u15)
  have u17 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u5 hp u15)
  have u18 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r110 ctx hp u7 u8 u4 u1)
  have u19 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 u17 hp u18)
  have u20 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 7 lt01 lt13 lt34 lt47 hp u19 u13)
  have u21 : ctx.σ 0 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u20 hp u12)
  have u22 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 u21 hp u16)
  c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u14 u22 u18
private lemma r112 (ctx : Ctx) : ctx.σ 0 1 3 = false → ctx.σ 0 4 5 = true → ctx.σ 5 6 7 = false → ctx.σ 1 3 4 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 a0 a3 hp)
  have u1 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 0 1 3 4 5 lt01 lt13 lt34 lt45 a0 a1 hp)
  have u2 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 7 lt01 lt13 lt34 lt47 a0 a3 hp)
  have u3 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u2 hp a2)
  have u4 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp u1 u3)
  have u5 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u6 : ctx.σ 0 1 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u5 u4 hp)
  r97 ctx u0 u6
private lemma r113 (ctx : Ctx) : ctx.σ 4 5 6 = false → ctx.σ 5 6 7 = false → ctx.σ 1 2 3 = false → ctx.σ 2 4 5 = true → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 4 5 6 7 lt45 lt56 lt67 a0 a1 hp)
  have u1 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 6 7 lt45 lt56 lt67 u0 a1 hp)
  have u2 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 4 5 6 7 lt04 lt45 lt56 lt67 hp a0 a1)
  have u3 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp a0 a1)
  have u4 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 a2 u3 hp)
  have u5 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp a0 a1)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u7 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r97 ctx u5 hp)
  have u8 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u6 hp u7)
  have u9 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u6 hp u7)
  have u10 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u11 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 7 8 lt23 lt35 lt57 lt78 u4 hp u10)
  have u12 : ctx.σ 2 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r111 ctx hp a0 a1 a2 a3)
  have u13 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u12 hp a1)
  have u14 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp u13 u8)
  have u15 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 2 5 6 lt12 lt25 lt56 hp u13 u9)
  have u16 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u14 u3)
  have u17 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u16 hp u1)
  have u18 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u15 hp u5)
  have u19 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r112 ctx hp u2 a1 u18)
  have u20 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u19 u14 hp)
  have u21 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 u20 u17 hp)
  have u22 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 u20 hp u11)
  have u23 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u16 u22 hp)
  have u24 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u4 u21 hp)
  c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 a0 u23 u24
private lemma r114 (ctx : Ctx) : ctx.σ 5 6 7 = false → ctx.σ 1 2 3 = false → ctx.σ 2 4 5 = true → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 hp a2)
  have u2 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u3 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u2)
  have u4 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u2)
  have u5 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u6 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 a2 hp u5)
  have u7 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 6 7 lt45 lt56 lt67 u6 a0 hp)
  have u8 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u1 hp u7)
  have u9 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u8 u3)
  have u10 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r113 ctx hp a0 a1 a2)
  have u11 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 2 4 5 6 lt24 lt45 lt56 u8 u10 hp)
  have u12 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 2 5 6 lt12 lt25 lt56 hp u11 u4)
  have u13 : ctx.σ 1 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u4 hp u10)
  have u14 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 5 7 lt01 lt14 lt45 lt57 hp u13 u6)
  have u15 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a2 u10)
  have u16 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 3 6 lt02 lt23 lt36 hp u15 u3)
  have u17 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u14 u16 hp)
  have u18 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u17 hp u10)
  have u19 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 4 5 7 lt34 lt45 lt57 u18 u6 hp)
  have u20 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 5 7 lt34 lt45 lt57 u19 u6 hp)
  have u21 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 7 lt13 lt34 lt45 lt57 hp u18 u6)
  have u22 : ctx.σ 0 1 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp u9 u21)
  r83 ctx u22 u5 u13 a0 u19 u12 u20 u1
private lemma r115 (ctx : Ctx) : ctx.σ 1 3 6 = true → ctx.σ 3 4 6 = false → ctx.σ 0 1 3 = false → ctx.σ 1 2 4 = false → ctx.σ 2 5 6 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 1 3 4 6 lt13 lt34 lt46 hp a1 a0)
  have u1 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 1 2 3 4 lt12 lt23 lt34 a3 hp u0)
  have u2 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 a3 a0 hp)
  have u3 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 hp a0 a4)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 7 lt01 lt12 lt25 lt57 u4 u3 hp)
  have u6 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u4 u3 hp)
  have u7 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 u2 u5 hp)
  have u8 : ctx.σ 4 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 u2 u6 hp)
  have u9 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 a1 u7 hp)
  have u10 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u6 hp u9)
  have u11 : ctx.σ 3 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 a1 hp u8)
  have u12 : ctx.σ 1 3 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 7 8 lt01 lt13 lt37 lt78 a2 hp u11)
  have u13 : ctx.σ 1 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 hp u12 u10)
  have u14 : ctx.σ 0 1 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u4 u13 hp)
  r88 ctx u1 u14
private lemma r116 (ctx : Ctx) : ctx.σ 1 3 4 = true → ctx.σ 0 1 3 = false → ctx.σ 4 5 7 = false → ctx.σ 1 2 4 = false → ctx.σ 2 5 6 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 1 2 3 4 lt12 lt23 lt34 a3 hp a0)
  have u1 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u0 a4 hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 1 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r115 ctx hp u1 a1 a3 a4)
  have u4 : ctx.σ 3 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 6 7 lt01 lt13 lt36 lt67 a1 u3 hp)
  have u5 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 hp u4 u2)
  have u6 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 2 3 4 6 lt23 lt34 lt46 u0 hp u5)
  have u7 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a3 u6 hp)
  have u8 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 hp u4 a2)
  have u9 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 3 4 5 8 lt13 lt34 lt45 lt58 a0 u8 hp)
  c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u9 u7 u2
private lemma r117 (ctx : Ctx) : ctx.σ 0 1 3 = false → ctx.σ 2 5 6 = false → ctx.σ 1 2 3 = false → ctx.σ 4 5 7 = false → ctx.σ 1 2 4 = false → False :=
  fun a0 a1 a2 a3 a4 =>
  have u0 : ctx.σ 2 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 7 lt12 lt24 lt45 lt57 a4 hp a3)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u4 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u3)
  have u5 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u6 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r114 ctx hp a2 u0)
  have u7 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp u6 u2)
  have u8 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 a0 hp u7)
  have u9 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 1 3 5 7 8 lt13 lt35 lt57 lt78 u8 hp u5)
  have u10 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r116 ctx hp a0 a3 a4 a1)
  have u11 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 0 1 3 4 lt01 lt13 lt34 a0 u10 hp)
  have u12 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 a0 u10 hp)
  have u13 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 3 4 7 lt01 lt13 lt34 lt47 a0 u10 hp)
  have u14 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u12 u9 hp)
  have u15 : ctx.σ 1 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u11 hp u14)
  have u16 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 1 2 3 4 6 lt12 lt23 lt34 lt46 a2 u15 hp)
  have u17 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 hp u15 a1)
  have u18 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u1 u17 hp)
  have u19 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u16 u18 hp)
  have u20 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 3 5 6 8 lt35 lt56 lt68 u7 u19 hp)
  have u21 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u18 hp u2)
  have u22 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u4 hp u21)
  have u23 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u11 u22 hp)
  c101 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u13 u20 u23
private lemma r118 (ctx : Ctx) : ctx.σ 1 2 5 = true → ctx.σ 0 2 3 = false → ctx.σ 1 2 3 = false → ctx.σ 2 5 6 = false → ctx.σ 0 1 3 = true → ctx.σ 1 2 4 = false → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have u0 : ctx.σ 1 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 1 2 3 5 lt12 lt23 lt35 a2 hp a0)
  have u1 : ctx.σ 0 1 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 3 5 lt01 lt13 lt35 a4 u0 hp)
  have u2 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m1F ctx 1 2 4 5 lt12 lt24 lt45 a5 hp a0)
  have u3 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 0 1 4 5 lt01 lt14 lt45 u1 u2 hp)
  have u4 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 5 6 lt01 lt13 lt35 lt56 a4 u0 hp)
  have u5 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 3 5 8 lt01 lt13 lt35 lt58 a4 u0 hp)
  have u6 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u7 : ctx.σ 2 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 5 8 lt01 lt12 lt25 lt58 u6 a0 hp)
  have u8 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r43 ctx u4 hp)
  have u9 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 u7 hp u8)
  have u10 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u5 hp u8)
  have u11 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 6 7 lt02 lt23 lt36 lt67 a1 hp u10)
  have u12 : ctx.σ 3 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u11 u7 hp)
  have u13 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u14 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u6 hp u13)
  have u15 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u6 hp u13)
  have u16 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 3 6 lt01 lt13 lt36 a4 hp u13)
  have u17 : ctx.σ 0 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 0 3 6 8 lt03 lt36 lt68 u16 u12 hp)
  have u18 : ctx.σ 0 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 0 3 6 8 lt03 lt36 lt68 u17 u12 hp)
  have u19 : ctx.σ 0 1 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 0 1 6 8 lt01 lt16 lt68 u13 u18 hp)
  have u20 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 4 5 8 lt01 lt14 lt45 lt58 u19 u3 hp)
  have u21 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u15 hp u9)
  have u22 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u20 hp u8)
  have u23 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a5 hp u22)
  have u24 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u23 u14)
  have u25 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a4 u24 hp)
  have u26 : ctx.σ 3 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 u25 hp u22)
  have u27 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a3 u26)
  have u28 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp a1 u27)
  have u29 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u28 u21 hp)
  have u30 : ctx.σ 3 4 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 4 7 lt02 lt23 lt34 lt47 a1 u27 hp)
  c101 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 u30 u5 u29
private lemma r119 (ctx : Ctx) : ctx.σ 3 4 6 = true → ctx.σ 0 2 3 = false → ctx.σ 1 4 6 = false → ctx.σ 2 5 6 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp a3 a0)
  have u1 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 hp a1 u0)
  have u2 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 6 7 lt01 lt14 lt46 lt67 u1 a2 hp)
  have u3 : ctx.σ 6 7 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 a0 u2 hp)
  r44 ctx u3
private lemma r120 (ctx : Ctx) : ctx.σ 4 6 7 = false → ctx.σ 0 1 3 = true → ctx.σ 3 4 6 = false → ctx.σ 1 2 4 = false → False :=
  fun a0 a1 a2 a3 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a3 hp a0)
  have u1 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2F ctx 2 3 4 6 lt23 lt34 lt46 hp a2 u0)
  have u2 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3F ctx 2 3 4 6 lt23 lt34 lt46 hp a2 u1)
  have u3 : ctx.σ 1 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 6 7 lt13 lt34 lt46 lt67 hp a2 a0)
  have u4 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 a1 hp u3)
  have u5 : ctx.σ 0 2 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 u4 u0 hp)
  have u6 : ctx.σ 0 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 0 2 3 6 lt02 lt23 lt36 u5 u1 hp)
  have u7 : ctx.σ 0 1 6 = true := Bool.eq_true_of_not_eq_false (fun hp => m1T ctx 0 1 3 6 lt01 lt13 lt36 a1 u6 hp)
  r88 ctx u2 u7
private lemma r121 (ctx : Ctx) : ctx.σ 1 2 3 = false → ctx.σ 2 4 5 = true → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 hp a1)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u4 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 a1 hp u3)
  have u5 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r114 ctx hp a0 a1)
  have u6 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 4 5 6 7 lt45 lt56 lt67 hp u5 u4)
  have u7 : ctx.σ 0 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 5 6 7 8 lt05 lt56 lt67 lt78 hp u5 u2)
  have u8 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 5 6 7 8 lt25 lt56 lt67 lt78 hp u5 u2)
  have u9 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 hp u5 u2)
  have u10 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 a0 hp u9)
  have u11 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => r69 ctx hp u7 u10)
  have u12 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r117 ctx hp u8 a0 u4 u1)
  have u13 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r118 ctx hp u11 a0 u8 u12 u1)
  have u14 : ctx.σ 1 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u13 hp u8)
  have u15 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r119 ctx hp u11 u14 u8)
  have u16 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 4 6 lt02 lt23 lt34 lt46 u11 hp u15)
  have u17 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r120 ctx hp u12 u15 u1)
  have u18 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u17 u2)
  have u19 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 2 4 5 8 lt02 lt24 lt45 lt58 hp a1 u18)
  have u20 : ctx.σ 1 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u12 u19 hp)
  have u21 : ctx.σ 3 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 4 5 6 lt13 lt34 lt45 lt56 u20 hp u6)
  c111 ctx 2 3 4 5 8 lt23 lt34 lt45 lt58 u16 u21 u18
private lemma r122 (ctx : Ctx) : ctx.σ 2 4 5 = true → False :=
  fun a0 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 hp a0)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u4 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u3)
  have u5 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u3)
  have u6 : ctx.σ 1 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => r121 ctx hp a0)
  have u7 : ctx.σ 0 1 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 3 lt01 lt12 lt23 u0 u6 hp)
  have u8 : ctx.σ 0 2 3 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 0 1 2 3 lt01 lt12 lt23 u7 u6 hp)
  have u9 : ctx.σ 0 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 3 6 lt01 lt13 lt36 u7 hp u3)
  have u10 : ctx.σ 2 3 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 3 6 lt02 lt23 lt36 u8 hp u4)
  have u11 : ctx.σ 2 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 u6 hp)
  have u12 : ctx.σ 2 3 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u0 u6 hp)
  have u13 : ctx.σ 4 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u10 a0 hp)
  have u14 : ctx.σ 4 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 4 5 8 lt23 lt34 lt45 lt58 u12 a0 hp)
  have u15 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 6 7 8 lt23 lt36 lt67 lt78 u12 hp u2)
  have u16 : ctx.σ 1 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u5 hp u15)
  have u17 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u14 hp u2)
  have u18 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 u1 hp u17)
  have u19 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c010 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u11 u18 hp)
  have u20 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 3 5 6 lt03 lt35 lt56 hp u19 u9)
  have u21 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 3 5 lt01 lt12 lt23 lt35 u0 u20 hp)
  have u22 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 5 6 7 8 lt35 lt56 lt67 lt78 u19 hp u2)
  have u23 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u21 hp u22)
  have u24 : ctx.σ 0 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 5 6 lt02 lt25 lt56 hp u23 u4)
  have u25 : ctx.σ 1 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 4 5 6 7 lt14 lt45 lt56 lt67 hp u13 u22)
  have u26 : ctx.σ 0 1 4 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 hp u24 u25)
  have u27 : ctx.σ 4 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 1 4 7 8 lt01 lt14 lt47 lt78 u26 u16 hp)
  have u28 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 3 5 6 8 lt23 lt35 lt56 lt68 u12 u23 hp)
  c001 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u13 u27 u28
private lemma r123 (ctx : Ctx) : ctx.σ 1 2 4 = false → ctx.σ 4 6 7 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 6 7 lt12 lt24 lt46 lt67 a0 hp a1)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u3 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u2)
  have u4 : ctx.σ 0 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 hp u0 u3)
  have u5 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u6 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r122 ctx hp)
  have u7 : ctx.σ 0 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 0 2 3 4 5 lt02 lt23 lt34 lt45 u4 hp u6)
  have u8 : ctx.σ 4 5 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 4 5 7 lt02 lt24 lt45 lt57 u4 u6 hp)
  have u9 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2T ctx 4 5 6 7 lt45 lt56 lt67 u8 hp a1)
  have u10 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 3 5 6 7 lt03 lt35 lt56 lt67 u7 hp u9)
  have u11 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 5 7 8 lt34 lt45 lt57 lt78 hp u8 u5)
  have u12 : ctx.σ 4 6 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c101 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u8 hp u5)
  have u13 : ctx.σ 2 3 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 2 3 4 6 8 lt23 lt34 lt46 lt68 hp u0 u12)
  have u14 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 8 lt01 lt12 lt23 lt38 u1 hp u13)
  have u15 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u14 hp u11)
  r46 ctx u15 u10 u12 u9 u5 u6
private lemma r124 (ctx : Ctx) : ctx.σ 4 6 7 = false → False :=
  fun a0 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r98 ctx hp)
  have u2 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u0 hp u1)
  have u3 : ctx.σ 1 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => r123 ctx hp a0)
  have u4 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 4 lt01 lt12 lt24 u0 u3 hp)
  have u5 : ctx.σ 0 2 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m2T ctx 0 1 2 4 lt01 lt12 lt24 u4 u3 hp)
  have u6 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 4 6 lt02 lt24 lt46 u5 hp u2)
  have u7 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp u3)
  have u8 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 u1 u7 hp)
  have u9 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 3 4 6 7 lt34 lt46 lt67 u8 a0 hp)
  have u10 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 3 4 6 7 lt34 lt46 lt67 u9 a0 hp)
  have u11 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 hp u8 a0)
  have u12 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp u11)
  have u13 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u12 hp u10)
  have u14 : ctx.σ 0 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 2 3 6 lt02 lt23 lt36 hp u13 u2)
  have u15 : ctx.σ 3 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u8 hp a0)
  have u16 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 0 2 3 5 7 lt02 lt23 lt35 lt57 u14 hp u15)
  r56 ctx u6 u13 u12 u16 a0
private lemma r125 (ctx : Ctx) : ctx.σ 2 5 6 = true → ctx.σ 2 3 4 = true → ctx.σ 2 4 8 = false → False :=
  fun a0 a1 a2 =>
  have u0 : ctx.σ 5 6 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 6 8 lt24 lt45 lt56 lt68 a2 a0 hp)
  have u1 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u2 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u1 hp a1)
  have u3 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u4 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 5 6 7 8 lt56 lt67 lt78 hp u3 u0)
  have u5 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r88 ctx a1 hp)
  have u6 : ctx.σ 1 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 1 2 6 lt01 lt12 lt26 u1 hp u5)
  have u7 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u8 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 5 7 8 lt24 lt45 lt57 lt78 a2 hp u7)
  have u9 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r114 ctx u4 u2 hp)
  have u10 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 2 4 5 7 lt24 lt45 lt57 u9 u8 hp)
  have u11 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r49 ctx hp u2 u9 u0)
  have u12 : ctx.σ 2 4 6 = true := Bool.eq_true_of_not_eq_false (fun hp => r45 ctx hp a1 u4 u7 u11)
  have u13 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 1 2 4 6 lt12 lt24 lt46 hp u12 u6)
  have u14 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 2 4 6 7 lt24 lt46 lt67 u12 hp u10)
  r123 ctx u13 u14
private lemma r126 (ctx : Ctx) : ctx.σ 5 6 7 = false → ctx.σ 2 5 6 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 2 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 2 5 6 7 lt25 lt56 lt67 a1 a0 hp)
  have u1 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 2 5 6 7 lt25 lt56 lt67 u0 a0 hp)
  have u2 : ctx.σ 1 2 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 hp a1 a0)
  have u3 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c100 ctx 2 4 5 6 7 lt24 lt45 lt56 lt67 hp a1 a0)
  have u4 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u5 : ctx.σ 0 4 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u4 hp u2)
  have u6 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r68 ctx u3 hp)
  have u7 : ctx.σ 0 2 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 2 6 lt01 lt12 lt26 u4 hp u6)
  have u8 : ctx.σ 0 2 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 0 2 6 7 lt02 lt26 lt67 u7 u1 hp)
  have u9 : ctx.σ 0 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 0 2 4 7 lt02 lt24 lt47 u8 u3 hp)
  have u10 : ctx.σ 4 5 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 4 5 7 lt04 lt45 lt57 u5 hp u9)
  have u11 : ctx.σ 4 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => m2F ctx 4 5 6 7 lt45 lt56 lt67 u10 a0 hp)
  r124 ctx u11
private lemma r127 (ctx : Ctx) : ctx.σ 2 3 4 = true → ctx.σ 2 4 8 = false → False :=
  fun a0 a1 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 1 2 3 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp a0)
  have u2 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u3 : ctx.σ 2 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 a1 hp u2)
  have u4 : ctx.σ 3 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 2 3 4 6 7 lt23 lt34 lt46 lt67 a0 u3 hp)
  have u5 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r121 ctx u1 hp)
  have u6 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r124 ctx hp)
  have u7 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u6 u2)
  have u8 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 3 4 5 8 lt23 lt34 lt45 lt58 a0 hp u7)
  have u9 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r125 ctx hp a0 a1)
  have u10 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r126 ctx hp u9)
  have u11 : ctx.σ 3 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 3 4 5 6 7 lt34 lt45 lt56 lt67 u4 hp u10)
  have u12 : ctx.σ 2 3 5 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 5 6 lt12 lt23 lt35 lt56 u1 hp u11)
  have u13 : ctx.σ 3 5 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c101 ctx 2 3 4 5 8 lt23 lt34 lt45 lt58 u12 a1 hp)
  have u14 : ctx.σ 3 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => m1F ctx 3 4 5 8 lt34 lt45 lt58 u8 u13 hp)
  have u15 : ctx.σ 3 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 u14 hp u2)
  have u16 : ctx.σ 2 3 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 3 6 7 lt12 lt23 lt36 lt67 u1 hp u15)
  have u17 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c100 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u16 u5 hp)
  c111 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u17 u10 u2
private lemma r128 (ctx : Ctx) : ctx.σ 1 2 4 = true → False :=
  fun a0 =>
  have u0 : ctx.σ 0 1 2 = true := Bool.eq_true_of_not_eq_false (fun hp => hsym ctx hp)
  have u1 : ctx.σ 0 1 4 = true := Bool.eq_true_of_not_eq_false (fun hp => m3T ctx 0 1 2 4 lt01 lt12 lt24 u0 a0 hp)
  have u2 : ctx.σ 0 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c110 ctx 0 1 2 3 4 lt01 lt12 lt23 lt34 u0 hp a0)
  have u3 : ctx.σ 2 4 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 7 lt01 lt12 lt24 lt47 u0 a0 hp)
  have u4 : ctx.σ 2 4 8 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 1 2 4 8 lt01 lt12 lt24 lt48 u0 a0 hp)
  have u5 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u6 : ctx.σ 0 1 6 = false := Bool.eq_false_of_not_eq_true (fun hp => r68 ctx u3 hp)
  have u7 : ctx.σ 0 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => m1T ctx 0 1 4 6 lt01 lt14 lt46 u1 hp u6)
  have u8 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c011 ctx 0 1 3 4 6 lt01 lt13 lt34 lt46 u6 u2 hp)
  have u9 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r124 ctx hp)
  have u10 : ctx.σ 4 5 8 = true := Bool.eq_true_of_not_eq_false (fun hp => c011 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 hp u9 u5)
  have u11 : ctx.σ 3 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 0 3 4 5 8 lt03 lt34 lt45 lt58 u2 hp u10)
  have u12 : ctx.σ 2 3 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r127 ctx hp u4)
  have u13 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u12 u11 hp)
  have u14 : ctx.σ 0 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3T ctx 0 4 5 6 lt04 lt45 lt56 hp u13 u7)
  have u15 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c110 ctx 0 1 2 4 5 lt01 lt12 lt24 lt45 u0 u14 hp)
  have u16 : ctx.σ 2 5 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 u12 hp u8)
  have u17 : ctx.σ 5 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u15 u16 hp)
  c111 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u13 u17 u5
private lemma r129 (ctx : Ctx) : False :=
  have u0 : ctx.σ 6 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r44 ctx hp)
  have u1 : ctx.σ 5 7 8 = true := Bool.eq_true_of_not_eq_false (fun hp => r109 ctx hp)
  have u2 : ctx.σ 2 4 5 = false := Bool.eq_false_of_not_eq_true (fun hp => r122 ctx hp)
  have u3 : ctx.σ 4 6 7 = true := Bool.eq_true_of_not_eq_false (fun hp => r124 ctx hp)
  have u4 : ctx.σ 2 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 2 4 6 7 8 lt24 lt46 lt67 lt78 hp u3 u0)
  have u5 : ctx.σ 3 4 6 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 3 4 6 7 8 lt34 lt46 lt67 lt78 hp u3 u0)
  have u6 : ctx.σ 1 2 4 = false := Bool.eq_false_of_not_eq_true (fun hp => r128 ctx hp)
  have u7 : ctx.σ 1 2 5 = false := Bool.eq_false_of_not_eq_true (fun hp => m3F ctx 1 2 4 5 lt12 lt24 lt45 u6 u2 hp)
  have u8 : ctx.σ 1 3 5 = false := Bool.eq_false_of_not_eq_true (fun hp => c010 ctx 1 2 3 4 5 lt12 lt23 lt34 lt45 u6 hp u2)
  have u9 : ctx.σ 4 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 4 5 6 lt12 lt24 lt45 lt56 u6 u2 hp)
  have u10 : ctx.σ 5 6 7 = false := Bool.eq_false_of_not_eq_true (fun hp => c111 ctx 4 5 6 7 8 lt45 lt56 lt67 lt78 u9 hp u0)
  have u11 : ctx.σ 2 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 2 5 6 7 lt12 lt25 lt56 lt67 u7 hp u10)
  have u12 : ctx.σ 3 5 6 = true := Bool.eq_true_of_not_eq_false (fun hp => c000 ctx 1 3 5 6 7 lt13 lt35 lt56 lt67 u8 hp u10)
  have u13 : ctx.σ 2 3 4 = true := Bool.eq_true_of_not_eq_false (fun hp => c001 ctx 2 3 4 5 6 lt23 lt34 lt45 lt56 hp u11 u5)
  r45 ctx u4 u13 u10 u1 u12

private theorem es5_true_012 (σ : Fin 9 → Fin 9 → Fin 9 → Bool)
    (hmono : IsSignotope σ) (h012 : σ 0 1 2 = true) :
    ∃ S : Finset (Fin 9), S.card = 5 ∧ IsConv σ S := by
  by_contra h
  have hno : NoConv5 σ := fun S hcard hconv => h ⟨S, hcard, hconv⟩
  exact r129 ⟨σ, hmono, hno, h012⟩

private lemma bool_not_inj {x y : Bool} (h : (!x) = (!y)) : x = y := by
  cases x <;> cases y <;> simp_all

theorem es5_signotope (σ : Fin 9 → Fin 9 → Fin 9 → Bool)
    (hmono : IsSignotope σ) :
    ∃ S : Finset (Fin 9), S.card = 5 ∧ IsConv σ S := by
  cases h0 : σ 0 1 2 with
  | true => exact es5_true_012 σ hmono h0
  | false =>
    let τ : Fin 9 → Fin 9 → Fin 9 → Bool := fun a b c => !(σ a b c)
    have hτ : IsSignotope τ := by
      intro a b c d hab hbc hcd
      obtain ⟨h1, h2, h3⟩ := hmono a b c d hab hbc hcd
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
      · exact congrArg Bool.not (h1 (bool_not_inj he))
      · exact congrArg Bool.not (h2 (bool_not_inj he))
      · exact congrArg Bool.not (h3 (bool_not_inj he))
    have hτ0 : τ 0 1 2 = true := by simp [τ, h0]
    obtain ⟨S, hSc, hSconv⟩ := es5_true_012 τ hτ hτ0
    refine ⟨S, hSc, fun a ha b hb c hc d hd hab hbc hcd => ?_⟩
    obtain ⟨e1, e2⟩ := hSconv a ha b hb c hc d hd hab hbc hcd
    exact ⟨bool_not_inj e1, bool_not_inj e2⟩

end ES5Signotope

namespace Erdos107R2H2R2H1

private def det3 (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)

private lemma syzygy_abd_of_abc_bcd (p₀ p₁ p₂ p₃ : ℤ × ℤ) :
    (p₂.1 - p₁.1) * det3 p₀ p₁ p₃ =
      (p₃.1 - p₁.1) * det3 p₀ p₁ p₂ + (p₁.1 - p₀.1) * det3 p₁ p₂ p₃ := by
  unfold det3; ring

private lemma syzygy_abd_of_abc_acd (p₀ p₁ p₂ p₃ : ℤ × ℤ) :
    (p₂.1 - p₀.1) * det3 p₀ p₁ p₃ =
      (p₃.1 - p₀.1) * det3 p₀ p₁ p₂ + (p₁.1 - p₀.1) * det3 p₀ p₂ p₃ := by
  unfold det3; ring

private lemma syzygy_acd_of_abd_bcd (p₀ p₁ p₂ p₃ : ℤ × ℤ) :
    (p₃.1 - p₁.1) * det3 p₀ p₂ p₃ =
      (p₃.1 - p₂.1) * det3 p₀ p₁ p₃ + (p₃.1 - p₀.1) * det3 p₁ p₂ p₃ := by
  unfold det3; ring

private lemma sign_between_int {α β γ u v w : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlin : γ * v = α * u + β * w) (heq : decide (0 < u) = decide (0 < w)) :
    decide (0 < v) = decide (0 < u) := by
  by_cases hu : 0 < u
  · have hw : 0 < w := of_decide_eq_true (heq.symm.trans (decide_eq_true hu))
    have hpos : 0 < γ * v := by rw [hlin]; nlinarith
    have hv : 0 < v := by nlinarith
    rw [decide_eq_true hv, decide_eq_true hu]
  · have hw : ¬ 0 < w := of_decide_eq_false (heq.symm.trans (decide_eq_false hu))
    have hnonpos : γ * v ≤ 0 := by rw [hlin]; nlinarith
    have hv : ¬ 0 < v := by intro hpos; nlinarith
    rw [decide_eq_false hv, decide_eq_false hu]

private lemma signotope_of_int_pts (Q : Fin 9 → ℤ × ℤ)
    (hmono : StrictMono (fun i => (Q i).1)) :
    ES5Signotope.IsSignotope (fun a b c => decide (0 < det3 (Q a) (Q b) (Q c))) := by
  intro a b c d hab hbc hcd
  have hba : 0 < (Q b).1 - (Q a).1 := sub_pos.mpr (hmono hab)
  have hcb : 0 < (Q c).1 - (Q b).1 := sub_pos.mpr (hmono hbc)
  have hdc : 0 < (Q d).1 - (Q c).1 := sub_pos.mpr (hmono hcd)
  have hca : 0 < (Q c).1 - (Q a).1 := sub_pos.mpr (hmono (lt_trans hab hbc))
  have hdb : 0 < (Q d).1 - (Q b).1 := sub_pos.mpr (hmono (lt_trans hbc hcd))
  have hda : 0 < (Q d).1 - (Q a).1 := sub_pos.mpr (hmono (lt_trans (lt_trans hab hbc) hcd))
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · exact sign_between_int hda hba hca (syzygy_abd_of_abc_acd (Q a) (Q b) (Q c) (Q d)) he
  · exact sign_between_int hdc hda hdb (syzygy_acd_of_abd_bcd (Q a) (Q b) (Q c) (Q d)) he
  · exact sign_between_int hdb hba hcb (syzygy_abd_of_abc_bcd (Q a) (Q b) (Q c) (Q d)) he

private lemma conv_const_at_mid {σ : Fin 9 → Fin 9 → Fin 9 → Bool} {S : Finset (Fin 9)}
    (hconv : ES5Signotope.IsConv σ S) {a₁ a₂ b c₁ c₂ : Fin 9}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hb : b ∈ S) (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S)
    (h1 : a₁ < b) (h2 : a₂ < b) (h3 : b < c₁) (h4 : b < c₂) :
    σ a₁ b c₁ = σ a₂ b c₂ := by
  have stepR : ∀ {x y z : Fin 9}, x ∈ S → y ∈ S → z ∈ S → x < b → b < y → b < z →
      σ x b y = σ x b z := by
    intro x y z hx hy hz hxb hby hbz
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · exact (hconv x hx b hb y hy z hz hxb hby hlt).1
    · rfl
    · exact (hconv x hx b hb z hz y hy hxb hbz hgt).1.symm
  have stepL : ∀ {x y z : Fin 9}, x ∈ S → y ∈ S → z ∈ S → x < b → y < b → b < z →
      σ x b z = σ y b z := by
    intro x y z hx hy hz hxb hyb hbz
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact (hconv x hx y hy b hb z hz hlt hyb hbz).2
    · rfl
    · exact (hconv y hy x hx b hb z hz hgt hxb hbz).2.symm
  exact (stepR ha₁ hc₁ hc₂ h1 h3 h4).trans (stepL ha₁ ha₂ hc₂ h1 h2 h4)

theorem main : OMA.R_Erdos107_erdos_107_R2_H2_R2.H1 := by
  intro Q hmono hnz
  let σ : Fin 9 → Fin 9 → Fin 9 → Bool := fun a b c => decide (0 < det3 (Q a) (Q b) (Q c))
  obtain ⟨S, hSc, hSconv⟩ := ES5Signotope.es5_signotope σ (signotope_of_int_pts Q hmono)
  refine ⟨S, hSc, fun b hb => ?_⟩
  rintro ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos⟩⟩
  have heq : σ p b q = σ a b c := conv_const_at_mid hSconv hp ha hb hq hc hpb hab hbq hbc
  have hF : σ p b q = false := decide_eq_false (not_lt.mpr (le_of_lt hneg))
  have hT : σ a b c = true := decide_eq_true hpos
  rw [hF, hT] at heq
  exact Bool.noConfusion heq

end Erdos107R2H2R2H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R2.H1 :=
  Erdos107R2H2R2H1.main
