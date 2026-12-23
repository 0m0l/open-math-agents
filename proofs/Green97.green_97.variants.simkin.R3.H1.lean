import OMAReductions.R_Green97_green_97_variants_simkin_R3

import Mathlib.Analysis.SpecialFunctions.Stirling
/-! Credit: @bigdegenenergy. -/
open Finset hiding diag
open Real Filter Green97
open scoped BigOperators
namespace QueensEntropy
noncomputable section

variable {Ω I : Type} [LinearOrder I]

def charge (a b : Prop) [Decidable a] [Decidable b] (z : ℝ) :=
  (if a then z else 0) - (if b then log z else 0)

/-- Sequential binary coding. An unavailable bit is known to be zero for free. -/
theorem kraft (A B : I → Ω → Prop) [∀ i x, Decidable (A i x)]
    [∀ i x, Decidable (B i x)] (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (hb : ∀ i x, B i x → A i x) (s : Finset I) (t : Finset Ω)
    (ha : ∀ i ∈ s, ∀ x ∈ t, ∀ y ∈ t, (∀ j ∈ s, j < i → (B j x ↔ B j y)) → (A i x ↔ A i y))
    (hin : ∀ x ∈ t, ∀ y ∈ t, (∀ i ∈ s, B i x ↔ B i y) → x = y) :
    ∑ x ∈ t, exp (-(∑ i ∈ s, charge (A i x) (B i x) (z i))) ≤ 1 := by
  classical
  induction s using Finset.induction_on_min generalizing t with
  | empty =>
    have h : t.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => hin x hx y hy (by simp))
    simpa using (show (t.card : ℝ) ≤ 1 by exact_mod_cast h)
  | @insert i s hi ih =>
    have hni : i ∉ s := fun h => (hi i h).false
    rcases t.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp
    let f x := exp (-(∑ j ∈ s, charge (A j x) (B j x) (z j)))
    have hsub (v : Finset Ω) (hv : v ⊆ t) (h : ∀ x ∈ v, ∀ y ∈ v, B i x ↔ B i y) :
        ∑ x ∈ v, f x ≤ 1 := by
      apply ih v
      · intro j hj x hx y hy hxy
        apply ha j (mem_insert_of_mem hj) x (hv hx) y (hv hy)
        intro k hk hk'
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk hk'
      · intro x hx y hy hxy
        apply hin x (hv hx) y (hv hy)
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk
    have hA (x) (hx : x ∈ t) : A i x ↔ A i u := by
      apply ha i (mem_insert_self ..) x hx u hu
      intro j hj hji
      rcases mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hji).elim
      exact (hi j hj).not_gt.elim hji
    by_cases h : A i u
    · rw [← sum_filter_add_sum_filter_not t (B i)]
      have h₁ := hsub (t.filter (B i)) (filter_subset ..) (by simp_all only [mem_filter]; tauto)
      have h₀ := hsub (t.filter (fun x => ¬ B i x)) (filter_subset ..) (by simp_all only [mem_filter]; tauto)
      calc
        _ = exp (-z i) * z i * (∑ x ∈ t.filter (B i), f x) +
            exp (-z i) * ∑ x ∈ t.filter (fun x => ¬ B i x), f x := by
          simp only [mul_sum]
          congr 1 <;> apply sum_congr rfl <;> intro x hx <;> obtain ⟨hx,hb'⟩ := mem_filter.mp hx <;>
            simp [sum_insert hni, charge, (hA x hx).mpr h, hb', neg_add, sub_eq_add_neg,
              exp_add, exp_log (hz i), f, mul_assoc, mul_comm, mul_left_comm]
        _ ≤ exp (-z i) * z i * 1 + exp (-z i) * 1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (exp_pos _).le (hz i).le))
            (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)
        _ ≤ 1 := by
          rw [exp_neg]
          have := exp_pos (z i)
          field_simp
          linarith [add_one_le_exp (z i)]
    · have hn (x) (hx : x ∈ t) : ¬ B i x := fun b => h ((hA x hx).mp (hb i x b))
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hsub t (Subset.refl _) ?_)
      · intro x hx
        simp [sum_insert hni, charge, hn x hx, (hA x hx).not.mpr h, f]
      · intro x hx y hy
        simp [hn x hx, hn y hy]

theorem entropy [Fintype Ω] [Nonempty Ω] [Fintype I]
    (A B : I → Ω → Prop) [∀ i x, Decidable (A i x)] [∀ i x, Decidable (B i x)]
    (z : I → ℝ) (hz : ∀ i, 0 < z i) (hb : ∀ i x, B i x → A i x)
    (ha : ∀ i x y, (∀ j, j < i → (B j x ↔ B j y)) → (A i x ↔ A i y))
    (hin : ∀ x y, (∀ i, B i x ↔ B i y) → x = y) :
    log (Fintype.card Ω) ≤ ∑ i, 𝔼 x, charge (A i x) (B i x) (z i) := by
  have h := kraft A B z hz hb univ univ
    (fun i _ x _ y _ h => ha i x y (fun j => h j (mem_univ _)))
    (fun x _ y _ h => hin x y (fun i => h i (mem_univ _)))
  let N := (Fintype.card Ω : ℝ)
  have hp : 0 < N := by unfold N; positivity
  let f x := ∑ i, charge (A i x) (B i x) (z i)
  have he (x : Ω) : log N + 1 - f x ≤ N * exp (-f x) := by
    have hh := add_one_le_exp (log N + -f x)
    rw [exp_add, exp_log hp] at hh
    linarith
  have hs := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hs
  rw [← expect_sum_comm, Fintype.expect_eq_sum_div_card]
  apply (le_div_iff₀ hp).mpr
  change log N * N ≤ ∑ x, f x
  change N * _ - (∑ x, f x) ≤ N * ∑ x, exp (-f x) at hs
  change (∑ x, exp (-f x)) ≤ 1 at h
  linarith [mul_le_mul_of_nonneg_left h hp.le]

variable {J E Q : Type} [Fintype J] [DecidableEq J] [Fintype E] [Fintype Q] {L : ℕ} [NeZero L]

def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma all_prob (P : J → Fin L → Prop) [∀ j t, Decidable (P j t)] :
    (𝔼 f : J → Fin L, bit (∀ j, P j (f j))) = ∏ j, 𝔼 t, bit (P j t) := by
  classical
  have h (f : J → Fin L) : bit (∀ j, P j (f j)) = ∏ j, bit (P j (f j)) := by
    by_cases a : ∀ j, P j (f j)
    · simp [bit, a]
    · rw [show bit (∀ j, P j (f j)) = 0 by simp [bit, a]]
      push Not at a
      obtain ⟨j,hj⟩ := a
      exact (prod_eq_zero (mem_univ j) (by simp [bit,hj])).symm
  simp only [h, Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]
  congr 1
  simpa using (prod_univ_sum (fun _ : J => (univ : Finset (Fin L))) (fun j t => bit (P j t))).symm

def u (t : Fin L) : ℝ := ((L - t.val : ℕ) : ℝ) / L

lemma u_pos (t : Fin L) : 0 < u t := by
  have : 0 < L - t.val := by omega
  exact div_pos (by exact_mod_cast this) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))

lemma available_prob (t : Fin L) (C : J → Prop) [DecidablePred C] :
    (𝔼 f : J → Fin L, bit (∀ j, C j → t ≤ f j)) = u t ^ (univ.filter C).card := by
  classical
  rw [all_prob (fun j r => C j → t ≤ r)]
  have hh : (𝔼 r : Fin L, bit (t ≤ r)) = u t := by
    rw [Fintype.expect_eq_sum_div_card]
    have eq : univ.filter (fun r : Fin L => t ≤ r) = Ici t := by ext; simp
    simp [bit, ← sum_filter, eq, Fin.card_Ici, u]
  rw [← prod_const, prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases hj : C j
  · simpa [hj] using hh
  simp [hj, bit]

lemma time_prob (j : J) (t : Fin L) :
    (𝔼 f : J → Fin L, bit (f j = t)) = 1 / (L : ℝ) := by
  classical
  have h := all_prob (fun k : J => fun r : Fin L => k = j → r = t)
  simp only [forall_eq] at h
  rw [h, prod_eq_single j]
  · simp [Fintype.expect_eq_sum_div_card,bit]
  · intro k _ hk; simp [hk, bit]
  · simp

variable [LinearOrder E] (M : Q → J → E) (C : E → E → Prop) [DecidableRel C]

abbrev Ix (L : ℕ) (E : Type) := Fin L ×ₗ E

def event (i : Ix L E) (x : Q × (J → Fin L)) : Prop :=
  ∃ j, M x.1 j = (ofLex i).2 ∧ x.2 j = (ofLex i).1

def free (i : Ix L E) (x : Q × (J → Fin L)) : Prop :=
  ∀ j, C (ofLex i).2 (M x.1 j) → (ofLex i).1 ≤ x.2 j

lemma history (i : Ix L E) (x y : Q × (J → Fin L))
    (h : ∀ k, k < i → (event M k x ↔ event M k y)) : free M C i x → free M C i y := by
  intro hx j hj
  by_contra! hlt
  obtain ⟨k,hk,ht⟩ := (h (toLex (y.2 j, M y.1 j)) (Prod.Lex.left _ _ hlt)).mpr ⟨j,rfl,rfl⟩
  change M x.1 k = M y.1 j at hk
  change x.2 k = y.2 j at ht
  exact hlt.not_ge (ht ▸ hx k (hk ▸ hj))

lemma decode (hm : ∀ q, Function.Injective (M q))
    (hq : ∀ q r, (∀ j, ∃ k, M q j = M r k) → q = r)
    (x y : Q × (J → Fin L)) (h : ∀ i, event M i x ↔ event M i y) : x = y := by
  obtain ⟨q,f⟩ := x
  obtain ⟨r,g⟩ := y
  have hh (j : J) : ∃ k, M r k = M q j ∧ g k = f j :=
    (h (toLex (f j, M q j))).mp ⟨j,rfl,rfl⟩
  have eq := hq q r (fun j => by obtain ⟨k,hk,_⟩ := hh j; exact ⟨k,hk.symm⟩)
  subst r
  congr 1
  funext j
  obtain ⟨k,hk,ht⟩ := hh j
  exact (hm q hk ▸ ht.symm : f j = g j)

open scoped Classical
variable [Nonempty Q]

def used (q : Q) (e : E) := ∃ j, M q j = e

def marg (e : E) := 𝔼 q, bit (used M q e)

lemma prod_avg {X : Type} [Fintype X] (f : Q × X → ℝ) :
    (𝔼 x, f x) = 𝔼 q, 𝔼 y, f (q,y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, ← sum_div, div_div, mul_comm]

lemma event_avg (hm : ∀ q, Function.Injective (M q)) (t : Fin L) (e : E) :
    (𝔼 x, bit (event M (toLex (t,e)) x)) = marg M e / L := by
  rw [prod_avg, marg, expect_eq_sum_div_card, expect_eq_sum_div_card, div_right_comm]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro q _
  by_cases h : used M q e
  · obtain ⟨j,hj⟩ := h
    have he (f : J → Fin L) : event M (toLex (t,e)) (q,f) ↔ f j = t := by
      change (∃ k, M q k = e ∧ f k = t) ↔ _
      rw [← hj]
      simp [ (hm q).eq_iff ]
    simp only [show bit (used M q e) = 1 by simp [bit, used, show ∃ j, M q j = e from ⟨j,hj⟩]]
    simpa only [bit, he] using time_prob j t
  · have he (f : J → Fin L) : ¬ event M (toLex (t,e)) (q,f) := by
      rintro ⟨j,hj,_⟩
      exact h ⟨j,hj⟩
    simp [bit, he, h]

def active (i : Ix L E) (x : Q × (J → Fin L)) := free M C i x ∧ ∃ q, used M q (ofLex i).2

lemma free_avg (t : Fin L) (e : E) (r : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ q, (univ.filter (fun j => C e (M q j))).card = r ∨ (used M q e ∧ b = 1)) :
    (𝔼 x, bit (active M C (toLex (t,e)) x)) ≤ u t ^ r + b * marg M e := by
  have hu : u t ≤ 1 := (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L) : (0:ℝ)<L)).mpr
    (by exact_mod_cast Nat.sub_le L t.val)
  have hadd (f : Q → ℝ) : u t ^ r + (𝔼 q, f q) = 𝔼 q, (u t ^ r + f q) := by
    rw [expect_add_distrib, Fintype.expect_const]
  rw [prod_avg, marg, mul_expect, hadd]
  apply expect_le_expect
  intro q _
  refine le_trans (b := 𝔼 f : J → Fin L, bit (∀ j, C e (M q j) → t ≤ f j)) ?_ ?_
  · apply expect_le_expect
    intro f _
    by_cases h : active M C (toLex (t,e)) (q,f)
    · have hh : ∀ j, C e (M q j) → t ≤ f j := h.1
      unfold bit; rw [if_pos h, if_pos hh]
    · simp [bit,h]; split <;> norm_num
  rw [available_prob]
  rcases hc q with h|⟨h,hb⟩
  · rw [h]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by unfold bit; split <;> simp))
  · simp only [hb,bit,if_pos h,one_mul]
    exact (pow_le_one₀ (u_pos t).le hu).trans (le_add_of_nonneg_left (pow_nonneg (u_pos t).le _))

lemma marg_pos {e : E} (h : ∃ q, used M q e) : 0 < marg M e := by
  obtain ⟨q,hq⟩ := h
  rw [marg, Fintype.expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun i _ => by unfold bit; split <;> norm_num)
    ⟨q,mem_univ _,by simp [bit,hq]⟩) (by positivity)

lemma stage_bound (hm : ∀ q, Function.Injective (M q)) (t : Fin L) (e : E) (r : ℕ)
    (b : ℝ) (hb : 0 ≤ b) (hr : r ≤ 4)
    (hc : ∀ q, (univ.filter (fun j => C e (M q j))).card = r ∨ (used M q e ∧ b = 1)) :
    ∃ z : ℝ, 0 < z ∧ (𝔼 x, charge (active M C (toLex (t,e)) x) (event M (toLex (t,e)) x) z) ≤
      (marg M e * (1 + log L + r * log (u t) - log (marg M e)) +
        b * marg M e ^ 2 * (L : ℝ)^4) / L := by
  by_cases h : ∃ q, used M q e
  · let p := marg M e
    have hp : 0 < p := marg_pos M h
    have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have hu := u_pos t
    let z := p / ((L:ℝ) * u t ^ r)
    have hz : 0 < z := by unfold z; positivity
    refine ⟨z,hz,?_⟩
    have he (a d : Prop) [Decidable a] [Decidable d] : charge a d z = bit a * z - bit d * log z := by
      simp [charge,bit,ite_mul]
    simp only [he, expect_sub_distrib, ← expect_mul, event_avg M hm]
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (free_avg M C t e r b hb hc) hz.le) le_rfl) ?_
    have hlu : log z = log p - (log L + r * log (u t)) := by
      unfold z
      rw [log_div hp.ne' (by positivity),
        log_mul hL.ne' (by positivity), log_pow]
    have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have hi : (u t ^ r)⁻¹ ≤ (L:ℝ)^4 := by
      rw [← inv_pow]
      have hui : (u t)⁻¹ ≤ (L:ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hu, u, mul_comm, div_mul_cancel₀ _ hL.ne']
        exact_mod_cast (show 1 ≤ L - t.val by omega)
      exact (pow_le_pow_left₀ (by positivity) hui r).trans (pow_le_pow_right₀ h1 hr)
    rw [hlu]
    calc
      _ = (p * (1 + log L + r * log (u t) - log p) + b * p ^ 2 * (u t ^ r)⁻¹) / L := by
        dsimp [z,p]; field_simp; ring
      _ ≤ _ := by change _ ≤ (p * _ + b * p ^ 2 * _) / _; gcongr
  · have hn (q) : ¬used M q e := fun a => h ⟨q,a⟩
    have ha (x) : ¬active M C (toLex (t,e)) x := fun a => h a.2
    have he (x) : ¬event M (toLex (t,e)) x := by rintro ⟨j,hj,_⟩; exact hn x.1 ⟨j,hj⟩
    refine ⟨1,one_pos,?_⟩
    simp [charge,ha,he,marg,bit,hn]

def offset (L : ℕ) := (∑ t : Fin L, log (u t)) / L

/-- A finite entropy bound for families of matchings. The last term accounts for
collisions when a proposed edge belongs to the hidden matching. -/
theorem matching_bound (hm : ∀ q, Function.Injective (M q))
    (hq : ∀ q r, (∀ j, ∃ k, M q j = M r k) → q = r)
    (hind : ∀ q j k, C (M q j) (M q k) → j = k)
    (r : E → ℕ) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (hr : ∀ e, r e ≤ 4)
    (hc : ∀ e q, (univ.filter (fun j => C e (M q j))).card = r e ∨ (used M q e ∧ b e = 1))
    (L : ℕ) [NeZero L] :
    log (Fintype.card Q) ≤ ∑ e, (marg M e * (1 + r e * offset L - log (marg M e)) +
      b e * marg M e ^ 2 * (L : ℝ)^4) := by
  choose z hz hs using fun (t : Fin L) (e : E) => stage_bound M C hm t e (r e) (b e) (hb e) (hr e) (hc e)
  have ha (i : Ix L E) (x y) (h : ∀ k, k < i → (event M k x ↔ event M k y)) :
      active M C i x ↔ active M C i y :=
    and_congr ⟨history M C i x y h, history M C i y x (fun j hj => (h j hj).symm)⟩ Iff.rfl
  have he (i : Ix L E) (x) : event M i x → active M C i x := by
    rintro ⟨j,hj,ht⟩
    refine ⟨?_,x.1,j,hj⟩
    intro k hk
    rw [← hj] at hk
    rw [← hind x.1 j k hk, ht]
  have H := entropy (active M C) (event M) (fun i : Ix L E => z (ofLex i).1 (ofLex i).2)
    (fun i => hz _ _) he ha (decode M hm hq)
  have hl : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_pow, ← Equiv.sum_comp toLex,
    Fintype.sum_prod_type,sum_comm] at H
  have hmass : (∑ e, marg M e) = Fintype.card J := by
    unfold marg
    rw [← expect_sum_comm]
    have hq' (q : Q) : (∑ e, bit (used M q e)) = Fintype.card J := by
      have h : univ.filter (used M q) = univ.image (M q) := by ext; simp [used]
      simp only [bit, ← sum_filter,h,sum_const,card_image_of_injective _ (hm q),card_univ,nsmul_eq_mul,mul_one]
    simp [hq']
  apply le_of_add_le_add_right (a := (Fintype.card J : ℝ) * log L)
  refine H.trans ?_
  conv_rhs => rhs; lhs; rw [← hmass]
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  refine le_trans (sum_le_sum (fun t _ => hs t e)) (le_of_eq ?_)
  simp only [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin,offset]
  field_simp
  ring

section Board
variable {n : ℕ}
abbrev Board (n : ℕ) := {σ : Equiv.Perm (Fin n) // IsQueens σ}
abbrev D (n : ℕ) := Fin (2*n)
abbrev Edge (n : ℕ) := (Fin n × Fin n) ⊕ D n ⊕ D n
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n ⊕ D n ⊕ D n
abbrev Slot (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def plus (i j : Fin n) : D n := ⟨i.val + j.val, by omega⟩
def minus (i j : Fin n) : D n := plus i j.rev

lemma plus_inj (q : Board n) : Function.Injective (fun i => plus i (q.val i)) := by
  intro i j h
  have he : i.val + (q.val i).val = j.val + (q.val j).val := congrArg Fin.val h
  apply q.property.2
  dsimp
  omega

lemma minus_inj (q : Board n) : Function.Injective (fun i => minus i (q.val i)) := by
  intro i j h
  have he : i.val + (q.val i).rev.val = j.val + (q.val j).rev.val := congrArg Fin.val h
  simp only [Fin.val_rev] at he
  apply q.property.1
  dsimp
  omega

lemma completion (f : Fin n → D n) (hf : Function.Injective f) :
    ∃ g : Fin n → D n, Function.Injective g ∧ ∀ k, (∃ j, g j = k) ↔ ¬∃ i, f i = k := by
  let s := (univ.image f)ᶜ
  have hs : Fintype.card (Fin n) = Fintype.card ↥s := by
    rw [Fintype.card_coe, show s = _ from rfl, card_compl,card_image_of_injective _ hf,card_univ]; simp [D]; omega
  let e := Fintype.equivOfCardEq hs
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun k => ?_⟩
  have hk : k ∈ s ↔ ¬∃ i, f i = k := by simp [s]
  rw [← hk]
  constructor
  · rintro ⟨j,rfl⟩; exact (e j).property
  · intro h
    exact ⟨e.symm ⟨k,h⟩, by simp⟩

def gp (q : Board n) := (completion _ (plus_inj q)).choose
def gm (q : Board n) := (completion _ (minus_inj q)).choose

def place (q : Board n) : Slot n → Edge n
  | .inl i => .inl (i,q.val i)
  | .inr (.inl j) => .inr (.inl (gp q j))
  | .inr (.inr j) => .inr (.inr (gm q j))

lemma place_inj (q : Board n) : Function.Injective (place q) := by
  have hp : Function.Injective (gp q) := (completion _ (plus_inj q)).choose_spec.1
  have hm : Function.Injective (gm q) := (completion _ (minus_inj q)).choose_spec.1
  rintro (i|i|i) (j|j|j) <;> simp [place,hp.eq_iff,hm.eq_iff]

lemma place_ext (q r : Board n) (h : ∀ j, ∃ k, place q j = place r k) : q = r := by
  apply Subtype.ext
  ext i
  obtain ⟨k,hk⟩ := h (.inl i)
  rcases k with j|j|j <;> simp [place] at hk
  rw [hk.2,hk.1]

def vertices : Edge n → Finset (Vertex n)
  | .inl (i,j) => {.inl i, .inr (.inl j), .inr (.inr (.inl (plus i j))), .inr (.inr (.inr (minus i j)))}
  | .inr d => {.inr (.inr d)}

lemma cover (q : Board n) (v : Vertex n) : ∃! j, v ∈ vertices (place q j) := by
  rcases v with i | j | k | k
  · refine ⟨.inl i, by simp [place,vertices], ?_⟩
    rintro (a|a|a) <;> simp [place,vertices]
    exact Eq.symm
  · refine ⟨.inl (q.val.symm j), by simp [place,vertices], ?_⟩
    rintro (a|a|a) <;> simp [place,vertices]
    intro h
    rw [h,Equiv.symm_apply_apply]
  · have hp : Function.Injective (gp q) := (completion _ (plus_inj q)).choose_spec.1
    have hh : (∃ j, gp q j = k) ↔ ¬∃ i, plus i (q.val i) = k := (completion _ (plus_inj q)).choose_spec.2 k
    by_cases h : ∃ i, plus i (q.val i) = k
    · obtain ⟨i,hi⟩ := h
      refine ⟨.inl i, by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => plus_inj q (ha.symm.trans hi.symm)
      · exact fun ha => hh.mp ⟨a,ha.symm⟩ ⟨i,hi⟩
    · obtain ⟨i,hi⟩ := hh.mpr h
      refine ⟨.inr (.inl i), by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => h ⟨a,ha.symm⟩
      · exact fun ha => hp (ha.symm.trans hi.symm)
  · have hp : Function.Injective (gm q) := (completion _ (minus_inj q)).choose_spec.1
    have hh : (∃ j, gm q j = k) ↔ ¬∃ i, minus i (q.val i) = k := (completion _ (minus_inj q)).choose_spec.2 k
    by_cases h : ∃ i, minus i (q.val i) = k
    · obtain ⟨i,hi⟩ := h
      refine ⟨.inl i, by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => minus_inj q (ha.symm.trans hi.symm)
      · exact fun ha => hh.mp ⟨a,ha.symm⟩ ⟨i,hi⟩
    · obtain ⟨i,hi⟩ := hh.mpr h
      refine ⟨.inr (.inr i), by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => h ⟨a,ha.symm⟩
      · exact fun ha => hp (ha.symm.trans hi.symm)

def conflict (e f : Edge n) := ∃ v ∈ vertices e, v ∈ vertices f

lemma independent (q : Board n) (j k : Slot n) (h : conflict (place q j) (place q k)) : j = k := by
  obtain ⟨v,hj,hk⟩ := h
  exact (cover q v).unique hj hk

lemma linear_cells (i j a b : Fin n) (h : (i,j) ≠ (a,b)) :
    ∀ v ∈ vertices (.inl (i,j)), ∀ w ∈ vertices (.inl (i,j)),
      v ∈ vertices (.inl (a,b)) → w ∈ vertices (.inl (a,b)) → v = w := by
  simp only [vertices, forall_mem_insert]
  simp [plus, minus, Fin.ext_iff, Fin.val_rev] at *
  all_goals (repeat' apply And.intro) <;> omega

lemma blockers (e : Edge n) (q : Board n) :
    (univ.filter (fun j => conflict e (place q j))).card = (vertices e).card ∨
      (used place q e ∧ Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) e = 1) := by
  by_cases h : used place q e ∧ Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) e = 1
  · exact Or.inr h
  left
  let f (v : Vertex n) := (cover q v).choose
  have hf (v : Vertex n) (j : Slot n) : v ∈ vertices (place q j) ↔ f v = j :=
    ⟨fun hv => (cover q v).unique (cover q v).choose_spec.1 hv, by rintro rfl; exact (cover q v).choose_spec.1⟩
  have he : univ.filter (fun j => conflict e (place q j)) = (vertices e).image f := by
    ext j; simp [conflict,hf]
  rw [he]
  apply card_image_of_injOn
  intro v hv w hw hvw
  have hv' := (hf v (f w)).mpr hvw
  have hw' := (hf w (f w)).mpr rfl
  rcases e with ⟨i,j⟩|d
  · generalize heq : place q (f w) = a at hv' hw'
    rcases a with ⟨a,b⟩|c
    · exact linear_cells i j a b (by rintro h'; exact h ⟨⟨f w,by rw [h',heq]⟩,rfl⟩) v hv w hw hv' hw'
    · simp [vertices] at hv' hw'; exact hv'.trans hw'.symm
  · simp [vertices] at hv hw; exact hv.trans hw.symm

variable [Nonempty (Board n)]

theorem board_entropy (L : ℕ) [NeZero L] :
    log (numQueens n) ≤ ∑ e : Edge n, (marg place e * (1 + (vertices e).card * offset L - log (marg place e)) +
      Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) e * marg place e ^ 2 * (L : ℝ)^4) := by
  letI : LinearOrder (Edge n) := LinearOrder.lift' (Fintype.equivFin (Edge n)) (Fintype.equivFin _).injective
  have eq : numQueens n = Fintype.card (Board n) := by rw [Fintype.card_subtype]; rfl
  rw [eq]
  refine matching_bound place conflict place_inj place_ext independent (fun e => (vertices e).card)
    (Sum.elim (fun _ => 1) (fun _ => 0)) ?_ ?_ blockers L
  · rintro (a|b) <;> simp
  · rintro (⟨i,j⟩|b) <;> simp [vertices]

def p (i j : Fin n) : ℝ := marg place (Sum.inl (i,j) : Edge n)

def load (a : Fin n → Fin n → ℝ) (k : ℕ) :=
  ∑ i, ∑ j, if i.val + j.val = k then a i j else 0

def slack (a : Fin n → Fin n → ℝ) (k : ℕ) := 1 - load a k

def cost (a : Fin n → Fin n → ℝ) :=
  3 + ((∑ i, ∑ j, a i j * log (n * a i j)) +
    2 * ∑ k ∈ range (2*n), slack a k * log (slack a k)) / n

lemma p_eq (i j : Fin n) : p i j = 𝔼 q : Board n, bit (q.val i = j) := by
  apply expect_congr rfl
  intro q _
  have h : used place q (.inl (i,j)) ↔ q.val i = j := by
    constructor
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      rw [← h.1,h.2]
    exact fun h => ⟨.inl i, by simp [place,h]⟩
  simp [bit,h]

lemma p_nonneg (i j : Fin n) : 0 ≤ p i j := by
  rw [p_eq]; apply expect_nonneg; intro q _; unfold bit; split <;> simp

lemma row (i : Fin n) : ∑ j, p i j = 1 := by
  simp only [p_eq, ← expect_sum_comm]; simp [bit]

lemma col (j : Fin n) : ∑ i, p i j = 1 := by
  simp only [p_eq, ← expect_sum_comm]
  have h (q : Board n) : ∑ i, bit (q.val i = j) = 1 := by
    rw [Equiv.sum_comp q.val (fun i => bit (i = j))]; simp [bit]
  simp [h]

def flip (q : Board n) : Board n := by
  refine ⟨q.val.trans Fin.revPerm, ?_, ?_⟩
  · intro i j h
    apply q.property.2
    simp [Fin.val_rev] at h ⊢
    omega
  · intro i j h
    apply q.property.1
    simp [Fin.val_rev] at h ⊢
    omega

lemma flip_flip (q : Board n) : flip (flip q) = q := by
  apply Subtype.ext; ext i; simp [flip]

lemma reflection (i j : Fin n) : p i j.rev = p i j := by
  rw [p_eq,p_eq,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  let e : Equiv.Perm (Board n) := ⟨flip,flip,flip_flip,flip_flip⟩
  rw [← Equiv.sum_comp e (fun q => bit (q.val i = j.rev))]
  simp [e,flip,bit]

lemma dummyP (k : D n) : marg place (Sum.inr (.inl k) : Edge n) = slack (p (n := n)) k.val := by
  have hd (q : Board n) : used place q (.inr (.inl k)) ↔ ¬∃ i, plus i (q.val i) = k := by
    rw [← (completion _ (plus_inj q)).choose_spec.2 k]
    change _ ↔ ∃ j, gp q j = k
    constructor
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      exact ⟨a,h⟩
    rintro ⟨a,h⟩; exact ⟨.inr (.inl a), by simp [place,h]⟩
  have hh (q : Board n) : bit (used place q (.inr (.inl k))) +
      (∑ i, ∑ j, if i.val + j.val = k.val then bit (q.val i = j) else 0) = 1 := by
    have hj (i : Fin n) : (∑ j : Fin n, if i.val + j.val = k.val then bit (q.val i = j) else 0) =
        bit (plus i (q.val i) = k) := by
      rw [sum_eq_single (q.val i)]
      · simp [bit,plus,Fin.ext_iff]
      · intro j _ h; simp [bit,Ne.symm h]
      simp
    simp only [hj]
    by_cases h : ∃ i, plus i (q.val i) = k
    · rw [show bit (used place q (.inr (.inl k))) = 0 by simp [bit,hd,h],zero_add]
      obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i]
      · simp [bit,hi]
      · intro j _ hj; simp [bit,show plus j (q.val j) ≠ k from fun he => hj (plus_inj q (he.trans hi.symm))]
      simp
    · have hn (i) : plus i (q.val i) ≠ k := fun he => h ⟨i,he⟩
      simp [bit,hd,hn]
  apply eq_sub_of_add_eq
  unfold marg load
  have hx (i j : Fin n) : (if i.val + j.val = k.val then p i j else 0) =
      𝔼 q : Board n, if i.val + j.val = k.val then bit (q.val i = j) else 0 := by
    split <;> simp_all only [p_eq,if_pos,if_neg,expect_const_zero]
  simp only [hx, ← expect_sum_comm, ← expect_add_distrib, hh, Fintype.expect_const]

lemma dummyM (k : D n) : marg place (Sum.inr (.inr k) : Edge n) = slack (p (n := n)) k.val := by
  rw [← dummyP,marg,marg,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  let e : Equiv.Perm (Board n) := ⟨flip,flip,flip_flip,flip_flip⟩
  rw [← Equiv.sum_comp e (fun q => bit (used place q (.inr (.inl k))))]
  congr 1
  apply sum_congr rfl
  intro q _
  have h : used place q (.inr (.inr k)) ↔ used place (e q) (.inr (.inl k)) := by
    have he : (∃ j, gm q j = k) ↔ ∃ j, gp (e q) j = k := by
      unfold gm gp
      rw [(completion _ (minus_inj q)).choose_spec.2, (completion _ (plus_inj (e q))).choose_spec.2]
      rfl
    constructor
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      obtain ⟨j,hj⟩ := he.mp ⟨a,h⟩
      exact ⟨.inr (.inl j), by simp [place,hj]⟩
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      obtain ⟨j,hj⟩ := he.mpr ⟨a,h⟩
      exact ⟨.inr (.inr j), by simp [place,hj]⟩
  simp [bit,h]

lemma slack_nn (k : ℕ) : 0 ≤ slack (p (n := n)) k := by
  by_cases hk : k < 2*n
  · rw [← show marg place (Sum.inr (.inl ⟨k,hk⟩) : Edge n) = slack (p (n := n)) k from dummyP ⟨k,hk⟩]
    apply expect_nonneg; intro q _; unfold bit; split <;> simp
  have hz (i j : Fin n) : i.val + j.val ≠ k := by omega
  simp [slack,load,hz]

lemma total : ∑ i : Fin n, ∑ j, p i j = n := by simp [row]

lemma slack_total : (∑ k ∈ range (2*n), slack (p (n := n)) k) = n := by
  have hh : ∑ k ∈ range (2*n), load (p (n := n)) k = n := by
    unfold load
    rw [sum_comm]
    refine Eq.trans ?_ (total (n := n))
    apply sum_congr rfl; intro i _; rw [sum_comm]
    apply sum_congr rfl; intro j _
    simp [show i.val + j.val < 2*n by omega]
  simp [slack,sum_sub_distrib,hh]; ring

def cell (n : ℕ) := ∑ i : Fin n, ∑ j, p i j * log (n * p i j)
def diag (n : ℕ) := ∑ k ∈ range (2*n), slack (p (n := n)) k * log (slack (p (n := n)) k)
def collision (n : ℕ) := ∑ i : Fin n, ∑ j, p i j ^ 2

lemma finite_bound (hn : 0 < n) (L : ℕ) [NeZero L] :
    log (numQueens n) ≤ n * log n - 3*n - cell n - 2*diag n +
      6*n*(1 + offset L) + collision n * (L:ℝ)^4 := by
  have H := board_entropy (n := n) L
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type] at H
  have hc (i j : Fin n) : p i j * (1 + 4 * offset L - log (p i j)) =
      p i j * (1 + 4 * offset L + log n) - p i j * log (n * p i j) := by
    by_cases h : p i j = 0
    · simp [h]
    rw [log_mul (by positivity) h]; ring
  have hd (k : D n) : slack (p (n := n)) k.val * (1 + offset L - log (slack (p (n := n)) k.val)) =
      slack (p (n := n)) k.val * (1 + offset L) - slack (p (n := n)) k.val * log (slack (p (n := n)) k.val) := by ring
  have hp (i j : Fin n) : marg place (Sum.inl (i,j) : Edge n) = p i j := rfl
  simp [vertices,hp,dummyP,dummyM,hc,hd,sum_add_distrib,sum_sub_distrib,← sum_mul,total] at H
  have hS := Fin.sum_univ_eq_sum_range (fun k => slack (p (n := n)) k) (2*n)
  have hD := Fin.sum_univ_eq_sum_range (fun k => slack (p (n := n)) k * log (slack (p (n := n)) k)) (2*n)
  unfold cell diag collision
  linarith only [H,hD,congrArg (fun x : ℝ => x * (1 + offset L)) (hS.trans slack_total)]

end Board

set_option maxHeartbeats 1000000 in
theorem strict_exists (m : ℕ) (hm : 3 ≤ m) :
    ∃ a : Fin m → Fin m → ℝ, (∀ i j, 0 < a i j) ∧
      (∀ i, ∑ j, a i j = 1) ∧ (∀ j, ∑ i, a i j = 1) ∧
      (∀ i j, a i j.rev = a i j) ∧ (∀ k, load a k < 1) := by
  let z : Fin m := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  have hzrev : z.rev.val = m - 1 := by simp [Fin.val_rev, hz]
  have hr (i : Fin m) : i.val + i.rev.val = m - 1 := by rw [Fin.val_rev]; omega
  have hzz : z.rev ≠ z := by intro h; have := congrArg Fin.val h; omega
  let b : Fin m → ℝ := fun i => if i = z then 1 else 0
  let a : Fin m → ℝ := fun i => b i + b i.rev - 2 / (m : ℝ)
  let w : Fin m → Fin m → ℝ := fun i j => 1 / m - (a i * a j) / (m : ℝ)^2
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmP : (0 : ℝ) < m := by linarith
  have htwo : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  have hTwo : (2 : ℝ) / m < 1 := (div_lt_iff₀ hmP).2 (by linarith)
  have hA (i : Fin m) : |a i| ≤ 1 := by
    have h' : ¬ (i = z ∧ i.rev = z) := by rintro ⟨rfl, h⟩; exact hzz h
    dsimp [a, b]
    rw [abs_le]
    split_ifs <;> first | tauto | constructor <;> linarith
  have haZ : 0 < a z := by simpa [a, b, hzz] using (sub_pos.mpr hTwo)
  have hsumB : ∑ i, b i = 1 := by simp [b]
  have hsumBr : ∑ i : Fin m, b i.rev = 1 := (Equiv.sum_comp Fin.revPerm b).trans hsumB
  have hsumA : ∑ i, a i = 0 := by
    dsimp [a]
    rw [sum_sub_distrib, sum_add_distrib, hsumB, hsumBr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hmP.ne']
    norm_num
  let v : ℝ := 1 / (m : ℝ) + 1 / (m : ℝ)^2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hbds (i j : Fin m) : 0 < w i j ∧ w i j ≤ v := by
    have hprod : |a i * a j| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul (hA i) (hA j) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hden : 0 < (m : ℝ)^2 := by positivity
    have hrat' : (1 : ℝ) / (m : ℝ)^2 < 1 / m := by field_simp; linarith
    have hprod' := abs_le.mp hprod
    dsimp [w, v]
    constructor
    · exact sub_pos.mpr ((div_le_div_of_nonneg_right hprod'.2 hden.le).trans_lt hrat')
    · have hneg : -(1 / (m : ℝ)^2) ≤ a i * a j / (m : ℝ)^2 := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hprod'.1 hden.le
      linarith only [hneg]
  have hrow (i : Fin m) : ∑ j, w i j = 1 := by
    simp [w,sum_sub_distrib, ← sum_div, ← mul_sum, hsumA, hmP.ne']
  have hsymm (i j : Fin m) : w i j = w j i := by simp [w, mul_comm]
  have haRev (j : Fin m) : a j.rev = a j := by simp [a, add_comm]
  have hreflect (i j : Fin m) : w i j.rev = w i j := by simp [w, haRev]
  refine ⟨w, fun i j => (hbds i j).1, hrow, ?_, hreflect, ?_⟩
  · intro j; rw [← hrow j]; exact sum_congr rfl (fun i _ => hsymm i j)
  intro k
  by_cases hk : k = m - 1
  · subst k
    have hd (i : Fin m) : (∑ j, if i.val + j.val = m - 1 then w i j else 0) = w i i.rev := by
      rw [sum_eq_single i.rev, if_pos (hr i)]
      · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext (by linarith [hr i]))
      · simp
    have hsq : 0 < ∑ i, a i ^ 2 :=
      sum_pos' (fun i _ => sq_nonneg (a i)) ⟨z, mem_univ _, by positivity⟩
    have hd' (i : Fin m) : w i i.rev = 1 / m - a i ^ 2 / (m : ℝ)^2 := by simp [w, haRev, pow_two]
    simp only [load, hd, hd', sum_sub_distrib, ← sum_div]
    have hconst : (∑ _i : Fin m, (1 : ℝ)) / m = 1 := by simp [hmP.ne']
    rw [hconst]; exact sub_lt_self _ (by positivity)
  · let f (i : Fin m) : ℝ := ∑ j, if i.val + j.val = k then w i j else 0
    have hmiss : ∃ i : Fin m, ∀ j : Fin m, i.val + j.val ≠ k := by
      by_cases hk' : k < m - 1
      · exact ⟨z.rev, fun j => by omega⟩
      · exact ⟨z, fun j => by have := j.isLt; omega⟩
    obtain ⟨i₀, hi₀⟩ := hmiss
    have hf0 : f i₀ = 0 := by simp [f, hi₀]
    have hf (i : Fin m) : f i ≤ v := by
      by_cases h : ∃ j : Fin m, i.val + j.val = k
      · obtain ⟨j, hj⟩ := h
        dsimp [f]
        rw [sum_eq_single j, if_pos hj]
        · exact (hbds i j).2
        · intro j' _ hj'; rw [if_neg]; intro h; exact hj' (Fin.ext (by omega))
        · simp
      · have h' (j : Fin m) : i.val + j.val ≠ k := fun hj => h ⟨j, hj⟩
        simpa [f, h'] using hv
    change (∑ i, f i) < 1
    rw [← add_sum_erase _ f (mem_univ i₀), hf0, zero_add]
    calc
      _ ≤ ∑ i ∈ univ.erase i₀, v := sum_le_sum fun i _ => hf i
      _ = ((m : ℝ) - 1) * v := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _)]
        simp [Nat.cast_sub (show 1 ≤ m by omega)]
      _ < 1 := by
        dsimp [v]; field_simp; nlinarith

lemma perturb {m : ℕ} (hm : 3 ≤ m) (w : Fin m → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = 1)
    (hcol : ∀ j, ∑ i, w i j = 1) (hrefl : ∀ i j, w i j.rev = w i j)
    (hd : ∀ k, 0 ≤ slack w k) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin m → Fin m → ℝ, (∀ i j, 0 < q i j) ∧
      (∀ i, ∑ j, q i j = 1) ∧ (∀ j, ∑ i, q i j = 1) ∧
      (∀ i j, q i j.rev = q i j) ∧ (∀ k, 0 < slack q k) ∧ cost q < cost w + ε := by
  obtain ⟨r, hr, hrrow, hrcol, hrrefl, hrd⟩ := strict_exists m hm
  let q (t : ℝ) (i j : Fin m) := (1 - t) * w i j + t * r i j
  have hl (t : ℝ) (k : ℕ) : load (q t) k = (1 - t) * load w k + t * load r k := by
    simp only [load, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : i.val + j.val = k <;> simp [q, h]
  have hcq (i j : Fin m) : Continuous (fun t => q t i j) := by unfold q; fun_prop
  have hcd (k : ℕ) : Continuous (fun t => slack (q t) k) := by simp only [slack,hl]; fun_prop
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have ht (i j : Fin m) : Continuous (fun t => q t i j * log (m * q t i j)) := by
    have hmc : Continuous (fun t : ℝ => (m : ℝ) * q t i j) := continuous_const.mul (hcq i j)
    have h := (Real.continuous_mul_log.comp hmc).div_const (m : ℝ)
    convert h using 1
    ext t; simp only [Function.comp_apply]; field_simp
  have hc : Continuous (fun t => cost (q t)) := by
    exact continuous_const.add
      (((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ht i j).add
        (continuous_const.mul (continuous_finset_sum _ fun k _ =>
          Real.continuous_mul_log.comp (hcd k)))).div_const _)
  have hc0 : ContinuousAt (fun t => cost (q t)) 0 := hc.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc0 ε hε
  let t : ℝ := min δ 1 / 2
  have ht0 : 0 < t := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right δ (1 : ℝ)]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ (1 : ℝ)]
  have hclose' := hclose (x := t) (by simpa [Real.dist_eq, abs_of_pos ht0] using htδ)
  have hq0 : q 0 = w := by ext i j; simp [q]
  refine ⟨q t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp i j)) (mul_pos ht0 (hr i j))
  · intro i; simp [q, sum_add_distrib, ← mul_sum, hrow, hrrow]
  · intro j; simp [q, sum_add_distrib, ← mul_sum, hcol, hrcol]
  · intro i j; simp [q, hrefl, hrrefl]
  · intro k
    rw [slack,hl]
    have h₁ := mul_nonneg (show 0 ≤ 1 - t by linarith) (hd k)
    unfold slack at h₁
    linarith [mul_lt_mul_of_pos_left (hrd k) ht0]
  · simp only [Real.dist_eq, hq0] at hclose'
    linarith [(abs_lt.mp hclose').2]

open scoped Topology
lemma offset_limit : Tendsto offset atTop (𝓝 (-1)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hs : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n)) atTop
      (𝓝 (log (Real.sqrt Real.pi))) := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have htwo : Tendsto (fun n : ℕ => log 2 / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hst : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) := hs.div_atTop hn
  have ht : Tendsto (fun n : ℕ => ((log 2 / (n : ℝ) + log n / n) / 2 +
        log (Stirling.stirlingSeq n) / n) - 1) atTop (𝓝 (-1)) := by
    simpa using (((htwo.add hlog).div_const 2).add hst).sub_const 1
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hf := Stirling.log_stirlingSeq_formula n
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hn', log_div hn' (exp_ne_zero 1), log_exp] at hf
  have hu (i : Fin n) : log (u i.rev) = log ((i.val:ℝ)+1) - log n := by
    have he : n - i.rev.val = i.val + 1 := by rw [Fin.val_rev]; omega
    rw [u,he,Nat.cast_add,Nat.cast_one,log_div (by positivity) hn']
  have hg : ∑ i : Fin n, log ((i.val:ℝ)+1) = log (n.factorial : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => log ((i:ℝ)+1)), ← log_prod (by intros; positivity)]
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [offset,← Equiv.sum_comp Fin.revPerm (fun i : Fin n => log (u i))]
  simp only [Fin.revPerm_apply,hu,sum_sub_distrib,hg,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp [hn']; linarith

lemma xlog (x : ℝ) (hx : 0 ≤ x) : -1 ≤ x * log x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) hx
  rw [log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at hh
  linarith

lemma heavy {n : ℕ} [Nonempty (Board n)] (K : ℝ) (hK : 0 < K) (hn : 0 < n)
    (hbig : K * exp K ≤ n) : K * collision n ≤ cell n + 2*n := by
  have hn' : (0:ℝ) < n := by positivity
  have h (i j : Fin n) : K * p i j ^ 2 ≤ p i j * log (n * p i j) + p i j + 1 / n := by
    have hp := p_nonneg i j
    have hu : p i j ≤ 1 := by
      rw [← row i]; exact single_le_sum (fun k _ => p_nonneg i k) (mem_univ j)
    by_cases he : 1 ≤ K * p i j
    · have hh : exp K ≤ n * p i j := by
        nlinarith [mul_le_mul_of_nonneg_left he (exp_pos K).le, mul_le_mul_of_nonneg_right hbig hp]
      have hl := log_le_log (exp_pos K) hh
      rw [log_exp] at hl
      nlinarith [mul_le_mul_of_nonneg_right hl hp, mul_le_mul_of_nonneg_left (show p i j ^ 2 ≤ p i j by nlinarith) hK.le,show (0:ℝ) < 1 / n by positivity]
    · have hh : -1 / (n:ℝ) ≤ p i j * log (n * p i j) := by
        rw [div_le_iff₀ hn']; linarith [xlog (n * p i j) (by positivity)]
      rw [neg_div] at hh
      have hh' : K * p i j ^ 2 ≤ p i j := by
        rw [sq, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right (not_le.mp he).le hp).trans_eq (one_mul _)
      linarith only [hh,hh']
  have H := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib, ← mul_sum, total, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin] at H
  rw [mul_div_cancel₀ _ hn'.ne'] at H
  unfold cell collision; linarith

end
end QueensEntropy
open QueensEntropy

theorem OMA.solution : OMA.R_Green97_green_97_variants_simkin_R3.H1 := by
  intro ε hε
  obtain ⟨w,hw,hr,hc,hf,hd⟩ := strict_exists 3 le_rfl
  obtain ⟨L,hL,ho⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (offset_limit.eventually (gt_mem_nhds (show (-1:ℝ) < ε/24 - 1 by linarith)))).exists
  letI : NeZero L := ⟨hL.ne'⟩
  let K := (L:ℝ)^4 + (|cost w| + 10) * 4 * (L:ℝ)^4 / ε
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop (K * exp K)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (cost w))] with n hn hb hg
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  by_cases h : cost w ≤ log n - log (numQueens n) / n + ε
  · exact ⟨cost w,⟨3,by decide,w,hw,hr,hc,hf,fun k => sub_pos.mpr (hd k),rfl⟩,h⟩
  haveI : Nonempty (Board n) := by
    apply Fintype.card_pos_iff.mp
    have eq : numQueens n = Fintype.card (Board n) := by rw [Fintype.card_subtype]; rfl
    rw [← eq]; by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero,zero_div,sub_zero] at h
    change cost w ≤ log n at hg
    linarith
  have H := finite_bound hn0 L
  have hdg : -2 * (n:ℝ) ≤ diag n := by
    have hh := sum_le_sum (s := range (2*n)) (fun k _ => xlog _ (slack_nn (n := n) k))
    simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat] at hh
    unfold diag; linarith
  have hl : (n:ℝ) * log n + n * ε - n * cost w < log (numQueens n) := by
    have ht' : log n + ε - cost w < log (numQueens n) / n := by linarith
    linarith [(lt_div_iff₀ hn').mp ht']
  have he : 6*n*(1 + offset L) ≤ (n:ℝ) * ε / 4 := by
    change offset L < ε / 24 - 1 at ho
    linarith only [mul_lt_mul_of_pos_left ho hn']
  have hh := heavy K hK hn0 hb
  have hsmall : collision n * (L:ℝ)^4 ≤ n * ε / 4 := by
    have ha : (K - (L:ℝ)^4) * collision n ≤ (|cost w| + 10) * n := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self (cost w)) hn'.le,mul_pos hn' hε]
    dsimp [K] at ha
    rw [add_sub_cancel_left,div_mul_eq_mul_div,div_le_iff₀ hε] at ha
    apply le_of_mul_le_mul_left _ (show 0 < |cost w| + 10 by positivity)
    linarith
  obtain ⟨a,ha,hrow,hcol,href,hs,ha'⟩ := perturb hn p p_nonneg row col reflection slack_nn (half_pos hε)
  refine ⟨cost a,⟨n,hn0,a,ha,hrow,hcol,href,hs,rfl⟩,?_⟩
  change cost a < 3 + (cell n + 2 * diag n) / n + ε / 2 at ha'
  field_simp at ha' ⊢
  linarith

