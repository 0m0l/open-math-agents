import OMAReductions.R_oeis_a186886_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @Lavi246
-- Original projective and counting argument for the existence conjecture.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean
-- Adapted the accepted lemniscate certificate as indicated below.

-- Block
namespace Cloud186886
open Finset

variable {α ι : Type} (s : Finset α)

def energy (f : α → ℤ) : ℤ := ∑ x ∈ s, f x ^ 2

def mass (f : α → ℤ) (p : α → Bool) : ℤ :=
  ∑ x ∈ s, if p x then f x ^ 2 else 0

def apart (p q : α → Bool) : Prop := ∀ x, p x = true → q x = false

theorem separate (f g : α → ℤ) (p q : α → Bool) (h : apart p q)
    (E : ℤ) (hg : energy s g = E)
    (hf' : 3*E ≤ 4*mass s f p) (hg' : 3*E ≤ 4*mass s g q) :
    E ≤ 8 * energy s (fun x => f x - g x) := by
  have b : mass s f p + 2 * mass s g q ≤
      2 * energy s (fun x => f x - g x) + 2 * energy s g := by
    unfold mass energy
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hp : p x = true
    · simp only [hp, h x hp, if_true, Bool.false_eq_true, if_false]
      nlinarith [sq_nonneg (f x - 2 * g x)]
    · by_cases hq : q x = true <;> simp only [hp, hq, Bool.false_eq_true, if_false, if_true] <;>
        nlinarith [sq_nonneg (f x - g x), sq_nonneg (g x)]
  linarith

theorem variance (I : Finset ι) (v : ι → ℤ) :
    (∑ i ∈ I, ∑ j ∈ I, (v i - v j)^2) + 2 * (∑ i ∈ I, v i)^2 =
        2 * I.card * (∑ i ∈ I, v i ^ 2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_mul, sum_const, nsmul_eq_mul]
  ring

theorem contraction (I : Finset ι) (v : ι → α → ℤ) (E : ℤ)
    (eq : ∀ i ∈ I, energy s (v i) = E)
    (i j : ι) (hi : i ∈ I) (hj : j ∈ I)
    (loss : E ≤ 8 * energy s (fun x => v i x - v j x)) :
    16 * energy s (fun x => ∑ k ∈ I, v k x) + E ≤ 16 * (I.card : ℤ)^2 * E := by
  have point (x : α) :
      (v i x - v j x)^2 + 2*(∑ k ∈ I, v k x)^2 ≤
        2 * I.card * (∑ k ∈ I, v k x ^ 2) := by
    rw [← variance I (fun k => v k x)]
    apply add_le_add_left
    exact le_trans (single_le_sum (f := fun l => (v i x - v l x)^2)
      (fun l _ => sq_nonneg _) hj)
      (single_le_sum (f := fun k => ∑ l ∈ I, (v k x - v l x)^2)
        (fun k _ => sum_nonneg (fun l _ => sq_nonneg _)) hi)
  have h := sum_le_sum (s := s) (fun x _ => point x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s := s) (t := I)] at h
  have he : ∑ k ∈ I, ∑ x ∈ s, v k x ^ 2 = (I.card : ℤ)*E := by
    unfold energy at eq
    rw [sum_congr (s₂ := I) (g := fun _ => E) rfl eq, sum_const, nsmul_eq_mul]
  rw [he] at h
  unfold energy at *
  linarith only [h,loss]

theorem mass_split (f : α → ℤ) (p q : α → Bool) (h : apart p q) :
    mass s f p + mass s f q ≤ energy s f := by
  unfold mass energy
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hp : p x = true
  · simp [hp, h x hp]
  · by_cases hq : q x = true <;> simp [hp,hq,sq_nonneg]

theorem three_regions (f : α → ℤ) (t p q : α → Bool)
    (ht : apart t p) (ht' : apart t q) (hp : apart p q) :
    mass s f t + mass s f p + mass s f q ≤ energy s f := by
  unfold mass energy
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : t x = true
  · simp [h,ht x h,ht' x h]
  · by_cases g : p x = true
    · simp [h,g,hp x g]
    · by_cases k : q x = true <;> simp [h,g,k,sq_nonneg]

/-- The two special words take the complement of their own repelling region
into their own attracting region. Only this pushforward inequality is needed. -/
def sends (E : ℤ) (u v : α → ℤ) (a r : Bool → α → Bool) (b : Bool) :=
  E ≤ mass s u (r b) + mass s v (a b)

/-- Three consecutive blocks force a uniform loss of collision energy. The
ambient finite set need only contain the supports of the distributions.
The index set includes all words, even those outside the two special choices. -/
theorem three_blocks (I : Finset ι) (v : ι → α → ℤ) (E : ℤ)
    (eq : ∀ i ∈ I, energy s (v i) = E)
    (a r : Bool → α → Bool)
    (ha : apart (a false) (a true)) (hr : apart (r false) (r true))
    (hd : ∀ b c, apart (a b) (r c))
    (f : α → ℤ) (g : Bool → α → ℤ) (k : Bool → Bool → α → ℤ)
    (ef : energy s f = E) (eg : ∀ b, energy s (g b) = E)
    (ek : ∀ b c, energy s (k b c) = E)
    (first : ∀ b, sends s E f (g b) a r b)
    (second : ∀ b c, sends s E (g b) (k b c) a r c)
    (third : ∀ b c d, ∃ i ∈ I, sends s E (k b c) (v i) a r d) :
    16 * energy s (fun x => ∑ i ∈ I, v i x) + E ≤ 16 * (I.card : ℤ)^2 * E := by
  unfold sends at first second third
  obtain ⟨b,hb⟩ : ∃ b, E ≤ 2 * mass s (g b) (a b) := by
    by_cases h : E ≤ 2 * mass s (g false) (a false)
    · exact ⟨false,h⟩
    · exact ⟨true, by linarith only [h,ef,first false,first true,mass_split s f _ _ hr]⟩
  have aux := three_regions s (g b) _ _ _ (hd b false) (hd b true) hr
  obtain ⟨c,hc⟩ : ∃ c, 3*E ≤ 4*mass s (k b c) (a c) := by
    by_cases h : 3*E ≤ 4*mass s (k b false) (a false)
    · exact ⟨false,h⟩
    · exact ⟨true, by linarith only [aux,h,hb,eg b, second b false, second b true]⟩
  obtain ⟨i,hi,hp⟩ := third b c false
  obtain ⟨j,hj,hq⟩ := third b c true
  apply contraction s I v E eq i j hi hj
  apply separate s _ _ _ _ ha E (eq j hj)
  · linarith only [mass_split s (k b c) _ _ (hd c false), ek b c, hc, hp]
  · linarith only [mass_split s (k b c) _ _ (hd c true), ek b c, hc, hq]

end Cloud186886

-- Ratio
namespace Cloud186886
variable {K : Type} [Field K] [DecidableEq K]

def ratio (x y : K) : Option K := if y = 0 then none else some (x/y)

def flip : Option K ≃ Option K where
  toFun
    | none => some 0
    | some x => if x = 0 then none else some x⁻¹
  invFun
    | none => some 0
    | some x => if x = 0 then none else some x⁻¹
  left_inv := by
    intro x
    cases x with
    | none => simp
    | some x => by_cases h : x = 0 <;> simp [h]
  right_inv := by
    intro x
    cases x with
    | none => simp
    | some x => by_cases h : x = 0 <;> simp [h]

theorem flip_ratio (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    flip (ratio x y) = ratio y x := by
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    simp [ratio,flip,hy,hx]
  by_cases hx : x = 0
  · simp [ratio,flip,hy,hx]
  simp [ratio,flip,hy,hx,div_ne_zero hx hy]

def high {z : K} (hz : z ≠ 0) : Option K ≃ Option K :=
  Equiv.optionCongr (show K ≃ K from
    { toFun := fun t => (t+1)/z
      invFun := fun t => t*z-1
      left_inv := by intro t; simp [hz]
      right_inv := by intro t; simp [hz] })

theorem high_ratio {z : K} (hz : z ≠ 0) (x y : K) :
    high hz (ratio x y) = ratio (x+y) (z*y) := by
  by_cases hy : y = 0
  · simp [ratio,hy,high]
  simp only [ratio,if_neg hy,if_neg (mul_ne_zero hz hy)]
  change some ((x/y+1)/z) = _
  rw [mul_comm z y,div_mul_eq_div_div,add_div x y y,div_self hy]

def low {z : K} (hz : z ≠ 0) : Option K ≃ Option K :=
  flip.trans ((high hz).trans flip)

theorem low_ratio {z : K} (hz : z ≠ 0) (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    low hz (ratio x y) = ratio (z*x) (x+y) := by
  have ok : y+x ≠ 0 ∨ z*x ≠ 0 := by
    by_cases hx : x = 0
    · exact Or.inl (by simpa [hx] using h.resolve_left (not_not.mpr hx))
    exact Or.inr (mul_ne_zero hz hx)
  change flip (high hz (flip (ratio x y))) = _
  rw [flip_ratio _ _ h, high_ratio, flip_ratio _ _ ok, add_comm]

def step {z : K} (hz : z ≠ 0) (b : Bool) : Option K ≃ Option K :=
  if b then high hz else low hz

def indexStep (n : ℕ) (b : Bool) : ℕ := if b then 2*n+1 else 2*n

theorem tracks {z : K} (hz : z ≠ 0) (B : ℕ → K)
    (even : ∀ i, B (2*i) = z * B i)
    (odd : ∀ i, B (2*i+1) = B i + B (i+1))
    (l : List Bool) (i : ℕ) (h : B i ≠ 0 ∨ B (i+1) ≠ 0) :
    let j := l.foldl indexStep i
    (B j ≠ 0 ∨ B (j+1) ≠ 0) ∧
      l.foldl (fun t b => step hz b t) (ratio (B i) (B (i+1))) =
      ratio (B j) (B (j+1)) := by
  induction l generalizing i with
  | nil => exact ⟨h,rfl⟩
  | cons b l ih =>
    have u : B (indexStep i b) ≠ 0 ∨ B (indexStep i b+1) ≠ 0 := by
      cases b with
      | false =>
        simp only [indexStep,Bool.false_eq_true,if_false,even,odd]
        by_cases e : B i = 0
        · simpa [e] using h
        exact Or.inl (mul_ne_zero hz e)
      | true =>
        simp only [indexStep,if_true,odd,show 2*i+1+1 = 2*(i+1) by omega,even]
        by_cases e : B (i+1) = 0
        · simpa [e] using h
        exact Or.inr (mul_ne_zero hz e)
    have v : step hz b (ratio (B i) (B (i+1))) =
        ratio (B (indexStep i b)) (B (indexStep i b+1)) := by
      cases b with
      | false => simpa only [step,indexStep,Bool.false_eq_true,if_false,even,odd]
          using low_ratio hz _ _ h
      | true => simpa only [step,indexStep,if_true,odd,show 2*i+1+1 = 2*(i+1) by omega,even]
          using high_ratio hz (B i) (B (i+1))
    simp only [List.foldl_cons,v]
    exact ih _ u

theorem zero_iff {z : K} (hz : z ≠ 0) (B : ℕ → K)
    (h0 : B 0 = 0) (h1 : B 1 = 1)
    (even : ∀ i, B (2*i) = z * B i)
    (odd : ∀ i, B (2*i+1) = B i + B (i+1)) (l : List Bool) :
    B (l.foldl indexStep 0) = 0 ↔
      l.foldl (fun t b => step hz b t) (some 0) = some 0 := by
  obtain ⟨q,t⟩ := tracks hz B even odd l 0 (Or.inr (by simp [h1]))
  rw [show ratio (B 0) (B (0+1)) = some 0 by simp [ratio,h0,h1]] at t
  rw [t]
  by_cases e : B (l.foldl indexStep 0 + 1) = 0
  · simp [ratio,e,q.resolve_right (not_not.mpr e)]
  simp [ratio,e]

end Cloud186886

-- Orbit
namespace Cloud186886
open Finset Finsupp

variable {α ι : Type}

def en (f : α →₀ ℤ) := energy f.support f

theorem energy_at (f : α →₀ ℤ) {s : Finset α} (h : f.support ⊆ s) :
    energy s f = en f := by
  symm
  exact sum_subset h (fun x _ hn => by
    have : f x = 0 := by simpa using hn
    rw [this]; decide)

theorem mass_at (f : α →₀ ℤ) {s : Finset α} (h : f.support ⊆ s) (p : α → Bool) :
    mass s f p = mass f.support f p := by
  symm
  exact sum_subset h (fun x _ hn => by
    have : f x = 0 := by simpa using hn
    simp [this])

theorem en_move (f : α →₀ ℤ) (e : α ≃ α) :
    en (equivMapDomain e f) = en f := by
  unfold en energy
  change (∑ x ∈ f.support.map e.toEmbedding, f (e.symm x)^2) = _
  rw [sum_map]
  simp

theorem move_sends (f : α →₀ ℤ) (e : α ≃ α) {s : Finset α}
    (h : f.support ⊆ s) (h' : (equivMapDomain e f).support ⊆ s)
    (a r : Bool → α → Bool) (b : Bool)
    (he : ∀ x, r b x = false → a b (e x) = true) :
    sends s (en f) f (equivMapDomain e f) a r b := by
  unfold sends
  rw [mass_at f h, mass_at _ h']
  unfold mass en energy
  change _ ≤ _ + ∑ x ∈ f.support.map e.toEmbedding, if a b x then f (e.symm x)^2 else 0
  rw [sum_map, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  cases hx : r b x with
  | false => simp [he x hx]
  | true =>
    simp only [if_true, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    split <;> linarith [sq_nonneg (f x)]

structure Domains (p : Bool → α ≃ α) where
  a : Bool → α → Bool
  r : Bool → α → Bool
  ha : apart (a false) (a true)
  hr : apart (r false) (r true)
  hd : ∀ b c, apart (a b) (r c)
  move : ∀ b x, r b x = false → a b (p b x) = true

noncomputable def transfer (I : Finset ι) (w : ι → α ≃ α) (f : α →₀ ℤ) : α →₀ ℤ :=
  ∑ i ∈ I, equivMapDomain (w i) f

def covers (I : Finset ι) (w : ι → α ≃ α) (p : Bool → α ≃ α) : Prop :=
  ∀ b c d, ∃ i ∈ I, ∀ x, w i x = p d (p c (p b x))

theorem orbit_step (I : Finset ι) (w : ι → α ≃ α) (p : Bool → α ≃ α)
    (D : Domains p) (h : covers I w p) (f : α →₀ ℤ) :
    16 * en (transfer I w f) ≤ (16*(I.card : ℤ)^2-1)*en f := by
  classical
  let g := fun b => equivMapDomain (p b) f
  let k := fun b c => equivMapDomain (p c) (g b)
  let v := fun i => equivMapDomain (w i) f
  let s := f.support ∪ (transfer I w f).support ∪ (I.biUnion fun i => (v i).support) ∪
    (univ.biUnion fun b => (g b).support ∪ (univ.biUnion fun c => (k b c).support))
  have sf : f.support ⊆ s := by intro x hx; simp [s,hx]
  have st : (transfer I w f).support ⊆ s := by intro x hx; simp [s,hx]
  have sv (i) (hi : i ∈ I) : (v i).support ⊆ s := by
    intro x hx
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩))
  have sg (b) : (g b).support ⊆ s := by
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,mem_union_left _ hx⟩)
  have sk (b c) : (k b c).support ⊆ s := by
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_univ _,mem_union_right _
      (mem_biUnion.mpr ⟨c,mem_univ _,hx⟩)⟩)
  have eg (b) : en (g b) = en f := en_move _ _
  have ek (b c) : en (k b c) = en f := (en_move _ _).trans (eg b)
  have third (b c d) : ∃ i ∈ I, sends s (en f) (k b c) (v i) D.a D.r d := by
    obtain ⟨i,hi,hw⟩ := h b c d
    refine ⟨i,hi,?_⟩
    have hv : v i = equivMapDomain (p d) (k b c) := by
      ext x
      have t : (w i).symm x = (p b).symm ((p c).symm ((p d).symm x)) := by
        apply (w i).injective
        rw [Equiv.apply_symm_apply,hw]
        simp
      simp only [v,g,k,equivMapDomain_apply,t]
    have H := sv i hi
    rw [hv] at H ⊢
    rw [← ek b c]
    exact move_sends _ _ (sk b c) H _ _ d (D.move d)
  have res := three_blocks s I (fun i => v i) (en f)
    (fun i hi => (energy_at _ (sv i hi)).trans (en_move _ _))
    _ _ D.ha D.hr D.hd f (fun b => g b) (fun b c => k b c)
    (energy_at _ sf)
    (fun b => (energy_at _ (sg b)).trans (eg b))
    (fun b c => (energy_at _ (sk b c)).trans (ek b c))
    (fun b => move_sends _ _ sf (sg b) _ _ b (D.move b))
    (fun b c => by rw [← eg b]; exact move_sends _ _ (sg b) (sk b c) _ _ c (D.move c))
    third
  have ev : (fun x => ∑ i ∈ I, v i x) = ⇑(transfer I w f) := by
    funext x
    simp only [transfer, Finset.sum_apply', v]
  rw [ev,energy_at _ st] at res
  linarith only [res]

theorem orbit_iterate (I : Finset ι) (w : ι → α ≃ α) (p : Bool → α ≃ α)
    (D : Domains p) (h : covers I w p) (f : α →₀ ℤ) (n : ℕ) :
    16^n * en ((transfer I w)^[n] f) ≤ (16*(I.card : ℤ)^2-1)^n*en f := by
  have pos : (1 : ℤ) ≤ I.card := by
    obtain ⟨i,hi,_⟩ := h false false false
    exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have nonneg : 0 ≤ 16*(I.card : ℤ)^2-1 := by nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_succ]
    have a := mul_le_mul_of_nonneg_left (orbit_step I w p D h ((transfer I w)^[n] f))
      (pow_nonneg (show (0 : ℤ) ≤ 16 by decide) n)
    have b := mul_le_mul_of_nonneg_left ih nonneg
    linarith only [a,b]

/-- For each endpoint y, the square of its word count is exponentially smaller
than the square of the total word count. Initial state x has weight one. -/
theorem word_bound (I : Finset ι) (w : ι → α ≃ α) (p : Bool → α ≃ α)
    (D : Domains p) (h : covers I w p) (x y : α) (n : ℕ) :
    16^n * (((transfer I w)^[n] (Finsupp.single x 1)) y)^2 ≤
    (16*(I.card : ℤ)^2-1)^n := by
  classical
  have b := orbit_iterate I w p D h (Finsupp.single x 1) n
  have unit : en (Finsupp.single x 1) = 1 := by simp [en,energy]
  rw [unit,mul_one] at b
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by decide) n)) b
  generalize (transfer I w)^[n] (Finsupp.single x 1) = g
  by_cases hy : y ∈ g.support
  · exact single_le_sum (f := fun z => g z ^ 2) (fun _ _ => sq_nonneg _) hy
  · have hz : g y = 0 := by simpa using hy
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end Cloud186886

-- Bridge
namespace Cloud186886
open Finset Finsupp

variable {K : Type} [Field K] [DecidableEq K] {z : K}

/-- Read the bits from most significant to least significant. -/
def wordPerm (hz : z ≠ 0) : List Bool → Option K ≃ Option K
  | [] => Equiv.refl _
  | b :: l => (step hz b).trans (wordPerm hz l)

theorem wordPerm_apply (hz : z ≠ 0) (l : List Bool) (x : Option K) :
    wordPerm hz l x = l.foldl (fun t b => step hz b t) x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    change wordPerm hz l (step hz b x) = _
    exact ih _

theorem wordPerm_append (hz : z ≠ 0) (u v : List Bool) (x : Option K) :
    wordPerm hz (u ++ v) x = wordPerm hz v (wordPerm hz u x) := by
  rw [wordPerm_apply,List.foldl_append,wordPerm_apply,wordPerm_apply]

/-- All words of a fixed length, with leading zero bits allowed. -/
def bitWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (bitWords k).image (fun l => l ++ [false]) ∪
      (bitWords k).image (fun l => l ++ [true])

private theorem snoc_disjoint (s : Finset (List Bool)) :
    Disjoint (s.image (fun l => l ++ [false])) (s.image (fun l => l ++ [true])) := by
  rw [Finset.disjoint_left]
  intro l h g
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp g
  have r := congrArg List.reverse hb
  simp at r

private theorem snoc_inj (b : Bool) :
    Function.Injective (fun l : List Bool => l ++ [b]) := by
  intro i j h
  exact List.append_cancel_right h

theorem bitWords_card (k : ℕ) : (bitWords k).card = 2^k := by
  induction k with
  | zero => simp [bitWords]
  | succ k ih =>
    rw [bitWords, Finset.card_union_of_disjoint (snoc_disjoint _),
      Finset.card_image_of_injective _ (snoc_inj false),
      Finset.card_image_of_injective _ (snoc_inj true),ih,pow_succ]
    omega

theorem bitWords_mem (l : List Bool) (k : ℕ) (h : l.length = k) :
    l ∈ bitWords k := by
  subst k
  induction l using List.reverseRecOn with
  | nil => simp [bitWords]
  | append_singleton l b ih =>
    rw [List.length_append,List.length_singleton,bitWords]
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,ih,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,ih,rfl⟩)

theorem word_covers (hz : z ≠ 0) (k : ℕ) (special : Bool → List Bool)
    (hlen : ∀ b, (special b).length * 3 = k) :
    covers (bitWords k) (wordPerm hz) (fun b => wordPerm hz (special b)) := by
  intro b c d
  refine ⟨special b ++ special c ++ special d,bitWords_mem _ _ ?_,?_⟩
  · simp only [List.length_append]
    have hb := hlen b
    have hc := hlen c
    have hd := hlen d
    omega
  · intro x
    rw [wordPerm_append, wordPerm_append]


private theorem snoc_symm (hz : z ≠ 0) (l : List Bool) (b : Bool) (t : Option K) :
    (wordPerm hz (l ++ [b])).symm t = (wordPerm hz l).symm ((step hz b).symm t) := by
  apply (wordPerm hz (l ++ [b])).injective
  rw [Equiv.apply_symm_apply,wordPerm_append,Equiv.apply_symm_apply]
  change t = step hz b ((step hz b).symm t)
  rw [Equiv.apply_symm_apply]

theorem transfer_succ (hz : z ≠ 0) (k : ℕ) (f : Option K →₀ ℤ) (t : Option K) :
    transfer (bitWords (k+1)) (wordPerm hz) f t =
    transfer (bitWords k) (wordPerm hz) f ((step hz false).symm t) +
    transfer (bitWords k) (wordPerm hz) f ((step hz true).symm t) := by
  classical
  simp only [transfer, Finset.sum_apply', equivMapDomain_apply]
  rw [bitWords,Finset.sum_union (snoc_disjoint _),
    Finset.sum_image (snoc_inj false).injOn,Finset.sum_image (snoc_inj true).injOn]
  simp only [snoc_symm]

/-- Integer multiplicity of a projective endpoint on the half-open range [0,N). -/
def endpointCount (B : ℕ → K) (N : ℕ) (t : Option K) : ℤ :=
  ∑ i ∈ Finset.range N, if ratio (B i) (B (i+1)) = t then 1 else 0

section
variable (hz : z ≠ 0) (B : ℕ → K) (h0 : B 0 = 0) (h1 : B 1 = 1)
    (even : ∀ i, B (2*i) = z * B i)
    (odd : ∀ i, B (2*i+1) = B i + B (i+1))

include hz h1 even odd in
theorem pair_ne_zero (i : ℕ) : B i ≠ 0 ∨ B (i+1) ≠ 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      exact Or.inr (by simp [h1])
    have u := ih (i/2) (by omega)
    by_cases he : i = 2*(i/2)
    · have q := (tracks hz B even odd [false] (i/2) u).1
      simpa only [List.foldl_cons,List.foldl_nil,indexStep,Bool.false_eq_true,if_false,
        ← he] using q
    · have q := (tracks hz B even odd [true] (i/2) u).1
      have he' : i = 2*(i/2)+1 := by omega
      simpa only [List.foldl_cons,List.foldl_nil,indexStep,if_true,← he'] using q

include hz h1 even odd in
theorem endpointCount_double (N : ℕ) (t : Option K) :
    endpointCount B (2*N) t =
    endpointCount B N ((step hz false).symm t) + endpointCount B N ((step hz true).symm t) := by
  unfold endpointCount
  induction N with
  | zero => simp
  | succ n ih =>
    have q := pair_ne_zero hz B h1 even odd n
    have x := (tracks hz B even odd [false] n q).2
    have y := (tracks hz B even odd [true] n q).2
    simp only [List.foldl_cons,List.foldl_nil,indexStep,Bool.false_eq_true,if_false,if_true] at x y
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, ← x, ← y]
    simp only [← Equiv.eq_symm_apply]
    ring

include hz h1 even odd in
theorem transfer_expand (N k : ℕ) (f : Option K →₀ ℤ)
    (hf : ∀ t, f t = endpointCount B N t) (t : Option K) :
    transfer (bitWords k) (wordPerm hz) f t = endpointCount B (2^k*N) t := by
  induction k generalizing t with
  | zero =>
    simp only [bitWords,transfer,Finset.sum_singleton,equivMapDomain_apply,pow_zero,one_mul]
    exact hf t
  | succ k ih =>
    rw [transfer_succ,ih,ih,pow_succ',mul_assoc,endpointCount_double hz B h1 even odd]

include hz h0 h1 even odd in
theorem iterate_count (k n : ℕ) (t : Option K) :
    ((transfer (bitWords k) (wordPerm hz))^[n] (Finsupp.single (some 0) 1)) t =
      endpointCount B ((2^k)^n) t := by
  classical
  induction n generalizing t with
  | zero =>
    simp only [Function.iterate_zero_apply,Finsupp.single_apply,pow_zero,endpointCount,
      Finset.range_one,Finset.sum_singleton,Nat.zero_add,h0,h1]
    simp [ratio]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ' (2^k)]
    exact transfer_expand hz B h1 even odd _ k _ ih t

include hz h1 even odd in
theorem endpointCount_zero (N : ℕ) :
    endpointCount B N (some 0) =
      (((Finset.range N).filter (fun i => B i = 0)).card : ℤ) := by
  have e (i : ℕ) : ratio (B i) (B (i+1)) = some 0 ↔ B i = 0 := by
    have q := pair_ne_zero hz B h1 even odd i
    by_cases h : B (i+1) = 0
    · simp [ratio,h,q.resolve_right (not_not.mpr h)]
    simp [ratio,h]
  simp only [endpointCount,e]
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]

include hz h0 h1 even odd in
theorem zero_count_bound (k : ℕ) (special : Bool → List Bool)
    (hlen : ∀ b, (special b).length * 3 = k)
    (D : Domains (fun b => wordPerm hz (special b))) (n : ℕ) :
    (16 : ℤ)^n * (((Finset.range ((2^k)^n)).filter (fun i => B i = 0)).card : ℤ)^2 ≤
      (16*((2^k : ℕ) : ℤ)^2-1)^n := by
  have h := word_bound (bitWords k) (wordPerm hz) _ D (word_covers hz k special hlen)
    (some 0) (some 0) n
  rw [iterate_count hz B h0 h1 even odd, endpointCount_zero hz B h1 even odd, bitWords_card] at h
  exact h

end
end Cloud186886

-- PrimeLower
namespace Cloud186886
open Finset

/-- At the scale 2n, each prime power occurring in the central binomial
coefficient is bounded by 2n, independently of its multiplicity. -/
theorem central_cap (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2*n) ^ (((range (2*n+1)).filter Nat.Prime).card) := by
  let S := (range (2*n+1)).filter Nat.Prime
  have hs : (∏ p ∈ S, p ^ n.centralBinom.factorization p) = n.centralBinom := by
    refine Eq.trans (Finset.prod_subset (Finset.filter_subset Nat.Prime _) ?_)
      (Nat.prod_pow_factorization_centralBinom n)
    intro p hp h
    have hnp : ¬ Nat.Prime p := fun hprime => h (mem_filter.mpr ⟨hp,hprime⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp,pow_zero]
  calc
    n.centralBinom = ∏ p ∈ S, p ^ n.centralBinom.factorization p := hs.symm
    _ ≤ ∏ _p ∈ S, 2*n := by
      apply Finset.prod_le_prod'
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    _ = (2*n)^S.card := by rw [Finset.prod_const]

/-- A dyadic lower bound for the primes exceeding both a and 3.
The additive 6 allows a short initial interval, the right endpoint,
and the leading factor in the central binomial estimate. -/
theorem prime_lower (a d T : ℕ) (hd : 4 ≤ d) (hT : 2^d ≤ T) :
    2^d ≤ d * (((Finset.range T).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)).card +
      (a + 6)) := by
  let n : ℕ := 2^(d-1)
  have hn : 4 ≤ n := by
    change 2^2 ≤ 2^(d-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^d = 2*n := by
    change 2^d = 2*2^(d-1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  let S := (range (2*n+1)).filter Nat.Prime
  let P := (range T).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)
  have hs : S ⊆ P ∪ range (a+4) ∪ {2*n} := by
    intro p hp
    obtain ⟨hr,hprime⟩ := mem_filter.mp hp
    have le := mem_range.mp hr
    by_cases ht : p = 2*n
    · exact mem_union_right _ (mem_singleton.mpr ht)
    apply mem_union_left
    by_cases hsmall : p < a+4
    · exact mem_union_right _ (mem_range.mpr hsmall)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hprime,by omega,by omega⟩)
  have hc : S.card + 1 ≤ P.card + (a+6) := by
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le P (range (a+4))
    rw [Finset.card_singleton] at h
    rw [Finset.card_range] at h'
    omega
  have lower : 2^(2^d) < 2^(d * (S.card+1)) := by
    calc
      2^(2^d) = 4^n := by rw [he,pow_mul,show (2:ℕ)^2 = 4 by decide]
      _ < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn
      _ ≤ 2*n * (2*n)^S.card :=
        Nat.mul_le_mul (by omega) (central_cap n (by omega))
      _ = 2^(d * (S.card+1)) := by rw [pow_mul,he,pow_succ']
  have hlt : 2^d < d * (S.card+1) := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp lower
  exact hlt.le.trans (Nat.mul_le_mul_left d hc)

private theorem square_vs_dyadic (d : ℕ) (hd : 4 ≤ d) : d*d ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    nlinarith

/-- Absorb the loss of a fixed initial segment once the exponent is large. -/
theorem prime_lower_clean (a d T : ℕ) (hd : 2*(a+6) ≤ d) (hT : 2^d ≤ T) :
    2^d ≤ 2*d * (((Finset.range T).filter
      (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)).card) := by
  have hd' : 4 ≤ d := by omega
  have x := prime_lower a d T hd' hT
  have y := (Nat.mul_le_mul_left d hd).trans (square_vs_dyadic d hd')
  linarith only [x,y]

end Cloud186886

-- Density
namespace Cloud186886

/-- A one-term lower estimate for a binomial power. -/
private theorem binomial_gain (R r : ℕ) : r * R^r ≤ R * (R+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      (r+1)*R^(r+1) = (r*R^r)*R + R*R^r := by rw [pow_succ]; ring
      _ ≤ (R*(R+1)^r)*R + R*(R+1)^r :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_left R (Nat.pow_le_pow_left (by omega) r))
      _ = R*(R+1)^(r+1) := by rw [pow_succ]; ring

/-- Three powers gain a cubic factor. One copy of r then absorbs the
fixed loss C times R cubed. -/
private theorem absorb (C R r : ℕ) (hr : 0 < r) (h : C*R^3 ≤ r) :
    C * r^2 * R^(3*r) ≤ (R+1)^(3*r) := by
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    r * (C*r^2 * R^(3*r)) = C * (r*R^r)^3 := by
      rw [Nat.mul_comm 3 r, pow_mul]
      ring
    _ ≤ C * (R*(R+1)^r)^3 :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (binomial_gain R r) _)
    _ = (C*R^3) * (R+1)^(3*r) := by
      rw [Nat.mul_comm 3 r, pow_mul]
      ring
    _ ≤ r * (R+1)^(3*r) := Nat.mul_le_mul_right _ h

private theorem compare_counts (a d k r R P Z : ℕ)
    (hR : R+1 = 16*(2^k)^2) (hkr : 0 < 3*k*r)
    (hr : (6*k*d)^2 * R^(a+3) * R^3 ≤ r)
    (hp : 2^(3*k*r) ≤ 2*(3*k*r)*P)
    (hz : 16^(3*r+(a+3)) * Z^2 ≤ R^(3*r+(a+3))) :
    d*Z ≤ P := by
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro e; simp [e] at hkr)
  have gain := absorb _ _ _ rp hr
  rw [hR] at gain
  have h : 16^(3*r)*Z^2 ≤ R^(3*r+(a+3)) :=
    (Nat.mul_le_mul_right (Z^2) (Nat.pow_le_pow_right (by decide : 0 < 16)
      (Nat.le_add_right (3*r) (a+3)))).trans hz
  have b : (2*(3*k*r)*(d*Z))^2 ≤ (2^(3*k*r))^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 16) (n := 3*r))
    calc
      16^(3*r) * (2*(3*k*r)*(d*Z))^2 =
          (6*k*d)^2 * r^2 * (16^(3*r)*Z^2) := by ring
      _ ≤ (6*k*d)^2 * r^2 * R^(3*r+(a+3)) := Nat.mul_le_mul_left _ h
      _ = (6*k*d)^2 * R^(a+3) * r^2 * R^(3*r) := by rw [pow_add]; ring
      _ ≤ (16*(2^k)^2)^(3*r) := gain
      _ = 16^(3*r) * (2^(3*k*r))^2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2
        ring
  have b' := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp b
  exact Nat.le_of_mul_le_mul_left (b'.trans hp) (Nat.mul_pos (by decide) hkr)

private theorem scale_cover (a T k r : ℕ) (hk : 0 < k) (ht : T < (2^(3*k))^(r+1)) :
    a*T ≤ 2^(k*(3*r+(a+3))) := by
  calc
    a*T ≤ 2^a * (2^(3*k))^(r+1) := Nat.mul_le_mul Nat.lt_two_pow_self.le ht.le
    _ = 2^(a+(3*k)*(r+1)) := by rw [← pow_mul, pow_add]
    _ ≤ 2^(k*(3*r+(a+3))) := by
      apply Nat.pow_le_pow_right (by decide)
      have h := Nat.mul_le_mul_right a hk
      nlinarith only [h]

/-- A finite-scale comparison suffices for arbitrary relative density.
The threshold m depends on a, d, k and not on the sequence or its zeros. -/
theorem density (a d k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, ∀ T ≥ m, ∃ n : ℕ, a*T ≤ 2^(k*n) ∧
      ∀ Z : ℕ, 16^n * Z^2 ≤ (16*(2^k)^2-1)^n →
      d*Z ≤ ((Finset.range T).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)).card := by
  let R := 16*(2^k)^2-1
  have hR : R+1 = 16*(2^k)^2 := Nat.sub_add_cancel
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide))))
  let M := (6*k*d)^2 * R^(a+3) * R^3 + 2*(a+6)
  have kp : 0 < 3*k := Nat.mul_pos (by decide) hk
  have base : 1 < 2^(3*k) := Nat.one_lt_two_pow kp.ne'
  refine ⟨(2^(3*k))^M,?_⟩
  intro T hT
  let r := Nat.log (2^(3*k)) T
  have hl : M ≤ r := Nat.le_log_of_pow_le base hT
  have bound : 2*(a+6) ≤ 3*k*r :=
    (Nat.le_add_left _ _).trans (hl.trans (Nat.le_mul_of_pos_left _ kp))
  have scale : 2^(3*k*r) ≤ T := by
    rw [pow_mul]
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.pow_pos (by omega)).trans_le hT))
  have hp := prime_lower_clean a (3*k*r) T bound scale
  refine ⟨3*r+(a+3), scale_cover a T k r hk (Nat.lt_pow_succ_log_self base T),?_⟩
  intro Z hZ
  exact compare_counts a d k r R _ Z hR (by omega) ((Nat.le_add_right _ _).trans hl) hp hZ

/-- Integer version of the comparison, matching zero_count_bound. -/
theorem density_int (a d k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, ∀ T ≥ m, ∃ n : ℕ, a*T ≤ (2^k)^n ∧
      ∀ Z : ℕ, (16 : ℤ)^n * (Z : ℤ)^2 ≤ (16*((2^k : ℕ) : ℤ)^2-1)^n →
      d*Z ≤ ((Finset.range T).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)).card := by
  obtain ⟨m,h⟩ := density a d k hk
  refine ⟨m,?_⟩
  intro T hT
  obtain ⟨n,hn,hz⟩ := h T hT
  rw [pow_mul] at hn
  refine ⟨n,hn,?_⟩
  intro Z hZ
  apply hz Z
  have hp : 1 ≤ 16*(2^k)^2 :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp,Nat.cast_ofNat,Nat.cast_one] using hZ

end Cloud186886

-- Lines
namespace Cloud186886
noncomputable section
open Complex

abbrev Line := ℂ × ℂ
def valL (l : Line) (x y : ℂ) := l.1*x + l.2*y
def detL (l m : Line) := l.1*m.2 - l.2*m.1
def wt (x y : ℂ) := Complex.normSq x + Complex.normSq y

lemma wt_nonneg (x y : ℂ) : 0 ≤ wt x y :=
  add_nonneg (normSq_nonneg x) (normSq_nonneg y)

lemma wt_pos {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < wt x y := by
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (normSq_pos.mpr hx) (normSq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg x) (normSq_pos.mpr hy)

private def lineCost (l : Line) : ℝ := 2 * wt l.1 l.2

private lemma line_upper (l : Line) (x y : ℂ) :
    normSq (valL l x y) ≤ lineCost l * wt x y := by
  have h : ∀ u v : ℂ, normSq (u + v) ≤ 2 * (normSq u + normSq v) := by
    intro u v
    have k := normSq_nonneg (u - v)
    rw [normSq_sub] at k
    rw [normSq_add]
    linarith only [k]
  unfold valL lineCost wt
  refine (h _ _).trans ?_
  rw [normSq_mul, normSq_mul]
  linarith only [mul_nonneg (normSq_nonneg l.1) (normSq_nonneg y),
    mul_nonneg (normSq_nonneg l.2) (normSq_nonneg x)]

private def invCost (l m : Line) : ℝ :=
  (lineCost (m.2, -l.2) + lineCost (-m.1, l.1)) / normSq (detL l m)

private lemma line_lower (l m : Line) (hne : detL l m ≠ 0) (x y : ℂ) :
    wt x y ≤ invCost l m * wt (valL l x y) (valL m x y) := by
  have hx : valL (m.2, -l.2) (valL l x y) (valL m x y) = detL l m * x := by
    simp only [valL, detL]
    ring
  have hy : valL (-m.1, l.1) (valL l x y) (valL m x y) = detL l m * y := by
    simp only [valL, detL]
    ring
  have h := add_le_add (line_upper (m.2, -l.2) (valL l x y) (valL m x y))
    (line_upper (-m.1, l.1) (valL l x y) (valL m x y))
  rw [hx, hy, normSq_mul, normSq_mul, ← mul_add, ← add_mul] at h
  rw [invCost, div_mul_eq_mul_div, le_div_iff₀ (normSq_pos.mpr hne), mul_comm]
  exact h

private def maxLines (f : Bool → Bool → ℝ) :=
  max (max (f false false) (f false true)) (max (f true false) (f true true))

private lemma le_maxLines (f : Bool → Bool → ℝ) (b c : Bool) : f b c ≤ maxLines f := by
  cases b <;> cases c
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem line_bounds (L : Bool → Bool → Line)
    (hd : ∀ b c d e, (b,c) ≠ (d,e) → detL (L b c) (L d e) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ b c x y, Complex.normSq (valL (L b c) x y) ≤ C * wt x y) ∧
      (∀ b c d e, (b,c) ≠ (d,e) → ∀ x y, wt x y ≤ C *
        (Complex.normSq (valL (L b c) x y) + Complex.normSq (valL (L d e) x y))) := by
  let f := fun b c => lineCost (L b c)
  let g := fun b c d e => invCost (L b c) (L d e)
  let k := fun b c => maxLines (g b c)
  refine ⟨max 1 (max (maxLines f) (maxLines k)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro b c x y
    refine (line_upper _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (wt_nonneg x y))
    exact (le_maxLines f b c).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro b c d e h x y
    refine (line_lower _ _ (hd b c d e h) x y).trans
      (mul_le_mul_of_nonneg_right ?_ (wt_nonneg _ _))
    exact (le_maxLines (g b c) d e).trans ((le_maxLines k b c).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

end
end Cloud186886

-- Nonreal
namespace Cloud186886
noncomputable section
open Complex

private lemma orderRoots {z : ℂ} (hi : z.im ≠ 0) (hroot : ∃ t : ℂ, t^2+t=z) :
    ∃ a b : ℂ, a^2+a=z ∧ b^2+b=z ∧ a*b = -z ∧ normSq a < normSq b := by
  obtain ⟨a,ha⟩ := hroot
  let b := -1-a
  have hb : b^2+b=z := by rw [← ha]; unfold b; ring
  have hab : a*b = -z := by rw [← ha]; unfold b; ring
  have hn : normSq a ≠ normSq b := by
    intro he
    simp only [b,normSq_apply,sub_re,sub_im,neg_re,neg_im,one_re,one_im] at he
    apply hi
    rw [← ha, add_im, pow_two, mul_im]
    have ht : 2*a.re + 1 = 0 := by linarith only [he]
    calc
      _ = (2*a.re+1)*a.im := by ring
      _ = 0 := by rw [ht,zero_mul]
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨a,b,ha,hb,hab,h⟩
  · exact ⟨b,a,hb,ha,(mul_comm _ _).trans hab,h⟩

private lemma rootSqNe {z a : ℂ} (hi : z.im ≠ 0) (ha : a^2+a=z) : a*a ≠ 1 := by
  intro h
  have he : (a-1)*(a+1)=0 := by
    rw [show (a-1)*(a+1) = a*a-1 by ring, h, sub_self]
  apply hi
  rw [← ha, pow_two, h, add_im, one_im, zero_add]
  rcases mul_eq_zero.mp he with h1 | h1
  · rw [sub_eq_zero.mp h1, one_im]
  · rw [eq_neg_of_add_eq_zero_left h1, neg_im, one_im, neg_zero]

private def pairL (f : Bool → ℂ) (b c : Bool) : Line :=
  if b then (-f c, 1) else (1, -f c)

private lemma pairDet {f : Bool → ℂ} (hf : Function.Injective f)
    (hp : ∀ c e, f c * f e ≠ 1) (b c d e : Bool) (hne : (b,c) ≠ (d,e)) :
    detL (pairL f b c) (pairL f d e) ≠ 0 := by
  cases b <;> cases d <;> simp [detL, pairL]
  · intro h
    rw [add_comm, ← sub_eq_add_neg] at h
    exact hne (by rw [hf (sub_eq_zero.mp h)])
  · exact fun h => (hp c e).symm (sub_eq_zero.mp h)
  · exact fun h => hp c e (sub_eq_zero.mp h)
  · intro h
    rw [add_comm, ← sub_eq_add_neg] at h
    exact hne (by rw [hf (sub_eq_zero.mp h)])

private lemma lowNZ {z : ℂ} (hz : z ≠ 0) {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) :
    z*x ≠ 0 ∨ x+y ≠ 0 := by
  by_cases hx : x = 0
  · simpa [hx] using h
  · exact Or.inl (mul_ne_zero hz hx)

private lemma highNZ {z : ℂ} (hz : z ≠ 0) {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) :
    x+y ≠ 0 ∨ z*y ≠ 0 := by
  by_cases hy : y = 0
  · simpa [hy] using h
  · exact Or.inr (mul_ne_zero hz hy)

private lemma firstForm {t z : ℂ} (h : t^2+t=z) (x y : ℂ) :
    valL (1,-t) (z*(x+y)) (x+y+z*y) = t^2 * valL (1,-t) x y := by
  rw [← h]
  simp only [valL]
  ring

private lemma secondForm {t z : ℂ} (h : t^2+t=z) (x y : ℂ) :
    valL (-t,1) (z*x+(x+y)) (z*(x+y)) = t^2 * valL (-t,1) x y := by
  rw [← h]
  simp only [valL]
  ring

theorem nonreal_data {z : ℂ} (hz : z ≠ 0) (hi : z.im ≠ 0) (hroot : ∃ t : ℂ, t^2+t=z) :
    ∃ (l : Bool → List Bool) (L : Bool → Bool → Line) (u v : ℂ),
      (∀ b, (l b).length = 2) ∧ Complex.normSq u < Complex.normSq v ∧
      (∀ b c d e, (b,c) ≠ (d,e) → detL (L b c) (L d e) ≠ 0) ∧
      ∀ b x y, x ≠ 0 ∨ y ≠ 0 → ∃ X Y : ℂ, (X ≠ 0 ∨ Y ≠ 0) ∧
        wordPerm hz (l b) (ratio x y) = ratio X Y ∧
        valL (L b true) X Y = u * valL (L b true) x y ∧
        valL (L b false) X Y = v * valL (L b false) x y := by
  obtain ⟨a,b,ha,hb,hab,hn⟩ := orderRoots hi hroot
  let f := fun c : Bool => if c then a else b
  have hne : a ≠ b := fun h => hn.ne (congrArg normSq h)
  have hf : Function.Injective f := by
    intro c d h
    cases c <;> cases d
    · rfl
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · rfl
  have hmul : a*b ≠ 1 := by
    rw [hab]
    intro h
    exact hi (by simpa using congrArg Complex.im h)
  have hp : ∀ c e, f c * f e ≠ 1 := by
    intro c e
    cases c <;> cases e
    · exact rootSqNe hi hb
    · exact (mul_comm b a).trans_ne hmul
    · exact hmul
    · exact rootSqNe hi ha
  refine ⟨fun d => [!d,d], pairL f, a^2, b^2, fun _ => rfl, ?_, pairDet hf hp, ?_⟩
  · rw [map_pow,map_pow]
    exact pow_lt_pow_left₀ hn (normSq_nonneg _) (by decide)
  · intro d x y h
    cases d
    · refine ⟨_,_,lowNZ hz (highNZ hz h),?_,firstForm ha x y,firstForm hb x y⟩
      change low hz (high hz (ratio x y)) = _
      rw [high_ratio,low_ratio _ _ _ (highNZ hz h)]
    · refine ⟨_,_,highNZ hz (lowNZ hz h),?_,secondForm ha x y,secondForm hb x y⟩
      change high hz (low hz (ratio x y)) = _
      rw [low_ratio _ _ _ h,high_ratio]

end
end Cloud186886

-- Separate
namespace Cloud186886

variable {K X : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Avoid division at an attracting point. Positivity of the other
coordinate propagates using the joint lower bound. -/
theorem shrink_iterate (a r : X → K) (p : X → X) (q : K)
    (hr : ∀ x, 0 ≤ r x)
    (pair : ∀ x, 0 < a x + r x)
    (cross : ∀ x, a (p x) * r x = q * r (p x) * a x)
    (n : ℕ) (x : X) (pos : 0 < r x) :
    0 < r (p^[n] x) ∧ a (p^[n] x) * r x = q^n * r (p^[n] x) * a x := by
  induction n with
  | zero => simp [pos,mul_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let y := p^[n] x
    have hy : 0 < r y := ih.1
    constructor
    · by_contra! h
      have u : r (p y) = 0 := le_antisymm h (hr _)
      have g := cross y
      rw [u,mul_zero,zero_mul] at g
      have f := (mul_eq_zero.mp g).resolve_right hy.ne'
      exact (pair (p y)).ne' (by rw [f,u,add_zero])
    · apply mul_right_cancel₀ hy.ne'
      change a (p y) * r x * r y = q^(n+1) * r (p y) * a x * r y
      calc
        _ = (a (p y)*r y)*r x := by ring
        _ = q*r (p y)*(a y*r x) := by rw [cross]; ring
        _ = _ := by rw [show a y * r x = q^n*r y*a x from ih.2]; ring

theorem force_small (u v U V w W C t : K)
    (hc : 0 < C) (ht : 0 ≤ t) (hw : 0 < w) (hW : 0 < W)
    (hu : 0 ≤ u) (hu' : u ≤ C*w) (hV : V ≤ C*W)
    (hv : w ≤ 4*C*v) (he : U*v = t*V*u)
    (h : t*(16*C^4) < 1) : 4*C*U < W := by
  by_contra! fail
  have ge : W*w ≤ (4*C*U)*(4*C*v) :=
    mul_le_mul fail hv hw.le (hW.le.trans fail)
  have m : V*u ≤ (C*W)*(C*w) := mul_le_mul hV hu' hu (mul_nonneg hc.le hW.le)
  apply (lt_irrefl (W*w))
  calc
    W*w ≤ _ := ge
    _ = 16*C^2*t*(V*u) := by
      rw [show 4*C*U*(4*C*v) = 16*C^2*(U*v) by ring, he]; ring
    _ ≤ 16*C^2*t*((C*W)*(C*w)) := mul_le_mul_of_nonneg_left m
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ht)
    _ = t*(16*C^4)*(W*w) := by ring
    _ < W*w := by simpa using mul_lt_mul_of_pos_right h (mul_pos hW hw)

theorem regions [Archimedean K] (p : Bool → X ≃ X)
    (f : Bool → Bool → X → K) (w : X → K) (C q : K)
    (hc : 0 < C) (hq : 0 ≤ q) (hl : q < 1)
    (hw : ∀ x, 0 < w x) (hf : ∀ b c x, 0 ≤ f b c x)
    (hu : ∀ b c x, f b c x ≤ C * w x)
    (hd : ∀ b c d e, (b,c) ≠ (d,e) → ∀ x,
      w x ≤ C * (f b c x + f d e x))
    (cross : ∀ b x, f b true (p b x) * f b false x =
      q * f b false (p b x) * f b true x) :
    ∃ n : ℕ, 0 < n ∧ ∀ P : Bool → X ≃ X, (∀ b x, P b x = (p b)^[n] x) →
      Nonempty (Domains P) := by
  classical
  let small := fun b c x => decide (4*C*f b c x < w x)
  have sep (b c d e : Bool) (h : (b,c) ≠ (d,e)) :
      apart (small b c) (small d e) := by
    intro x h1
    simp only [small,decide_eq_true_eq] at h1
    simp only [small,decide_eq_false_iff_not]
    intro h2
    linarith only [h1,h2,hw x,hd b c d e h x]
  have hp : 0 < 16*C^4 := mul_pos (by norm_num) (pow_pos hc _)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hp) hl
  have hq' : q^(n+1)*(16*C^4) < 1 := by
    apply (lt_div_iff₀ hp).mp
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg hq _) hl.le) hn
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro P hP
  refine ⟨⟨fun b => small b true,fun b => small b false,sep _ _ _ _ (by decide),
    sep _ _ _ _ (by decide),fun b d => sep _ _ _ _ (by simp),?_⟩⟩
  intro b x h
  simp only [small,decide_eq_false_iff_not,not_lt] at h
  simp only [small,decide_eq_true_eq,hP]
  have pos : 0 < f b false x := by
    by_contra! hh
    exact (hw x).not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hh))
  have pair (y : X) : 0 < f b true y + f b false y := by
    have t := (hw y).trans_le (hd b true b false (by simp) y)
    exact pos_of_mul_pos_right t hc.le
  have r := shrink_iterate _ _ (p b) q (hf b false) pair
    (cross b) (n+1) x pos
  exact force_small _ _ _ _ _ _ C _ hc (pow_nonneg hq _) (hw x) (hw _) (hf _ _ _)
    (hu _ _ _) (hu _ _ _) h r.2 hq'

end Cloud186886

-- Project
namespace Cloud186886
noncomputable section
open Complex
open scoped Classical

def cx : Option ℂ → ℂ
  | none => 1
  | some x => x

def cy : Option ℂ → ℂ
  | none => 0
  | some _ => 1

theorem canon_ne (t : Option ℂ) : cx t ≠ 0 ∨ cy t ≠ 0 := by
  cases t <;> simp [cx,cy]

theorem canon (t : Option ℂ) : ratio (cx t) (cy t) = t := by
  cases t <;> simp [cx,cy,ratio]

def valAt (L : Line) (t : Option ℂ) := normSq (valL L (cx t) (cy t))

theorem val_scale (x y : ℂ) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ L, normSq (valL L x y) = s * valAt L (ratio x y) := by
  by_cases e : y = 0
  · refine ⟨normSq x,normSq_pos.mpr (h.resolve_right (not_not.mpr e)),?_⟩
    intro L
    simp [e,ratio,valAt,cx,cy,valL,normSq_mul,mul_comm]
  · refine ⟨normSq y,normSq_pos.mpr e,?_⟩
    intro L
    unfold valAt
    rw [← normSq_mul]
    congr 1
    simp only [ratio, if_neg e, cx, cy,valL]
    field_simp

def repeatBits (l : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => repeatBits l n ++ l

lemma repeat_len (l : List Bool) (n : ℕ) : (repeatBits l n).length = n*l.length := by
  induction n with
  | zero => simp [repeatBits]
  | succ n ih => simp [repeatBits,ih,Nat.add_mul]

lemma repeat_perm {z : ℂ} (hz : z ≠ 0) (l : List Bool) (n : ℕ) (x : Option ℂ) :
    wordPerm hz (repeatBits l n) x = (wordPerm hz l)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatBits,wordPerm_append,ih,Function.iterate_succ_apply']

def dynamics {z : ℂ} (hz : z ≠ 0) (m : ℕ) : Prop :=
  ∃ (l : Bool → List Bool) (L : Bool → Bool → Line) (u v : ℂ),
    (∀ b, (l b).length = m) ∧ normSq u < normSq v ∧
    (∀ b c d e, (b,c) ≠ (d,e) → detL (L b c) (L d e) ≠ 0) ∧
    ∀ b x y, x ≠ 0 ∨ y ≠ 0 → ∃ X Y : ℂ, (X ≠ 0 ∨ Y ≠ 0) ∧
      wordPerm hz (l b) (ratio x y) = ratio X Y ∧
      valL (L b true) X Y = u * valL (L b true) x y ∧
      valL (L b false) X Y = v * valL (L b false) x y

theorem get_words {z : ℂ} (hz : z ≠ 0) {m : ℕ} (hm : 0 < m) (data : dynamics hz m) :
    ∃ k : ℕ, 0 < k ∧ ∃ special : Bool → List Bool,
    (∀ b, (special b).length * 3 = k) ∧
      Nonempty (Domains (fun b => wordPerm hz (special b))) := by
  obtain ⟨l,L,u,v,hl,huv,hd,act⟩ := data
  obtain ⟨C,hC,hi,lo⟩ := line_bounds L hd
  let p := fun b => wordPerm hz (l b)
  let f := fun b c => valAt (L b c)
  let w := fun t => wt (cx t) (cy t)
  let q := normSq u / normSq v
  have hv := (normSq_nonneg u).trans_lt huv
  have cross (b t) : f b true (p b t) * f b false t =
      q * f b false (p b t) * f b true t := by
    obtain ⟨X,Y,h,hp,e1,e2⟩ := act b (cx t) (cy t) (canon_ne t)
    rw [canon] at hp
    obtain ⟨s,hs,scale⟩ := val_scale X Y h
    have h1 := scale (L b true)
    have h2 := scale (L b false)
    rw [e1,normSq_mul,← hp] at h1
    rw [e2,normSq_mul,← hp] at h2
    change normSq u * f b true t = s * f b true (p b t) at h1
    change normSq v * f b false t = s * f b false (p b t) at h2
    apply mul_left_cancel₀ hs.ne'
    calc
      _ = s * f b true (p b t) * f b false t := by ring
      _ = q * (normSq v * f b false t) * f b true t := by
        rw [← h1,← mul_assoc,show q * normSq v = normSq u from div_mul_cancel₀ _ hv.ne']
        ring
      _ = _ := by rw [h2]; ring
  obtain ⟨n,hn,H⟩ := regions p f w C q hC (div_nonneg (normSq_nonneg _) hv.le)
    (by exact (div_lt_one hv).mpr huv)
    (fun t => wt_pos (canon_ne t)) (fun _ _ _ => normSq_nonneg _)
    (fun b c t => hi b c (cx t) (cy t))
    (fun b c d e h t => lo b c d e h (cx t) (cy t)) cross
  exact ⟨n*m*3,Nat.mul_pos (Nat.mul_pos hn hm) (by decide),fun b => repeatBits (l b) n,
    fun b => by rw [repeat_len,hl],H _ (fun b x => repeat_perm hz (l b) n x)⟩

end
end Cloud186886

-- Small
namespace Cloud186886
noncomputable section
open Complex

def tri (z : ℂ) : Bool → Bool → Line
  | false, true => (1,0)
  | false, false => (1,1-z)
  | true, true => (0,1)
  | true, false => (1-z,1)

lemma small_data {z : ℂ} (hz : z ≠ 0) (hs : normSq z < 1) : dynamics hz 1 := by
  have h1 : 1-z ≠ 0 := sub_ne_zero.mpr (by intro e; simp [← e] at hs)
  have h2 : 2-z ≠ 0 := sub_ne_zero.mpr (by intro e; norm_num [← e, normSq_apply] at hs)
  have hn : 1 - (1-z)*(1-z) ≠ 0 := by
    rw [show 1 - (1-z)*(1-z) = z*(2-z) by ring]
    exact mul_ne_zero hz h2
  refine ⟨fun b => [b],tri z,z,1,fun _ => rfl,by simpa,?_,?_⟩
  · intro b c d e h
    cases b <;> cases c <;> cases d <;> cases e <;>
      simp [tri,detL,h1,hn,sub_ne_zero, Ne.symm (sub_ne_zero.mp hn)] at h ⊢ <;> exact Ne.symm (sub_ne_zero.mp h1)
  intro b x y h
  cases b
  · refine ⟨z*x,x+y,?_,low_ratio hz x y h,?_,?_⟩
    · by_cases hx : x = 0
      · simpa [hx] using h
      · exact Or.inl (mul_ne_zero hz hx)
    · simp [tri,valL]
    · simp [tri,valL]; ring
  · refine ⟨x+y,z*y,?_,high_ratio hz x y,?_,?_⟩
    · by_cases hy : y = 0
      · simpa [hy] using h
      · exact Or.inr (mul_ne_zero hz hy)
    · simp [tri,valL]
    · simp [tri,valL]; ring

theorem disk_data {z : ℂ} (hz : z ≠ 0) (hs : normSq z ≤ 1) (hp : z ≠ 1)
    (hm : z ≠ -1) (hroot : ∃ t : ℂ, t^2+t=z) : ∃ m, 0 < m ∧ dynamics hz m := by
  rcases hs.eq_or_lt with h | h
  · have hi : z.im ≠ 0 := by
      intro hi
      rw [normSq_apply,hi] at h
      have q : (z.re-1)*(z.re+1) = 0 := by linarith
      rcases mul_eq_zero.mp q with e | e
      · exact hp (Complex.ext (sub_eq_zero.mp e) hi)
      · exact hm (Complex.ext (by simp; linarith) (by simp [hi]))
    exact ⟨2,by decide,nonreal_data hz hi hroot⟩
  exact ⟨1,by decide,small_data hz h⟩
end
end Cloud186886

-- Sparse
namespace Cloud186886
noncomputable section
open Complex Finset

theorem sparse {z : ℂ} (hz : z ≠ 0) (hs : normSq z ≤ 1) (hp : z ≠ 1)
    (hm : z ≠ -1) (hroot : ∃ t : ℂ, t^2+t=z)
    (B : ℕ → ℂ) (h0 : B 0 = 0) (h1 : B 1 = 1)
    (even : ∀ i, B (2*i) = z * B i)
    (odd : ∀ i, B (2*i+1) = B i + B (i+1))
    (a : ℕ) (ha : 0 < a) (d : ℕ) :
    ∃ m : ℕ, ∀ T ≥ m,
    let P := (range T).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)
    ∀ U : Finset ℕ, U ⊆ P → (∀ p ∈ U, B (a*p) = 0) → d * U.card ≤ P.card := by
  obtain ⟨l,hl,data⟩ := disk_data hz hs hp hm hroot
  obtain ⟨k,hk,s,hS,⟨D⟩⟩ := get_words hz hl data
  obtain ⟨m,h⟩ := density_int a d k hk
  refine ⟨m,?_⟩
  intro T hT P U hU hu
  obtain ⟨n,hn,H⟩ := h T hT
  refine le_trans (Nat.mul_le_mul_left d ?_) (H _ (zero_count_bound hz B h0 h1 even odd k s hS D n))
  apply card_le_card_of_injOn (fun p => a*p)
  · intro p hpu
    have lt := mem_range.mp (mem_filter.mp (hU hpu)).1
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left lt ha).trans_le hn),hu p hpu⟩
  · intro x _ y _ e
    exact Nat.eq_of_mul_eq_mul_left ha e

end
end Cloud186886

-- Quadratic
namespace Cloud186886

private theorem realSquare {x : ℝ} (hx : 0 ≤ x) : ∃ u : ℝ, 0 ≤ u ∧ u^2 = x := by
  let S := {a : ℝ | a^2 ≤ x}
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using hx
  have hb : BddAbove S := by
    refine ⟨x+1, ?_⟩
    intro a ha
    change a^2 ≤ x at ha
    linarith only [ha,sq_nonneg (a-1),hx]
  obtain ⟨u,hu⟩ := Real.exists_isLUB ⟨0,h0⟩ hb
  have hnn : 0 ≤ u := hu.1 h0
  have hp : 0 < 2*u+1 := by linarith
  refine ⟨u,hnn,?_⟩
  rcases lt_trichotomy (u^2) x with h | h | h
  · let d := min 1 ((x-u^2)/(2*u+1))
    have hd : 0 < d := lt_min zero_lt_one (div_pos (sub_pos.mpr h) hp)
    have hd1 : d ≤ 1 := min_le_left _ _
    have hdu : d*(2*u+1) ≤ x-u^2 := (le_div_iff₀ hp).mp (min_le_right _ _)
    have hs : (u+d)^2 ≤ x := by
      linarith only [hdu,mul_le_mul_of_nonneg_left hd1 hd.le]
    exact False.elim ((not_le_of_gt (lt_add_of_pos_right u hd)) (hu.1 hs))
  · exact h
  · let d := (u^2-x)/(2*u+1)
    have hd : 0 < d := div_pos (sub_pos.mpr h) hp
    have hdu : d*(2*u+1) = u^2-x := div_mul_cancel₀ _ hp.ne'
    have hdle : d ≤ u := by
      apply (div_le_iff₀ hp).mpr
      linarith only [sq_nonneg u,hnn,hx]
    have hbound : u-d ∈ upperBounds S := by
      intro a ha
      change a^2 ≤ x at ha
      have hs : a^2 ≤ (u-d)^2 := by linarith only [ha,hdu,hd,sq_nonneg d]
      by_cases hneg : a < 0
      · exact hneg.le.trans (sub_nonneg.mpr hdle)
      exact (sq_le_sq₀ (le_of_not_gt hneg) (sub_nonneg.mpr hdle)).mp hs
    exact False.elim ((not_le_of_gt (sub_lt_self u hd)) (hu.2 hbound))

/-- The two real components of a square root of x + iy. Choose the sign
of the second component algebraically, including when x + iy is real. -/
private theorem squareParts (x y : ℝ) :
    ∃ u v : ℝ, u^2 - v^2 = x ∧ 2*u*v = y := by
  obtain ⟨r,hr0,hr⟩ := realSquare (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hx : |x| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg x) hr0).mp
    rw [sq_abs,hr]
    exact le_add_of_nonneg_right (sq_nonneg y)
  obtain ⟨u,_,hu⟩ := realSquare (show 0 ≤ (r+x)/2 by linarith only [(abs_le.mp hx).1])
  obtain ⟨v,_,hv⟩ := realSquare (show 0 ≤ (r-x)/2 by linarith only [(abs_le.mp hx).2])
  have h : (2*u*v-y)*(2*u*v+y) = 0 := by
    calc
      _ = 4*u^2*v^2-y^2 := by ring
      _ = 0 := by rw [hu,hv]; linarith only [hr]
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨u,v,by linarith only [hu,hv],sub_eq_zero.mp h⟩
  · exact ⟨u,-v,by linarith only [hu,hv],by linarith only [h]⟩

theorem quad_root (z : ℂ) : ∃ t : ℂ, t^2+t=z := by
  obtain ⟨u,v,hu,hv⟩ := squareParts (z.re + 1/4) z.im
  refine ⟨⟨u-1/2,v⟩, ?_⟩
  rw [pow_two]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re]
    linarith only [hu]
  · simp only [Complex.add_im, Complex.mul_im]
    linarith only [hv]

end Cloud186886

-- MinRoot
namespace Cloud186886
open Complex

private def balancedSum (a b : ℂ) : Prop :=
  0 < normSq (a+b) ∧ normSq a ≤ 4*normSq (a+b) ∧ normSq b ≤ 4*normSq (a+b)

private lemma smallLeft (a b : ℂ) (hb : 0 < normSq b) (ha : 4*normSq a ≤ normSq b) :
    balancedSum a b := by
  have h : normSq b ≤ 2 * (normSq (a+b) + normSq a) := by
    have h1 := normSq_nonneg ((a+b)+a)
    rw [normSq_add (a+b) a] at h1
    have h2 := normSq_sub (a+b) a
    rw [add_sub_cancel_left] at h2
    linarith only [h1,h2]
  unfold balancedSum
  exact ⟨by linarith only [h,ha,hb],by linarith only [h,ha,hb],by linarith only [h,ha]⟩

private lemma shrinkTerm {z a b : ℂ} (hz : 16*normSq z < 1)
    (h : normSq a ≤ 4*normSq b) : 4*normSq (z*a) ≤ normSq b := by
  rw [normSq_mul]
  linarith only [h,mul_le_mul_of_nonneg_right hz.le (normSq_nonneg a)]

theorem min_root {z : ℂ} (B : ℕ → ℂ) (h0 : B 0 = 0) (h1 : B 1 = 1)
    (even : ∀ i, B (2*i) = z * B i) (odd : ∀ i, B (2*i+1) = B i + B (i+1))
    (n : ℕ) (hn : n % 2 = 1) (h : B n = 0) : 1 ≤ 16 * Complex.normSq z := by
  by_contra! hz
  have pair : ∀ i, balancedSum (B i) (B (i+1)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i = 0
      · subst i
        simp [balancedSum,h0,h1]
      obtain ⟨hpos,hleft,hright⟩ := ih (i/2) (by omega)
      by_cases he : i = 2*(i/2)
      · rw [he, even, odd]
        exact smallLeft _ _ hpos (shrinkTerm hz hleft)
      · have he' : i = 2*(i/2)+1 := by omega
        rw [he', odd, show 2*(i/2)+1+1 = 2*(i/2+1) by omega, even]
        obtain ⟨hp,ha,hb⟩ := smallLeft _ _ hpos (shrinkTerm hz hright)
        rw [add_comm (z * B (i/2+1))] at hp ha hb
        exact ⟨hp,hb,ha⟩
  have hh := (pair (n/2)).1
  rw [← odd, show 2*(n/2)+1=n by omega, h, map_zero] at hh
  exact lt_irrefl _ hh

end Cloud186886

-- Extract
namespace Cloud186886
open OMA.S_oeis_a186886 Polynomial

theorem B_zero : B 0 = 0 := by rw [B]
theorem B_one : B 1 = 1 := by rw [B]

theorem B_even (n : ℕ) : B (2*n) = X * B n := by
  cases n with
  | zero => simp [B_zero]
  | succ n =>
    rw [Nat.mul_succ, B, dif_pos (by omega : (2*n+2)%2 = 0)]
    rw [show (2*n+2)/2 = n+1 by omega]

theorem B_odd (n : ℕ) : B (2*n+1) = B n + B (n+1) := by
  cases n with
  | zero => simp [B_zero]
  | succ n =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, B,
      dif_neg (by omega : ¬ (2*n+1+2)%2 = 0)]
    rw [show (2*n+1+2)/2 = n+1 by omega]

theorem B_eval_even (x : ℤ) (n : ℕ) :
    (B (2*n)).eval x = x * (B n).eval x := by
  rw [B_even,eval_mul,eval_X]

theorem B_eval_odd (x : ℤ) (n : ℕ) :
    (B (2*n+1)).eval x = (B n).eval x + (B (n+1)).eval x := by
  rw [B_odd, eval_add]

private theorem binary_induction (P : ℕ → Prop) (h0 : P 0) (h1 : P 1)
    (he : ∀ n, P n → P (2*n)) (ho : ∀ n, P n → P (n+1) → P (2*n+1))
    (m : ℕ) : P m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 0
    · exact h.symm ▸ h0
    by_cases g : m = 1
    · exact g.symm ▸ h1
    obtain ⟨n,rfl | rfl⟩ := Nat.even_or_odd' m
    · exact he n (ih n (by omega))
    · exact ho n (ih n (by omega)) (ih (n+1) (by omega))

theorem B_eval_two (n : ℕ) : (B n).eval 2 = (n:ℤ) := by
  refine binary_induction (fun i => (B i).eval 2 = (i:ℤ)) ?_ ?_ ?_ ?_ n
  · simp [B_zero]
  · simp [B_one]
  · intro i hi
    simp [B_eval_even,hi]
  · intro i hi hj
    rw [B_eval_odd,hi,hj]
    omega

theorem B_eval_zero (n : ℕ) : (B n).eval 0 = ((n%2 : ℕ) : ℤ) := by
  refine binary_induction (fun i => (B i).eval 0 = ((i%2 : ℕ) : ℤ)) ?_ ?_ ?_ ?_ n
  · simp [B_zero]
  · simp [B_one]
  · intro i _
    rw [B_eval_even,zero_mul]
    omega
  · intro i hi hj
    rw [B_eval_odd,hi,hj]
    omega

theorem B_eval_one_pos (n : ℕ) (hn : 0 < n) : 0 < (B n).eval 1 := by
  have u : 0 ≤ (B n).eval 1 ∧ (0 < n → 0 < (B n).eval 1) := by
    refine binary_induction (fun i => 0 ≤ (B i).eval 1 ∧ (0 < i → 0 < (B i).eval 1))
      ?_ ?_ ?_ ?_ n
    · simp [B_zero]
    · simp [B_one]
    · intro i hi
      rw [B_eval_even,one_mul]
      exact ⟨hi.1,fun h => hi.2 (by omega)⟩
    · intro i hi hj
      rw [B_eval_odd]
      have := hj.2 (by omega)
      omega
  exact u.2 hn

theorem B_eval_neg_one (n : ℕ) :
    (B n).eval (-1) = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  refine binary_induction (fun i => (B i).eval (-1) =
    if i % 3 = 0 then 0 else if i % 3 = 1 then 1 else -1) ?_ ?_ ?_ ?_ n
  · simp [B_zero]
  · simp [B_one]
  · intro i hi
    rw [B_eval_even,hi,neg_one_mul]
    split_ifs <;> omega
  · intro i hi hj
    rw [B_eval_odd,hi,hj]
    split_ifs <;> omega

private theorem one_small {a p x y : ℕ} (ha : 0 < a) (hp : Nat.Prime p)
    (h : x*y = a*p) : x ≤ a ∨ y ≤ a := by
  have hdiv : p ∣ x*y := h.symm ▸ Nat.dvd_mul_left p a
  rcases hp.dvd_mul.mp hdiv with ⟨m,hm⟩ | ⟨m,hm⟩
  · right
    apply Nat.le_of_dvd ha
    refine ⟨m,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← h,hm]
    ring
  · left
    apply Nat.le_of_dvd ha
    refine ⟨m,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← h,hm]
    ring

private theorem normalize_factor {Q G H : Polynomial ℤ} {a : ℕ}
    (h0 : Q.eval 0 = 1) (h1 : Q.eval 1 ≠ 0) (hm : Q.eval (-1) ≠ 0)
    (hg : Q = G*H) (hnu : ¬ IsUnit G) (hs : (G.eval 2).natAbs ≤ a) :
    ∃ F : Polynomial ℤ, F ∣ Q ∧ 0 < F.natDegree ∧ F.eval 0 = 1 ∧
      F.eval 1 ≠ 0 ∧ F.eval (-1) ≠ 0 ∧ (F.eval 2).natAbs ≤ a := by
  rw [hg,eval_mul] at h0 h1 hm
  have unit : IsUnit (G.eval 0) := IsUnit.of_mul_eq_one _ h0
  have pos : 0 < G.natDegree := by
    by_contra! h
    apply hnu
    have e := eq_C_of_natDegree_eq_zero (show G.natDegree = 0 by omega)
    rw [coeff_zero_eq_eval_zero] at e
    exact Polynomial.isUnit_iff.mpr ⟨_,unit,e.symm⟩
  have hn1 : G.eval 1 ≠ 0 := left_ne_zero_of_mul h1
  have hnm : G.eval (-1) ≠ 0 := left_ne_zero_of_mul hm
  rcases Int.isUnit_iff.mp unit with u | u
  · exact ⟨G,⟨H,hg⟩,pos,u,hn1,hnm,hs⟩
  · refine ⟨-G,⟨-H,by rw [neg_mul_neg,hg]⟩,?_⟩
    simpa [eval_neg,u,hn1,hnm,pos] using hs

/-- One nonconstant factor has small evaluation at 2. Its constant
coefficient can be normalized to 1 and it avoids both real units. -/
theorem extract_factor (a p : ℕ) (ha : 0 < a) (hc : a.Coprime 6)
    (hp : p.Prime) (hpa : a < p) (hp3 : 3 < p) (hr : ¬Irreducible (B (a*p))) :
    ∃ F : Polynomial ℤ, F ∣ B (a*p) ∧ 0 < F.natDegree ∧ F.eval 0 = 1 ∧
      F.eval 1 ≠ 0 ∧ F.eval (-1) ≠ 0 ∧ (F.eval 2).natAbs ≤ a := by
  have hap : a < a*p := hpa.trans_le (Nat.le_mul_of_pos_left p ha)
  have h2 : (a*p).Coprime 2 := (hc.of_dvd_right (by decide : 2 ∣ 6)).mul_left
    (Nat.coprime_of_lt_prime (by decide) (by omega) hp)
  have h3 : (a*p).Coprime 3 := (hc.of_dvd_right (by decide : 3 ∣ 6)).mul_left
    (Nat.coprime_of_lt_prime (by decide) hp3 hp)
  have h0 : (B (a*p)).eval 0 = 1 := by
    obtain ⟨t,ht⟩ := Nat.coprime_two_right.mp h2
    rw [B_eval_zero]
    omega
  have h1 : (B (a*p)).eval 1 ≠ 0 := (B_eval_one_pos _ (by omega)).ne'
  have hm : (B (a*p)).eval (-1) ≠ 0 := by
    have h : ¬3 ∣ a*p := (Nat.prime_three.coprime_iff_not_dvd).mp h3.symm
    rw [B_eval_neg_one, if_neg (fun u => h (Nat.dvd_of_mod_eq_zero u))]
    split <;> decide
  have hn : ¬ IsUnit (B (a*p)) := by
    intro hu
    have h : IsUnit ((B (a*p)).eval 2) := hu.map (evalRingHom 2)
    rw [B_eval_two,Int.isUnit_iff_natAbs_eq,Int.natAbs_natCast] at h
    omega
  by_contra no
  apply hr
  refine ⟨hn,?_⟩
  intro G H he
  by_cases hg : IsUnit G
  · exact Or.inl hg
  by_cases hh : IsUnit H
  · exact Or.inr hh
  have eval : (G.eval 2).natAbs * (H.eval 2).natAbs = a*p := by
    rw [← Int.natAbs_mul, ← eval_mul, ← he,B_eval_two,Int.natAbs_natCast]
  exfalso
  apply no
  rcases one_small ha hp eval with h | h
  · exact normalize_factor h0 h1 hm he hg h
  · exact normalize_factor h0 h1 hm (he.trans (mul_comm _ _)) hh h

end Cloud186886

-- Law
namespace Cloud186886
open Complex Polynomial
noncomputable section

def evC (z : ℂ) := eval₂RingHom (Int.castRingHom ℂ) z

def RootsLaw : Prop := ∀ F : Polynomial ℤ, F.eval 0 = 1 →
  ∃ (c : ℝ) (r : Fin F.natDegree → ℂ), 1 ≤ c ∧ (∀ i, evC (r i) F = 0) ∧
    ∀ j : ℤ, ((F.eval j : ℤ) : ℝ)^2 = c * ∏ i, normSq ((j : ℂ) - r i)

end
end Cloud186886

-- FactorLaw
namespace Cloud186886
open Complex Polynomial

private theorem complex_diff_dvd (z : ℂ) (p : Polynomial ℂ) :
    X - C z ∣ p - C (p.eval z) := by
  induction p using Polynomial.induction_on with
  | C b => simp
  | add p q hp hq =>
    rw [eval_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, eval_mul, eval_X, map_mul]
    let p : Polynomial ℂ := C b * X ^ n
    rw [← sub_add_sub_cancel (p * X) (C (eval z p) * X) (C (eval z p) * C z),
      ← sub_mul, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

private theorem factor_norm
    (fta : ∀ p : Polynomial ℂ, 0 < p.natDegree → ∃ z, p.eval z = 0)
    (n : ℕ) (p : Polynomial ℂ) (hp : p ≠ 0) (hd : p.natDegree = n) :
    ∃ r : Fin n → ℂ, (∀ i, p.eval (r i) = 0) ∧
      ∀ x : ℂ, normSq (p.eval x) =
        normSq p.leadingCoeff * ∏ i, normSq (x - r i) := by
  induction n generalizing p with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro x
    rw [eq_C_of_natDegree_eq_zero hd]
    simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := fta p (by omega)
    have dv := complex_diff_dvd z p
    rw [hz,C_0,sub_zero] at dv
    obtain ⟨q,rfl⟩ := dv
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    rw [natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hd
    obtain ⟨r,hr,he⟩ := ih q hq (by omega)
    refine ⟨Fin.cons z r, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hz
      | succ i => simp only [Fin.cons_succ,eval_mul,hr,mul_zero]
    · intro x
      rw [eval_mul,eval_sub,eval_X,eval_C,normSq_mul,he,leadingCoeff_mul,
        leadingCoeff_X_sub_C,one_mul,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact mul_left_comm _ _ _

/-- The root-product identity needed for the factor bound uses only the
existence of one complex root for each nonconstant complex polynomial. -/
theorem rootsLaw_of_fta
    (fta : ∀ p : Polynomial ℂ, 0 < p.natDegree → ∃ z, p.eval z = 0) :
    RootsLaw := by
  intro F hF
  have hn : F ≠ 0 := by
    intro h
    rw [h,eval_zero] at hF
    exact zero_ne_one hF
  let f := Int.castRingHom ℂ
  have hi : Function.Injective f := Int.cast_injective
  obtain ⟨r,hr,he⟩ := factor_norm fta F.natDegree (F.map f)
    ((Polynomial.map_ne_zero_iff hi).mpr hn) (natDegree_map_eq_of_injective hi F)
  refine ⟨normSq (F.map f).leadingCoeff, r, ?_, ?_, ?_⟩
  · rw [leadingCoeff_map_of_injective hi]
    change 1 ≤ normSq (F.leadingCoeff : ℂ)
    rw [normSq_intCast, ← Int.cast_mul, ← Int.cast_one, Int.cast_le]
    have hs := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hn)
    rw [sq] at hs
    omega
  · intro i
    have h := hr i
    rw [eval_map] at h
    exact h
  · intro j
    have h := he (f j)
    rw [eval_map,eval₂_at_apply] at h
    refine Eq.trans ?_ h
    change ((F.eval j : ℤ) : ℝ)^2 = normSq ((F.eval j : ℤ) : ℂ)
    rw [normSq_intCast,sq]

/-- Interface matching Complex.exists_root in Mathlib.Analysis.Complex.Polynomial.Basic. -/
theorem rootsLaw_of_exists_root
    (exists_root : ∀ {f : Polynomial ℂ}, 0 < f.degree → ∃ z : ℂ, IsRoot f z) :
    RootsLaw :=
  rootsLaw_of_fta fun _ h => exists_root (natDegree_pos_iff_degree_pos.mp h)

end Cloud186886

-- Gap
namespace Cloud186886
open Finset Complex

/-- Work exclusively with squared moduli. -/
theorem sq_gap (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (small : 1 ≤ 16*x) (tri : y ≤ 2+2*x)
    (par : 2*y = x+w-2) (lem : y ≤ w^2) :
    100*y^4 ≤ 81*x*w^6 := by
  by_cases b : 100*y ≤ 81*x
  · have q := mul_le_mul b (pow_le_pow_left₀ hy lem 3) (pow_nonneg hy 3)
      (show 0 ≤ 81*x by linarith)
    linarith only [q]
  · have p : 6*y ≤ w^2 := by
      linarith only [b,par,sq_nonneg (w-4),hy]
    have q := mul_le_mul (show 100*y ≤ 3400*x by linarith)
      (pow_le_pow_left₀ (by linarith : 0 ≤ 6*y) p 3)
      (pow_nonneg (by linarith : 0 ≤ 6*y) 3) (show 0 ≤ 3400*x by linarith)
    linarith only [q, mul_nonneg hx (pow_nonneg (sq_nonneg w) 3)]

theorem complex_gap (z : ℂ) (small : 1 ≤ 16 * normSq z)
    (lem : normSq (1-z) ≤ normSq (2-z)^2) :
    100*normSq (1-z)^4 ≤ 81*normSq z*normSq (2-z)^6 := by
  refine sq_gap _ _ _ (normSq_nonneg _) (normSq_nonneg _) small ?_ ?_ lem
  · simp only [normSq_apply,sub_re,sub_im,one_re,one_im]
    linarith only [sq_nonneg (z.re+1),sq_nonneg z.im]
  · norm_num [normSq_apply]
    ring

theorem degree_sq (n : ℕ) (r : Fin n → ℂ) (a N : ℝ) (ha : 1 ≤ a)
    (small : ∀ i, 1 ≤ 16*normSq (r i))
    (lem : ∀ i, normSq (1-r i) ≤ normSq (2-r i)^2)
    (h0 : a * (∏ i, normSq (r i)) = 1)
    (h1 : 1 ≤ a * (∏ i, normSq (1-r i)))
    (h2 : a * (∏ i, normSq (2-r i)) ≤ N^2) :
    (100 : ℝ)^n ≤ 81^n * N^12 := by
  let x := fun i => normSq (r i)
  let y := fun i => normSq (1-r i)
  let w := fun i => normSq (2-r i)
  have hprod := prod_le_prod (s := univ)
    (fun i _ => mul_nonneg (show (0 : ℝ) ≤ 100 by norm_num) (pow_nonneg (normSq_nonneg (1-r i)) 4))
    (fun i _ => complex_gap _ (small i) (lem i))
  simp only [prod_mul_distrib, prod_const, prod_pow,card_univ,Fintype.card_fin] at hprod
  have hw := prod_nonneg (s := univ) (fun i _ => normSq_nonneg (2-r i))
  have h3 := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ha) hw) h2 6
  have h4 := pow_le_pow_left₀ zero_le_one h1 4
  have ha3 : 1 ≤ a^3 := by simpa using pow_le_pow_left₀ zero_le_one ha 3
  have q := mul_le_mul ha3 h4 (show (0:ℝ) ≤ 1^4 by simp)
    (pow_nonneg (zero_le_one.trans ha) 3)
  calc
    (100:ℝ)^n ≤ 100^n * (a^3 * (a * ∏ i, y i)^4) := by
      simpa [y] using mul_le_mul_of_nonneg_left q
        (pow_nonneg (show (0:ℝ) ≤ 100 by norm_num) n)
    _ = a^7 * (100^n * (∏ i, y i)^4) := by ring
    _ ≤ a^7 * (81^n * (∏ i, x i) * (∏ i, w i)^6) :=
      mul_le_mul_of_nonneg_left hprod (pow_nonneg (zero_le_one.trans ha) _)
    _ = 81^n * (a * ∏ i, x i) * (a * ∏ i, w i)^6 := by ring
    _ ≤ 81^n * N^12 := by
      unfold x
      rw [h0,mul_one,show N^12 = (N^2)^6 by ring]
      exact mul_le_mul_of_nonneg_left h3 (pow_nonneg (by norm_num) _)

end Cloud186886

-- Interp
namespace Cloud186886

open Polynomial

private theorem diff_dvd (a : ℤ) (p : Polynomial ℤ) :
    X - C a ∣ p - C (p.eval a) := by
  induction p using Polynomial.induction_on with
  | C b => simp
  | add p q hp hq =>
    rw [eval_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, eval_mul, eval_X, map_mul]
    let p : Polynomial ℤ := C b * X ^ n
    rw [← sub_add_sub_cancel (p * X) (C (eval a p) * X) (C (eval a p) * C a),
      ← sub_mul, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

private theorem zero_by_samples (D : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ D)
    (h : ∀ i : ℕ, i ≤ D → p.eval (i : ℤ) = 0) : p = 0 := by
  induction D generalizing p with
  | zero =>
    have e := h 0 (le_refl _)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp), eval_C] at e
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp), e, C_0]
  | succ D ih =>
    have hd := diff_dvd ((D+1 : ℕ) : ℤ) p
    rw [h _ (le_refl _), C_0, sub_zero] at hd
    obtain ⟨q, rfl⟩ := hd
    by_cases hq : q = 0
    · rw [hq, mul_zero]
    rw [natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hp
    have e : q = 0 := by
      apply ih _ (by omega)
      intro i hi
      have hv := h i (by omega)
      rw [eval_mul, eval_sub, eval_X, eval_C] at hv
      exact (mul_eq_zero.mp hv).resolve_left (by omega)
    rw [e, mul_zero]

theorem finite_box (D M : ℕ) :
    Set.Finite {F : Polynomial ℤ |
      F.natDegree ≤ D ∧ ∀ j : ℕ, j ≤ D → (F.eval (j : ℤ)).natAbs ≤ M} := by
  let S := {F : Polynomial ℤ |
    F.natDegree ≤ D ∧ ∀ j : ℕ, j ≤ D → (F.eval (j : ℤ)).natAbs ≤ M}
  let box : S → Fin (D+1) → Fin (2*M+1) := fun F i =>
    ⟨(F.val.eval (i.val : ℤ) + (M : ℤ)).toNat, by
      have h := F.property.2 i.val (Nat.le_of_lt_succ i.isLt)
      omega⟩
  refine Finite.of_injective box ?_
  intro F G h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply zero_by_samples D _ (le_trans (natDegree_sub_le _ _) (max_le F.property.1 G.property.1))
  intro j hj
  rw [eval_sub, sub_eq_zero]
  let i : Fin (D+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hF := F.property.2 i.val (Nat.le_of_lt_succ i.isLt)
  have hG := G.property.2 i.val (Nat.le_of_lt_succ i.isLt)
  have hval := congrArg Fin.val (congrFun h i)
  dsimp only [box, i] at hval hF hG
  omega

end Cloud186886

-- Box
namespace Cloud186886

theorem eval_bound (n D : ℕ) (hn : n ≤ D) (c : ℝ) (hc : 1 ≤ c) (r : Fin n → ℂ)
    (h0 : c * ∏ i, Complex.normSq (r i) = 1)
    (small : ∀ i, 1 ≤ 16 * Complex.normSq (r i)) (j : ℕ) (hj : j ≤ D) (v : ℤ)
    (hv : (v : ℝ)^2 = c * ∏ i, Complex.normSq ((j : ℂ) - r i)) :
    v.natAbs ≤ (32*D^2+2)^D := by
  have hfac (i : Fin n) : Complex.normSq ((j : ℂ) - r i) ≤
      (32 * (D : ℝ)^2 + 2) * Complex.normSq (r i) := by
    have hsq : (j : ℝ)^2 ≤ (D : ℝ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left hj 2
    have hm := mul_le_mul_of_nonneg_left (small i) (sq_nonneg (D : ℝ))
    calc
      _ ≤ 2 * (j : ℝ)^2 + 2 * Complex.normSq (r i) := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
          Complex.natCast_im, Complex.normSq_apply]
        nlinarith only [sq_nonneg ((j : ℝ) + (r i).re), sq_nonneg (r i).im]
      _ ≤ _ := by linarith only [hsq, hm]
  have hsq : (v : ℝ)^2 ≤ (32 * (D : ℝ)^2 + 2)^D := by
    rw [hv]
    calc
      _ ≤ c * ∏ i, ((32 * (D : ℝ)^2 + 2) * Complex.normSq (r i)) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun _ _ => Complex.normSq_nonneg _) (fun i _ => hfac i))
          (le_trans zero_le_one hc)
      _ = (32 * (D : ℝ)^2 + 2)^n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_left_comm, h0, mul_one]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [sq_nonneg (D : ℝ)]) hn
  have hi : v^2 ≤ ((32*D^2+2 : ℕ) : ℤ)^D := by exact_mod_cast hsq
  rw [sq, ← Int.natAbs_mul_self, ← Int.natCast_pow] at hi
  exact le_trans (Nat.le_mul_self _) (Int.ofNat_le.mp hi)

end Cloud186886

-- Rare
namespace Cloud186886
open Complex Polynomial Finset OMA.S_oeis_a186886
noncomputable section

def seqC (z : ℂ) (n : ℕ) := evC z (B n)

lemma seq_zero (z : ℂ) : seqC z 0 = 0 := by rw [seqC,B_zero,map_zero]
lemma seq_one (z : ℂ) : seqC z 1 = 1 := by rw [seqC,B_one,map_one]
lemma seq_even (z : ℂ) (n : ℕ) : seqC z (2*n) = z*seqC z n := by
  rw [seqC,B_even,map_mul,seqC]
  exact congrArg (· * evC z (B n)) (eval₂_X (Int.castRingHom ℂ) z)
lemma seq_odd (z : ℂ) (n : ℕ) : seqC z (2*n+1) = seqC z n + seqC z (n+1) := by
  rw [seqC,B_odd,map_add,seqC,seqC]

lemma hits {z : ℂ} {F : ℤ[X]} (h : evC z F = 0) {n : ℕ} (hd : F ∣ B n) :
    seqC z n = 0 := by
  obtain ⟨G,hg⟩ := hd
  rw [seqC,hg,map_mul,h,zero_mul]

lemma avoid_int {z : ℂ} {F : ℤ[X]} (h : evC z F = 0) (j : ℤ) (hj : F.eval j ≠ 0) :
    z ≠ (j : ℂ) := by
  rintro rfl
  have eq : evC (j : ℂ) F = ((F.eval j : ℤ) : ℂ) := eval₂_at_apply (Int.castRingHom ℂ) j
  exact hj (Int.cast_eq_zero.mp (eq.symm.trans h))

lemma pick_root (law : RootsLaw) (F : ℤ[X]) (hn : 0 < F.natDegree) (h0 : F.eval 0 = 1) :
    ∃ z, evC z F = 0 ∧ normSq z ≤ 1 := by
  obtain ⟨c,r,hc,hr,he⟩ := law F h0
  have eq : c * ∏ i, normSq (r i) = 1 := by simpa [h0] using (he 0).symm
  by_contra! h
  have lg : 1 < ∏ i, normSq (r i) := by
    simpa using prod_lt_prod_of_nonempty (f := fun _ => (1:ℝ))
      (g := fun i => normSq (r i)) (fun _ _ => zero_lt_one) (fun i _ => h _ (hr i))
      (show (univ : Finset (Fin F.natDegree)).Nonempty from ⟨⟨0,hn⟩,mem_univ _⟩)
  exact lg.not_ge (eq ▸ le_mul_of_one_le_left (zero_le_one.trans lg.le) hc :
    (∏ i, normSq (r i)) ≤ 1)

theorem rare (law : RootsLaw) (F : ℤ[X]) (hn : 0 < F.natDegree) (h0 : F.eval 0 = 1)
    (hp : F.eval 1 ≠ 0) (hm : F.eval (-1) ≠ 0) (a : ℕ) (ha : 0 < a) (d : ℕ) :
    ∃ m : ℕ, ∀ T ≥ m,
    let P := (range T).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)
    ∀ U : Finset ℕ, U ⊆ P → (∀ p ∈ U, F ∣ B (a*p)) → d * U.card ≤ P.card := by
  obtain ⟨z,hz,hs⟩ := pick_root law F hn h0
  obtain ⟨m,h⟩ := sparse (z := z) (by simpa using avoid_int hz 0 (by simp [h0])) hs
    (by simpa using avoid_int hz 1 hp) (by simpa using avoid_int hz (-1) hm) (quad_root z)
    (seqC z) (seq_zero z) (seq_one z) (seq_even z) (seq_odd z) a ha d
  exact ⟨m,fun T hT U hu hd => h T hT U hu (fun p hpu => hits hz (hd p hpu))⟩

end
end Cloud186886

-- FiniteList
namespace Cloud186886
open Complex Polynomial Finset OMA.S_oeis_a186886
noncomputable section

def RegionInput : Prop := ∀ n : ℕ, n % 2 = 1 → ∀ z : ℂ, seqC z n = 0 →
  normSq (1-z) ≤ normSq (2-z)^2

lemma degree_cap (a : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, (100:ℝ)^n ≤ 81^n * (a:ℝ)^12 → n ≤ D := by
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt ((a:ℝ)^12) (by norm_num : (1:ℝ) < 100/81)
  refine ⟨D,fun n hn => ?_⟩
  by_contra! h
  have H := hD.trans (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 100/81) h)
  rw [div_pow,lt_div_iff₀ (by exact pow_pos (by norm_num) _),mul_comm] at H
  exact hn.not_gt H

theorem finite_list (law : RootsLaw) (reg : RegionInput)
    (a : ℕ) (ha : 0 < a) (hc : a.Coprime 6) :
    ∃ L : Finset (Polynomial ℤ),
    (∀ F ∈ L, 0 < F.natDegree ∧ F.eval 0 = 1 ∧ F.eval 1 ≠ 0 ∧ F.eval (-1) ≠ 0) ∧
    ∀ p : ℕ, p.Prime → a < p → 3 < p →
      ¬ Irreducible (B (a*p)) → ∃ F ∈ L, F ∣ B (a*p) := by
  classical
  obtain ⟨D,hD⟩ := degree_cap a
  let S := (finite_box D ((32*D^2+2)^D)).toFinset
  let good := fun F : ℤ[X] => 0 < F.natDegree ∧ F.eval 0 = 1 ∧ F.eval 1 ≠ 0 ∧ F.eval (-1) ≠ 0
  refine ⟨S.filter good, fun _ h => (mem_filter.mp h).2,?_⟩
  intro p hp hpa hp3 hr
  obtain ⟨F,hd,hn,h0,h1,hm,h2⟩ := extract_factor a p ha hc hp hpa hp3 hr
  refine ⟨F,mem_filter.mpr ⟨?_,hn,h0,h1,hm⟩,hd⟩
  unfold S
  rw [Set.Finite.mem_toFinset]
  have hap : (a*p)%2 = 1 := by
    have he : (a*p).Coprime 2 := (hc.of_dvd_right (by decide : 2 ∣ 6)).mul_left
      (Nat.coprime_of_lt_prime (by decide) (by omega) hp)
    obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp he
    omega
  obtain ⟨c,r,hc',hr',he⟩ := law F h0
  have small (i) := min_root _ (seq_zero (r i)) (seq_one _) (seq_even _) (seq_odd _)
    (a*p) hap (hits (hr' i) hd)
  have lem (i) := reg (a*p) hap _ (hits (hr' i) hd)
  have eq : c * ∏ i, normSq (r i) = 1 := by simpa [h0] using (he 0).symm
  have pos : 1 ≤ c * ∏ i, normSq (1-r i) := by
    have t : (1:ℤ) ≤ (F.eval 1)^2 := by
      have ht : 0 < (F.eval 1)^2 := sq_pos_of_ne_zero h1
      omega
    have t' : (1:ℝ) ≤ ((F.eval 1 : ℤ):ℝ)^2 := by exact_mod_cast t
    simpa using t'.trans_eq (he 1)
  have cap : c * ∏ i, normSq (2-r i) ≤ (a:ℝ)^2 := by
    have h : -(a:ℤ) ≤ F.eval 2 ∧ F.eval 2 ≤ (a:ℤ) := by omega
    have t : (F.eval 2)^2 ≤ (a:ℤ)^2 := by
      nlinarith only [h.1,h.2]
    have t' : ((F.eval 2 : ℤ):ℝ)^2 ≤ (a:ℝ)^2 := by exact_mod_cast t
    simpa using (he 2).symm.trans_le t'
  have dn := hD _ (degree_sq _ r c a hc' small lem eq pos cap)
  refine ⟨dn, fun j hj => eval_bound _ D dn c hc' r eq small j hj _ ?_⟩
  simpa using he (j:ℤ)

end
end Cloud186886

-- Union
-- For a fixed multiplier a, one prime cofactor supplies the last distinct prime.
-- Reducibility forces a factor from a finite list, whereas each fixed factor is rare.
namespace Cloud186886.Assemble
open Finset Polynomial OMA.S_oeis_a186886

/-- Finite obstruction list. Evaluate factors at 2, where the values multiply
to a*p. The factor missing p has bounded degree by root separation. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → a.Coprime 6 → ∃ L : Finset (Polynomial ℤ),
    (∀ F ∈ L, 0 < F.natDegree ∧ F.eval 0 = 1 ∧ F.eval 1 ≠ 0 ∧ F.eval (-1) ≠ 0) ∧
    ∀ p : ℕ, p.Prime → a < p → 3 < p →
      ¬ Irreducible (B (a*p)) → ∃ F ∈ L, F ∣ B (a*p)

/-- Zero relative density among primes, for each fixed possible divisor.
Use the projective Stern action on a root and a collision-energy estimate. -/
def H2 : Prop :=
  ∀ F : Polynomial ℤ, 0 < F.natDegree → F.eval 0 = 1 → F.eval 1 ≠ 0 → F.eval (-1) ≠ 0 →
  ∀ a : ℕ, 0 < a → ∀ d : ℕ, ∃ m : ℕ, ∀ t : ℕ, m ≤ t →
    let P := (range t).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)
    ∀ U : Finset ℕ, U ⊆ P → (∀ p ∈ U, F ∣ B (a*p)) → d * U.card ≤ P.card

lemma append_prime (a p : ℕ) (ha : 0 < a) (hp : p.Prime) (h : a < p) :
    (a*p).primeFactors.card = a.primeFactors.card + 1 := by
  have hn : p ∉ a.primeFactors := fun u =>
    (Nat.not_le_of_gt h) (Nat.le_of_dvd ha (Nat.mem_primeFactors.mp u).2.1)
  rw [Nat.primeFactors_mul ha.ne' hp.ne_zero, hp.primeFactors, union_comm,
    singleton_union, card_insert_of_notMem hn]

lemma multiplier (n : ℕ) : ∃ a : ℕ, 0 < a ∧ a.Coprime 6 ∧ a.primeFactors.card = n := by
  induction n with
  | zero => exact ⟨1, by decide, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,hc,ht⟩ := ih
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (a+7)
    refine ⟨a*p, Nat.mul_pos ha pr.pos, ?_, ?_⟩
    · exact hc.mul_left (Nat.coprime_of_lt_prime (by decide) (by omega) pr)
    · rw [append_prime a p ha pr (by omega), ht]

theorem main : H1 → H2 → OMA.R_oeis_a186886_R1.H1 := by
  classical
  intro fin rare n hn
  obtain ⟨a,ha,hc,ht⟩ := multiplier (n-1)
  obtain ⟨L,hL,hit⟩ := fin a ha hc
  let d := L.card + 1
  let P := fun t => (range t).filter (fun p => Nat.Prime p ∧ a < p ∧ 3 < p)
  let U := fun t (F : Polynomial ℤ) => (P t).filter (fun p => F ∣ B (a*p))
  have bound : ∀ F ∈ L, ∃ m : ℕ, ∀ t ≥ m, d * (U t F).card ≤ (P t).card := by
    intro F h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hL F h
    obtain ⟨m,hm⟩ := rare F h₁ h₂ h₃ h₄ a ha d
    exact ⟨m,fun t hmt => hm t hmt (U t F) (filter_subset _ _)
      (fun _ hu => (mem_filter.mp hu).2)⟩
  choose! m hm using bound
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (a + 4 + ∑ F ∈ L, m F)
  let t := q+1
  have pos : 0 < (P t).card := card_pos.mpr ⟨q, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _), pr, by omega, by omega⟩⟩
  have total : d * (L.biUnion (U t)).card ≤ L.card * (P t).card := by
    calc
      _ ≤ d * (∑ F ∈ L, (U t F).card) := Nat.mul_le_mul_left d card_biUnion_le
      _ = ∑ F ∈ L, d * (U t F).card := mul_sum _ _ _
      _ ≤ ∑ _F ∈ L, (P t).card := by
        apply sum_le_sum
        intro F hF
        have h : m F ≤ ∑ G ∈ L, m G := single_le_sum (fun _ _ => Nat.zero_le _) hF
        exact hm F hF t (by unfold t; omega)
      _ = _ := by simp
  by_contra bad
  have cover : P t ⊆ L.biUnion (U t) := by
    intro p hp
    obtain ⟨_,hpr,hl,h3⟩ := mem_filter.mp hp
    have red : ¬ Irreducible (B (a*p)) := by
      intro ir
      apply bad
      refine ⟨a*p, ?_, ir⟩
      rw [append_prime a p ha hpr hl, ht]
      omega
    obtain ⟨F,hF,hdiv⟩ := hit p hpr hl h3 red
    exact mem_biUnion.mpr ⟨F,hF,mem_filter.mpr ⟨hp,hdiv⟩⟩
  have bad' := (Nat.mul_le_mul_left d (card_le_card cover)).trans total
  unfold d at bad'
  rw [Nat.add_mul,one_mul] at bad'
  omega

end Cloud186886.Assemble

-- Close
namespace Cloud186886
open Polynomial

theorem existence
    (exists_root : ∀ {f : Polynomial ℂ}, 0 < f.degree → ∃ z : ℂ, IsRoot f z)
    (reg : RegionInput) : OMA.R_oeis_a186886_R1.H1 := by
  have law := rootsLaw_of_exists_root exists_root
  exact Cloud186886.Assemble.main (finite_list law reg) (rare law)

end Cloud186886

-- RegionCore
-- Adapted from the accepted OEIS A186891 proof, lines 274–397.
-- https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean#L274-L397
-- Changes: evaluate A186886's B via evC and use explicit squared-modulus
-- identities in the certificate proof, avoiding normed-space imports.
namespace OMA.Aux186891
open Polynomial OMA.S_oeis_a186886
noncomputable section

abbrev V := ℂ × ℂ
abbrev M := (ℂ × ℂ) × (ℂ × ℂ)
def good (u : V) : Prop := 16 * Complex.normSq u.1 < 9 * Complex.normSq u.2
def act (m : M) (u : V) : V :=
  (m.1.1*u.1+m.1.2*u.2,m.2.1*u.1+m.2.2*u.2)
def nxt (z s : ℂ) (v : V) : V :=
  (z*v.1+s*(2-z)*v.2, -s*z*v.1+(2+z)*v.2)
def appendM (z s : ℂ) (m : M) : M :=
  let row (r : V) := (z*(r.1-s*r.2),r.1*s*(2-z)+r.2*(2+z))
  (row m.1,row m.2)
lemma act_append (z s : ℂ) (m : M) (u : V) :
    act (appendM z s m) u = act m (nxt z s u) := by
  apply Prod.ext <;> dsimp [act,appendM,nxt] <;> ring
def orbit (z : ℂ) : List Bool → V
  | [] => (z-1,z+1)
  | b::l => nxt z (if b then 1 else -1) (orbit z l)
def covers (z : ℂ) (m : M) : ℕ → Prop
  | 0 => ∀ u, good u → good (act m u)
  | n+1 => (∀ u, good u → good (act m u)) ∨
      (good (act m (z-1,z+1)) ∧ covers z (appendM z 1 m) n ∧ covers z (appendM z (-1) m) n)
lemma run_cover (z : ℂ) (m : M) (n : ℕ) (hc : covers z m n) (w : List Bool)
    (ih : ∀ u : List Bool, u.length ≤ w.length → good (orbit z u)) : good (act m (orbit z w)) := by
  induction n generalizing m w with
  | zero => exact hc _ (ih w le_rfl)
  | succ n hi =>
    rcases hc with h|⟨he,hp,hm⟩
    · exact h _ (ih w le_rfl)
    · cases w with
      | nil => exact he
      | cons b l =>
        cases b
        · rw [orbit,if_neg (by decide),← act_append]; apply hi _ hm
          intro u hu; exact ih _ (by simp; omega)
        · rw [orbit,if_pos rfl,← act_append]; apply hi _ hp
          intro u hu; exact ih _ (by simp; omega)

def eye : M := ((1,0),(0,1))
lemma act_eye (u : V) : act eye u = u := by simp [act,eye]
lemma runs (z : ℂ) (n : ℕ) (he : good (z-1,z+1))
    (hp : covers z (appendM z 1 eye) n) (hm : covers z (appendM z (-1) eye) n)
    (w : List Bool) : good (orbit z w) := by
  generalize hw : w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases w with
    | nil => exact he
    | cons b w =>
      have hh : ∀ u : List Bool, u.length ≤ w.length → good (orbit z u) := by
        intro u hu; exact ih u.length (by simp at hw; omega) u rfl
      cases b
      · simpa [orbit,act_append,act_eye] using run_cover z _ n hm w hh
      · simpa [orbit,act_append,act_eye] using run_cover z _ n hp w hh

noncomputable def ev (z : ℂ) (n : ℕ) := Cloud186886.evC z (B n)
noncomputable def pair (z : ℂ) (n : ℕ) : V := (ev z (n+1)-ev z n,ev z (n+1)+ev z n)
lemma exists_word (z : ℂ) (n : ℕ) (hn : 0<n) : ∃ w : List Bool, ∃ c : ℂ, c ≠ 0 ∧
    (orbit z w).1 = c*(pair z n).1 ∧ (orbit z w).2 = c*(pair z n).2 := by
  have he (j : ℕ) : ev z (2*j) = z*ev z j := by
    rw [ev,Cloud186886.B_even,map_mul,ev]
    exact congrArg (· * Cloud186886.evC z (B j)) (eval₂_X (Int.castRingHom ℂ) z)
  have ho (j : ℕ) : ev z (2*j+1) = ev z j + ev z (j+1) := by
    rw [ev,Cloud186886.B_odd,map_add,ev,ev]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      have hOne : ev z 1 = 1 := by rw [ev,Cloud186886.B_one,map_one]
      have hTwo : ev z (1+1) = z := by simpa [hOne] using he 1
      refine ⟨[],1,one_ne_zero,?_,?_⟩ <;> simp [orbit,pair,hOne,hTwo]
    let j := n / 2
    have hj : 0<j := by dsimp [j]; omega
    obtain ⟨w,c,hc,ha,hb⟩ := ih j (by dsimp [j]; omega) hj
    by_cases h : n = 2*j
    · rw [h]
      refine ⟨true::w,2*c,mul_ne_zero (by norm_num) hc,?_,?_⟩ <;>
        simp only [orbit,nxt,ite_true,ha,hb,pair,ho,he] <;> ring
    · have hn' : n = 2*j+1 := by dsimp [j] at *; omega
      rw [hn']
      refine ⟨false::w,2*c,mul_ne_zero (by norm_num) hc,?_,?_⟩ <;>
        simp only [orbit,nxt,Bool.false_eq_true,ite_false,ha,hb,pair,ho,
          show 2*j+1+1=2*(j+1) by omega,he] <;> ring

lemma exclude (z : ℂ) (n : ℕ) (hn : 0<n) (hr : ∀ w, good (orbit z w)) :
    ev z n ≠ 0 := by
  obtain ⟨w,c,_,ha,hb⟩ := exists_word z n hn
  intro h
  have hh := hr w
  simp only [good,ha,hb,pair,h,sub_zero,add_zero] at hh
  linarith [Complex.normSq_nonneg (c * ev z (n+1))]

def certVals (m : M) : ℝ × ℝ × ℝ × ℂ :=
  let C := 9*Complex.normSq m.2.2-16*Complex.normSq m.1.2
  let A := 9*Complex.normSq m.2.1-16*Complex.normSq m.1.1
  let B := 9*m.2.1*(star m.2.2)-16*m.1.1*(star m.1.2)
  (C,A,16*C+9*A,B)
def certOK (m : M) : Prop :=
  let (C,A,L,B) := certVals m
  0<C ∧ 0<16*C-9*A ∧ 0<L ∧ 576*Complex.normSq B < L^2

private lemma normWitness (z : ℂ) : ∃ r : ℝ, 0 ≤ r ∧ Complex.normSq z = r^2 := by
  obtain ⟨t,ht⟩ := Cloud186886.quad_root (z-1/4)
  have h : (t+1/2)^2 = z := by
    calc
      _ = t^2+t+1/4 := by ring
      _ = z := by rw [ht,sub_add_cancel]
  exact ⟨_, Complex.normSq_nonneg (t+1/2), by rw [← h,map_pow]⟩

private lemma reBound (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hs : Complex.normSq z = r^2) :
    -r ≤ z.re := by
  apply (abs_le.mp (show |z.re| ≤ r from ?_)).1
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs,← hs,Complex.normSq_apply,pow_two]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma matrix_good (m : M) (h : certOK m) : ∀ u, good u → good (act m u) := by
  intro u hu
  let C := (certVals m).1
  let A := (certVals m).2.1
  let L := (certVals m).2.2.1
  let B := (certVals m).2.2.2
  obtain ⟨hc,ha,hl,hs⟩ : 0<C ∧ 0<16*C-9*A ∧ 0<L ∧ 576*Complex.normSq B < L^2 := h
  have hL : L = 16*C+9*A := rfl
  obtain ⟨d,hd,ed⟩ := normWitness B
  obtain ⟨x,hx,ex⟩ := normWitness u.1
  obtain ⟨y,hy,ey⟩ := normWitness u.2
  rw [ed] at hs
  have hB : 24*d < L := by
    apply (sq_lt_sq₀ (by linarith only [hd]) hl.le).mp
    linarith only [hs]
  have hxy : 4*x < 3*y := by
    unfold good at hu
    rw [ex,ey] at hu
    apply (sq_lt_sq₀ (by linarith only [hx]) (by linarith only [hy])).mp
    linarith only [hu]
  have hv : 0 < y := by linarith only [hxy,hx]
  have hh : 0 < 3*C*y - (9/4:ℝ)*A*x := by
    by_cases hA : A ≤ 0
    · linarith only [mul_nonpos_of_nonpos_of_nonneg hA hx,mul_pos hc hv]
    · linarith only [mul_pos (by linarith : 0<A) (by linarith : 0<3*y-4*x), mul_pos ha hv]
  have hquad : 0 < C*y^2+A*x^2-2*d*x*y := by
    rw [hL] at hB
    linarith only [mul_pos (by linarith : 0<3*y-4*x) hh,
      mul_nonneg (sub_nonneg.mpr hB.le) (mul_nonneg hx hy)]
  have hr := reBound (B*u.1*star u.2) (d*x*y) (mul_nonneg (mul_nonneg hd hx) hy) (by
    rw [Complex.star_def,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,ed,ex,ey,
      mul_pow,mul_pow])
  have he : 9*Complex.normSq (act m u).2-16*Complex.normSq (act m u).1 =
      C*Complex.normSq u.2+A*Complex.normSq u.1+2*(B*u.1*star u.2).re := by
    simp only [C,A,B,certVals,act,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im, Complex.star_def, Complex.conj_re,Complex.conj_im]
    norm_num; ring
  rw [ey,ex] at he
  unfold good
  linarith only [he,hquad,hr]

end
end OMA.Aux186891

-- RegionCalc
/- Adapted from the public A186891 certificate by the authors of
https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean#L399-L838
(lines 399–838). This is reused verification code, not a new certificate. -/
namespace OMA.Aux186891
def addL {α : Type} (a : α → α → α) : List α → List α → List α
  | [],y => y
  | x,[] => x
  | x::xs,y::ys => a x y :: addL a xs ys
def mulL {α : Type} (a m : α → α → α) (z : α) : List α → List α → List α
  | [],_ => []
  | x::xs,ys => addL a (ys.map (m x)) (z::mulL a m z xs ys)
def valL {α : Type} (f : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | x::xs => f x + t * valL f t xs
lemma val_addL {α : Type} (f : α → ℝ) (t : ℝ) (a : α → α → α)
    (ha : ∀ x y, f (a x y) = f x + f y) (x y : List α) :
    valL f t (addL a x y) = valL f t x + valL f t y := by
  induction x generalizing y with
  | nil => simp [addL,valL]
  | cons h x ih => cases y <;> simp [addL,valL,ha,ih]; ring
lemma val_smulL {α : Type} (f : α → ℝ) (t : ℝ) (m : α → α) (k : ℝ)
    (hm : ∀ x, f (m x) = k*f x) (l : List α) :
    valL f t (l.map m) = k * valL f t l := by
  induction l <;> simp_all [valL]; ring
lemma val_mulL {α : Type} (f : α → ℝ) (t : ℝ) (a m : α → α → α) (z : α)
    (ha : ∀ x y, f (a x y) = f x + f y) (hm : ∀ x y, f (m x y) = f x * f y)
    (hz : f z = 0) (x y : List α) :
    valL f t (mulL a m z x y) = valL f t x * valL f t y := by
  induction x with
  | nil => simp [mulL,valL]
  | cons h x ih =>
    rw [mulL,val_addL f t a ha,val_smulL f t _ (f h) (hm h)]
    simp only [valL,hz,zero_add,ih];ring

def hor {α : Type} (f : α → ℤ) (b : ℤ) : List α → ℤ
  | [] => 0
  | x :: xs => f x + b * hor f b xs

lemma hor_add {α : Type} (f : α → ℤ) (t : ℤ) (a : α → α → α)
    (ha : ∀ x y, f (a x y) = f x + f y) (x y : List α) :
    hor f t (addL a x y) = hor f t x + hor f t y := by
  induction x generalizing y with
  | nil => simp [addL,hor]
  | cons h x ih => cases y <;> simp [addL,hor,ha,ih]; ring

lemma hor_map {α : Type} (f : α → ℤ) (t : ℤ) (m : α → α) (k : ℤ)
    (hm : ∀ x, f (m x) = k * f x) (l : List α) :
    hor f t (l.map m) = k * hor f t l := by
  induction l <;> simp_all [hor]; ring

lemma hor_mul {α : Type} (f : α → ℤ) (t : ℤ) (a m : α → α → α) (z : α)
    (ha : ∀ x y, f (a x y) = f x + f y) (hm : ∀ x y, f (m x y) = f x * f y)
    (hz : f z = 0) (x y : List α) :
    hor f t (mulL a m z x y) = hor f t x * hor f t y := by
  induction x with
  | nil => simp [mulL,hor]
  | cons h x ih =>
    rw [mulL,hor_add f t a ha,hor_map f t _ (f h) (hm h)]
    simp only [hor,hz,zero_add,ih];ring

lemma hor_add_le {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0 ≤ t) (a : α → α → α)
    (ha : ∀ x y, f (a x y) ≤ f x + f y) (x y : List α) :
    hor f t (addL a x y) ≤ hor f t x + hor f t y := by
  induction x generalizing y with
  | nil => simp [addL,hor]
  | cons h x ih =>
    cases y with
    | nil => simp [addL,hor]
    | cons k y =>
      simp only [addL,hor]
      linarith [ha h k,mul_le_mul_of_nonneg_left (ih y) ht]

lemma hor_map_le {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0 ≤ t) (m : α → α) (k : ℤ)
    (hm : ∀ x, f (m x) ≤ k * f x) (l : List α) :
    hor f t (l.map m) ≤ k * hor f t l := by
  induction l with
  | nil => simp [hor]
  | cons x l ih => simp only [List.map_cons,hor]; nlinarith [hm x,mul_le_mul_of_nonneg_left ih ht]

lemma hor_mul_le {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0 ≤ t) (a m : α → α → α) (z : α)
    (ha : ∀ x y, f (a x y) ≤ f x + f y) (hm : ∀ x y, f (m x y) ≤ f x * f y)
    (hz : f z = 0) (x y : List α) :
    hor f t (mulL a m z x y) ≤ hor f t x * hor f t y := by
  induction x with
  | nil => simp [mulL,hor]
  | cons h x ih =>
    apply le_trans (hor_add_le f ht a ha _ _)
    have hh := hor_map_le f ht _ (f h) (hm h) y
    simp only [hor,hz,zero_add]
    nlinarith [mul_le_mul_of_nonneg_left ih ht]

abbrev Grid := List (List ℤ)
def rawAdd : Grid → Grid → Grid := addL (addL (·+·))
def rawMul : Grid → Grid → Grid := mulL (addL (·+·)) (mulL (·+·) (·*·) 0) []
def rawSc (k : ℤ) (p : Grid) := p.map (fun l => l.map (k*·))
def enc (b t : ℤ) (p : Grid) := hor (hor id t) b p
def mag (t : ℤ) (p : Grid) := hor (hor (fun i : ℤ => |i|) t) 1 p

lemma enc_add (b t : ℤ) (x y : Grid) : enc b t (rawAdd x y) = enc b t x + enc b t y :=
  hor_add _ _ _ (hor_add _ _ _ (fun _ _ => rfl)) _ _
lemma enc_mul (b t : ℤ) (x y : Grid) : enc b t (rawMul x y) = enc b t x * enc b t y :=
  hor_mul (hor id t) b _ _ [] (hor_add id t _ (fun _ _ => rfl))
    (hor_mul id t (·+·) (·*·) 0 (fun _ _ => rfl) (fun _ _ => rfl) rfl) rfl x y
lemma enc_sc (b t k : ℤ) (x : Grid) : enc b t (rawSc k x) = k * enc b t x :=
  hor_map (hor id t) b _ k (hor_map id t _ k (fun _ => rfl)) x
lemma mag_add {t : ℤ} (ht : 0≤t) (x y : Grid) : mag t (rawAdd x y) ≤ mag t x + mag t y :=
  hor_add_le _ (by decide : (0:ℤ)≤1) _ (hor_add_le _ ht _ abs_add_le) _ _
lemma mag_mul {t : ℤ} (ht : 0≤t) (x y : Grid) : mag t (rawMul x y) ≤ mag t x * mag t y :=
  hor_mul_le _ (by decide : (0:ℤ)≤1) _ _ _ (hor_add_le _ ht _ abs_add_le)
    (hor_mul_le _ ht _ _ _ abs_add_le (fun _ _ => le_of_eq (abs_mul ..)) (by simp)) rfl _ _
lemma mag_sc {t : ℤ} (ht : 0≤t) (k : ℤ) (x : Grid) : mag t (rawSc k x) ≤ |k| * mag t x :=
  hor_map_le _ (by decide : (0:ℤ)≤1) _ _ (hor_map_le _ ht _ _ (fun _ => le_of_eq (abs_mul ..))) _

lemma hor_nn {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0≤t) (hf : ∀ a, 0≤f a) (l : List α) :
    0 ≤ hor f t l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (hf a) (mul_nonneg ht ih)
lemma mag_nn {t : ℤ} (ht : 0≤t) (l : Grid) : 0 ≤ mag t l :=
  hor_nn _ (by decide) (hor_nn _ ht abs_nonneg) l

lemma term_le_hor {α : Type} (f : α → ℤ) (hf : ∀ a, 0≤f a) (l : List α) :
    ∀ a ∈ l, f a ≤ hor f 1 l := by
  induction l with
  | nil => simp
  | cons h l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp only [hor,one_mul];linarith [hor_nn f (by decide : (0:ℤ)≤1) hf l]
    · simp only [hor,one_mul];linarith [ih _ ha,hf h]
lemma abs_hor_le {b : ℤ} (hb : 0≤b) (r : List ℤ) :
    |hor id b r| ≤ hor (fun i : ℤ => |i|) b r := by
  induction r with
  | nil => simp [hor]
  | cons a r ih =>
    simp only [hor,id_eq]
    calc
      _ ≤ |a| + |b * hor id b r| := abs_add_le ..
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hb];gcongr

def radix : ℤ := 2^336
def block : ℤ := radix^36
lemma radix_pos : 0 < radix := by exact pow_pos (by decide : (0 : ℤ) < 2) _
lemma block_pos : 0 < block := by exact pow_pos radix_pos _
structure P where
  code : ℤ
  mass : ℤ
  weighted : ℤ
  origin : ℤ
  raw : Grid
  code_ok : code = enc block radix raw
  mass_ok : mag 1 raw ≤ mass
  weighted_ok : mag radix raw ≤ weighted
  origin_ok : origin = enc 0 0 raw

def makeP (g : Grid) : P := ⟨enc block radix g, mag 1 g, mag radix g, enc 0 0 g,
  g, rfl, le_rfl, le_rfl, rfl⟩
def pa (x y : P) : P := ⟨x.code+y.code,x.mass+y.mass,x.weighted+y.weighted,
  x.origin+y.origin,rawAdd x.raw y.raw,by rw [x.code_ok,y.code_ok,enc_add],
  (mag_add (by decide) ..).trans (add_le_add x.mass_ok y.mass_ok),
  (mag_add radix_pos.le ..).trans (add_le_add x.weighted_ok y.weighted_ok),
  by rw [x.origin_ok,y.origin_ok,enc_add]⟩
def pm (x y : P) : P := ⟨x.code*y.code,x.mass*y.mass,x.weighted*y.weighted,
  x.origin*y.origin,rawMul x.raw y.raw,by rw [x.code_ok,y.code_ok,enc_mul],
  (mag_mul (by decide) ..).trans (mul_le_mul x.mass_ok y.mass_ok (mag_nn (by decide) _) ((mag_nn (by decide) _).trans x.mass_ok)),
  (mag_mul radix_pos.le ..).trans (mul_le_mul x.weighted_ok y.weighted_ok
    (mag_nn radix_pos.le _) ((mag_nn radix_pos.le _).trans x.weighted_ok)),
  by rw [x.origin_ok,y.origin_ok,enc_mul]⟩
def ps (k : ℤ) (x : P) : P := ⟨k*x.code,|k| * x.mass,|k| * x.weighted,k*x.origin,
  rawSc k x.raw,by rw [x.code_ok,enc_sc],
  (mag_sc (by decide) ..).trans (mul_le_mul_of_nonneg_left x.mass_ok (abs_nonneg k)),
  (mag_sc radix_pos.le ..).trans (mul_le_mul_of_nonneg_left x.weighted_ok (abs_nonneg k)),
  by rw [x.origin_ok,enc_sc]⟩
def pd (a b : P) := pa a (ps (-1) b)
def maskBits : ℕ → ℕ
  | 0 => 2^335
  | n+1 => maskBits n ||| (maskBits n <<< (2^n*336))
def clearBits (n : ℕ) : Prop := ∀ j : ℕ, n.testBit (j*336+335)=false

lemma mask_hits (n j : ℕ) (hj : j<2^n) : (maskBits n).testBit (j*336+335)=true := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    subst j; rw [maskBits,Nat.testBit_two_pow]; decide
  | succ n ih =>
    rw [maskBits,Nat.testBit_or]
    by_cases h : j<2^n
    · simp [ih _ h]
    · have eq : j*336+335-2^n*336 = (j-2^n)*336+335 := by omega
      have hlow : 2^n*336 ≤ j*336+335 := by omega
      have hj' : j-2^n<2^n := by rw [pow_succ] at hj; omega
      simp [Nat.testBit_shiftLeft,hlow,eq,ih _ hj']

private lemma bit_after {z n j : ℕ} (hz : z < 2 ^ n) (h : n ≤ j) : z.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) h))

lemma mask_clear (z : ℕ) (hz : z<2^(2048*336)) (hm : z &&& maskBits 11 = 0) : clearBits z := by
  intro j
  by_cases hj : j < 2^11
  · have h := congrArg (fun n : ℕ => n.testBit (j*336+335)) hm
    simpa [Nat.testBit_and,mask_hits 11 j hj] using h
  · have hj' : 2048 ≤ j := by exact Nat.le_of_not_gt hj
    exact bit_after hz (Nat.le_trans (Nat.mul_le_mul_right 336 hj') (Nat.le_add_right _ _))

lemma clear_mod (z n : ℕ) (h : clearBits z) : clearBits (z % 2^(n*336)) := by
  intro j; simp [Nat.testBit_mod_two_pow,h j]
lemma clear_div (z n : ℕ) (h : clearBits z) : clearBits (z / 2^(n*336)) := by
  intro j; rw [Nat.testBit_div_two_pow]
  convert h (j+n) using 2; omega
lemma clear_half (z n : ℕ) (h : clearBits z) : 2*(z % 2^((n+1)*336)) < 2^((n+1)*336) := by
  have e : (n+1)*336 = n*336+335+1 := by omega
  rw [e,pow_succ]
  have hp := Nat.two_pow_pos (n*336+335)
  by_contra! bad
  have bad' : 2^(n*336+335) ≤ z % (2^(n*336+335)*2) := by omega
  have upper := Nat.mod_lt z (show 0<2^(n*336+335)*2 by omega)
  rw [← pow_succ] at bad' upper
  have hit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt bad' upper
  simp [Nat.testBit_mod_two_pow,h n] at hit

def clearInt (z : ℤ) : Prop := ∃ n : ℕ, z = n ∧ clearBits n
lemma clear_extract (n : ℕ) (z : ℤ) (h : clearInt z) :
    let b : ℤ := 2^((n+1)*336)
    2*(z%b)<b ∧ clearInt (z%b) ∧ clearInt (z/b) := by
  obtain ⟨x,rfl,hx⟩ := h
  dsimp only
  have e : (2:ℤ)^((n+1)*336) = ((2^((n+1)*336) : ℕ) : ℤ) := by push_cast; rfl
  rw [e,← Int.natCast_emod,← Int.natCast_ediv]
  exact ⟨by exact_mod_cast clear_half x n hx,⟨_,rfl,clear_mod x (n+1) hx⟩,⟨_,rfl,clear_div x (n+1) hx⟩⟩

lemma signed_digits {α : Type} (f : α → ℤ) (b : ℤ) (hb : 0<b)
    (split : ∀ z, clearInt z → 2*(z%b)<b ∧ clearInt (z%b) ∧ clearInt (z/b))
    (l : List α) (hsmall : ∀ a ∈ l, 2*|f a| < b) (h : clearInt (hor f b l)) :
    ∀ a ∈ l, clearInt (f a) ∧ 0 ≤ f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let z := hor f b (a::l)
    have he : z = f a + b * hor f b l := rfl
    obtain ⟨hs,hm,hd⟩ := split z h
    have hmod : z % b = (f a) % b := by rw [he,Int.add_mul_emod_self_left]
    have ha := hsmall a (by simp)
    have hab := abs_le.mp (show |f a| ≤ |f a| from le_rfl)
    have lo : 0≤f a := by
      by_contra! hn
      have eq : z % b = f a+b := by
        rw [hmod,← Int.add_emod_right (f a) b]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [eq] at hs; omega
    have hi : f a<b := by omega
    have e := hmod.trans (Int.emod_eq_of_lt lo hi)
    have hdiv : z/b=hor f b l := by
      rw [he,Int.add_mul_ediv_left _ _ (ne_of_gt hb), Int.ediv_eq_zero_of_lt lo hi,zero_add]
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨e ▸ hm,lo⟩
    · exact ih (fun w hw => hsmall w (by simp [hw])) (hdiv ▸ hd) v hv
def positiveP (p : P) : Bool :=
  decide (0 < p.origin ∧ 2*p.mass < radix ∧ 2*p.weighted < block ∧ 0 ≤ p.code ∧
    p.code.toNat < 2^(2048*336) ∧ (p.code.toNat &&& maskBits 11) = 0)
lemma all_nonneg (p : P) (h : positiveP p = true) :
    0 < enc 0 0 p.raw ∧ ∀ r ∈ p.raw, ∀ k ∈ r, 0≤k := by
  simp only [positiveP,decide_eq_true_eq] at h
  refine ⟨p.origin_ok ▸ h.1,?_⟩
  have clear : clearInt (enc block radix p.raw) := ⟨p.code.toNat,
    p.code_ok.symm.trans (Int.toNat_of_nonneg h.2.2.2.1).symm,mask_clear _ h.2.2.2.2.1 h.2.2.2.2.2⟩
  intro r hr k hk
  have coeffSmall (u : List ℤ) (hu : u ∈ p.raw) (a : ℤ) (ha : a∈u) : 2*|a| < radix := by
    have small := term_le_hor (fun j : ℤ => |j|) abs_nonneg u a ha
    have sum := term_le_hor (hor (fun j : ℤ => |j|) 1) (hor_nn _ (by decide) abs_nonneg) p.raw u hu
    change _ ≤ mag 1 p.raw at sum
    linarith [p.mass_ok,h.2.1]
  have rowSmall (u : List ℤ) (hu : u ∈ p.raw) : 2 * |hor id radix u| < block := by
    have small := abs_hor_le radix_pos.le u
    have sum := term_le_hor (hor (fun j : ℤ => |j|) radix) (hor_nn _ radix_pos.le abs_nonneg) p.raw u hu
    change _ ≤ mag radix p.raw at sum
    linarith [p.weighted_ok,h.2.2.1]
  have hblock : block = (2:ℤ)^((35+1)*336) := by unfold block radix; rw [← pow_mul]
  have H := signed_digits (hor id radix) block block_pos (by rw [hblock]; exact clear_extract 35)
    p.raw rowSmall clear r hr
  exact (signed_digits id radix radix_pos (clear_extract 0) r (coeffSmall r hr) H.1 k hk).2

def pv (t u : ℝ) (p : P) := valL (valL (fun i : ℤ => (i:ℝ)) u) t p.raw
lemma pv_add (t u : ℝ) (a b : P) : pv t u (pa a b) = pv t u a + pv t u b :=
  val_addL _ _ _ (val_addL _ _ _ (fun _ _ => Int.cast_add ..)) a.raw b.raw
lemma pv_mul (t u : ℝ) (a b : P) : pv t u (pm a b) = pv t u a * pv t u b :=
  val_mulL _ _ _ _ _ (val_addL _ _ _ (fun _ _ => Int.cast_add ..))
    (val_mulL _ _ _ _ _ (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..) (by simp)) rfl a.raw b.raw
lemma pv_sc (t u : ℝ) (k : ℤ) (a : P) : pv t u (ps k a) = (k:ℝ) * pv t u a :=
  val_smulL _ _ _ _ (val_smulL _ _ _ _ (fun _ => Int.cast_mul ..)) a.raw
lemma pv_sub (t u : ℝ) (a b : P) : pv t u (pd a b) = pv t u a - pv t u b := by
  simp [pd,pv_add,pv_sc];ring
lemma val_nonneg {α : Type} (f : α → ℝ) (t : ℝ) (ht : 0≤t) (l : List α)
    (h : ∀ k ∈ l, 0 ≤ f k) : 0 ≤ valL f t l := by
  induction l with
  | nil => simp [valL]
  | cons a s ih =>
    exact add_nonneg (h _ (by simp)) (mul_nonneg ht (ih (fun k hk => h k (by simp [hk]))))
lemma posP_sound (p : P) (h : positiveP p) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < pv t u p := by
  obtain ⟨hc,ha⟩ := all_nonneg p h
  unfold pv
  generalize p.raw = l at hc ha ⊢
  cases l with
  | nil => simp [enc,hor] at hc
  | cons r rs =>
    cases r with
    | nil => simp [enc,hor] at hc
    | cons k ks =>
      simp [enc,hor] at hc
      have hn (r : List ℤ) (hr : ∀ k ∈ r, (0:ℤ) ≤ k) : 0 ≤ valL (fun i : ℤ => (i:ℝ)) u r :=
        val_nonneg _ _ hu _ (fun k hk => by exact_mod_cast hr k hk)
      have htail := val_nonneg (valL (fun i : ℤ => (i:ℝ)) u) t ht rs
        (fun r hr => hn r (ha r (by simp [hr])))
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by change 0 < (k:ℝ); exact_mod_cast hc)
        (mul_nonneg hu (hn _ (fun j hj => ha (k :: ks) (by simp) j (by simp [hj]))))) (mul_nonneg ht htail)

abbrev CP := P × P
def cplus (a b : CP) : CP := (pa a.1 b.1, pa a.2 b.2)
def cminus (a b : CP) : CP := (pd a.1 b.1, pd a.2 b.2)
def cmul (a b : CP) : CP := (pd (pm a.1 b.1) (pm a.2 b.2),pa (pm a.1 b.2) (pm a.2 b.1))
def cs (k : ℤ) (a : CP) : CP := (ps k a.1,ps k a.2)
def cc (a : CP) : CP := (a.1,ps (-1) a.2)
def cn (a : CP) : P := pa (pm a.1 a.1) (pm a.2 a.2)
def cv (t u : ℝ) (a : CP) : ℂ := ⟨pv t u a.1,pv t u a.2⟩
lemma cv_add (t u : ℝ) (a b : CP) : cv t u (cplus a b) = cv t u a + cv t u b := by
  apply Complex.ext <;> simp [cv,cplus,pv_add]
lemma cv_sub (t u : ℝ) (a b : CP) : cv t u (cminus a b) = cv t u a - cv t u b := by
  apply Complex.ext <;> simp [cv,cminus,pv_sub]
lemma cv_mul (t u : ℝ) (a b : CP) : cv t u (cmul a b) = cv t u a * cv t u b := by
  apply Complex.ext <;> simp [cv,cmul,pv_add,pv_sub,pv_mul,Complex.mul_re,Complex.mul_im]
lemma cv_sc (t u : ℝ) (k : ℤ) (a : CP) : cv t u (cs k a) = (k:ℂ)*cv t u a := by
  apply Complex.ext <;> simp [cv,cs,pv_sc,Complex.mul_re,Complex.mul_im]
lemma cv_conj (t u : ℝ) (a : CP) : cv t u (cc a) = star (cv t u a) := by
  apply Complex.ext <;> simp [cv,cc,pv_sc]
lemma cv_norm (t u : ℝ) (a : CP) : pv t u (cn a) = Complex.normSq (cv t u a) := by
  simp [cn,cv,pv_add,pv_mul,Complex.normSq_apply]
abbrev MP := (CP × CP) × (CP × CP)
def cmv (x y : ℝ) (m : MP) : M := ((cv x y m.1.1,cv x y m.1.2),(cv x y m.2.1,cv x y m.2.2))
def testM (m : MP) : Bool :=
  let C := pd (ps 9 (cn m.2.2)) (ps 16 (cn m.1.2))
  let A := pd (ps 9 (cn m.2.1)) (ps 16 (cn m.1.1))
  let L := pa (ps 16 C) (ps 9 A)
  let B := cminus (cs 9 (cmul m.2.1 (cc m.2.2))) (cs 16 (cmul m.1.1 (cc m.1.2)))
  positiveP C && positiveP (pd (ps 16 C) (ps 9 A)) && positiveP L &&
    positiveP (pd (pm L L) (ps 576 (cn B)))
lemma testM_ok (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (m : MP) (h : testM m) : certOK (cmv x y m) := by
  simp only [testM,Bool.and_eq_true] at h
  have H := posP_sound _ h.2 x y hx hy
  have I := posP_sound _ h.1.2 x y hx hy
  have J := posP_sound _ h.1.1.2 x y hx hy
  have K := posP_sound _ h.1.1.1 x y hx hy
  simp only [pv_sub,pv_mul,pv_sc,cv_norm,cv_sub,cv_sc,cv_mul,cv_conj,pv_add] at *
  change _ ∧ _ ∧ _ ∧ _
  dsimp [certOK,certVals,cmv]
  norm_num at H I J K ⊢
  exact ⟨K,J,I,by simpa only [mul_assoc,pow_two] using H⟩
def sm (c : ℂ) (m : M) : M := ((c*m.1.1,c*m.1.2),(c*m.2.1,c*m.2.2))
def sv (c : ℂ) (v : V) : V := (c*v.1,c*v.2)
lemma sm_act (c : ℂ) (m : M) (v : V) : act (sm c m) v = sv c (act m v) := by
  apply Prod.ext <;> simp [act,sm,sv] <;> ring
lemma good_scale (c : ℂ) (hc : c≠0) (v : V) : good (sv c v) ↔ good v := by
  simp only [good,sv,Complex.normSq_mul]
  rw [show 16*(Complex.normSq c*Complex.normSq v.1)=Complex.normSq c*(16*Complex.normSq v.1) by ring,
      show 9*(Complex.normSq c*Complex.normSq v.2)=Complex.normSq c*(9*Complex.normSq v.2) by ring]
  exact mul_lt_mul_iff_right₀ (Complex.normSq_pos.mpr hc)
lemma append_sm (z s c : ℂ) (m : M) : appendM z s (sm c m) = sm c (appendM z s m) := by
  apply Prod.ext <;> apply Prod.ext <;> dsimp [appendM,sm] <;> ring
lemma cover_sm (z c : ℂ) (hc : c ≠ 0) (m : M) (n : ℕ) :
    covers z (sm c m) n ↔ covers z m n := by
  induction n generalizing m with
  | zero => simp only [covers,sm_act,good_scale c hc]
  | succ n ih => simp only [covers,sm_act,good_scale c hc,append_sm,ih]

def packM (z d : CP) (s : ℤ) (m : MP) : MP :=
  let row (r : CP × CP) :=
    let a := cmul z (cminus r.1 (cs s r.2))
    (a,cminus (cs 2 (cmul d (cplus (cs s r.1) r.2))) (cs s a))
  (row m.1,row m.2)
lemma packM_ok (x y : ℝ) (z d : CP) (s : ℤ) (h : s=1 ∨ s= -1) (m : MP) (t : ℂ)
    (ht : cv x y z=cv x y d*t) :
    cmv x y (packM z d s m) = sm (cv x y d) (appendM t s (cmv x y m)) := by
  rcases h with rfl|rfl <;> apply Prod.ext <;> apply Prod.ext <;>
    simp [cmv,packM,sm,appendM,cv_add,cv_sub,cv_sc,cv_mul,ht] <;> ring
def baseP (z d : CP) (m : MP) : P :=
  let v := cminus z d
  let w := cplus z d
  let dot (r : CP × CP) := cplus (cmul r.1 v) (cmul r.2 w)
  pd (ps 9 (cn (dot m.2))) (ps 16 (cn (dot m.1)))
lemma baseP_ok (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (z d : CP) (m : MP) (t : ℂ)
    (ht : cv x y z=cv x y d*t) (hd : cv x y d ≠ 0) (h : positiveP (baseP z d m)) :
    good (act (cmv x y m) (t-1,t+1)) := by
  have H := posP_sound _ h x y hx hy
  simp only [baseP,pv_sub,pv_sc,cv_norm,cv_add,cv_sub,cv_mul,ht] at H
  apply (good_scale _ hd _).mp
  dsimp [good,act,cmv,sv]
  norm_num at H
  convert! H using 1 <;> congr 3 <;> ring
inductive W where
  | leaf
  | fork (l r : W)
def wt : W → ℕ
  | .leaf => 0
  | .fork l r => max (wt l) (wt r) + 1
def testW (z d : CP) (m : MP) : W → Bool
  | .leaf => testM m
  | .fork l r => positiveP (baseP z d m) && testW z d (packM z d 1 m) l &&
      testW z d (packM z d (-1) m) r
lemma testW_ok (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (z d : CP) (m : MP) (t : ℂ)
    (ht : cv x y z=cv x y d*t) (hd : cv x y d ≠ 0) (w : W) (n : ℕ) (hn : wt w ≤ n)
    (h : testW z d m w) : covers t (cmv x y m) n := by
  induction w generalizing m n with
  | leaf =>
    have H := matrix_good _ (testM_ok x y hx hy _ h)
    cases n with
    | zero => exact H
    | succ n => exact Or.inl H
  | fork l r il ir =>
    cases n with
    | zero => simp [wt] at hn
    | succ n =>
      simp only [testW,Bool.and_eq_true] at h
      have H := il _ n (by simp [wt] at hn; omega) h.1.2
      have J := ir _ n (by simp [wt] at hn; omega) h.2
      rw [packM_ok _ _ _ _ _ (Or.inl rfl) _ _ ht] at H
      rw [packM_ok _ _ _ _ _ (Or.inr rfl) _ _ ht] at J
      push_cast at H J
      exact Or.inr ⟨baseP_ok _ _ hx hy _ _ _ _ ht hd h.1.1,
        (cover_sm _ _ hd _ _).mp H, (cover_sm _ _ hd _ _).mp J⟩
def flipW : W → W
  | .leaf => .leaf
  | .fork l r => .fork (flipW r) (flipW l)
lemma wt_flip (w : W) : wt (flipW w) = wt w := by
  induction w <;> simp_all [wt,flipW,max_comm]
def eP : MP := (((makeP [[1]],makeP []),(makeP [],makeP [])),((makeP [],makeP []),(makeP [[1]],makeP [])))
lemma eP_eval (x y : ℝ) : cmv x y eP = eye := by
  simp [cmv,eP,cv,pv,makeP,valL,eye,Complex.ext_iff]
def numP (a b c d : ℤ) : CP := (makeP [[a,a],[b,b]],makeP [[c,d],[c,d]])
def denP (q : ℤ) : CP := (makeP [[q,q],[q,q]],makeP [])
def outsideP (z d : CP) := pd (pm (cn (cminus z (cs 2 d))) (cn (cminus z (cs 2 d))))
  (pm (cn d) (cn (cminus z d)))
def insideP (z d : CP) (w : W) := positiveP (baseP z d eP) &&
  testW z d (packM z d 1 eP) w && testW z d (packM z d (-1) eP) (flipW w)
def tile (a b c d q : ℤ) (v : Option W) : Bool :=
  match v with
  | none => positiveP (outsideP (numP a b c d) (denP q))
  | some w => insideP (numP a b c d) (denP q) w
end OMA.Aux186891

-- RegionTile
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean#L839-L889
-- Squared-modulus adaptation.
namespace OMA.Aux186891
lemma tile_ok (a b c d q : ℤ) (hq : 0<q) (v : Option W) (h : tile a b c d q v)
    (z : ℂ) (h1 : a ≤ q*z.re) (h2 : q*z.re < b) (h3 : c ≤ q*z.im) (h4 : q*z.im < d)
    (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
  let x := (q*z.re-a)/(b-q*z.re)
  let y := (q*z.im-c)/(d-q*z.im)
  have hx : 0≤x := div_nonneg (by linarith) (by linarith)
  have hy : 0≤y := div_nonneg (by linarith) (by linarith)
  let D := denP q
  let N := numP a b c d
  have hx' : (b-q*z.re)*x = q*z.re-a := by
    dsimp [x];field_simp [sub_ne_zero.mpr h2.ne']
  have hy' : (d-q*z.im)*y = q*z.im-c := by
    dsimp [y];field_simp [sub_ne_zero.mpr h4.ne']
  have ht : cv x y N = cv x y D*z := by
    apply Complex.ext <;> simp [N,D,cv,numP,denP,pv,makeP,valL,Complex.mul_re,Complex.mul_im]
    · linarith only [congrArg (fun t => (1+y)*t) hx']
    · linarith only [congrArg (fun t => (1+x)*t) hy']
  have hd : cv x y D ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    simp [D,denP,cv,pv,makeP,valL] at h
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    nlinarith [mul_nonneg hx (mul_nonneg hq'.le hy), mul_nonneg hq'.le hx,
      mul_nonneg hq'.le hy]
  cases v with
  | none =>
    have H := posP_sound _ h x y hx hy
    change 0 < pv x y (outsideP N D) at H
    simp only [outsideP,pv_sub,pv_mul,cv_norm,cv_sub,cv_sc,ht] at H
    have h2' : cv x y D*z-(2:ℤ)*cv x y D = -cv x y D*(2-z) := by push_cast;ring
    have h1' : cv x y D*z-cv x y D = -cv x y D*(1-z) := by ring
    rw [h2',h1'] at H
    simp only [Complex.normSq_mul,Complex.normSq_neg] at H
    nlinarith only [H,mul_nonneg (sq_nonneg (Complex.normSq (cv x y D))) (sub_nonneg.mpr hz)]
  | some w =>
    change insideP N D w = true at h
    simp only [insideP,Bool.and_eq_true] at h
    have he := baseP_ok x y hx hy N D eP z ht hd h.1.1
    rw [eP_eval,act_eye] at he
    apply runs _ (wt w) he
    · have H := testW_ok x y hx hy N D _ z ht hd w _ le_rfl h.1.2
      rw [packM_ok _ _ _ _ _ (Or.inl rfl) _ _ ht,eP_eval] at H
      push_cast at H
      exact (cover_sm _ _ hd _ _).mp H
    · have H := testW_ok x y hx hy N D _ z ht hd (flipW w) (wt w) (by rw [wt_flip]) h.2
      rw [packM_ok _ _ _ _ _ (Or.inr rfl) _ _ ht,eP_eval] at H
      push_cast at H
      exact (cover_sm _ _ hd _ _).mp H
def RegionCert := ∀ z : ℂ, 0 ≤ (1:ℝ)*z.re → (1:ℝ)*z.re < 4 → 0 ≤ (1:ℝ)*z.im → (1:ℝ)*z.im < 2 → Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z) → ∀ w, good (orbit z w)
end OMA.Aux186891

-- RegionEnd
namespace OMA.Aux186891
open Polynomial Complex Cloud186886 OMA.S_oeis_a186886

-- Adapted from the upper-half-plane and conjugation argument at
-- https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean#L890-L927
theorem upper (region : RegionCert) (z : ℂ) (hi : 0 ≤ z.im)
    (hz : normSq (2-z)^2 ≤ normSq (1-z)) : ∀ w, good (orbit z w) := by
  have tri : normSq (1-z) + normSq (3-z) = 2 + 2*normSq (2-z) := by
    norm_num [normSq_apply]
    ring
  have lt : normSq (2-z) < 4 := by
    linarith only [hz,tri,normSq_nonneg (3-z),sq_nonneg (normSq (2-z)-2)]
  norm_num [normSq_apply] at lt
  apply region z _ _ _ _ hz
  · nlinarith only [lt,sq_nonneg z.im,sq_nonneg z.re]
  · nlinarith only [lt,sq_nonneg z.im,sq_nonneg (z.re-4)]
  · simpa
  · nlinarith only [lt,sq_nonneg (z.re-2),sq_nonneg (z.im-2)]

lemma seq_star (z : ℂ) (n : ℕ) : seqC (star z) n = star (seqC z n) := by
  unfold seqC evC
  generalize B n = f
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,star_add,hp,hq]
  | monomial n a =>
    change eval₂ _ _ _ = star (eval₂ _ _ _)
    simp [eval₂_monomial]

theorem exclusion (region : RegionCert) : RegionInput := by
  intro n hn z hz
  have hp : 0 < n := by omega
  by_contra! e
  by_cases hi : 0 ≤ z.im
  · exact exclude z n hp (upper region z hi e.le) hz
  have hi' : 0 ≤ (star z).im := by simp; linarith
  have he' : normSq (2-star z)^2 ≤ normSq (1-star z) := by
    have he := e.le
    norm_num [normSq_apply,Complex.star_def] at he ⊢
    exact he
  apply exclude (star z) n hp (upper region _ hi' he')
  change seqC (star z) n = 0
  rw [seq_star,hz,star_zero]

end OMA.Aux186891

-- RegionGrid
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean#L929-L1222
namespace OMA.Aux186891
def finiteCertificate : Prop :=
  tile 0 4 0 2 4 none = true ∧
  tile 16 20 0 2 16 none = true ∧
  tile 20 24 0 2 16 (some .leaf) = true ∧
  tile 16 20 2 4 16 none = true ∧
  tile 20 24 2 4 16 (some .leaf) = true ∧
  tile 12 16 0 2 8 (some .leaf) = true ∧
  tile 16 20 4 6 16 none = true ∧
  tile 40 44 8 10 32 none = true ∧
  tile 44 48 8 10 32 (some .leaf) = true ∧
  tile 80 84 20 22 64 none = true ∧
  tile 84 88 20 22 64 (some (.fork (.fork .leaf .leaf) .leaf)) = true ∧
  tile 80 84 22 24 64 none = true ∧
  tile 84 88 22 24 64 none = true ∧
  tile 44 48 10 12 32 (some .leaf) = true ∧
  tile 16 20 6 8 16 none = true ∧
  tile 40 44 12 14 32 none = true ∧
  tile 44 48 12 14 32 (some (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 14 16 32 none = true ∧
  tile 44 48 14 16 32 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 12 16 2 4 8 (some .leaf) = true ∧
  tile 0 4 2 4 4 none = true ∧
  tile 16 20 8 10 16 none = true ∧
  tile 40 44 16 18 32 none = true ∧
  tile 44 48 16 18 32 (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 18 20 32 none = true ∧
  tile 44 48 18 20 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 16 20 10 12 16 none = true ∧
  tile 40 44 20 22 32 none = true ∧
  tile 44 48 20 22 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 22 24 32 none = true ∧
  tile 44 48 22 24 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 12 16 4 6 8 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 16 20 12 14 16 none = true ∧
  tile 40 44 24 26 32 none = true ∧
  tile 44 48 24 26 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 26 28 32 none = true ∧
  tile 44 48 26 28 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 16 20 14 16 16 none = true ∧
  tile 20 24 14 16 16 none = true ∧
  tile 12 16 6 8 8 (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 4 8 0 2 2 (some (.fork (.fork .leaf .leaf) .leaf)) = true ∧
  tile 0 4 4 6 4 none = true ∧
  tile 8 12 8 10 8 none = true ∧
  tile 24 28 16 18 16 (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 28 32 16 18 16 (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 48 52 36 38 32 none = true ∧
  tile 52 56 36 38 32 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 48 52 38 40 32 none = true ∧
  tile 52 56 38 40 32 none = true ∧
  tile 28 32 18 20 16 (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 8 12 10 12 8 none = true ∧
  tile 24 28 20 22 16 none = true ∧
  tile 28 32 20 22 16 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 24 28 22 24 16 none = true ∧
  tile 28 32 22 24 16 none = true ∧
  tile 0 4 6 8 4 none = true ∧
  tile 4 8 6 8 4 none = true ∧
  tile 4 8 2 4 2 (some (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) = true
set_option maxHeartbeats 3000000 in
lemma finite_region (h : finiteCertificate) : RegionCert := by
  obtain ⟨cell0,cell1,cell2,cell3,cell4,cell5,cell6,cell7,cell8,cell9,cell10,cell11,cell12,cell13,cell14,cell15,cell16,cell17,cell18,cell19,cell20,cell21,cell22,cell23,cell24,cell25,cell26,cell27,cell28,cell29,cell30,cell31,cell32,cell33,cell34,cell35,cell36,cell37,cell38,cell39,cell40,cell41,cell42,cell43,cell44,cell45,cell46,cell47,cell48,cell49,cell50,cell51,cell52,cell53,cell54,cell55,cell56,cell57⟩ := h
  have tile00 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 0 ≤ 4*z.im) (h4 : 4*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 0 2 4 (by decide) none cell0 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0100 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 0 ≤ 16*z.im) (h4 : 16*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 0 2 16 (by decide) none cell1 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0101 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 0 ≤ 16*z.im) (h4 : 16*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 20 24 0 2 16 (by decide) (some .leaf) cell2 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0102 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 2 ≤ 16*z.im) (h4 : 16*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 2 4 16 (by decide) none cell3 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0103 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 2 ≤ 16*z.im) (h4 : 16*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 20 24 2 4 16 (by decide) (some .leaf) cell4 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile011 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 0 ≤ 8*z.im) (h4 : 8*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 0 2 8 (by decide) (some .leaf) cell5 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0120 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 4 ≤ 16*z.im) (h4 : 16*z.im < 6) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 4 6 16 (by decide) none cell6 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01210 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 8 ≤ 32*z.im) (h4 : 32*z.im < 10) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 8 10 32 (by decide) none cell7 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01211 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 8 ≤ 32*z.im) (h4 : 32*z.im < 10) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 8 10 32 (by decide) (some .leaf) cell8 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012120 (z : ℂ) (h1 : 80 ≤ 64*z.re) (h2 : 64*z.re < 84) (h3 : 20 ≤ 64*z.im) (h4 : 64*z.im < 22) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 80 84 20 22 64 (by decide) none cell9 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012121 (z : ℂ) (h1 : 84 ≤ 64*z.re) (h2 : 64*z.re < 88) (h3 : 20 ≤ 64*z.im) (h4 : 64*z.im < 22) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 84 88 20 22 64 (by decide) (some (.fork (.fork .leaf .leaf) .leaf)) cell10 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012122 (z : ℂ) (h1 : 80 ≤ 64*z.re) (h2 : 64*z.re < 84) (h3 : 22 ≤ 64*z.im) (h4 : 64*z.im < 24) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 80 84 22 24 64 (by decide) none cell11 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012123 (z : ℂ) (h1 : 84 ≤ 64*z.re) (h2 : 64*z.re < 88) (h3 : 22 ≤ 64*z.im) (h4 : 64*z.im < 24) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 84 88 22 24 64 (by decide) none cell12 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01213 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 10 ≤ 32*z.im) (h4 : 32*z.im < 12) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 10 12 32 (by decide) (some .leaf) cell13 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0122 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 6 ≤ 16*z.im) (h4 : 16*z.im < 8) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 6 8 16 (by decide) none cell14 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01230 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 12 ≤ 32*z.im) (h4 : 32*z.im < 14) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 12 14 32 (by decide) none cell15 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01231 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 12 ≤ 32*z.im) (h4 : 32*z.im < 14) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 12 14 32 (by decide) (some (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) cell16 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01232 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 14 ≤ 32*z.im) (h4 : 32*z.im < 16) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 14 16 32 (by decide) none cell17 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01233 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 14 ≤ 32*z.im) (h4 : 32*z.im < 16) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 14 16 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell18 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile013 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 2 ≤ 8*z.im) (h4 : 8*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 2 4 8 (by decide) (some .leaf) cell19 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile02 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 2 ≤ 4*z.im) (h4 : 4*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 2 4 4 (by decide) none cell20 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0300 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 8 ≤ 16*z.im) (h4 : 16*z.im < 10) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 8 10 16 (by decide) none cell21 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03010 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 16 ≤ 32*z.im) (h4 : 32*z.im < 18) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 16 18 32 (by decide) none cell22 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03011 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 16 ≤ 32*z.im) (h4 : 32*z.im < 18) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 16 18 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell23 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03012 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 18 ≤ 32*z.im) (h4 : 32*z.im < 20) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 18 20 32 (by decide) none cell24 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03013 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 18 ≤ 32*z.im) (h4 : 32*z.im < 20) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 18 20 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell25 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0302 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 10 ≤ 16*z.im) (h4 : 16*z.im < 12) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 10 12 16 (by decide) none cell26 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03030 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 20 ≤ 32*z.im) (h4 : 32*z.im < 22) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 20 22 32 (by decide) none cell27 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03031 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 20 ≤ 32*z.im) (h4 : 32*z.im < 22) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 20 22 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell28 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03032 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 22 ≤ 32*z.im) (h4 : 32*z.im < 24) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 22 24 32 (by decide) none cell29 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03033 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 22 ≤ 32*z.im) (h4 : 32*z.im < 24) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 22 24 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell30 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile031 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 4 ≤ 8*z.im) (h4 : 8*z.im < 6) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 4 6 8 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell31 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0320 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 12 ≤ 16*z.im) (h4 : 16*z.im < 14) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 12 14 16 (by decide) none cell32 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03210 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 24 ≤ 32*z.im) (h4 : 32*z.im < 26) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 24 26 32 (by decide) none cell33 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03211 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 24 ≤ 32*z.im) (h4 : 32*z.im < 26) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 24 26 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell34 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03212 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 26 ≤ 32*z.im) (h4 : 32*z.im < 28) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 26 28 32 (by decide) none cell35 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03213 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 26 ≤ 32*z.im) (h4 : 32*z.im < 28) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 26 28 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell36 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0322 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 14 ≤ 16*z.im) (h4 : 16*z.im < 16) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 14 16 16 (by decide) none cell37 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0323 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 14 ≤ 16*z.im) (h4 : 16*z.im < 16) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 20 24 14 16 16 (by decide) none cell38 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile033 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 6 ≤ 8*z.im) (h4 : 8*z.im < 8) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 6 8 8 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell39 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile1 (z : ℂ) (h1 : 4 ≤ 2*z.re) (h2 : 2*z.re < 8) (h3 : 0 ≤ 2*z.im) (h4 : 2*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 4 8 0 2 2 (by decide) (some (.fork (.fork .leaf .leaf) .leaf)) cell40 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile20 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 4 ≤ 4*z.im) (h4 : 4*z.im < 6) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 4 6 4 (by decide) none cell41 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile210 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 8 ≤ 8*z.im) (h4 : 8*z.im < 10) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 8 12 8 10 8 (by decide) none cell42 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2110 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 16 ≤ 16*z.im) (h4 : 16*z.im < 18) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 24 28 16 18 16 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell43 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2111 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 16 ≤ 16*z.im) (h4 : 16*z.im < 18) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 16 18 16 (by decide) (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) cell44 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21120 (z : ℂ) (h1 : 48 ≤ 32*z.re) (h2 : 32*z.re < 52) (h3 : 36 ≤ 32*z.im) (h4 : 32*z.im < 38) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 48 52 36 38 32 (by decide) none cell45 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21121 (z : ℂ) (h1 : 52 ≤ 32*z.re) (h2 : 32*z.re < 56) (h3 : 36 ≤ 32*z.im) (h4 : 32*z.im < 38) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 52 56 36 38 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell46 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21122 (z : ℂ) (h1 : 48 ≤ 32*z.re) (h2 : 32*z.re < 52) (h3 : 38 ≤ 32*z.im) (h4 : 32*z.im < 40) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 48 52 38 40 32 (by decide) none cell47 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21123 (z : ℂ) (h1 : 52 ≤ 32*z.re) (h2 : 32*z.re < 56) (h3 : 38 ≤ 32*z.im) (h4 : 32*z.im < 40) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 52 56 38 40 32 (by decide) none cell48 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2113 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 18 ≤ 16*z.im) (h4 : 16*z.im < 20) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 18 20 16 (by decide) (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) cell49 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile212 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 10 ≤ 8*z.im) (h4 : 8*z.im < 12) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 8 12 10 12 8 (by decide) none cell50 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2130 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 20 ≤ 16*z.im) (h4 : 16*z.im < 22) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 24 28 20 22 16 (by decide) none cell51 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2131 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 20 ≤ 16*z.im) (h4 : 16*z.im < 22) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 20 22 16 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell52 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2132 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 22 ≤ 16*z.im) (h4 : 16*z.im < 24) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 24 28 22 24 16 (by decide) none cell53 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2133 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 22 ≤ 16*z.im) (h4 : 16*z.im < 24) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 22 24 16 (by decide) none cell54 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile22 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 6 ≤ 4*z.im) (h4 : 4*z.im < 8) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 6 8 4 (by decide) none cell55 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile23 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 6 ≤ 4*z.im) (h4 : 4*z.im < 8) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 4 8 6 8 4 (by decide) none cell56 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile3 (z : ℂ) (h1 : 4 ≤ 2*z.re) (h2 : 2*z.re < 8) (h3 : 2 ≤ 2*z.im) (h4 : 2*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    apply tile_ok 4 8 2 4 2 (by decide) (some (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) cell57 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have region010 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 0 ≤ 8*z.im) (h4 : 8*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 2
    · apply tile0100 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0102 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0101 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0103 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region01212 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 10 ≤ 32*z.im) (h4 : 32*z.im < 12) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 64*z.re < 84 <;> by_cases hy : 64*z.im < 22
    · apply tile012120 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile012122 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile012121 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile012123 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0121 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 4 ≤ 16*z.im) (h4 : 16*z.im < 6) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 10
    · apply tile01210 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region01212 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01211 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01213 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0123 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 6 ≤ 16*z.im) (h4 : 16*z.im < 8) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 14
    · apply tile01230 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01232 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01231 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01233 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region012 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 2 ≤ 8*z.im) (h4 : 8*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 6
    · apply tile0120 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0122 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0121 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0123 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region01 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 0 ≤ 4*z.im) (h4 : 4*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 8*z.re < 12 <;> by_cases hy : 8*z.im < 2
    · apply region010 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region012 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile011 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile013 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0301 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 8 ≤ 16*z.im) (h4 : 16*z.im < 10) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 18
    · apply tile03010 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03012 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03011 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03013 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0303 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 10 ≤ 16*z.im) (h4 : 16*z.im < 12) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 22
    · apply tile03030 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03032 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03031 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03033 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region030 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 4 ≤ 8*z.im) (h4 : 8*z.im < 6) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 10
    · apply tile0300 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0302 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0301 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0303 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0321 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 12 ≤ 16*z.im) (h4 : 16*z.im < 14) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 26
    · apply tile03210 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03212 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03211 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03213 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region032 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 6 ≤ 8*z.im) (h4 : 8*z.im < 8) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 14
    · apply tile0320 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0322 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0321 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0323 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region03 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 2 ≤ 4*z.im) (h4 : 4*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 8*z.re < 12 <;> by_cases hy : 8*z.im < 6
    · apply region030 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region032 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile031 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile033 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0 (z : ℂ) (h1 : 0 ≤ 2*z.re) (h2 : 2*z.re < 4) (h3 : 0 ≤ 2*z.im) (h4 : 2*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 4*z.re < 4 <;> by_cases hy : 4*z.im < 2
    · apply tile00 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile02 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region01 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region03 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region2112 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 18 ≤ 16*z.im) (h4 : 16*z.im < 20) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 52 <;> by_cases hy : 32*z.im < 38
    · apply tile21120 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile21122 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile21121 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile21123 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region211 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 8 ≤ 8*z.im) (h4 : 8*z.im < 10) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 28 <;> by_cases hy : 16*z.im < 18
    · apply tile2110 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region2112 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2111 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2113 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region213 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 10 ≤ 8*z.im) (h4 : 8*z.im < 12) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 28 <;> by_cases hy : 16*z.im < 22
    · apply tile2130 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2132 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2131 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2133 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region21 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 4 ≤ 4*z.im) (h4 : 4*z.im < 6) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 8*z.re < 12 <;> by_cases hy : 8*z.im < 10
    · apply tile210 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile212 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region211 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region213 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region2 (z : ℂ) (h1 : 0 ≤ 2*z.re) (h2 : 2*z.re < 4) (h3 : 2 ≤ 2*z.im) (h4 : 2*z.im < 4) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 4*z.re < 4 <;> by_cases hy : 4*z.im < 6
    · apply tile20 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile22 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region21 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile23 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region (z : ℂ) (h1 : 0 ≤ 1*z.re) (h2 : 1*z.re < 4) (h3 : 0 ≤ 1*z.im) (h4 : 1*z.im < 2) (hz : Complex.normSq (2-z)^2 ≤ Complex.normSq (1-z)) : ∀ w, good (orbit z w) := by
    by_cases hx : 2*z.re < 4 <;> by_cases hy : 2*z.im < 2
    · apply region0 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region2 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile1 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile3 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz

  exact region
end OMA.Aux186891

-- Certificate
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09a0e7053c1abbe37a1dab3aed16250a8620df4d/proofs/oeis-a186891.lean#L1227-L1235
namespace OMA.Aux186891
set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma certificate_ok : finiteCertificate := by
  unfold finiteCertificate
  repeat' apply And.intro
  all_goals simp only [tile,insideP,testW,flipW,Bool.and_eq_true]
  all_goals repeat' apply And.intro
  all_goals decide +kernel
end OMA.Aux186891

open OMA.Aux186891 in
theorem OMA.solution : OMA.R_oeis_a186886_R1.H1 :=
  Cloud186886.existence (@Complex.exists_root) (exclusion (finite_region certificate_ok))
