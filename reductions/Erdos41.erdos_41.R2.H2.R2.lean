import OMAReductions.R_Erdos41_erdos_41_R2
import Mathlib

/-!
# Positive gaps and a nested family of cosine polynomials

For the first n marks, let D be the set of positive gaps. An additive
relation x + y = z among gaps must come from cutting the interval of
length z at a third mark. Hence there are at most twice binom(n,3)
ordered solutions. This counting step is proved below.

The polynomial n + 2 ∑ cos(t d) over D is a squared modulus. Adding one
mark changes it by one plus a term whose square is at most four times
the old polynomial. The second input asks for excess additive relations
in a finite chain subject to these inequalities and size bounds. It has
no marks or representation hypotheses. This is a sufficient condition,
and the transfer does not require convergence of the scaled enumeration.
-/

namespace OMA.R_Erdos41_erdos_41_R2_H2_R2

open Finset Filter

/-- The ordered gap sum count for a finite set with unique triple sums. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, Erdos41.NtupleCondition (S : Set ℕ) 3 →
    let D := ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1
    ((D ×ˢ D).filter fun p => p.1 + p.2 ∈ D).card ≤ 2 * S.card.choose 3

/-- A finite extremal question about nested frequency supports. -/
def H2 : Prop :=
  ∀ d C K : ℕ, 0 < d → ∃ N : ℕ, ∀ D : ℕ → Finset ℕ,
    let F := fun (n : ℕ) (t : ℝ) => (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)
    (∀ n < N, D n ⊆ D (n + 1)) →
    (∀ n ≤ N, (D n).card = n.choose 2) →
    (∀ n ≤ N, ∀ x ∈ D n, 0 < x ∧ x ≤ (d * n) ^ 3) →
    (∀ n ≤ N, ∀ k ≥ K, ((D n).filter fun x => x ≤ k ^ 3).card ≤ C * k ^ 2) →
    (∀ n ≤ N, ∀ t, 0 ≤ F n t) →
    (∀ n < N, ∀ t, (F (n + 1) t - F n t - 1) ^ 2 ≤ 4 * F n t) →
    ∃ n ≤ N, 2 * n.choose 3 < ((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card

lemma sort_three {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ({a,b,c} : Finset ℕ).sort (· ≤ ·) = [a,b,c] := by
  rw [sort_insert _ (by simp; omega) (by simp; omega),
    sort_insert _ (by simp; omega) (by simp; omega), sort_singleton]

private def pairs (S : Finset ℕ) := (S ×ˢ S).filter fun p => p.1 < p.2

private def gaps (S : Finset ℕ) := (pairs S).image fun p => p.2 - p.1

private lemma gap_iff {S : Finset ℕ} {x : ℕ} :
    x ∈ gaps S ↔ ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b - a = x := by
  simp only [gaps, pairs, mem_image, Prod.exists, mem_filter, mem_product]
  grind

private lemma rigid {S : Finset ℕ} (h : Erdos41.NtupleCondition (S : Set ℕ) 3)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hcd : c < d) (eq : b - a = d - c) : a = c ∧ b = d := by
  have e := h (a ::ₘ d ::ₘ {b}) (c ::ₘ b ::ₘ {b})
    (by simp only [Multiset.mem_cons, Multiset.mem_singleton, mem_coe]; grind)
    (by simp only [Multiset.mem_cons, Multiset.mem_singleton, mem_coe]; grind)
    (by simp) (by simp) (by simp; omega)
  have hm : a ∈ (c ::ₘ b ::ₘ {b} : Multiset ℕ) := e ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm
  omega

private lemma chain {S : Finset ℕ} (h : Erdos41.NtupleCondition (S : Set ℕ) 3)
    {x y : ℕ} (hx : x ∈ gaps S) (hy : y ∈ gaps S) (hz : x + y ∈ gaps S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
      ((x = b - a ∧ y = c - b) ∨ (y = b - a ∧ x = c - b)) := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := gap_iff.mp hx
  obtain ⟨c, hc, d, hd, hcd, rfl⟩ := gap_iff.mp hy
  obtain ⟨u, hu, v, hv, huv, eq⟩ := gap_iff.mp hz
  have e := h (b ::ₘ d ::ₘ {u}) (v ::ₘ a ::ₘ {c})
    (by simp only [Multiset.mem_cons, Multiset.mem_singleton, mem_coe]; grind)
    (by simp only [Multiset.mem_cons, Multiset.mem_singleton, mem_coe]; grind)
    (by simp) (by simp) (by simp; omega)
  have hm : v ∈ (b ::ₘ d ::ₘ {u} : Multiset ℕ) := e.symm ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl | hbad
  · have he := rigid h hu ha hc hd (by omega) hcd (by omega)
    exact ⟨c, hc, a, ha, v, hb, by omega, hab, Or.inr ⟨by omega, rfl⟩⟩
  · have he := rigid h hu hc ha hb (by omega) hab (by omega)
    exact ⟨a, ha, c, hc, v, hd, by omega, hcd, Or.inl ⟨by omega, rfl⟩⟩
  · omega

private def readCut (p : Bool × Finset ℕ) : ℕ × ℕ :=
  match p.2.sort (· ≤ ·) with
  | [a,b,c] => if p.1 then (b-a,c-b) else (c-b,b-a)
  | _ => (0,0)

theorem count_cuts : H1 := by
  intro S h
  change (((gaps S) ×ˢ (gaps S)).filter fun p => p.1 + p.2 ∈ gaps S).card ≤ _
  have hs : Set.SurjOn readCut ↑((univ : Finset Bool) ×ˢ S.powersetCard 3)
      ↑(((gaps S) ×ˢ (gaps S)).filter fun p => p.1 + p.2 ∈ gaps S) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy, hz⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, he⟩ := chain h hx hy hz
    have hm : ({a,b,c} : Finset ℕ) ∈ S.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_, card_eq_three.mpr ⟨a,b,c,hab.ne,(hab.trans hbc).ne,hbc.ne,rfl⟩⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hsrt := sort_three hab hbc
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(true,{a,b,c}), mem_product.mpr ⟨mem_univ _, hm⟩, by simp [readCut, hsrt]⟩
    · exact ⟨(false,{a,b,c}), mem_product.mpr ⟨mem_univ _, hm⟩, by simp [readCut, hsrt]⟩
  simpa only [card_product, card_powersetCard, card_univ, Fintype.card_bool] using
    card_le_card_of_surjOn readCut hs

private noncomputable def energy (S : Finset ℕ) (t : ℝ) :=
  (∑ a ∈ S, Real.cos (t * a)) ^ 2 + (∑ a ∈ S, Real.sin (t * a)) ^ 2

private lemma spectral {S : Finset ℕ} (h : Erdos41.NtupleCondition (S : Set ℕ) 3) (t : ℝ) :
    (S.card : ℝ) + 2 * ∑ d ∈ gaps S, Real.cos (t * d) = energy S t := by
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) ↑(pairs S) := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    simp only [pairs, mem_coe, mem_filter, mem_product] at hp hq
    exact Prod.ext_iff.mpr (rigid h hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2 hq.2 he)
  let w (a b : ℕ) := if a < b then Real.cos (t * ↑(b - a)) else 0
  have cut : ∑ d ∈ gaps S, Real.cos (t * d) = ∑ a ∈ S, ∑ b ∈ S, w a b := by
    unfold gaps
    rw [sum_image inj, pairs, sum_filter, sum_product]
  have diag : (S.card : ℝ) = ∑ a ∈ S, ∑ b ∈ S, if a = b then (1 : ℝ) else 0 := by
    simp
  rw [cut, diag, two_mul, ← show (∑ a ∈ S, ∑ b ∈ S, w a b) +
      (∑ a ∈ S, ∑ b ∈ S, w b a) = (∑ a ∈ S, ∑ b ∈ S, w a b) +
      (∑ a ∈ S, ∑ b ∈ S, w a b) by rw [sum_comm (f := fun a b => w b a)]]
  unfold energy
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [w, if_neg hab.ne, if_pos hab, if_neg (not_lt.mpr hab.le),
      Nat.cast_sub hab.le, mul_sub, Real.cos_sub]
    ring
  · simp only [w, if_true, lt_self_iff_false, if_false, add_zero]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  · simp only [w, if_neg hba.ne', if_pos hba, if_neg (not_lt.mpr hba.le),
      Nat.cast_sub hba.le, mul_sub, Real.cos_sub]
    ring

private lemma gap_card {S : Finset ℕ} (h : Erdos41.NtupleCondition (S : Set ℕ) 3) :
    (gaps S).card = S.card.choose 2 := by
  have hz := spectral h 0
  simp [energy] at hz
  have hh : S.card + 2 * (gaps S).card = S.card ^ 2 := by exact_mod_cast hz
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one, ← sq, ← hh]
  omega

private lemma step_bound {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) (t : ℝ) :
    (energy (insert x S) t - energy S t - 1) ^ 2 ≤ 4 * energy S t := by
  let a := ∑ i ∈ S, Real.cos (t * i)
  let b := ∑ i ∈ S, Real.sin (t * i)
  let c := Real.cos (t * x)
  let s := Real.sin (t * x)
  have hu : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  unfold energy
  rw [sum_insert hx, sum_insert hx]
  change ((c + a) ^ 2 + (s + b) ^ 2 - (a ^ 2 + b ^ 2) - 1) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2)
  rw [show (c + a) ^ 2 + (s + b) ^ 2 - (a ^ 2 + b ^ 2) - 1 = 2 * (a*c + b*s) by
    linarith only [hu]]
  calc
    _ ≤ (2 * (a*c + b*s)) ^ 2 + (2 * (a*s - b*c)) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = 4 * (a ^ 2 + b ^ 2) * (c ^ 2 + s ^ 2) := by ring
    _ = _ := by rw [hu, mul_one]

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R2.H2 := by
  intro count force f hf hb hg hc _
  obtain ⟨d, hd, hg⟩ := hg
  obtain ⟨C, hc⟩ := hc
  obtain ⟨L, hL⟩ := eventually_atTop.mp hg
  obtain ⟨K, hK⟩ := eventually_atTop.mp hc
  let g := fun i => f (L + i)
  have hg' : StrictMono g := fun i j hij => hf (Nat.add_lt_add_left hij L)
  let S := fun n => (range n).image g
  have sub (n : ℕ) : (S n : Set ℕ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨L + i, rfl⟩
  have triple (n : ℕ) : Erdos41.NtupleCondition (S n : Set ℕ) 3 := by
    intro I J hI hJ
    exact hb I J (fun i hi => sub n (hI i hi)) (fun j hj => sub n (hJ j hj))
  have size (n : ℕ) : (S n).card = n := by
    simp only [S, card_image_of_injective _ hg'.injective, card_range]
  have nextS (n : ℕ) : S (n+1) = insert (g n) (S n) := by
    simp only [S, range_add_one, image_insert]
  have fresh (n : ℕ) : g n ∉ S n := by
    intro hn
    obtain ⟨i, hi, he⟩ := mem_image.mp hn
    exact (mem_range.mp hi).ne (hg'.injective he)
  let D := fun n => gaps (S n)
  let F := fun (n : ℕ) (t : ℝ) => (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)
  have spec (n : ℕ) (t : ℝ) : F n t = energy (S n) t := by
    simpa only [size] using spectral (triple n) t
  obtain ⟨N, hN⟩ := force (d * (L + 1)) C K (by positivity)
  have mono (n : ℕ) (_ : n < N) : D n ⊆ D (n+1) := by
    intro x hx
    obtain ⟨a, ha, b, hb', hab, he⟩ := gap_iff.mp hx
    apply gap_iff.mpr
    rw [nextS]
    exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb', hab, he⟩
  have cardD (n : ℕ) (_ : n ≤ N) : (D n).card = n.choose 2 := by
    exact (gap_card (triple n)).trans (by rw [size])
  have bound (n : ℕ) (_ : n ≤ N) (x : ℕ) (hx : x ∈ D n) :
      0 < x ∧ x ≤ (d * (L + 1) * n) ^ 3 := by
    obtain ⟨a, _, b, hb', hab, rfl⟩ := gap_iff.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb'
    have hi' := mem_range.mp hi
    refine ⟨by omega, (Nat.sub_le _ _).trans ((hL (L+i) (by omega)).trans ?_)⟩
    apply Nat.pow_le_pow_left
    rw [mul_assoc]
    exact Nat.mul_le_mul_left d (by nlinarith)
  have short (n : ℕ) (_ : n ≤ N) (k : ℕ) (hk : K ≤ k) :
      ((D n).filter fun x => x ≤ k ^ 3).card ≤ C * k ^ 2 := by
    let T := (pairs (S n)).filter fun p => p.2 ≤ p.1 + k ^ 3
    have cover : ((D n).filter fun x => x ≤ k ^ 3) ⊆ T.image (fun p => p.2 - p.1) := by
      intro x hx
      obtain ⟨hx, hsmall⟩ := mem_filter.mp hx
      obtain ⟨a, ha, b, hb', hab, rfl⟩ := gap_iff.mp hx
      exact mem_image.mpr ⟨(a,b), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb'⟩, hab⟩, by dsimp; omega⟩, rfl⟩
    refine (card_le_card cover).trans (card_image_le.trans (hK k hk T ?_))
    rintro ⟨a,b⟩ hp
    simp only [T, pairs, mem_filter, mem_product] at hp
    exact ⟨sub n hp.1.1.1, sub n hp.1.1.2, hp.1.2.ne, by dsimp; omega, hp.2⟩
  have pos (n : ℕ) (_ : n ≤ N) (t : ℝ) : 0 ≤ F n t := by
    rw [spec]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have step (n : ℕ) (_ : n < N) (t : ℝ) :
      (F (n + 1) t - F n t - 1) ^ 2 ≤ 4 * F n t := by
    rw [spec, spec, nextS]
    exact step_bound (fresh n) t
  obtain ⟨n, _, hn⟩ := hN D mono cardD bound short pos step
  have upper := count (S n) (triple n)
  rw [size] at upper
  exact (not_lt_of_ge upper) hn

end OMA.R_Erdos41_erdos_41_R2_H2_R2
