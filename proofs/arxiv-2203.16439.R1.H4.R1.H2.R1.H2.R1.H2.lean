import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! The Crnković family of regular Hadamard matrices, in sign form.
See D. Crnković, A series of regular Hadamard matrices, Des. Codes Cryptogr.
39 (2006), 247–251, and the first design in Section 3 of
https://hrcak.srce.hr/en/file/27943.  We use only quadratic characters.
A row in each block is expanded in the basis 1, delta, character,
and the inner product is evaluated first on the smaller field. -/
namespace Crn
open OMA.S_arxiv_2203_16439
open Finset

def delta {F : Type} [DecidableEq F] (x y : F) : ℤ := if x = y then 1 else 0

structure Kernel {F : Type} [Fintype F] [DecidableEq F]
    (K : F → F → ℤ) (e : ℤ) : Prop where
  diag : ∀ x, K x x = 0
  signs : ∀ x y, x ≠ y → K x y = 1 ∨ K x y = -1
  swap : ∀ x y, K y x = e * K x y
  sum : ∀ x, ∑ y, K x y = 0
  prod : ∀ x z, (∑ y, K x y * K z y) = (Fintype.card F : ℤ) * delta x z - 1

theorem paley {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h2 : ringChar F ≠ 2) :
    Kernel (fun x y : F => quadraticChar F (y-x)) (quadraticChar F (-1)) := by
  let χ : F → ℤ := quadraticChar F
  have hm (a b : F) : χ (a*b) = χ a * χ b := map_mul (quadraticChar F) _ _
  have hz : χ 0 = 0 := quadraticChar_zero
  have ho : χ 1 = 1 := map_one (quadraticChar F)
  have hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1 := fun _ h => quadraticChar_sq_one h
  have ht : ∑ x, χ x = 0 := quadraticChar_sum_zero h2
  refine ⟨fun x => by rw [sub_self]; exact hz,
    fun x y h => quadraticChar_dichotomy (sub_ne_zero.mpr h.symm), ?_, ?_, ?_⟩
  · intro x y
    change χ (x-y) = χ (-1) * χ (y-x)
    rw [← hm,neg_one_mul,neg_sub]
  · intro x
    exact (Equiv.sum_comp (Equiv.subRight x) χ).trans ht
  intro x z
  have R : (∑ y : F, χ (y-x) * χ (y-z)) = ∑ t : F, χ t * χ (t + (x-z)) := by
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => ?_)
    rw [Equiv.subRight_apply, show y-x+(x-z) = y-z by abel]
  change (∑ y : F, χ (y-x) * χ (y-z)) = _
  rw [R]
  by_cases h : x = z
  · subst z
    have H (t : F) : χ t * χ t = 1 - (if t=0 then (1:ℤ) else 0) := by
      by_cases ht0 : t = 0
      · simp [ht0, hz]
      · simp [ht0, ← sq, hs t ht0]
    simp [H, delta, sum_sub_distrib]
  let inv : F ≃ F := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  let perm := inv.trans
    ((Equiv.mulLeft₀ (x-z) (sub_ne_zero.mpr h)).trans (Equiv.addLeft 1))
  have H (t : F) : χ t * χ (t+(x-z)) = χ (perm t) - (if t=0 then (1:ℤ) else 0) := by
    change χ t * χ (t+(x-z)) = χ (1 + (x-z)*t⁻¹) - (if t=0 then (1:ℤ) else 0)
    by_cases h0 : t=0
    · simp [h0,hz,ho]
    · have R' : t+(x-z) = t * (1 + (x-z)*t⁻¹) := by field_simp
      rw [R',hm,← mul_assoc,← sq,hs t h0]
      simp [h0]
  simp_rw [H]
  rw [sum_sub_distrib,Equiv.sum_comp perm χ,ht]
  simp [delta,h]

theorem field_of_power (n : ℕ) (hn : IsPrimePow n) (odd : n % 2 = 1) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = n ∧ ringChar F ≠ 2 := by
  classical
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff n).mp hn
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨F,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', eq]
  · rw [ringChar.eq F p]
    rintro rfl
    have h : 2 ∣ n := eq ▸ dvd_pow_self 2 hk.ne'
    omega

private abbrev V := ℤ × ℤ × ℤ
private abbrev T := V × V × V
private abbrev Shape := ℤ × V × T × T

variable {F : Type} [Fintype F] [DecidableEq F]

private def valK (K : F → F → ℤ) (x : F) (a : V) (y : F) : ℤ :=
  a.1 + a.2.1 * delta x y + a.2.2 * K x y

private def mass (n : ℤ) (a : V) := n * a.1 + a.2.1

private def gram (n d s e : ℤ) (a b : V) : ℤ :=
  n * (a.1 * b.1) + a.1 * b.2.1 + a.2.1 * b.1 +
  d * (a.2.1 * b.2.1) + s * (a.2.2 * b.2.1) + (e*s) * (a.2.1 * b.2.2) +
  (n*d-1) * (a.2.2 * b.2.2)

private lemma sum_D (x : F) (f : F → ℤ) : (∑ y, delta x y * f y) = f x := by
  simp [delta,ite_mul]
private lemma sum_K {K : F → F → ℤ} {e : ℤ} (h : Kernel K e) (x : F) (a : V) :
    (∑ y, valK K x a y) = mass (Fintype.card F) a := by
  simp [valK, mass, sum_add_distrib, ← mul_sum,h.sum,delta]

private lemma weighted {K : F → F → ℤ} (x : F) (a : V) (f : F → ℤ) :
    (∑ y, valK K x a y * f y) =
      a.1 * (∑ y, f y) + a.2.1 * f x + a.2.2 * (∑ y, K x y * f y) := by
  simp only [valK, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, sum_D]

private lemma dot_K {K : F → F → ℤ} {e : ℤ} (h : Kernel K e) (x z : F) (a b : V) :
    (∑ y, valK K x a y * valK K z b y) =
      gram (Fintype.card F) (delta x z) (K x z) e a b := by
  rw [weighted, sum_K h]
  have C : (∑ y, K x y * valK K z b y) =
      b.2.1 * K x z + b.2.2 * ((Fintype.card F : ℤ) * delta x z - 1) := by
    simp_rw [show ∀ y, K x y * valK K z b y = valK K z b y * K x y from fun _ => mul_comm _ _]
    rw [weighted, h.sum, h.prod, show delta z x = delta x z by simp [delta, eq_comm]]
    ring
  rw [C]
  simp only [gram, mass, valK, h.swap x z, show delta z x = delta x z by simp [delta, eq_comm]]
  ring

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
variable {S : Q → Q → ℤ} {U : P → P → ℤ}

private def slice (S : Q → Q → ℤ) (x : Q) (a : T) (y : Q) : V :=
  (valK S x a.1 y, valK S x a.2.1 y, valK S x a.2.2 y)

private def tile (S : Q → Q → ℤ) (U : P → P → ℤ) (x : Q) (u : P) (a : T)
    (j : Q × P) : ℤ := valK U u (slice S x a j.1) j.2

private def area (p q : ℤ) (a : T) : ℤ := p * mass q a.1 + mass q a.2.1

private def gram2 (p q d e s t : ℤ) (a b : T) : ℤ :=
  let g := gram q d s 1
  p * g a.1 b.1 + g a.1 b.2.1 + g a.2.1 b.1 +
  e * g a.2.1 b.2.1 + t * g a.2.2 b.2.1 + (-1*t) * g a.2.1 b.2.2 +
  (p*e-1) * g a.2.2 b.2.2

private lemma sum_T (hs : Kernel S 1) (hu : Kernel U (-1)) (x : Q) (u : P) (a : T) :
    (∑ j, tile S U x u a j) = area (Fintype.card P) (Fintype.card Q) a := by
  rw [Fintype.sum_prod_type]
  simp only [tile,sum_K hu]
  change (∑ y, ((Fintype.card P : ℤ) * valK S x a.1 y + valK S x a.2.1 y)) = _
  rw [sum_add_distrib, ← mul_sum, sum_K hs, sum_K hs]
  rfl

private lemma dot_T (hs : Kernel S 1) (hu : Kernel U (-1)) (x z : Q) (u w : P) (a b : T) :
    (∑ j, tile S U x u a j * tile S U z w b j) =
    gram2 (Fintype.card P) (Fintype.card Q) (delta x z) (delta u w) (S x z) (U u w) a b := by
  rw [Fintype.sum_prod_type]
  simp only [tile, dot_K hu, gram, slice, sum_add_distrib, ← mul_sum, dot_K hs]
  rfl

private abbrev Idx (Q P : Type) := Unit ⊕ Q ⊕ (Q × P) ⊕ (Q × P)

private def row (S : Q → Q → ℤ) (U : P → P → ℤ) (x : Q) (u : P) (a : Shape) :
    Idx Q P → ℤ
  | .inl _ => a.1
  | .inr (.inl y) => valK S x a.2.1 y
  | .inr (.inr (.inl j)) => tile S U x u a.2.2.1 j
  | .inr (.inr (.inr j)) => tile S U x u a.2.2.2 j

private def total (p q : ℤ) (a : Shape) : ℤ :=
  a.1 + (mass q a.2.1 + (area p q a.2.2.1 + area p q a.2.2.2))

private def innerRow (p q d e s t : ℤ) (a b : Shape) : ℤ :=
  a.1*b.1 + (gram q d s 1 a.2.1 b.2.1 +
   (gram2 p q d e s t a.2.2.1 b.2.2.1 + gram2 p q d e s t a.2.2.2 b.2.2.2))

private lemma sum_row (hs : Kernel S 1) (hu : Kernel U (-1)) (x : Q) (u : P) (a : Shape) :
    (∑ j, row S U x u a j) = total (Fintype.card P) (Fintype.card Q) a := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, row, sum_T hs hu, sum_K hs, total]

private lemma dot_row (hs : Kernel S 1) (hu : Kernel U (-1)) (x z : Q) (u w : P) (a b : Shape) :
    (∑ j, row S U x u a j * row S U z w b j) =
      innerRow (Fintype.card P) (Fintype.card Q) (delta x z) (delta u w) (S x z) (U u w) a b := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, row, dot_T hs hu, dot_K hs, innerRow]

private def r0 : Shape :=
  (1,(1,0,0), ((-1,0,0),(0,0,0),(0,0,0)), ((1,0,0),(0,0,0),(0,0,0)))
private def r1 : Shape :=
  (1,(1,0,0), ((0,1,1),(0,0,0),(0,0,0)), ((0,-1,1),(0,0,0),(0,0,0)))
private def r2 : Shape :=
  (-1,(0,1,-1), ((0,-1,0),(1,1,0),(0,0,-1)), ((0,1,0),(0,0,1),(0,0,-1)))
private def r3 : Shape :=
  (1,(0,-1,-1), ((0,1,0),(0,0,-1),(0,0,-1)), ((0,-1,0),(1,1,0),(0,0,1)))

private def build (S : Q → Q → ℤ) (U : P → P → ℤ) (x₀ : Q) (u₀ : P) :
    Idx Q P → Idx Q P → ℤ
  | .inl _ => row S U x₀ u₀ r0
  | .inr (.inl x) => row S U x u₀ r1
  | .inr (.inr (.inl (x,u))) => row S U x u r2
  | .inr (.inr (.inr (x,u))) => row S U x u r3

private lemma options {K : F → F → ℤ} {e : ℤ} (h : Kernel K e) (x y : F) :
    (delta x y = 1 ∧ K x y = 0) ∨
    (delta x y = 0 ∧ K x y = 1) ∨ (delta x y = 0 ∧ K x y = -1) := by
  by_cases hxy : x = y
  · simp [delta, hxy, h.diag]
  · simp [delta, hxy, h.signs x y hxy]

set_option maxHeartbeats 1300000 in
private theorem signs (hs : Kernel S 1) (hu : Kernel U (-1)) (x₀ : Q) (u₀ : P) :
    ∀ i j, build S U x₀ u₀ i j = 1 ∨ build S U x₀ u₀ i j = -1 := by
  rintro (a | x | ⟨x,u⟩ | ⟨x,u⟩) (b | y | ⟨y,v⟩ | ⟨y,v⟩)
  all_goals simp [build, row, r0, r1, r2, r3, tile, slice, valK]
  all_goals rcases options hs x y with ⟨d,s⟩|⟨d,s⟩|⟨d,s⟩ <;> norm_num [d,s]
  all_goals rcases options hu u v with ⟨e,t⟩|⟨e,t⟩|⟨e,t⟩ <;> norm_num [e,t]

private theorem sums (p : ℕ) (hp : Fintype.card P = p) (hq : (Fintype.card Q : ℤ) = 2*p-1)
    (hs : Kernel S 1) (hu : Kernel U (-1)) (x₀ : Q) (u₀ : P) :
    ∀ i, ∑ j, build S U x₀ u₀ i j = ((2*p : ℕ) : ℤ) := by
  rintro (a | x | ⟨x,u⟩ | ⟨x,u⟩)
  all_goals simp [build, sum_row hs hu, total, area, mass, hp, hq, r0, r1, r2, r3] <;> ring

private lemma dx {W : Type} [DecidableEq W] (x z : W) (p : ℤ) :
    (if x = z then p else 0) = p * delta x z := by
  simp [delta,mul_ite]

private lemma dxy {W Z : Type} [DecidableEq W] [DecidableEq Z] (x z : W) (u w : Z) (p : ℤ) :
    (if x = z ∧ u = w then p else 0) = p * delta x z * delta u w := by
  by_cases h : x=z <;> simp [h, delta,mul_ite]

set_option maxHeartbeats 2400000 in
private theorem grams (p : ℕ) (hp : Fintype.card P = p) (hq : (Fintype.card Q : ℤ) = 2*p-1)
    (hs : Kernel S 1) (hu : Kernel U (-1)) (x₀ : Q) (u₀ : P) :
    ∀ i j, (∑ k, build S U x₀ u₀ i k * build S U x₀ u₀ j k) =
      if i = j then ((2*p : ℕ) : ℤ)^2 else 0 := by
  rintro (⟨⟩ | x | ⟨x,u⟩ | ⟨x,u⟩) (⟨⟩ | z | ⟨z,w⟩ | ⟨z,w⟩)
  all_goals simp [build, dot_row hs hu, hp, hq, r0, r1, r2, r3, innerRow,
     gram2, gram, dxy, dx]
  all_goals ring

theorem regular_of_kernels (p : ℕ) (hp : Fintype.card P = p) (hq : Fintype.card Q + 1 = 2*p)
    (hs : Kernel S 1) (hu : Kernel U (-1)) (x₀ : Q) (u₀ : P) :
    ∃ H : Matrix (Fin ((2*p)^2)) (Fin ((2*p)^2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2*p : ℕ) : ℤ) • (fun _ => 1) := by
  have he : Fintype.card (Idx Q P) = (2*p)^2 := by
    simp only [Idx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hp]
    nlinarith
  have hq' : (Fintype.card Q : ℤ) = 2*p-1 := by omega
  exact OMA.R_arxiv_2203_16439_R1.regular_of_rows
    (Fintype.equivFinOfCardEq he).symm (build S U x₀ u₀) (signs hs hu x₀ u₀)
    (grams p hp hq' hs hu x₀ u₀) (sums p hp hq' hs hu x₀ u₀)

theorem symmetric (q : ℕ) (hq : IsPrimePow q) (h1 : q % 4 = 1) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (S : Q → Q → ℤ),
      Fintype.card Q = q ∧ Kernel S 1 := by
  obtain ⟨Q,_,_,_,hc,h2⟩ := field_of_power q hq (by omega)
  have he : quadraticChar Q (-1) = 1 := by
    apply (quadraticChar_one_iff_isSquare (by simp)).mpr
    rw [FiniteField.isSquare_neg_one_iff,hc,h1]
    decide
  have H := paley h2
  rw [he] at H
  exact ⟨Q,inferInstance,inferInstance,_,hc,H⟩

theorem skew (p : ℕ) (hp : IsPrimePow p) (h3 : p % 4 = 3) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (U : P → P → ℤ),
      Fintype.card P = p ∧ Kernel U (-1) := by
  obtain ⟨P,_,_,_,hc,h2⟩ := field_of_power p hp (by omega)
  have he : quadraticChar P (-1) = -1 := by
    rcases quadraticChar_dichotomy (show (-1 : P) ≠ 0 by simp) with h | h
    · have h' := (quadraticChar_one_iff_isSquare (by simp)).mp h
      rw [FiniteField.isSquare_neg_one_iff,hc] at h'
      exact (h' h3).elim
    · exact h
  have H := paley h2
  rw [he] at H
  exact ⟨P,inferInstance,inferInstance,_,hc,H⟩


/-- Doubling a skew conference matrix in terms of its normalized core. -/
def doubled {I : Type} [DecidableEq I] (K : I → I → ℤ) :
    (I ⊕ Option I) → (I ⊕ Option I) → ℤ
  | .inl x, .inl y => K x y
  | .inl _, .inr none => -1
  | .inl x, .inr (some y) => K x y + delta x y
  | .inr none, .inl _ => 1
  | .inr none, .inr none => 0
  | .inr none, .inr (some _) => -1
  | .inr (some x), .inl y => K x y - delta x y
  | .inr (some _), .inr none => 1
  | .inr (some x), .inr (some y) => -K x y

lemma Kernel.doubled_core {I : Type} [Fintype I] [DecidableEq I]
    {K : I → I → ℤ} (h : Kernel K (-1)) : Kernel (doubled K) (-1) := by
  have skew (x y : I) : K y x = - K x y := by simpa using h.swap x y
  have pm (x y : I) : (K x y + delta x y = 1 ∨ K x y + delta x y = -1) ∧
      (K x y - delta x y = 1 ∨ K x y - delta x y = -1) := by
    by_cases e : x=y
    · simp [e,h.diag,delta]
    · rcases h.signs x y e with hx|hx <;> simp [hx,e,delta]
  constructor
  · rintro (x|(_|x)) <;> simp [doubled, h.diag]
  · rintro (x|(_|x)) (y|(_|y)) hn <;> simp only [doubled]
    · exact h.signs _ _ (by simpa using hn)
    · exact Or.inr trivial
    · exact (pm _ _).1
    · exact Or.inl trivial
    · exact False.elim (hn rfl)
    · exact Or.inr trivial
    · exact (pm _ _).2
    · exact Or.inl trivial
    · rcases h.signs x y (by simpa using hn) with hy|hy <;> simp [hy]
  · rintro (x|(_|x)) (y|(_|y)) <;> simp [doubled]
    all_goals have hh := skew x y
    all_goals have hd : delta x y = delta y x := by simp [delta,eq_comm]
    all_goals linarith
  · rintro (x|(_|x)) <;> simp [Fintype.sum_sum_type, Fintype.sum_option, doubled,
      sum_add_distrib, sum_sub_distrib,h.sum,delta]
  · have dl (x y : I) : ∑ z, delta x z * K y z = K y x := by simp [delta]
    have dr (x y : I) : ∑ z, K x z * delta y z = K x y := by simp [delta]
    have dd (x y : I) : ∑ z, delta x z * delta y z = delta x y := by
      simp [delta]
    have du (x : I) : ∑ z, delta x z = 1 := by simp [delta]
    rintro (x|(_|x)) (y|(_|y)) <;>
      simp only [Fintype.sum_sum_type,Fintype.sum_option,doubled,add_mul,mul_add,sub_mul,mul_sub,
        neg_mul,mul_neg,one_mul,mul_one,mul_zero,neg_neg,sum_add_distrib,sum_sub_distrib,
        sum_neg_distrib,h.prod,h.sum,dl,dr,dd,du]
    all_goals simp [delta, Fintype.card_sum, Fintype.card_option]
    all_goals first | ring1 | (rw [skew x y]; split_ifs <;> ring)

lemma repeat_double {I : Type} [Fintype I] [DecidableEq I] {K : I → I → ℤ}
    (h : Kernel K (-1)) (a : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (U : P → P → ℤ),
      Fintype.card P + 1 = 2^a * (Fintype.card I + 1) ∧ Kernel U (-1) := by
  induction a with
  | zero => exact ⟨I, inferInstance, inferInstance, K, by simp, h⟩
  | succ a ih =>
    obtain ⟨P,tP,dP,U,hc,hu⟩ := ih
    refine ⟨P ⊕ Option P,inferInstance,inferInstance,doubled U,?_,hu.doubled_core⟩
    rw [Fintype.card_sum, Fintype.card_option, pow_succ', mul_assoc, ← hc]
    omega

end Crn

open Crn in
theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1.H2 := by
  rintro p ⟨r,a,hr,h3,eq⟩ hq
  have two : 4 ∣ p+1 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨I,_,_,U,hI,hu⟩ := skew r hr h3
  obtain ⟨P,_,_,V,hc,hv⟩ := repeat_double hu a
  rw [hI,← eq] at hc
  obtain ⟨Q,_,_,S,hQ,hs⟩ := symmetric (2*p-1) hq (by omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
  exact regular_of_kernels p (by omega) (by omega) hs hv x u
