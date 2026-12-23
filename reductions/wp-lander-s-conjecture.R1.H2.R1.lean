import OMAReductions.R_wp_lander_s_conjecture_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
An odd prime divisor gives a surjective prime-order quotient. At the prime
three the order, divided by nine, must be an Eisenstein norm. At larger
primes the nonconstant fibre counts have a prescribed correlation at every
nonzero shift. These conditions come from the actual ordered differences
of the given set.
-/

namespace OMA.R_wp_lander_s_conjecture_R1_H2_R1
open Finset OMA.S_wp_lander_s_conjecture

variable {G : Type*}

private theorem sum_three (f : ZMod 3 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  have all : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide +kernel
  have h0 : (0 : ZMod 3) ∉ ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3)) := by decide
  have h1 : (1 : ZMod 3) ∉ ({(2 : ZMod 3)} : Finset (ZMod 3)) := by decide
  rw [all, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  omega

theorem total (D : Finset G) (l : G → ZMod 3) :
    D.card = #{a ∈ D | l a = 0} + #{a ∈ D | l a = 1} + #{a ∈ D | l a = 2} := by
  have grouped := Finset.card_eq_sum_card_fiberwise (s := D) (t := Finset.univ) (f := l)
    (fun x _ => Finset.mem_univ (l x))
  exact grouped.trans (sum_three (fun i => #{a ∈ D | l a = i}))

variable [Group G] [Fintype G] [DecidableEq G]

/-- The cyclic correlation at any nonzero shift counts ordered differences
in the corresponding quotient class. -/
theorem correlation {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {D : Finset G} {lam : ℕ} (hD : IsDifferenceSet D lam) (l : G → Q)
    (hom : ∀ a b, l (a*b⁻¹) = l a - l b) (t : Q) (ht : t ≠ 0) :
    (∑ i, #{a ∈ D | l a = i+t} * #{a ∈ D | l a = i}) = lam * #{g : G | l g = t} := by
  classical
  let P := (D.product D).filter fun ab => l ab.1 - l ab.2 = t
  let U := (Finset.univ : Finset G).filter fun g => l g = t
  have split (i : Q) : (P.filter fun ab => l ab.2 = i) =
      (D.filter fun a => l a = i+t).product (D.filter fun b => l b = i) := by
    ext ⟨a,b⟩
    simp only [P, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩, hab⟩, hi⟩
      refine ⟨⟨ha, ?_⟩, hb, hi⟩
      simpa [hi, add_comm] using sub_eq_iff_eq_add.mp hab
    · rintro ⟨⟨ha,hai⟩, hb, hi⟩
      exact ⟨⟨⟨ha,hb⟩, by rw [hai,hi]; abel⟩, hi⟩
  have byLabel : P.card = ∑ i, #{a ∈ D | l a = i+t} * #{a ∈ D | l a = i} := by
    calc
      P.card = ∑ i : Q, (P.filter fun ab => l ab.2 = i).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun ab : G×G => l ab.2) (fun _ _ => Finset.mem_univ _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [split, Finset.product_eq_sprod, Finset.card_product]
  have identity : l 1 = 0 := by simpa using hom 1 1
  have lands : (P : Set (G×G)).MapsTo (fun ab => ab.1*ab.2⁻¹) U := by
    intro ab hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hom _ _).trans (Finset.mem_filter.mp hab).2⟩
  have each (g : G) (hg : g ∈ U) : (P.filter fun ab => ab.1*ab.2⁻¹ = g).card = lam := by
    have lab : l g = t := (Finset.mem_filter.mp hg).2
    have non : g ≠ 1 := by
      rintro rfl
      exact ht (lab.symm.trans identity)
    have same : (P.filter fun ab => ab.1*ab.2⁻¹ = g) =
        (D.product D).filter fun ab => ab.1*ab.2⁻¹ = g := by
      ext ⟨a,b⟩
      simp only [P, Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨hab, eq⟩
        exact ⟨⟨hab, (hom a b).symm.trans ((congrArg l eq).trans lab)⟩, eq⟩
    rw [same]
    exact hD g non
  rw [← byLabel, Finset.card_eq_sum_card_fiberwise lands]
  change (∑ g ∈ U, (P.filter fun ab => ab.1*ab.2⁻¹ = g).card) = lam * U.card
  calc
    _ = ∑ _g ∈ U, lam := Finset.sum_congr rfl each
    _ = _ := by simp [mul_comm]

theorem label_one_incidence {D : Finset G} {lam : ℕ} (hD : IsDifferenceSet D lam)
    (l : G → ZMod 3) (hom : ∀ a b, l (a*b⁻¹) = l a - l b) :
    #{a ∈ D | l a = 1} * #{a ∈ D | l a = 0} + #{a ∈ D | l a = 2} * #{a ∈ D | l a = 1} + #{a ∈ D | l a = 0} * #{a ∈ D | l a = 2} =
      lam * #{g : G | l g = 1} := by
  exact (sum_three (fun i => #{a ∈ D | l a = i+1} * #{a ∈ D | l a = i})).symm.trans
    (correlation hD l hom 1 one_ne_zero)

/-- All three fibre counts have the same residue, including for non-surjective
labels. No commutativity of the original group is needed. -/
theorem fibre_residues {D : Finset G} {lam : ℕ} (hD : IsDifferenceSet D lam)
    (hk : 3 ∣ D.card) (hl : 3 ∣ lam) (l : G → ZMod 3)
    (hom : ∀ a b, l (a*b⁻¹) = l a - l b) :
    #{a ∈ D | l a = 0} % 3 = #{a ∈ D | l a = 1} % 3 ∧ #{a ∈ D | l a = 1} % 3 = #{a ∈ D | l a = 2} % 3 := by
  let a := #{a ∈ D | l a = 0}
  let b := #{a ∈ D | l a = 1}
  let c := #{a ∈ D | l a = 2}
  have sum : 3 ∣ a+b+c := (total D l) ▸ hk
  have cross : 3 ∣ b*a+c*b+a*c := by
    change 3 ∣ #{a ∈ D | l a = 1} * #{a ∈ D | l a = 0} + #{a ∈ D | l a = 2} * #{a ∈ D | l a = 1} + #{a ∈ D | l a = 0} * #{a ∈ D | l a = 2}
    rw [label_one_incidence hD l hom]
    exact dvd_mul_of_dvd_left hl _
  have sums : (a : ZMod 3)+b+c = 0 := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr sum
  have products : (b : ZMod 3)*a+c*b+a*c = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      (show ((b*a+c*b+a*c : ℕ) : ZMod 3) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr cross)
  have residues : ∀ x y z : ZMod 3, x+y+z=0 → y*x+z*y+x*z=0 → x=y ∧ y=z := by decide +kernel
  obtain ⟨ab,bc⟩ := residues a b c sums products
  exact ⟨(ZMod.natCast_eq_natCast_iff' ..).mp ab, (ZMod.natCast_eq_natCast_iff' ..).mp bc⟩

/-- The usual difference-set parameter identity in a form without truncated subtraction. -/
theorem parameter_count {D : Finset G} {lam : ℕ} (hD : IsDifferenceSet D lam) :
    D.card * D.card + lam = D.card + lam * Fintype.card G := by
  classical
  let F (g : G) := ((D.product D).filter fun ab => ab.1*ab.2⁻¹ = g).card
  have diag : (D.product D).filter (fun ab => ab.1*ab.2⁻¹ = 1) = D.diag := by
    ext ⟨a,b⟩
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_diag,
      mul_inv_eq_one]
    grind
  have atId : F 1 = D.card := by
    change ((D.product D).filter fun ab => ab.1*ab.2⁻¹ = 1).card = D.card
    rw [diag, Finset.diag_card]
  have grouped : (D.product D).card = ∑ g, F g :=
    Finset.card_eq_sum_card_fiberwise (f := fun ab : G×G => ab.1*ab.2⁻¹) (fun _ _ => Finset.mem_univ _)
  rw [Finset.product_eq_sprod, Finset.card_product,
    ← Finset.add_sum_erase Finset.univ F (Finset.mem_univ (1:G)), atId] at grouped
  have nonId : (∑ g ∈ (Finset.univ : Finset G).erase 1, F g) = (Fintype.card G - 1)*lam := by
    calc
      _ = ∑ _g ∈ (Finset.univ : Finset G).erase 1, lam :=
        Finset.sum_congr rfl (fun g hg => hD g (Finset.mem_erase.mp hg).1)
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ (1:G))]
  rw [nonId] at grouped
  have enough : 1 ≤ Fintype.card G := Fintype.card_pos
  have eq : (Fintype.card G - 1) * lam + lam = lam * Fintype.card G := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel enough, mul_comm]
  omega

omit [DecidableEq G] in
/-- Right translation identifies any two fibres of a surjective group map. -/
theorem equal_fibres {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (l : G → Q) (hom : ∀ a b, l (a*b⁻¹) = l a - l b) (surj : Function.Surjective l) (i : Q) :
    Fintype.card G = Fintype.card Q * #{g : G | l g = i} := by
  classical
  have equal (j : Q) : #{g : G | l g = j} = #{g : G | l g = i} := by
    obtain ⟨z,hz⟩ := surj (i-j)
    have mulLabel (x : G) : l (x*z) = l x + l z := by
      have e := hom (x*z) z
      rw [mul_inv_cancel_right] at e
      exact sub_eq_iff_eq_add.mp e.symm
    apply Finset.card_bij (fun x _ => x*z)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mulLabel, (Finset.mem_filter.mp hx).2, hz]; abel⟩
    · intro x _ y _ eq
      exact mul_right_cancel eq
    · intro y hy
      refine ⟨y*z⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      rw [hom, (Finset.mem_filter.mp hy).2, hz]
      abel
  calc
    Fintype.card G = ∑ j, #{g : G | l g = j} := by
      simpa only [Finset.card_univ] using
        Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := l)
          (fun x _ => Finset.mem_univ (l x))
    _ = ∑ _j : Q, #{g : G | l g = i} := Finset.sum_congr rfl (fun j _ => equal j)
    _ = _ := by simp

/-- The order of a difference set with a quotient of order three is an
Eisenstein norm, with witnesses given by the differences of its fibre counts. -/
theorem eisenstein_norm {D : Finset G} {lam : ℕ} (hD : IsDifferenceSet D lam)
    (l : G → ZMod 3) (hom : ∀ a b, l (a*b⁻¹) = l a - l b) (surj : Function.Surjective l) :
    let x := (#{a ∈ D | l a = 0} : ℤ) - #{a ∈ D | l a = 2}
    let y := (#{a ∈ D | l a = 1} : ℤ) - #{a ∈ D | l a = 2}
    (D.card : ℤ) - lam = x^2-x*y+y^2 := by
  dsimp only
  have size := parameter_count hD
  have groupSize := equal_fibres l hom surj 1
  rw [ZMod.card] at groupSize
  rw [groupSize, total D l] at size
  have cs := label_one_incidence hD l hom
  change _ = lam * #{g : G | l g = 1} at cs
  have a := congrArg (fun n : ℕ => (n : ℤ)) size
  have b := congrArg (fun n : ℕ => (n : ℤ)) cs
  push_cast at a b
  rw [total D l]
  push_cast
  nlinarith only [a,b]

/-- The normalized order is still an Eisenstein norm. -/
theorem normalized_norm {D : Finset G} {lam : ℕ} (hD : IsDifferenceSet D lam)
    (hk : 3 ∣ D.card) (hl : 3 ∣ lam) (l : G → ZMod 3)
    (hom : ∀ a b, l (a*b⁻¹) = l a - l b) (surj : Function.Surjective l) :
    ∃ m n : ℤ, (D.card : ℤ) - lam = 9 * (m^2-m*n+n^2) := by
  obtain ⟨hab,hbc⟩ := fibre_residues hD hk hl l hom
  have hx : (3 : ℤ) ∣ (#{a ∈ D | l a = 0} : ℤ) - #{a ∈ D | l a = 2} := by omega
  have hy : (3 : ℤ) ∣ (#{a ∈ D | l a = 1} : ℤ) - #{a ∈ D | l a = 2} := by omega
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m,n, ?_⟩
  rw [eisenstein_norm hD l hom surj, hm, hn]
  ring

/-- A nontrivial difference set cannot be equidistributed in a prime quotient. -/
theorem nonconstant_profile {p : ℕ} (hp : p.Prime) {D : Finset G} {lam : ℕ}
    (hD : IsDifferenceSet D lam) (hk : lam < D.card) (l : G → ZMod p)
    (hom : ∀ a b, l (a*b⁻¹) = l a - l b) (surj : Function.Surjective l) :
    ∃ i j, #{a ∈ D | l a = i} ≠ #{a ∈ D | l a = j} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! all
  let c := #{a ∈ D | l a = 0}
  have uniform (i : ZMod p) : #{a ∈ D | l a = i} = c := all i 0
  have sized : D.card = p*c := by
    calc
      D.card = ∑ i : ZMod p, #{a ∈ D | l a = i} :=
        Finset.card_eq_sum_card_fiberwise (s := D) (t := Finset.univ) (f := l) (fun x _ => Finset.mem_univ (l x))
      _ = ∑ _i : ZMod p, c := Finset.sum_congr rfl (fun i _ => uniform i)
      _ = _ := by simp [ZMod.card]
  have groups := equal_fibres l hom surj 1
  rw [ZMod.card] at groups
  have cross := correlation hD l hom 1 (one_ne_zero : (1 : ZMod p) ≠ 0)
  simp only [uniform, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at cross
  have scaled := congrArg (fun n : ℕ => p*n) cross
  have param := parameter_count hD
  rw [sized, groups] at param
  rw [sized] at hk
  nlinarith only [scaled,param,hk]

/-- The numerical profile on a prime quotient, in terms of the original group order. -/
theorem prime_correlation {p : ℕ} [NeZero p] (hp : p.Prime) {D : Finset G} {lam : ℕ}
    (hD : IsDifferenceSet D lam) (l : G → ZMod p)
    (hom : ∀ a b, l (a*b⁻¹) = l a - l b) (surj : Function.Surjective l) (t : ZMod p) (ht : t ≠ 0) :
    (∑ i, #{a ∈ D | l a = i+t} * #{a ∈ D | l a = i}) = lam * (Fintype.card G / p) := by
  have size := equal_fibres l hom surj t
  rw [ZMod.card] at size
  rw [correlation hD l hom t ht, size, Nat.mul_div_cancel_left _ hp.pos]

section Abelian
variable {A : Type*} [CommGroup A] [Fintype A]

/-- Any prime divisor of the order of a finite abelian group gives a
surjective prime-order quotient, expressed in additive coordinates. -/
theorem prime_label {p : ℕ} (hp : p.Prime) (hv : p ∣ Fintype.card A) :
    ∃ l : A → ZMod p, (∀ a b, l (a*b⁻¹) = l a - l b) ∧ Function.Surjective l := by
  classical
  obtain ⟨ι, inst, n, large, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let (i : ι) : NeZero (n i) := ⟨by have := large i; omega⟩
  have card : Fintype.card A = ∏ i, n i := by
    simpa only [Fintype.card_pi, Fintype.card_multiplicative, ZMod.card] using Fintype.card_congr e.toEquiv
  rw [card] at hv
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff n).mp hv
  let C := ZMod.castHom hi (ZMod p)
  let l (a : A) := C ((e a i).toAdd)
  refine ⟨l, ?_, ?_⟩
  · intro a b
    dsimp only [l]
    rw [map_mul, map_inv]
    change C ((e a i).toAdd + - (e b i).toAdd) = _
    rw [← sub_eq_add_neg, map_sub]
  · intro y
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective hi y
    let v := Function.update (fun j : ι => (1 : Multiplicative (ZMod (n j)))) i (Multiplicative.ofAdd x)
    refine ⟨e.symm v, ?_⟩
    simpa [l,v,C] using hx

variable [DecidableEq A]

theorem abelian_residue {D : Finset A} {lam : ℕ} (hD : IsDifferenceSet D lam)
    (hv : 3 ∣ Fintype.card A) (hk : 3 ∣ D.card) (hl : 3 ∣ lam) :
    ((D.card : ℤ)-lam) % 27 = 0 ∨ ((D.card : ℤ)-lam) % 27 = 9 := by
  obtain ⟨l,hom,surj⟩ := prime_label Nat.prime_three hv
  obtain ⟨u,v,huv⟩ := normalized_norm hD hk hl l hom surj
  have residues : ∀ a b : ZMod 3, a^2-a*b+b^2=0 ∨ a^2-a*b+b^2=1 := by decide +kernel
  have cast : ((u^2-u*v+v^2 : ℤ) : ZMod 3) = (u : ZMod 3)^2-u*v+v^2 := by push_cast; rfl
  rcases residues u v with h | h
  · have div : (3 : ℤ) ∣ u^2-u*v+v^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (cast.trans h)
    omega
  · have div : (3 : ℤ) ∣ (u^2-u*v+v^2)-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, cast, h, Int.cast_one, sub_self]
    omega
end Abelian

/-- For the prime 3 it suffices to treat orders equal to nine times an
Eisenstein norm. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam : ℕ),
    Odd (Fintype.card G) → IsDifferenceSet D lam → 0 < lam → lam < D.card →
    2 * D.card ≤ Fintype.card G → 3 ∣ Fintype.card G → 3 ∣ D.card → 3 ∣ lam →
    12 ≤ Fintype.card G →
    (∃ x y : ℤ, (D.card : ℤ)-lam = 9*(x^2-x*y+y^2)) →
    ∀ P : Sylow 3 G, ¬ IsCyclic (P : Subgroup G)

/-- For primes at least five, the remaining group problem has an explicit
nonconstant prime-quotient profile with all of its nonzero correlations fixed. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam p : ℕ) [NeZero p],
    Odd (Fintype.card G) → 5 ≤ p → IsDifferenceSet D lam → 0 < lam → lam < D.card →
    2 * D.card ≤ Fintype.card G → p.Prime → p ∣ Fintype.card G →
    p ∣ D.card → p ∣ lam → 4*p ≤ Fintype.card G →
    (∃ l : G → ZMod p, (∀ a b, l (a*b⁻¹) = l a - l b) ∧ Function.Surjective l ∧
      (∃ i j, #{a ∈ D | l a = i} ≠ #{a ∈ D | l a = j}) ∧
      (∀ t : ZMod p, t ≠ 0 → (∑ i, #{a ∈ D | l a = i+t}*#{a ∈ D | l a = i}) = lam*(Fintype.card G/p))) →
    ∀ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)

theorem main : H1 → H2 → OMA.R_wp_lander_s_conjecture_R1.H2 := by
  intro hThree hLarge G _ _ _ D lam p oddV oddP hD pos smaller half hp hv hk hl large P
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨l,hom,surj⟩ := prime_label hp hv
  by_cases h3 : p = 3
  · subst p
    exact hThree G D lam oddV hD pos smaller half hv hk hl large
      (normalized_norm hD hk hl l hom surj) P
  · have ge : 5 ≤ p := by
      obtain ⟨a,ha⟩ := oddP
      have hge := hp.two_le
      omega
    exact hLarge G D lam p oddV ge hD pos smaller half hp hv hk hl large
      ⟨l,hom,surj,nonconstant_profile hp hD smaller l hom surj,prime_correlation hp hD l hom surj⟩ P

end OMA.R_wp_lander_s_conjecture_R1_H2_R1
