import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2
import Mathlib

/-!
Remove both the formal series and the forbidden squares from the
dyadic prime pair problem in the R2 reduction of Wang's argument.
In the class 11 modulo 24, the coefficient test is precisely the
exclusion of the form 32 X² + 3 Y². A prime such as 59 shows why
the extra restriction matters even after uniqueness is proved.
-/

open PowerSeries Finset

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2_H1_R1

private lemma eighth (i : ℕ) :
    coeff i ((pentagonalSeries (ZMod 2))^8) ≠ 0 ↔
      ∃ x : ℕ, Odd x ∧ 3*i+1 = x^2 := by
  have hf : iterateFrobenius (ZMod 2) 2 3 = RingHom.id _ := by
    ext x
    exact ZMod.pow_card_pow (n := 3) x
  have he (f : PowerSeries (ZMod 2)) : f^8 = expand 8 (by decide) f := by
    have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f 3
    rw [hf, MvPowerSeries.map_id] at h
    exact h.symm
  rw [he]
  have hsq (k : ℤ) :
      3 * (8 * (pentagonal k : ℤ)) + 1 = (6*k-1)^2 := by
    nlinarith [two_mul_natCast_pentagonal k]
  constructor
  · intro hn
    have hd : 8 ∣ i := by
      by_contra h
      exact hn (coeff_expand_of_not_dvd _ _ _ h)
    obtain ⟨m, rfl⟩ := hd
    rw [coeff_expand_mul, Ne, coeff_pentagonalSeries_eq_zero_iff, not_not] at hn
    obtain ⟨k, rfl⟩ := hn
    refine ⟨(6*k-1).natAbs, Nat.odd_iff.mpr (by omega), ?_⟩
    exact_mod_cast (hsq k).trans (Int.natAbs_sq _).symm
  · rintro ⟨x, ho, hx⟩
    have h3 : x % 3 ≠ 0 := by
      have hh := congrArg (· % 3) hx
      rw [Nat.pow_mod] at hh
      intro heq
      rw [heq] at hh
      omega
    rw [Nat.odd_iff] at ho
    have h6 : ∃ k : ℤ, (6*k-1)^2 = (x : ℤ)^2 := by
      rcases (show x % 6 = 1 ∨ x % 6 = 5 by omega) with ha|ha
      · refine ⟨-((x/6 : ℕ) : ℤ), ?_⟩
        rw [show 6 * -((x/6 : ℕ) : ℤ) - 1 = -(x : ℤ) by omega, neg_sq]
      · refine ⟨((x/6 : ℕ) : ℤ)+1, ?_⟩
        rw [show 6 * (((x/6 : ℕ) : ℤ)+1) - 1 = (x : ℤ) by omega]
    obtain ⟨k, hk⟩ := h6
    have hki : i = 8*pentagonal k := by
      have hi : 3*(i : ℤ)+1 = (x : ℤ)^2 := by exact_mod_cast hx
      linarith [hsq k]
    rw [hki, coeff_expand_mul, Ne, coeff_pentagonalSeries_eq_zero_iff, not_not]
    exact ⟨k, rfl⟩

private lemma prime_test
    (jac : ∀ j : ℕ, coeff j ((pentagonalSeries (ZMod 2))^3) ≠ 0 ↔
      ∃ y : ℕ, 8*j+1 = y^2)
    (s : ℕ) (hs : s%24 = 11)
    (hu : ∃! z : ℕ × ℕ, s = 8*z.1^2 + 3*z.2^2) :
    coeff ((s-11)/24) ((pentagonalSeries (ZMod 2))^11) ≠ 0 ↔
      ¬ ∃ x y : ℕ, s = 32*x^2 + 3*y^2 := by
  let n := (s-11)/24
  have hn : s = 24*n+11 := by dsimp [n]; omega
  let E := pentagonalSeries (ZMod 2)
  let f := fun a : ℕ × ℕ => coeff a.1 (E^8) * coeff a.2 (E^3)
  have he : coeff n (E^11) = ∑ a ∈ antidiagonal n, f a := by
    rw [show (11 : ℕ) = 8 + 3 by decide, pow_add, coeff_mul]
  change coeff n (E^11) ≠ 0 ↔ _
  rw [he]
  obtain ⟨⟨x,y⟩, hxy, huniq⟩ := hu
  simp only at hxy
  have hterm (a : ℕ × ℕ) (ha : a ∈ antidiagonal n) (ha' : f a ≠ 0) :
      Odd x ∧ 3*a.1+1 = x^2 ∧ 8*a.2+1 = y^2 := by
    have hsum := mem_antidiagonal.mp ha
    obtain ⟨u, ho, hu⟩ := (eighth a.1).mp (left_ne_zero_of_mul ha')
    obtain ⟨v, hv⟩ := (jac a.2).mp (right_ne_zero_of_mul ha')
    have huv : (u,v) = (x,y) := huniq (u,v) (by dsimp only; omega)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj huv
    exact ⟨ho,hu,hv⟩
  constructor
  · intro h
    obtain ⟨a, ha, ha'⟩ := exists_ne_zero_of_sum_ne_zero h
    have ho := (hterm a ha ha').1
    rintro ⟨u,v,huv⟩
    have h := huniq (2*u,v) (by dsimp only; nlinarith)
    have h' := (Prod.mk.inj h).1
    rw [Nat.odd_iff] at ho
    omega
  · intro h
    have ho : Odd x := by
      rw [Nat.odd_iff]
      by_contra h'
      have h2 : x = 2*(x/2) := by omega
      exact h ⟨x/2, y, by rw [hxy]; nlinarith [congrArg (· ^ 2) h2]⟩
    have ha : x^2 % 3 = 1 := by omega
    have hb : y^2 % 8 = 1 := by omega
    let a := ((x^2-1)/3, (y^2-1)/8)
    have hx : 3*a.1+1 = x^2 := by dsimp [a]; omega
    have hy : 8*a.2+1 = y^2 := by dsimp [a]; omega
    have ham : a ∈ antidiagonal n := mem_antidiagonal.mpr (by omega)
    rw [sum_eq_single_of_mem a ham]
    · exact mul_ne_zero ((eighth _).mpr ⟨x,ho,hx⟩) ((jac _).mpr ⟨y,hy⟩)
    · intro b hb hne
      by_contra hne'
      obtain ⟨_, hb₁, hb₂⟩ := hterm b hb hne'
      exact hne (Prod.ext (by omega) (by omega))

def H1 : Prop := ∀ p : ℕ, p.Prime → p%24 = 11 →
  ∃! z : ℕ × ℕ, p = 8*z.1^2 + 3*z.2^2

def H2 : Prop := ∀ (Y : ℕ) (D S : Finset ℕ),
  (∀ d ∈ D, d ≤ 2*Y) → (∀ s ∈ S, s ≤ 2*Y) →
  Y*(Y.sqrt+1) ≤ 32*D.card*S.card → 2*(Y.sqrt+1) ≤ S.card →
  ∃ G : Finset (ℕ × ℕ), Y*(Y.sqrt+1) ≤ 64*G.card ∧ G ⊆ D ×ˢ S ∧
    ∀ a ∈ G, ∀ u : ℕ, a.1+a.2 ≠ 16*u^2

def H3 : Prop := ∀ j : ℕ, coeff j ((pentagonalSeries (ZMod 2))^3) ≠ 0 ↔
  ∃ y : ℕ, 8*j+1 = y^2

def H4 : Prop := ∀ t : ℕ, 25 ≤ t →
  let Y := 2^t
  ∃ D S : Finset ℕ, Y*(Y.sqrt+1) ≤ 32*D.card*S.card ∧ 2*(Y.sqrt+1) ≤ S.card ∧
    (∀ d ∈ D, d.Prime ∧ Y ≤ d ∧ d ≤ 2*Y ∧ d%24 = 5) ∧
    (∀ s ∈ S, s.Prime ∧ Y ≤ s ∧ s ≤ 2*Y ∧ s%24 = 11 ∧
      ¬ ∃ x y : ℕ, s = 32*x^2 + 3*y^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2.H1 := by
  intro rep count jac primes t ht
  obtain ⟨D,S,hprod,hsize,hd,hs⟩ := primes t ht
  obtain ⟨G,hG,hsub,havoid⟩ := count (2^t) D S
    (fun d h => (hd d h).2.2.1) (fun s h => (hs s h).2.2.1) hprod hsize
  refine ⟨G,hG,fun a ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_product.mp (hsub ha)
  obtain ⟨pd,ld,ud,rd⟩ := hd _ h₁
  obtain ⟨ps,ls,us,rs,he⟩ := hs _ h₂
  exact ⟨pd,ps,ld,ud,ls,us,rd,rs,(prime_test jac _ rs (rep _ ps rs)).mpr he,havoid _ ha⟩

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2_H1_R1
