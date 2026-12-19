import OMAReductions.R_OeisA236998_conjecture_1_R2
import Mathlib

/-!
Write a squarefree input outside the multiples of 3, 7 and 10 as c*p*d,
where c is 1, 2 or 5, and p is the least prime factor after removing c.
Every prime in d is strictly larger than p. A split of c*p into two
summands with prime factors at most p therefore scales to the entire input.
The pairs (2,19) and (5,11) have elementary replacements when their
convenient witness acquires a common factor with d.

This continues the prime-factor descent in the upstream R2 of @julianibarz.
-/

namespace OMA.R_OeisA236998_conjecture_1_R2_H2_R1

private theorem scale {x y d n : ℕ} (hx : 0 < x) (hxy : x < y) (hd : 0 < d)
    (he : (x+y)*d = n) (hxd : x.Coprime d) (hyd : y.Coprime d)
    (hs : IsSquare (x.totient*y.totient)) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b=n ∧ IsSquare (a.totient*b.totient) := by
  obtain ⟨s,hs⟩ := hs
  refine ⟨x*d,y*d,Nat.mul_pos hx hd,Nat.mul_lt_mul_of_pos_right hxy hd,
    by simpa [add_mul] using he,s*d.totient,?_⟩
  rw [Nat.totient_mul hxd, Nat.totient_mul hyd]
  calc
    _ = (x.totient*y.totient)*(d.totient*d.totient) := by ring
    _ = _ := by rw [hs]; ring

private theorem coprime_of_bounds {x d p : ℕ} (hx : 0 < x)
    (hsmall : ∀ q ∈ x.primeFactors, q ≤ p)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ d → p < q) : x.Coprime d := by
  by_contra hn
  obtain ⟨q,hq,hqx,hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact (hlarge q hq hqd).not_ge (hsmall q (Nat.mem_primeFactors.mpr ⟨hq,hqx,hx.ne'⟩))

private theorem scale_smooth {x y d p n : ℕ} (hx : 0 < x) (hxy : x < y)
    (hd : 0 < d) (he : (x+y)*d=n) (hs : IsSquare (x.totient*y.totient))
    (hf : ∀ q ∈ (x*y).primeFactors, q ≤ p)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ d → p < q) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b=n ∧ IsSquare (a.totient*b.totient) := by
  have hc := coprime_of_bounds (Nat.mul_pos hx (by omega)) hf hlarge
  exact scale hx hxy hd he (hc.of_dvd_left (dvd_mul_right x y))
    (hc.of_dvd_left (dvd_mul_left y x)) hs

private theorem exceptional_38 {d : ℕ} (hd : 0 < d)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ d → 19 < q) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b=38*d ∧ IsSquare (a.totient*b.totient) := by
  by_cases h : 37 ∣ d
  · obtain ⟨e,he⟩ := h
    exact scale_smooth (x:=75) (y:=1331) (p:=19) (d:=e) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (fun q hq hqe => hlarge q hq (he ▸ dvd_mul_of_dvd_right hqe 37))
  · exact scale (x:=1) (y:=37) (by decide) (by decide) hd rfl (by simp)
      ((show Nat.Prime 37 by decide).coprime_iff_not_dvd.mpr h) (by decide +kernel)

private theorem exceptional_55 {d : ℕ} (hd : 0 < d)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ d → 11 < q) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b=55*d ∧ IsSquare (a.totient*b.totient) := by
  by_cases h : 13 ∣ d
  · obtain ⟨e,he⟩ := h
    exact scale_smooth (x:=22) (y:=693) (p:=11) (d:=e) (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (fun q hq hqe => hlarge q hq (he ▸ dvd_mul_of_dvd_right hqe 13))
  · exact scale (x:=13) (y:=42) (by decide) (by decide) hd rfl
      ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr h)
      (coprime_of_bounds (p:=11) (by decide) (by decide +kernel) hlarge) (by decide +kernel)

private theorem remove_small {n : ℕ} (hn : 8 < n) (hs : Squarefree n) (h10 : ¬10 ∣ n) :
    ∃ c m : ℕ, (c = 1 ∨ c = 2 ∨ c = 5) ∧ n = c * m ∧ 1 < m ∧ (¬ 2 ∣ m) ∧ (¬ 5 ∣ m) := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m,he⟩ := h2
    have hsm : Squarefree (2*m) := he ▸ hs
    refine ⟨2,m,Or.inr (Or.inl rfl),he,by omega,
      Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsm),?_⟩
    rintro ⟨k,hk⟩
    exact h10 ⟨k,by omega⟩
  by_cases h5 : 5 ∣ n
  · obtain ⟨m,he⟩ := h5
    have hsm : Squarefree (5*m) := he ▸ hs
    exact ⟨5,m,Or.inr (Or.inr rfl),he,by omega,
      fun h => h2 (he.symm ▸ dvd_mul_of_dvd_right h 5),
      Nat.prime_five.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsm)⟩
  exact ⟨1,n,Or.inl rfl,by simp,by omega,h2,h5⟩

/-- The finite list of prime-indexed witness types. It implies infinitely many inputs. -/
def H1 : Prop := ∀ p c : ℕ, p.Prime → 11 ≤ p → p ≤ 997 → (c=1 ∨ c=2 ∨ c=5) →
  (c,p) ≠ (2,19) → (c,p) ≠ (5,11) →
  ∃ x y : ℕ, 0<x ∧ x<y ∧ x+y=c*p ∧ IsSquare (x.totient*y.totient) ∧
    ∀ q ∈ (x*y).primeFactors, q ≤ p

/-- The same three witness types for a single large prime. -/
def H2 : Prop := ∀ p c : ℕ, p.Prime → 997 < p → (c=1 ∨ c=2 ∨ c=5) →
  ∃ x y : ℕ, 0<x ∧ x<y ∧ x+y=c*p ∧ IsSquare (x.totient*y.totient) ∧
    ∀ q ∈ (x*y).primeFactors, q ≤ p

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R2.H2 := by
  intro hfin htail n hn hsq h3 h7 h10 _
  obtain ⟨c,m,hc,he,hm,h2m,h5m⟩ := remove_small hn hsq h10
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d,hem⟩ : p ∣ m := Nat.minFac_dvd m
  have hd : 0 < d := by
    by_contra! hz
    simp [show d=0 by omega] at hem
    omega
  have hpn : p ∣ n := he.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) c
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hge : 11 ≤ p := by
    by_contra! hl
    have tiny : ∀ a : Fin 11, a.val.Prime → a.val=2 ∨ a.val=3 ∨ a.val=5 ∨ a.val=7 := by decide
    rcases tiny ⟨p,hl⟩ hp with h|h|h|h <;> change p=_ at h <;> simp_all
  have hsm : Squarefree m := (he ▸ hsq).of_mul_right
  have hpd : p.Coprime d := Nat.coprime_of_squarefree_mul (hem ▸ hsm)
  have hbig (q : ℕ) (hq : q.Prime) (hqdiv : q∣d) : p<q := by
    have hm' : q∣m := hem.symm ▸ dvd_mul_of_dvd_right hqdiv p
    have hle : p≤q := Nat.minFac_le_of_dvd hq.two_le hm'
    exact lt_of_le_of_ne hle (by rintro rfl; exact hp.coprime_iff_not_dvd.mp hpd hqdiv)
  have hnd : n = c*p*d := by rw [he,hem,mul_assoc]
  by_cases h38 : (c,p) = (2,19)
  · have hc2 : c=2 := congrArg Prod.fst h38
    have hp19 : p=19 := congrArg Prod.snd h38
    rw [hnd,hc2,hp19]
    exact exceptional_38 hd (hp19 ▸ hbig)
  by_cases h55 : (c,p) = (5,11)
  · have hc5 : c=5 := congrArg Prod.fst h55
    have hp11 : p=11 := congrArg Prod.snd h55
    rw [hnd,hc5,hp11]
    exact exceptional_55 hd (hp11 ▸ hbig)
  have wit : ∃ x y : ℕ, 0<x ∧ x<y ∧ x+y=c*p ∧ IsSquare (x.totient*y.totient) ∧
      ∀ q ∈ (x*y).primeFactors, q ≤ p := by
    by_cases hle : p≤997
    · exact hfin p c hp hge hle hc h38 h55
    · exact htail p c hp (by omega) hc
  obtain ⟨x,y,hx,hxy,hsum,hsquare,hf⟩ := wit
  exact scale_smooth hx hxy hd (by rw [hsum,← hnd]) hsquare hf hbig

end OMA.R_OeisA236998_conjecture_1_R2_H2_R1
