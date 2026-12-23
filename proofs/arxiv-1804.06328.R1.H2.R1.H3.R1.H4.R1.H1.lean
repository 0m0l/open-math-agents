import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Ordered differences in distinct classes

Primitivity provides a pair separated modulo both primes. Unit invariance
then gives a lower bound for the number of ordered pairs separated modulo p.
The corresponding upper bound follows from Cauchy applied to class sizes.
See Malikiosis, arXiv:1704.04183, section 7 for the classical setting.
-/

namespace TwoPrimes
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma unit_hit {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dp : p ∣ N) (dq : q ∣ N) (e : N=p^(a+1)*q^(b+1))
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    0 < nu S 1 := by
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod q)
  have goal (x y : ZMod N) (hx : x∈S) (hy : y∈S) (tf : f x ≠ f y)
      (tg : g x ≠ g y) : 0 < nu S 1 := by
    have cop {r : ℕ} (hr : r.Prime) (d : r ∣ N)
        (ne : ZMod.castHom d (ZMod r) x ≠ ZMod.castHom d (ZMod r) y) :
        (x-y).val.Coprime r := by
      apply Nat.Coprime.symm
      apply hr.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [← map_sub,← ZMod.natCast_zmod_val (x-y),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    have hh : (x-y).val.Coprime N := (congrArg (Nat.Coprime (x-y).val) e).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨(cop hp dp tf).pow_right _,(cop hq dq tg).pow_right _⟩)
    have h : IsUnit (x-y) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hh
    rw [← orbit h.unit 1,mul_one,h.unit_spec]
    exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  obtain ⟨x,hx⟩ := non
  obtain ⟨y,hy,fy⟩ := split hp dp hs (x:=x)
  obtain ⟨z,hz,gz⟩ := split hq dq hs (x:=x)
  by_cases gy : g y = g x
  · by_cases fz : f z = f x
    · exact goal y z hy hz (by rw [fz]; exact fy) (by rw [gy]; exact Ne.symm gz)
    · exact goal z x hz hx fz gz
  · exact goal y x hy hx fy gy

omit [NeZero N] in
private lemma pair_count {p : ℕ} [NeZero p] (f : ZMod N → ZMod p) :
    S.card^2 ≤ p * ((S ×ˢ S).filter fun z => f z.1=f z.2).card := by
  let A (t : ZMod p) := S.filter fun x => f x=t
  let Y := (S ×ˢ S).filter fun z => f z.1=f z.2
  have sy : Y.card = ∑ t : ZMod p, (A t).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=fun z => f z.1)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun t _ => ?_
    have id : (Y.filter fun z => f z.1=t) = A t ×ˢ A t := by
      ext z
      simp only [A,Y,mem_filter,mem_product]
      grind
    rw [id,card_product,pow_two]
  have sx : S.card = ∑ t, (A t).card :=
    card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1:ℕ)) (fun t => (A t).card)
  change S.card^2 ≤ p * Y.card
  rw [sx,sy]
  simpa [ZMod.card] using h

private lemma unit_bound {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    p * (N.totient * nu S 1) ≤ (p-1)*S.card^2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ⟨0,1,fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  let f := ZMod.castHom d (ZMod p)
  let D := univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))
  let U := (S ×ˢ S).filter fun z => z.1-z.2 ∈ D
  let Y := (S ×ˢ S).filter fun z => f z.1=f z.2
  have hu : U.card = N.totient * nu S 1 := by
    have dsize : D.card = N.totient := by
      unfold D
      rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
    rw [card_eq_sum_card_fiberwise (s:=U) (t:=D) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2), ← dsize, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    have eq : (U.filter fun z => z.1-z.2=y) =
        (S ×ˢ S).filter fun z => y=z.1-z.2 := by
      ext z
      simp only [U,mem_filter]
      grind
    rw [eq]
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    simpa only [mul_one,nu] using orbit u 1
  have dis : Disjoint U Y := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨u,_,v⟩ := mem_image.mp (mem_filter.mp hz).2
    have w : IsUnit (f (z.1-z.2)) := by rw [← v]; exact u.isUnit.map f
    rw [map_sub,(mem_filter.mp h).2,sub_self] at w
    exact w.ne_zero rfl
  have sub : U ∪ Y ⊆ S ×ˢ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis,hu,card_product,← pow_two] at hc
  have equal : S.card^2 ≤ p * Y.card := pair_count f
  have e := Nat.mul_le_mul_left p hc
  rw [mul_add] at e
  rw [Nat.sub_mul,one_mul]
  omega

theorem solve : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p < q →
    N=p^(a+1)*q^(b+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    0 < nu S 1 ∧ (q-1)*nu S 1*N ≤ q*S.card^2 := by
  intro N p q a b _ hp hq lt e S non hs orbit
  have dp : p ∣ N := by
    rw [e,pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dq : q ∣ N := by
    rw [e,pow_succ q]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨unit_hit hp hq dp dq e non hs orbit,?_⟩
  have h := unit_bound hp dp orbit
  have cop := (Nat.coprime_primes hp hq).mpr lt.ne
  have tot : p*q*N.totient = (p-1)*(q-1)*N := by
    rw [e,Nat.totient_mul ((cop.pow_left _).pow_right _), Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq,pow_succ p,pow_succ q]
    ring
  apply le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  calc
    _ = (p*q*N.totient)*nu S 1 := by rw [tot]; ring
    _ = q * (p * (N.totient * nu S 1)) := by ring
    _ ≤ q * ((p-1)*S.card^2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end TwoPrimes

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1.H1 := TwoPrimes.solve
