import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# Counting unit differences with three prime divisors

Project onto the smallest prime field. Cauchy applied to the fiber sizes
bounds the ordered pairs in different classes. This cancels one factor
in the totient and gives a size ratio strictly below two for a positive
unit multiplicity. Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace ThreeBound
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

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

theorem solve : ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S T : Finset (ZMod N), S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card := by
  intro N p q r a b c _ hp hq hr pq qr e S T card orbit
  have dp : p ∣ N := by
    rw [e,pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have h := unit_bound hp dp orbit
  have c1 := ((Nat.coprime_primes hp hq).mpr pq.ne).pow (a+1) (b+1)
  have c2 := ((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne).pow (a+1) (c+1)
  have c3 := ((Nat.coprime_primes hq hr).mpr qr.ne).pow (b+1) (c+1)
  have tot : p*q*r*N.totient = (p-1)*(q-1)*(r-1)*N := by
    rw [e,Nat.totient_mul (c2.mul_left c3),Nat.totient_mul c1,Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr,pow_succ p,pow_succ q,pow_succ r]
    ring
  have pos : 0<S.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at card
    exact NeZero.ne N card.symm
  apply le_of_mul_le_mul_left _ pos
  apply le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  calc
    _ = (p*q*r*N.totient)*nu S 1 := by rw [tot.trans (congrArg ((p-1)*(q-1)*(r-1)*·) card.symm)]; ring
    _ = q*r * (p * (N.totient * nu S 1)) := by ring
    _ ≤ q*r * ((p-1)*S.card^2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end ThreeBound

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := ThreeBound.solve
