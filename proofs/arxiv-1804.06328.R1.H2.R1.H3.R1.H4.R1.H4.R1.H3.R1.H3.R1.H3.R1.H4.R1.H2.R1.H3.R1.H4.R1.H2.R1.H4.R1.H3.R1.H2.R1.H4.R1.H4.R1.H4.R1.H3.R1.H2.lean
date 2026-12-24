import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Counting pairs outside a residue class

Use divisibility of individual populations, the exact nonzero difference
count and its lower bound from units. Handle the two limiting triples
by integrality of class sizes and the directed count.
-/

namespace LargestPrimeBound

private lemma numbers {p q r s e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p<q) (qr : q<r) (lt : r<p*q) (sz : s=p*q*r)
    (pos : 0<d) (dv : r∣d) (de : r∣e)
    (ed : p*(q-1)*(r-1)≤e) (low : (p-1)*(q-1)≤d)
    (bound : e^2+s*((r-1)*d) ≤ s^2) : False := by
  have p2 := hp.two_le
  have q3 : 3≤q := by omega
  have r5 : 5≤r := by
    by_contra! h
    have e : r=4 := by omega
    rw [e] at hr
    norm_num at hr
  have sp : 0<s := by rw [sz]; positivity
  have dr := Nat.le_of_dvd pos dv
  have qstep : q+2≤r := by
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
    omega
  by_cases sm : q=3
  · have a : p=2 := by omega
    have b : r=5 := by rw [sm,a] at lt;omega
    subst p q r s
    norm_num at ed bound de dr
    have g : 20≤e := by omega
    nlinarith
  have q5 : 5≤q := by
    by_contra! h
    have e : q=4 := by omega
    rw [e] at hq
    norm_num at hq
  have r7 : 7≤r := by omega
  by_cases two : p=2
  · subst p
    have m : (q+1)*r ≤ (r-1)*d := Nat.mul_le_mul (by omega) dr
    have k : (2*(q-1)*(r-1))^2+2*q*r*((q+1)*r) ≤ (2*q*r)^2 := by
      rw [← sz]
      exact le_trans (Nat.add_le_add (Nat.pow_le_pow_left ed 2) (Nat.mul_le_mul_left s m)) bound
    have h : 2*(q-1)*(r-1)^2 ≤ q*r^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*(q-1))
      have qc : q=q-1+1 := by omega
      generalize q-1=a at k ⊢ qc
      rw [qc] at k ⊢
      nlinarith only [k]
    have big := Nat.mul_le_mul (by omega : 4*q ≤ 5*(q-1))
      (Nat.pow_le_pow_left (by omega : 6*r ≤ 7*(r-1)) 2)
    nlinarith only [big,h,show 0<q*r^2 by positivity]
  have p3 : 3≤p := by omega
  by_cases small : r≤7
  · have a : r=7 := by omega
    have b : q=5 := by omega
    have c : p=3 := by
      by_contra! h
      have e : p=4 := by omega
      rw [e] at hp
      norm_num at hp
    subst p q r s
    norm_num at ed bound dv low
    have g : 14≤d := by omega
    nlinarith
  have r11 : 11≤r := by
    by_contra! h
    have r8 : 8≤r := by omega
    interval_cases r <;> norm_num at hr
  have b : 8*(q*r) ≤ 11*((q-1)*(r-1)) := by
    have h := Nat.mul_le_mul (by omega : 4*q ≤ 5*(q-1))
      (by omega : 10*r ≤ 11*(r-1))
    nlinarith only [h]
  have big : 8*s ≤ 11*e := by
    rw [sz]
    nlinarith only [Nat.mul_le_mul_left p b,ed]
  have c := Nat.mul_le_mul (by omega : 2*p ≤ 3*(p-1)) b
  have m : 16*s ≤ 33*((r-1)*d) := by
    rw [sz]
    nlinarith only [c,Nat.mul_le_mul_left (r-1) low]
  nlinarith only [bound,Nat.pow_le_pow_left big 2,Nat.mul_le_mul_left s m,sq_pos_of_pos sp]

open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma counts {N r : ℕ} [NeZero N] [NeZero r]
    (hr : r.Prime) (dv : r ∣ N) (S : Finset (ZMod N)) (d : ℕ)
    (us : ∀ u : (ZMod N)ˣ, nu S u=1)
    (c : ZMod N) :
    let f := ZMod.castHom dv (ZMod r)
    (∀ u : ZMod r, u≠0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card=S.card*d) →
    N.totient ≤ S.card*((r-1)*d) ∧
      (S.filter fun x => x.val%r=c.val%r).card^2+S.card*((r-1)*d) ≤ S.card^2 := by
  classical
  intro f count
  have : Nontrivial (ZMod r) := ⟨0,1,fun e => hr.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  let R := (univ : Finset (ZMod r)).erase 0
  let g := fun z : ZMod N × ZMod N => f z.1-f z.2
  let K := (S ×ˢ S).filter fun z => g z≠0
  have size : K.card=S.card*((r-1)*d) := by
    have mem : ∀ z ∈ K, g z ∈ R := fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2,mem_univ _⟩
    rw [card_eq_sum_card_fiberwise (s:=K) (t:=R) (f:=g) mem]
    have v (t : ZMod r) (ht : t∈R) : (K.filter fun z => g z=t).card = S.card*d := by
      have ne := (mem_erase.mp ht).1
      have eq : (K.filter fun z => g z=t) = (S ×ˢ S).filter fun z => g z=t := by
        ext z
        simp only [K,mem_filter]
        grind
      rw [eq]
      exact count t ne
    rw [sum_const_nat v,show R.card = r-1 by unfold R; rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]]
    ring
  let D := univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))
  let U := (S ×ˢ S).filter fun z => z.1-z.2 ∈ D
  have hu : U.card = N.totient := by
    have dsize : D.card = N.totient := by
      unfold D
      rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
    rw [card_eq_sum_card_fiberwise (s:=U) (t:=D) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2), ← dsize,show D.card = ∑ _x ∈ D, (1:ℕ) by simp]
    refine sum_congr rfl fun y hy => ?_
    have eq : (U.filter fun z => z.1-z.2=y) =
        (S ×ˢ S).filter fun z => y=z.1-z.2 := by
      ext z
      simp only [U,mem_filter]
      grind
    rw [eq]
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact us u
  have sub : U ⊆ K := by
    intro z hz
    obtain ⟨u,_,v⟩ := mem_image.mp (mem_filter.mp hz).2
    have w : IsUnit (f (z.1-z.2)) := by rw [← v]; exact u.isUnit.map f
    rw [map_sub] at w
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,w.ne_zero⟩
  refine ⟨by rw [← size,← hu]; exact card_le_card sub,?_⟩
  let E := S.filter fun x => x.val%r=c.val%r
  have dis : Disjoint (E ×ˢ E) K := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨x,y⟩ := mem_product.mp hz
    apply (mem_filter.mp h).2
    apply sub_eq_zero.mpr
    apply ZMod.val_injective r
    have cast (w : ZMod N) : (f w).val=w.val%r := by
      rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
    rw [cast,cast,(mem_filter.mp x).2,(mem_filter.mp y).2]
  have sub2 : E ×ˢ E ∪ K ⊆ S ×ˢ S := union_subset
    (product_subset_product (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hc := card_le_card sub2
  rw [card_union_of_disjoint dis,size,card_product,card_product,← pow_two,← pow_two] at hc
  exact hc

theorem solve : ∀ (N p q r : ℕ) [NeZero N] [NeZero r], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=(p*q*r)^2 → r<p*q →
    ∀ (S : Finset (ZMod N)) (d : ℕ), S.card=p*q*r →
    (∀ u : (ZMod N)ˣ, nu S u=1) → 0<d → r∣d →
    ∀ (dv : r∣N), let f := ZMod.castHom dv (ZMod r)
    (∀ u : ZMod r, u≠0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card=S.card*d) →
    ∀ c : ZMod N, r ∣ (S.filter fun x => x.val%r=c.val%r).card →
      ¬ p*N.totient ≤ (p-1)*S.card*(S.filter fun x => x.val%r=c.val%r).card := by
  intro N p q r _ _ hp hq hr pq qr n lt S d sz us pos dv rd f unif c de E
  obtain ⟨le,bd⟩ := counts hr rd S d us c unif
  have cp := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left 2 |>.pow_right 2
  have cq := ((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne).pow_left 2 |>.pow_right 2
  have cr := ((Nat.coprime_primes hq hr).mpr qr.ne).pow_left 2 |>.pow_right 2
  have phi : N.totient=S.card*((p-1)*(q-1)*(r-1)) := by
    rw [sz,n,mul_pow,mul_pow,Nat.totient_mul (cq.mul_left cr),Nat.totient_mul cp,
      Nat.totient_prime_pow hp (by decide),Nat.totient_prime_pow hq (by decide),
      Nat.totient_prime_pow hr (by decide)]
    norm_num
    ring
  have sp : 0<S.card := by
    have := hp.pos
    have := hq.pos
    have := hr.pos
    rw [sz]
    positivity
  apply numbers hp hq hr pq qr lt sz pos dv de _ _ bd
  · rw [phi] at E
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) sp)
    exact le_trans (le_of_eq (by ring)) E
  · rw [phi] at le
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hr.one_lt)
    rw [mul_comm (r-1) ((p-1)*(q-1))]
    exact Nat.le_of_mul_le_mul_left le sp

end LargestPrimeBound

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := LargestPrimeBound.solve
