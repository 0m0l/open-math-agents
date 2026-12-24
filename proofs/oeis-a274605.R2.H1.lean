import OMAReductions.R_oeis_a274605_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a274605.R1.H1.lean (via LTS Wiki)
-- The endpoints in @longvvy's first branch are used here. We count the
-- union by prime exponents and their intersections, excluding 1 throughout.

namespace PowerGap
open Finset OMA.S_oeis_a274605
open scoped Classical

private noncomputable def P (e : ℕ) :=
  (Ico 2 503284375).filter (fun x => ∃ a : ℕ, a^e = x)

private lemma memP {e x : ℕ} : x ∈ P e ↔
    (2 ≤ x ∧ x < 503284375) ∧ ∃ a : ℕ, a^e = x := by
  simp only [P, Finset.mem_filter, Finset.mem_Ico]

private lemma base_ge {a e : ℕ} (h : 2 ≤ a^e) : 2 ≤ a := by
  by_contra! h'
  have := Nat.pow_le_pow_left (show a ≤ 1 by omega) e
  rw [one_pow] at this
  omega

private lemma exp_lt {a e : ℕ} (h : 2 ≤ a^e ∧ a^e < 503284375) : e < 29 := by
  by_contra! h'
  have : 2^29 ≤ a^e := (Nat.pow_le_pow_right (by decide : 0 < 2) h').trans
    (Nat.pow_le_pow_left (base_ge h.1) e)
  omega

private lemma large {e : ℕ} (h : 29 ≤ e) : P e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hb,a,rfl⟩ := memP.mp hx
  exact (exp_lt hb).not_ge h

private lemma cap {e f : ℕ} (h : e.Coprime f) : P e ∩ P f = P (e*f) := by
  ext x
  rw [mem_inter, memP, memP, memP]
  constructor
  · rintro ⟨⟨hx,a,rfl⟩,_,b,hb⟩
    obtain ⟨c,hc,_⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow h hb.symm
    exact ⟨hx,c,by rw [hc, mul_comm, pow_mul]⟩
  · rintro ⟨hx,a,rfl⟩
    exact ⟨⟨hx,a^f,by rw [← pow_mul, mul_comm]⟩,hx,a^e,(pow_mul a e f).symm⟩

private lemma size {e n : ℕ} (he : 0 < e) (lo : n^e < 503284375)
    (hi : 503284375 ≤ (n+1)^e) : (P e).card = n-1 := by
  have E : P e = (Icc 2 n).image (fun a : ℕ => a^e) := by
    ext x
    rw [memP, mem_image]
    constructor
    · rintro ⟨h,a,rfl⟩
      refine ⟨a, mem_Icc.mpr ⟨base_ge h.1, ?_⟩,rfl⟩
      by_contra! hu
      exact h.2.not_ge (hi.trans (Nat.pow_le_pow_left hu e))
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨l,u⟩ := mem_Icc.mp ha
      exact ⟨⟨l.trans (Nat.le_self_pow he.ne' _), (Nat.pow_le_pow_left u _).trans_lt lo⟩, a,rfl⟩
  rw [E, card_image_of_injective _ (Nat.pow_left_injective he.ne'), Nat.card_Icc]
  omega

private noncomputable def U := P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13 ∪ P 17 ∪ P 19 ∪ P 23

private lemma piece {f a c : ℕ} (T : Finset ℕ) (hT : T.card = a)
    (h : (T ∩ P f).card = c) (hf : 0 < f) {b : ℕ} (lo : b^f < 503284375)
    (hi : 503284375 ≤ (b+1)^f) : (T ∪ P f).card = a + (b-1) - c := by
  have t := card_union_add_card_inter T (P f)
  rw [hT,h,size hf lo hi] at t
  omega

private lemma count3 : (P 2 ∪ P 3).card = 23200 := by
  have hh : ((P 2) ∩ P 3).card = 27 := by
    rw [cap (by decide : Nat.Coprime 2 3)]
    rw [size (e:=2*3) (n:=28) (by decide) (by decide) (by decide)]
  exact piece (b:=795) _ (size (n:=22434) (by decide) (by decide) (by decide)) hh (by decide) (by decide) (by decide)

private lemma count5 : (P 2 ∪ P 3 ∪ P 5).card = 23245 := by
  have hh : ((P 2 ∪ P 3) ∩ P 5).card = 8 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 5),
        cap (by decide : Nat.Coprime 3 5)]
    rw [card_union_of_disjoint (by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hb,a,rfl⟩ := memP.mp hx
      obtain ⟨b,hb'⟩ := (memP.mp hy).2
      obtain ⟨c,hc,_⟩ := Nat.exists_eq_pow_of_pow_eq_pow (.inl (by decide : 2*5 ≠ 0)) hb'.symm
      rw [hc, ← pow_mul] at hb
      exact (exp_lt hb).not_ge (by decide))]
    rw [size (e:=2*5) (n:=7) (by decide) (by decide) (by decide),
        size (e:=3*5) (n:=3) (by decide) (by decide) (by decide)]
  exact piece (b:=54) _ (count3) hh (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private lemma count7 : (P 2 ∪ P 3 ∪ P 5 ∪ P 7).card = 23257 := by
  have hh : ((P 2 ∪ P 3 ∪ P 5) ∩ P 7).card = 4 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 7),
        cap (by decide : Nat.Coprime 3 7),
        cap (by decide : Nat.Coprime 5 7)]
    simp only [large (by decide : 29 ≤ 5*7), union_empty]
    rw [card_union_of_disjoint (by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hb,a,rfl⟩ := memP.mp hx
      obtain ⟨b,hb'⟩ := (memP.mp hy).2
      obtain ⟨c,hc,_⟩ := Nat.exists_eq_pow_of_pow_eq_pow (.inl (by decide : 2*7 ≠ 0)) hb'.symm
      rw [hc, ← pow_mul] at hb
      exact (exp_lt hb).not_ge (by decide))]
    rw [size (e:=2*7) (n:=4) (by decide) (by decide) (by decide),
        size (e:=3*7) (n:=2) (by decide) (by decide) (by decide)]
  exact piece (b:=17) _ (count5) hh (by decide) (by decide) (by decide)

private lemma count11 : (P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11).card = 23261 := by
  have hh : ((P 2 ∪ P 3 ∪ P 5 ∪ P 7) ∩ P 11).card = 1 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 11),
        cap (by decide : Nat.Coprime 3 11),
        cap (by decide : Nat.Coprime 5 11),
        cap (by decide : Nat.Coprime 7 11)]
    simp only [large (by decide : 29 ≤ 3*11), large (by decide : 29 ≤ 5*11), large (by decide : 29 ≤ 7*11), union_empty]
    rw [size (e:=2*11) (n:=2) (by decide) (by decide) (by decide)]
  exact piece (b:=6) _ (count7) hh (by decide) (by decide) (by decide)

private lemma count13 : (P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13).card = 23263 := by
  have hh : ((P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11) ∩ P 13).card = 1 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 13),
        cap (by decide : Nat.Coprime 3 13),
        cap (by decide : Nat.Coprime 5 13),
        cap (by decide : Nat.Coprime 7 13),
        cap (by decide : Nat.Coprime 11 13)]
    simp only [large (by decide : 29 ≤ 3*13), large (by decide : 29 ≤ 5*13), large (by decide : 29 ≤ 7*13), large (by decide : 29 ≤ 11*13), union_empty]
    rw [size (e:=2*13) (n:=2) (by decide) (by decide) (by decide)]
  exact piece (b:=4) _ (count11) hh (by decide) (by decide) (by decide)

private lemma count17 : (P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13 ∪ P 17).card = 23265 := by
  have hh : ((P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13) ∩ P 17).card = 0 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 17),
        cap (by decide : Nat.Coprime 3 17),
        cap (by decide : Nat.Coprime 5 17),
        cap (by decide : Nat.Coprime 7 17),
        cap (by decide : Nat.Coprime 11 17),
        cap (by decide : Nat.Coprime 13 17)]
    simp only [large (by decide : 29 ≤ 2*17), large (by decide : 29 ≤ 3*17), large (by decide : 29 ≤ 5*17), large (by decide : 29 ≤ 7*17), large (by decide : 29 ≤ 11*17), large (by decide : 29 ≤ 13*17), union_empty, card_empty]
  exact piece (b:=3) _ (count13) hh (by decide) (by decide) (by decide)

private lemma count19 : (P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13 ∪ P 17 ∪ P 19).card = 23266 := by
  have hh : ((P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13 ∪ P 17) ∩ P 19).card = 0 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 19),
        cap (by decide : Nat.Coprime 3 19),
        cap (by decide : Nat.Coprime 5 19),
        cap (by decide : Nat.Coprime 7 19),
        cap (by decide : Nat.Coprime 11 19),
        cap (by decide : Nat.Coprime 13 19),
        cap (by decide : Nat.Coprime 17 19)]
    simp only [large (by decide : 29 ≤ 2*19), large (by decide : 29 ≤ 3*19), large (by decide : 29 ≤ 5*19), large (by decide : 29 ≤ 7*19), large (by decide : 29 ≤ 11*19), large (by decide : 29 ≤ 13*19), large (by decide : 29 ≤ 17*19), union_empty, card_empty]
  exact piece (b:=2) _ (count17) hh (by decide) (by decide) (by decide)

private lemma count23 : (P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13 ∪ P 17 ∪ P 19 ∪ P 23).card = 23267 := by
  have hh : ((P 2 ∪ P 3 ∪ P 5 ∪ P 7 ∪ P 11 ∪ P 13 ∪ P 17 ∪ P 19) ∩ P 23).card = 0 := by
    simp only [union_inter_distrib_right]
    rw [cap (by decide : Nat.Coprime 2 23),
        cap (by decide : Nat.Coprime 3 23),
        cap (by decide : Nat.Coprime 5 23),
        cap (by decide : Nat.Coprime 7 23),
        cap (by decide : Nat.Coprime 11 23),
        cap (by decide : Nat.Coprime 13 23),
        cap (by decide : Nat.Coprime 17 23),
        cap (by decide : Nat.Coprime 19 23)]
    simp only [large (by decide : 29 ≤ 2*23), large (by decide : 29 ≤ 3*23), large (by decide : 29 ≤ 5*23), large (by decide : 29 ≤ 7*23), large (by decide : 29 ≤ 11*23), large (by decide : 29 ≤ 13*23), large (by decide : 29 ≤ 17*23), large (by decide : 29 ≤ 19*23), union_empty, card_empty]
  exact piece (b:=2) _ (count19) hh (by decide) (by decide) (by decide)

set_option maxHeartbeats 800000 in
private lemma in_u {x : ℕ} : x ∈ U ↔ 2 ≤ x ∧ x < 503284375 ∧ IsPerfectPower x := by
  constructor
  · have one {e : ℕ} (h : x ∈ P e) (he : 2 ≤ e) :
        2 ≤ x ∧ x < 503284375 ∧ IsPerfectPower x := by
      obtain ⟨⟨l,u⟩,a,rfl⟩ := memP.mp h
      exact ⟨l,u,by omega,a,e,he,rfl⟩
    simp only [U, mem_union]
    intro h
    rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)|h <;> exact one h (by decide)
  · rintro ⟨l,u,_,a,b,hb,rfl⟩
    have hu := exp_lt ⟨l,u⟩
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpb : p ∣ b := Nat.minFac_dvd b
    have hq : p < 29 := (Nat.le_of_dvd (by omega) hpb).trans_lt hu
    have hm : a^b ∈ P p := by
      refine memP.mpr ⟨⟨l,u⟩,?_⟩
      obtain ⟨c,hc⟩ := hpb
      exact ⟨a^c, by rw [← pow_mul,hc,mul_comm]⟩
    have possible (v : Fin 29) : v.val.Prime →
        v.val=2 ∨ v.val=3 ∨ v.val=5 ∨ v.val=7 ∨ v.val=11 ∨
        v.val=13 ∨ v.val=17 ∨ v.val=19 ∨ v.val=23 := by
      revert v
      decide
    have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 :=
      possible ⟨p,hq⟩ hp
    simp only [U, mem_union]
    rcases cases with h|h|h|h|h|h|h|h|h <;> rw [h] at hm
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
    · exact Or.inl (Or.inl (Or.inr hm))
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm

set_option maxRecDepth 4096 in
private lemma powerRank : Nat.count IsPerfectPower 503284375 = 23268 := by
  rw [Nat.count_eq_card_filter_range]
  have h : (range 503284375).filter IsPerfectPower = insert 1 U := by
    ext x
    rw [mem_filter, mem_range, mem_insert, in_u]
    constructor
    · rintro ⟨b,h⟩
      have := h.1
      by_cases e : x = 1
      · exact Or.inl e
      · exact Or.inr ⟨by omega,b,h⟩
    · rintro (rfl | ⟨_,u,w⟩)
      · exact ⟨by decide,by decide,1,2,le_rfl,by decide⟩
      · exact ⟨u,w⟩
  rw [h,card_insert_of_notMem (by rw [in_u]; omega)]
  have hu : U.card = 23267 := count23
  rw [hu]

-- Only a lower bound for the predecessor is needed. The square 22434²
-- lies below the next term, hence is no greater than the predecessor.
set_option maxHeartbeats 800000 in
private lemma gap (q : ℕ) (l : 503284356 < q) (u : q < 503284375) : ¬ q.Prime := by
  have check : ∀ i : Fin 18, ∃ d : Fin 16520, 2 ≤ d.val ∧ d.val ∣ 503284357 + i.val := by
    intro i
    fin_cases i
    · exact ⟨29, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨83, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨127, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨23, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨16519, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  let i : Fin 18 := ⟨q - 503284357, by omega⟩
  obtain ⟨d,hd,dvd⟩ := check i
  rw [show 503284357 + i.val = q by dsimp [i]; omega] at dvd
  exact Nat.not_prime_of_dvd_of_lt dvd hd (by omega)

end PowerGap

open OMA.S_oeis_a274605 PowerGap
open scoped Classical
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a274605_R2.H1 := by
  have top : pp (23268+1) = 503284375 := by
    change Nat.nth IsPerfectPower 23268 = 503284375
    rw [← PowerGap.powerRank]
    exact Nat.nth_count ⟨by decide,55,5,by decide,by decide⟩
  have low : 503284356 ≤ pp 23268 :=
    Nat.le_nth_of_lt_nth_succ (p := IsPerfectPower) (k := 23267)
      (by change 503284356 < pp (23268+1); rw [top]; decide)
      ⟨by decide,22434,2,le_rfl,by decide⟩
  rintro ⟨q,hq,l,u⟩
  rw [top] at u
  exact PowerGap.gap q (low.trans_lt l) u hq
