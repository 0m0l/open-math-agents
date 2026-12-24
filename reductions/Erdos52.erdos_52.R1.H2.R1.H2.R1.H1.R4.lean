import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1_H2_R1

/-!
## Gcd profiles of dense coprime pairs

Fix a nonzero product xy. For every other representation uv, the identity
|u| gcd(y,v) = |y| gcd(x,u) recovers u up to sign from two observed gcds.
Thus a large set of elements with short gcd profiles already gives enough
distinct products by counting on its square.

If u and v are coprime, each observed gcd in this encoding is a unitary
divisor of its reference factor. A popular coprime product therefore needs
at least one long unitary profile. After discarding the short total profiles,
the other endpoint either also has many unitary divisors or exhibits many
nonunitary divisors. All divisors counted here occur as gcds with members
of the original set. The two remaining bounds concern these two situations.
-/

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1_H1_R4

private lemma recover {x y u v : ℤ} (h : u * v = x * y) :
    u.natAbs * y.natAbs.gcd v.natAbs = x.natAbs.gcd u.natAbs * y.natAbs := by
  have e := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul] at e
  rw [← Nat.gcd_mul_left, e, Nat.gcd_comm, Nat.gcd_mul_right]

private lemma fiber_bound (E : Finset (ℤ × ℤ)) (x y : ℤ) (hn : x * y ≠ 0)
    (A B : Finset ℕ) (h : ∀ p ∈ E, p.1 * p.2 = x * y ∧
      x.natAbs.gcd p.1.natAbs ∈ A ∧ y.natAbs.gcd p.2.natAbs ∈ B) :
    E.card ≤ 2 * (A.card * B.card) := by
  let code (p : ℤ × ℤ) :=
    (decide (0 ≤ p.1), x.natAbs.gcd p.1.natAbs, y.natAbs.gcd p.2.natAbs)
  have bound : E.card ≤ ((univ : Finset Bool) ×ˢ (A ×ˢ B)).card := by
    apply card_le_card_of_injOn code
    · intro p hp
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr (h p hp).2⟩
    intro p hp q hq he
    simp only [code, Prod.mk.injEq] at he
    obtain ⟨hs, ha, hb⟩ := he
    have ep := (h p hp).1
    have eq := (h q hq).1
    have abs : p.1.natAbs = q.1.natAbs := by
      apply mul_right_cancel₀ (ne_of_gt (Nat.gcd_pos_of_pos_left q.2.natAbs
        (Int.natAbs_pos.mpr (right_ne_zero_of_mul hn))))
      rw [← hb, recover ep, ha, ← recover eq, hb]
    have first : p.1 = q.1 := by
      by_cases hp' : 0 ≤ p.1 <;> by_cases hq' : 0 ≤ q.1 <;>
        simp [hp', hq'] at hs <;> omega
    refine Prod.ext first ?_
    have nz : p.1 ≠ 0 := left_ne_zero_of_mul (show p.1 * p.2 ≠ 0 by rw [ep]; exact hn)
    apply mul_left_cancel₀ nz
    rw [ep, first, eq]
  simpa only [card_product, card_univ, Fintype.card_bool] using bound

private lemma unitary {x u v : ℕ} (hx : x ≠ 0) (hc : u.Coprime v) (hd : x ∣ u*v) :
    (x.gcd u).Coprime (x / x.gcd u) := by
  have he : x.gcd u * x.gcd v = x := by
    rw [← hc.gcd_mul, Nat.gcd_eq_left hd]
  have div : x / x.gcd u = x.gcd v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left u (Nat.pos_of_ne_zero hx))
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), he]
  rw [div]
  exact hc.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

private lemma low_bound (S L : Finset ℤ) (m M : ℕ) (hm : 1 ≤ m) (hn : 0 < S.card)
    (hM : (S * S).card ≤ M) (hl : S.card ≤ 32 * L.card)
    (hL : ∀ x ∈ L, x ∈ S ∧ x ≠ 0 ∧
      (S.image (fun u => x.natAbs.gcd u.natAbs)).card ^ (2*m) ≤ S.card) :
    S.card ^ (2*m-1) ≤ (2048*M) ^ m := by
  let D (x : ℤ) := S.image (fun u => x.natAbs.gcd u.natAbs)
  obtain ⟨a,ha,top⟩ := L.exists_max_image (fun x => (D x).card) (card_pos.mp (by omega))
  let B := (D a).card
  have hB : B ^ (2*m) ≤ S.card := (hL a ha).2.2
  have bound : (L ×ˢ L).card ≤ 2 * (B * B) * (S * S).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => p.1 * p.2)
    · intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_mul.mpr ⟨_,(hL _ hx).1,_,(hL _ hy).1,rfl⟩
    intro z _
    let E := (L ×ˢ L).filter (fun p => p.1 * p.2 = z)
    change E.card ≤ _
    rcases E.eq_empty_or_nonempty with he | ⟨p,hp⟩
    · simp [he]
    obtain ⟨hxy,hz⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine (fiber_bound E p.1 p.2 (mul_ne_zero (hL _ hx).2.1 (hL _ hy).2.1)
      (D p.1) (D p.2) ?_).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (top _ hx) (top _ hy)))
    intro q hq
    obtain ⟨huv,he⟩ := mem_filter.mp hq
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact ⟨he.trans hz.symm, mem_image_of_mem _ (hL _ hu).1, mem_image_of_mem _ (hL _ hv).1⟩
  rw [card_product] at bound
  have small : S.card ^ 2 ≤ 2048*M * B^2 := by
    calc
      _ ≤ (32 * L.card)^2 := Nat.pow_le_pow_left hl _
      _ = 1024 * (L.card * L.card) := by ring
      _ ≤ 1024 * (2 * (B * B) * M) :=
        Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_left _ hM))
      _ = _ := by ring
  have raised := Nat.pow_le_pow_left small m
  rw [← pow_mul, mul_pow, ← pow_mul] at raised
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
  exact raised.trans (Nat.mul_le_mul_left _ hB)
private lemma large_side {a b m N : ℕ} (h : N < (2 * (a * b)) ^ m) :
    N < (2*a) ^ (2*m) ∨ N < (2*b) ^ (2*m) := by
  rcases le_total a b with hab | hba
  · right
    rw [pow_mul]
    exact h.trans_le (Nat.pow_le_pow_left (by nlinarith) _)
  · left
    rw [pow_mul]
    exact h.trans_le (Nat.pow_le_pow_left (by nlinarith) _)

private lemma coprime_side (S : Finset ℤ) (m : ℕ) (x y : ℤ) (hn : x * y ≠ 0) :
    let C := (S ×ˢ S).filter (fun p => p.1 * p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
    let D (z : ℤ) := S.image (fun u => z.natAbs.gcd u.natAbs)
    let W (z : ℤ) := (D z).filter (fun d => d.Coprime (z.natAbs / d))
    S.card < (C.filter (fun p => p.1 * p.2 = x * y)).card ^ m →
      S.card < (2*(W x).card) ^ (2*m) ∨ S.card < (2*(W y).card) ^ (2*m) := by
  intro C D W heavy
  apply large_side
  apply heavy.trans_le
  apply Nat.pow_le_pow_left
  apply fiber_bound _ x y hn
  intro p hp
  obtain ⟨hc,he⟩ := mem_filter.mp hp
  obtain ⟨hmem,_,hcop⟩ := mem_filter.mp hc
  obtain ⟨hu,hv⟩ := mem_product.mp hmem
  have e := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul] at e
  refine ⟨he, mem_filter.mpr ⟨mem_image_of_mem _ hu, ?_⟩,
    mem_filter.mpr ⟨mem_image_of_mem _ hv, ?_⟩⟩
  · exact unitary (Int.natAbs_ne_zero.mpr (left_ne_zero_of_mul hn)) hcop
      (by rw [e]; exact dvd_mul_right _ _)
  · exact unitary (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hn)) hcop.symm
      (by rw [mul_comm, e]; exact dvd_mul_left _ _)

/-- Many pairs with two long unitary profiles. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
  let U := S ×ˢ S
  let C := U.filter (fun p => p.1 * p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
  let P := C.filter (fun p =>
    S.card < (U.filter (fun q => q.1 + q.2 = p.1 + p.2)).card ^ m ∧
    S.card < (C.filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)
  let D (z : ℤ) := S.image (fun u => z.natAbs.gcd u.natAbs)
  let W (z : ℤ) := (D z).filter (fun d => d.Coprime (z.natAbs / d))
  let rich (z : ℤ) := S.card < (2*(W z).card) ^ (2*m)
  (S + S).card ≤ M → (S * S).card ≤ M →
  S.card ^ (2*m+1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
  (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 + p.2 = x + y)).card ∧
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 * p.2 = x * y)).card)).card) →
  S.card ^ 2 ≤ 8 * P.card →
  S.card ^ 2 ≤ 32 * (P.filter (fun p => rich p.1 ∧ rich p.2)).card →
  S.card ^ (2*m-1) ≤ (A*M) ^ m

/-- Many pairs with a long unitary profile opposite a long nonunitary profile. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
  let U := S ×ˢ S
  let C := U.filter (fun p => p.1 * p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
  let P := C.filter (fun p =>
    S.card < (U.filter (fun q => q.1 + q.2 = p.1 + p.2)).card ^ m ∧
    S.card < (C.filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)
  let D (z : ℤ) := S.image (fun u => z.natAbs.gcd u.natAbs)
  let W (z : ℤ) := (D z).filter (fun d => d.Coprime (z.natAbs / d))
  let rich (z : ℤ) := S.card < (2*(W z).card) ^ (2*m)
  let V (z : ℤ) := (D z).filter (fun d => ¬ d.Coprime (z.natAbs / d))
  let mixed (z : ℤ) := ¬ rich z ∧ S.card < (2*(V z).card) ^ (2*m)
  (S + S).card ≤ M → (S * S).card ≤ M →
  S.card ^ (2*m+1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
  (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 + p.2 = x + y)).card ∧
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 * p.2 = x * y)).card)).card) →
  S.card ^ 2 ≤ 8 * P.card →
  S.card ^ 2 ≤ 32 * (P.filter (fun p =>
    (rich p.1 ∧ mixed p.2) ∨ (mixed p.1 ∧ rich p.2))).card →
  S.card ^ (2*m-1) ≤ (A*M) ^ m

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1.H1 := by
  intro both cross m hm
  obtain ⟨a,_,ha⟩ := both m hm
  obtain ⟨b,_,hb⟩ := cross m hm
  let A := 2048 + a + b
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro S M U C hs hp he hr hd
  have lift_bound {c : ℕ} (hc : c ≤ A) (h : S.card ^ (2*m-1) ≤ (c*M) ^ m) :
      S.card ^ (2*m-1) ≤ (A*M) ^ m :=
    h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right M hc) m)
  by_cases hz : S.card = 0
  · rw [hz, zero_pow (by omega : 2*m-1 ≠ 0)]
    exact Nat.zero_le _
  let P := C.filter (fun p =>
    S.card < (U.filter (fun q => q.1 + q.2 = p.1 + p.2)).card ^ m ∧
    S.card < (C.filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)
  let D (z : ℤ) := S.image (fun u => z.natAbs.gcd u.natAbs)
  let W (z : ℤ) := (D z).filter (fun d => d.Coprime (z.natAbs / d))
  let rich (z : ℤ) := S.card < (2*(W z).card) ^ (2*m)
  let V (z : ℤ) := (D z).filter (fun d => ¬ d.Coprime (z.natAbs / d))
  let mixed (z : ℤ) := ¬ rich z ∧ S.card < (2*(V z).card) ^ (2*m)
  let L := S.filter (fun z => z ≠ 0 ∧ (D z).card ^ (2*m) ≤ S.card)
  by_cases hl : S.card ≤ 32 * L.card
  · exact lift_bound (by dsimp [A]; omega : 2048 ≤ A)
      (low_bound S L m M hm (Nat.pos_of_ne_zero hz) hp hl fun _ h => mem_filter.mp h)
  change S.card ^ 2 ≤ 8 * P.card at hd
  have other (z : ℤ) (h : z ∈ S) (hn : z ≠ 0) (hout : z ∉ L) (hw : ¬ rich z) : mixed z := by
    refine ⟨hw, ?_⟩
    have large : S.card < (D z).card ^ (2*m) :=
      lt_of_not_ge fun hle => hout (mem_filter.mpr ⟨h,hn,hle⟩)
    have sum : (W z).card + (V z).card = (D z).card :=
      card_filter_add_card_filter_not (s := D z) (fun d => d.Coprime (z.natAbs / d))
    have w : 2*(W z).card < (D z).card := by
      by_contra! hle
      exact hw (large.trans_le (Nat.pow_le_pow_left hle _))
    exact large.trans_le (Nat.pow_le_pow_left (by omega) _)
  let B := P.filter (fun p => rich p.1 ∧ rich p.2)
  let T := P.filter (fun p => (rich p.1 ∧ mixed p.2) ∨ (mixed p.1 ∧ rich p.2))
  have cover : P ⊆ (L ×ˢ S ∪ S ×ˢ L) ∪ (B ∪ T) := by
    intro p h
    obtain ⟨hc,_,heavy⟩ := mem_filter.mp h
    obtain ⟨hu,hn,_⟩ := mem_filter.mp hc
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    by_cases hxl : p.1 ∈ L
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hxl,hy⟩))
    by_cases hyl : p.2 ∈ L
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hx,hyl⟩))
    apply mem_union_right
    by_cases hboth : rich p.1 ∧ rich p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hboth⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨h,?_⟩
    rcases coprime_side S m p.1 p.2 hn heavy with hw | hw
    · exact Or.inl ⟨hw,other _ hy (right_ne_zero_of_mul hn) hyl (fun h' => hboth ⟨hw,h'⟩)⟩
    · exact Or.inr ⟨other _ hx (left_ne_zero_of_mul hn) hxl (fun h' => hboth ⟨h',hw⟩),hw⟩
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [card_product, card_product, mul_comm S.card L.card] at count
  have loss : 32 * (L.card * S.card) < S.card^2 := by
    rw [← mul_assoc, sq]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hl) (Nat.pos_of_ne_zero hz)
  by_cases big : S.card^2 ≤ 32 * B.card
  · exact lift_bound (by dsimp [A]; omega : a ≤ A) (ha S M hs hp he hr hd big)
  have rest : S.card^2 ≤ 32 * T.card := by omega
  exact lift_bound (by dsimp [A]; omega : b ≤ A) (hb S M hs hp he hr hd rest)

end OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1_H1_R4
