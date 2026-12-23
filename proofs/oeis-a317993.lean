/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mradon1337 (upstream commit 7579faff8f8b9759d477ca7c4befd9ece6f56de6).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a317993.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a317993

namespace UF
open Finset
abbrev U (n : ℕ) := (ZMod n)ˣ
abbrev C (n : ℕ) := Multiplicative (ZMod n)
def rel : Setoid GrpCat.{0} where
  r A B := Nonempty (A ≃* B)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
def Cl := Quotient rel
def cl (G : Type) [Group G] : Cl := Quotient.mk rel (GrpCat.of G)
lemma eqcl {G H : Type} [Group G] [Group H] : cl G = cl H ↔ Nonempty (G ≃* H) := Quotient.eq
instance : CommMonoid Cl where
  mul := Quotient.map₂ (fun A B : GrpCat => GrpCat.of (A × B)) (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨e.prodCongr f⟩)
  one := cl PUnit
  mul_assoc := by rintro ⟨A⟩ ⟨B⟩ ⟨C⟩; exact Quotient.sound ⟨MulEquiv.prodAssoc⟩
  one_mul := by rintro ⟨A⟩; exact Quotient.sound ⟨MulEquiv.uniqueProd⟩
  mul_one := by rintro ⟨A⟩; exact Quotient.sound ⟨MulEquiv.prodUnique⟩
  mul_comm := by rintro ⟨A⟩ ⟨B⟩; exact Quotient.sound ⟨MulEquiv.prodComm⟩
abbrev u (n : ℕ) := cl (U n)
abbrev c (n : ℕ) := cl (C n)
lemma cc (n : ℕ) [NeZero n] : Nat.card (C n) = n := by change Nat.card (ZMod n) = n; simp [Nat.card_eq_fintype_card]
lemma cu (n : ℕ) [NeZero n] : Nat.card (U n) = n.totient := by simp [U, Nat.card_eq_fintype_card]
lemma umul {a b : ℕ} (h : a.Coprime b) : u (a*b) = u a * u b := eqcl.mpr ⟨(Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits⟩
lemma cmul {a b : ℕ} (h : a.Coprime b) : c (a*b) = c a * c b := eqcl.mpr ⟨(ZMod.chineseRemainder h).toAddEquiv.toMultiplicative⟩
lemma onecl {G : Type} [Group G] [Subsingleton G] : cl G = 1 := by
  let : Unique G := uniqueOfSubsingleton 1
  exact eqcl.mpr ⟨MulEquiv.ofUnique⟩
lemma uPP {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (e : ℕ) : u (p^(e+1)) = c (p-1) * c (p^e) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p-1) := ⟨by have := hp.two_le; omega⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp h2 (e+1)
  have hc : Nat.Coprime (p-1) p := by nth_rw 2 [← Nat.sub_one_add_one hp.ne_zero]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [← cmul (hc.pow_right e)]
  exact eqcl.mpr ⟨mulEquivOfCyclicCardEq (by rw [cu,cc,Nat.totient_prime_pow_succ hp,mul_comm])⟩
lemma twoPow (e : ℕ) : u (2^(e+2)) = c 2 * c (2^e) := by
  let N := 2^(e+2)
  let f : U N := ZMod.unitOfCoprime 5 (show Nat.Coprime 5 N from (by decide : Nat.Coprime 5 2).pow_right _)
  let g : U N := -1
  have hd : 4 ∣ N := by exact pow_dvd_pow 2 (show 2 ≤ e+2 by omega)
  let π := ZMod.unitsMap hd
  have hf : π f = 1 := by
    apply Units.ext; change ZMod.castHom hd (ZMod 4) (5 : ZMod N) = 1; rw [map_ofNat]; decide
  have hg : π g = -1 := by
    apply Units.ext; change ZMod.castHom hd (ZMod 4) (-1) = -1; rw [map_neg, map_one]
  have hne : (1 : U 4) ≠ -1 := by decide
  have hgf : g ≠ 1 := by intro h; exact hne (by simpa [h] using hg)
  have nf : Nat.card (Subgroup.zpowers f) = 2^e := by
    rw [Nat.card_zpowers, ← orderOf_injective (Units.coeHom _) Units.val_injective]; simpa [f,N] using ZMod.orderOf_five e
  have ng : Nat.card (Subgroup.zpowers g) = 2 := by rw [Nat.card_zpowers]; exact orderOf_eq_prime (by simp [g]) hgf
  have hh : (Subgroup.zpowers g).IsComplement' (Subgroup.zpowers f) := by
    apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [nf,ng,cu, Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]; omega
    · rw [Subgroup.disjoint_def]; rintro x ⟨i, rfl⟩ ⟨j,hj⟩
      have hi := congrArg π hj; simp [hf,hg] at hi
      rcases Int.even_or_odd i with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · simp [g, ← two_mul, zpow_mul]
      · exact (hne (by simpa [zpow_add,zpow_mul] using hi)).elim
  let h : Subgroup.zpowers g × Subgroup.zpowers f ≃* U N :=
    { Equiv.ofBijective _ hh with map_mul' := fun x y => by change (_ * _) * (_ * _) = (_ * _) * (_ * _); ac_rfl }
  apply eqcl.mpr
  exact ⟨h.symm.trans (.prodCongr (mulEquivOfCyclicCardEq (ng.trans (cc 2).symm)) (mulEquivOfCyclicCardEq (nf.trans (cc _).symm)))⟩
lemma ut (d : ℕ) : u (2^d) = c (if d ≥ 2 then 2 else 1) * c (2^(d-2)) := by
  have h1 : c 1 = 1 := onecl
  match d with
  | 0 => simpa [h1] using (show u 1 = 1 from onecl)
  | 1 => simpa [h1] using (show u 2 = 1 from onecl)
  | e+2 => simpa using twoPow e
abbrev rt (r : ℕ) (G : Type) [Group G] := {x : G // x^r = 1}
lemma roots (r : ℕ) : ∃ R : Cl →* ℕ, ∀ n, 0 < n → R (c n) = n.gcd r := by
  let R : Cl →* ℕ := {
    toFun := Quotient.lift (fun G : GrpCat => Nat.card (rt r G)) (by
      rintro A B ⟨e⟩; apply Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => ?_)); simp [← map_pow])
    map_one' := Nat.card_unique
    map_mul' := by
      rintro ⟨A⟩ ⟨B⟩
      let e : rt r (A × B) ≃ rt r A × rt r B := {
        toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
        invFun := fun x => ⟨(x.1,x.2),Prod.ext x.1.2 x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      exact (Nat.card_congr e).trans (Nat.card_prod _ _) }
  refine ⟨R, fun n hn => ?_⟩
  let : NeZero n := ⟨hn.ne'⟩
  change Nat.card (powMonoidHom r : C n →* C n).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, cc]
def ann (r : ℕ) : Cl → Prop := Quotient.lift (fun G : GrpCat => ∀ x : G, x^r=1) (by
  rintro A B ⟨e⟩; apply propext; constructor <;> intro h
  · intro y; rcases e.surjective y with ⟨x,rfl⟩; rw [← map_pow,h,map_one]
  · intro x; apply e.injective; rw [map_pow,map_one,h])
lemma amul {r : ℕ} {x y : Cl} : ann r (x*y) ↔ ann r x ∧ ann r y := by
  obtain ⟨A⟩ := x; obtain ⟨B⟩ := y; change (∀ x : A × B, x^r=1) ↔ _
  exact ⟨fun h => ⟨fun a => congrArg Prod.fst (h (a,1)), fun b => congrArg Prod.snd (h (1,b))⟩, fun ⟨ha,hb⟩ x => Prod.ext (ha x.1) (hb x.2)⟩
lemma aprod {r : ℕ} (s : Finset ℕ) (f : ℕ → Cl) : ann r (∏ p ∈ s, f p) ↔ ∀ p∈s, ann r (f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,notMem_empty,false_implies,implies_true,iff_true]; exact fun _ => Subsingleton.elim _ _
  | insert p s hp ih => simp [prod_insert hp,amul,ih]
lemma acyc {n r : ℕ} : ann r (c n) ↔ n ∣ r := by
  change (∀ x : C n, x ^ r = 1) ↔ _
  rw [← Monoid.exponent_dvd_iff_forall_pow_eq_one]; simp [C]
def Good (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2
abbrev rad (s : Finset ℕ) := ∏ p ∈ s, p
abbrev prodE (s : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ s, p ^ e p
lemma dprod {s : Finset ℕ} {e : ℕ → ℕ} (h : Good s) {q : ℕ} (hq : q.Prime) (hd : q ∣ prodE s e) : q ∈ s := by
  obtain ⟨p,hp,hv⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (h p hp).1).mp (hq.dvd_of_dvd_pow hv)]
lemma primeRad {s : Finset ℕ} (h : Good s) {q : ℕ} (hq : q.Prime) : q ∣ rad s ↔ q∈s := by
  constructor
  · intro hd; exact dprod (e := fun _ => 1) h hq (by simpa [prodE,rad] using hd)
  · intro hq; exact Finset.dvd_prod_of_mem _ hq
lemma posrad {s : Finset ℕ} (h : Good s) : 0 < rad s := Finset.prod_pos (fun p hp => (h p hp).1.pos)
lemma posE {s : Finset ℕ} (h : Good s) (e : ℕ → ℕ) : 0 < prodE s e := Finset.prod_pos (fun p hp => pow_pos (h p hp).1.pos _)
lemma recN {s : Finset ℕ} (hs : Good s) {t : ℕ} (ht : t ≠ 0) (h : t.primeFactors ⊆ insert 2 s) : t = 2 ^ t.factorization 2 * prodE s t.factorization := by
  have hx : 2 ∉ s := fun hh => (hs 2 hh).2 rfl
  rw [← Finset.prod_insert hx (f := fun p => p^t.factorization p)]
  refine (Nat.prod_primeFactors_pow_factorization ht).trans (Finset.prod_subset h (fun p _ hh => ?_))
  have : t.factorization p = 0 := by simpa [← Finsupp.notMem_support_iff] using hh
  simp [this]
lemma mapPE (f : ℕ → Cl) (fm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b) (f1 : f 1 = 1) {s : Finset ℕ} (hs : Good s) (e : ℕ → ℕ) : f (prodE s e) = ∏ p ∈ s, f (p^e p) := by
  induction s using Finset.induction_on with
  | empty => simpa [prodE]
  | insert p s hp ih =>
    have h := hs p (mem_insert_self ..)
    have hs' : Good s := fun q hq => hs q (mem_insert_of_mem hq)
    have hc := (h.1.coprime_iff_not_dvd.mpr (fun hh => hp (dprod (e := e) hs' h.1 hh))).pow_left (e p)
    simp only [prodE,prod_insert hp] at *
    rw [fm hc, ih hs']
abbrev grp (s : Finset ℕ) := ∏ p ∈ s, c (p-1)
lemma evalShape {s : Finset ℕ} (hs : Good s) (d : ℕ) (e : ℕ → ℕ) : u (2^d * prodE s (fun p => e p + 1)) = c (if d ≥ 2 then 2 else 1) * grp s * c (2^(d-2)*prodE s e) := by
  have hc (f : ℕ → ℕ) : Nat.Coprime 2 (prodE s f) := Nat.prime_two.coprime_iff_not_dvd.mpr (fun hh => (hs 2 (dprod hs Nat.prime_two hh)).2 rfl)
  rw [umul ((hc _).pow_left d), ut, cmul ((hc _).pow_left _), mapPE u @umul onecl hs, mapPE c @cmul onecl hs]
  rw [prod_congr rfl (fun p hp => uPP (hs p hp).1 (hs p hp).2 (e p)),prod_mul_distrib]; unfold grp; ac_rfl
lemma shiftE (s : Finset ℕ) (e : ℕ → ℕ) : prodE s (fun p => e p+1) = rad s * prodE s e := by simp [prodE,rad,pow_succ',prod_mul_distrib]
abbrev Shape (k : ℕ) (s : Finset ℕ) (d t : ℕ) := Good s ∧ t ≠ 0 ∧ t.primeFactors ⊆ insert 2 s ∧ (d < 2 → ¬2 ∣ t) ∧ k = 2^(min d 2)*rad s*t ∧ u k = c (if d ≥ 2 then 2 else 1)*grp s*c t
lemma normalize {k : ℕ} (hk : k ≠ 0) : ∃ s d t, Shape k s d t := by
  let s := k.primeFactors.erase 2
  have hs : Good s := fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2, (mem_erase.mp hp).1⟩
  have hsub : k.primeFactors ⊆ insert 2 s := by intro p hp; by_cases h : p=2 <;> simp [s,h,hp]
  let e (p : ℕ) := k.factorization p - 1
  let d := k.factorization 2
  have hh : prodE s k.factorization = prodE s (fun p => e p + 1) := by
    apply prod_congr rfl; intro p hp; have h := Finsupp.mem_support_iff.mp (show p∈k.factorization.support from (mem_erase.mp hp).2); dsimp [e]; congr 1; omega
  have H := recN hs hk hsub; rw [hh] at H
  let t := 2^(d-2)*prodE s e
  have ht : 0 < t := Nat.mul_pos (pow_pos (by decide) _) (posE hs e)
  refine ⟨s,d,t,hs,ht.ne',?_,?_,?_,H ▸ ?_⟩
  · intro q hq; have h := Nat.mem_primeFactors.mp hq; rcases h.1.dvd_mul.mp h.2.1 with hd | hd
    · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).mp (h.1.dvd_of_dvd_pow hd)))
    · exact mem_insert_of_mem (dprod hs h.1 hd)
  · intro hd; simpa [t,show d-2=0 by omega] using (fun h => (hs 2 (dprod hs Nat.prime_two h)).2 rfl : ¬2∣prodE s e)
  · calc k = _ := H
         _ = _ := by rw [shiftE]; change 2^d * _ = _; conv_lhs => lhs; rw [show d = min d 2 + (d-2) by omega, pow_add]; skip
                     dsimp only [t]; ring
  · exact evalShape hs d e
lemma evaluate {s : Finset ℕ} (hs : Good s) {t : ℕ} (ht : t ≠ 0) (hsub : t.primeFactors ⊆ insert 2 s) : u (4*rad s*t) = c 2 * grp s * c t := by
  let d := t.factorization 2
  have H := recN hs ht hsub
  have hk : 4*rad s*t = 2^(d+2)*prodE s (fun p => t.factorization p+1) := by
    nth_rewrite 1 [H]; rw [shiftE,pow_add]; dsimp [d]; ring
  calc u _ = _ := congrArg u hk
       _ = _ := by rw [evalShape hs, if_pos (by omega : d+2 ≥ 2), Nat.add_sub_cancel, ← H]
structure Config where
  P : Finset ℕ
  S : Finset ℕ
  E : ℕ
  W : ℕ
  gs : Good S
  wp : 0 < W
  wodd : ¬ 2 ∣ W
  sw : W.primeFactors ⊆ S
  se : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p-1 ∣ E
  de : 2 ∣ E
  we : W ∣ E
  p2 : 2 ∈ P
  ps : ∀ p ∈ P, p = 2 ∨ p ∈ S
  ok : ∀ p ∈ P, p ≠ 2 → ¬p ∣ W ∧ (p-1).Coprime W ∧ (p-1).primeFactors ⊆ insert 2 (S.erase p)
  back : ∀ p ∈ S, ¬p ∣ W → (p-1).Coprime W → p ∈ P

def eligible (a : ℕ) := (range (a+2)).filter fun p => Nat.Prime p ∧ p ≠ 2 ∧ p-1 ∣ a
lemma memEl {a p : ℕ} (ha : 0 < a) : p ∈ eligible a ↔ Nat.Prime p ∧ p ≠ 2 ∧ p-1 ∣ a := by
  simp only [eligible,mem_filter,mem_range,and_iff_right_iff_imp]; rintro ⟨_,_,h⟩; have := Nat.le_of_dvd ha h; omega
lemma config (m : ℕ) (hm : 0 < m) : ∃ z : Config, z.P.card = m := by
  obtain ⟨b,hb⟩ := Nat.surjective_primeCounting m
  have hb2 : 2 ≤ b := by by_contra! h; have := Nat.primeCounting_eq_zero_iff.mpr (show b ≤ 1 by omega); omega
  let P := (b+1).primesBelow
  have pm (p : ℕ) : p ∈ P ↔ Nat.Prime p ∧ p ≤ b := by simp [P,Nat.primesBelow,and_comm]
  let L := b.factorial
  have lp : 0 < L := Nat.factorial_pos _
  have lp2 : 2 ∣ L := Nat.dvd_factorial (by decide) hb2
  have pred (p) (hp : p∈P) : p-1 ∣ L := Nat.dvd_factorial (by have := ((pm p).mp hp).1.two_le; omega) (by have := ((pm p).mp hp).2; omega)
  let B := eligible L \ P
  have bm (p : ℕ) : p ∈ B ↔ (p.Prime ∧ p ≠ 2 ∧ p-1 ∣ L) ∧ p ∉ P := by simp [B,memEl lp]
  have gb : Good B := fun p h => ⟨((bm p).mp h).1.1,((bm p).mp h).1.2.1⟩
  let W := rad B
  have wp : 0 < W := posrad gb
  have wm {p : ℕ} (hp : p.Prime) : p ∣ W ↔ p ∈ B := primeRad gb hp
  let E := L*W
  have ep : 0 < E := Nat.mul_pos lp wp
  let S := eligible E
  have sm (p : ℕ) := @memEl E p ep
  have bs : B ⊆ S := by intro p hp; obtain ⟨⟨h,h2,hd⟩,_⟩ := (bm p).mp hp; exact (sm p).mpr ⟨h,h2,dvd_mul_of_dvd_left hd W⟩
  have ps (p) (hp : p ∈ P) (hne : p ≠ 2) : p ∈ S := (sm p).mpr ⟨((pm p).mp hp).1,hne,dvd_mul_of_dvd_left (pred p hp) W⟩
  refine ⟨⟨P,S,E,W,fun p h => ⟨((sm p).mp h).1,((sm p).mp h).2.1⟩, wp, fun h => (gb 2 ((wm Nat.prime_two).mp h)).2 rfl, fun p hp => bs ((wm (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mem_primeFactors hp)), sm, dvd_mul_of_dvd_left lp2 W, dvd_mul_left W L, (pm 2).mpr ⟨Nat.prime_two,hb2⟩, fun p h => or_iff_not_imp_left.mpr (ps p h), ?_, ?_⟩, ?_⟩
  · intro p hp h2; obtain ⟨pp,hle⟩ := (pm p).mp hp
    have h1 : 0 < p-1 := by have := pp.two_le; omega
    have small {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ p-1) : q∈P := (pm q).mpr ⟨hq,(Nat.le_of_dvd h1 hd).trans (by omega)⟩
    refine ⟨fun hd => ((bm p).mp ((wm pp).mp hd)).2 hp, Nat.coprime_of_dvd (fun q hq hd hW => ((bm q).mp ((wm hq).mp hW)).2 (small hq hd)), ?_⟩
    intro q hq; obtain ⟨qq,hd,_⟩ := Nat.mem_primeFactors.mp hq; by_cases he : q=2
    · simp [he]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨by have := Nat.le_of_dvd h1 hd; omega,ps q (small qq hd) he⟩)
  · intro p hp hn hc; obtain ⟨pp,h2,hd⟩ := (sm p).mp hp
    by_contra h; exact hn ((wm pp).mpr ((bm p).mpr ⟨⟨pp,h2,hc.dvd_of_dvd_mul_right hd⟩,h⟩))
  · exact (Nat.primesBelow_card_eq_primeCounting' _).trans hb

def idx (z : Config) (p : ℕ) := 4 * rad (z.S.erase p) * ((p-1)*z.W)
abbrev V (r : ℕ) (s : Finset ℕ) := ∏ p ∈ s, (p-1).gcd r
lemma predpos {p : ℕ} (h : p.Prime) : 0 < p-1 := by have := h.two_le; omega
lemma vpos (r : ℕ) {s : Finset ℕ} (h : Good s) : 0 < V r s := prod_pos (fun p hp => Nat.gcd_pos_of_pos_left r (predpos (h p hp).1))
lemma vtwo {s : Finset ℕ} (h : Good s) : V 2 s = 2^s.card := by
  have H (p) (hp : p∈s) : (p-1).gcd 2 = 2 := by
    apply Nat.gcd_eq_right_iff_dvd.mpr
    obtain ⟨j,hj⟩ := (h _ hp).1.odd_of_ne_two (h _ hp).2; omega
  simp [V,prod_congr rfl H]
lemma classify (z : Config) {s : Finset ℕ} {d t k : ℕ} (hs : Good s) (sub : s ⊆ z.S) (ht : t ≠ 0) (hts : t.primeFactors ⊆ insert 2 s) (hod : d<2 → ¬2∣t) (hk : k=2^(min d 2)*rad s*t)
    (inv : ∀ r : ℕ, (if d ≥ 2 then 2 else 1).gcd r * V r s * t.gcd r = Nat.gcd 2 r * V r z.S * z.W.gcd r) : ∃ p∈z.P, k=idx z p := by
  have size := inv 2
  have cardle := card_le_card sub
  have powle : 2^s.card ≤ 2^z.S.card := Nat.pow_le_pow_right (by decide) cardle
  have pos : 0 < 2^s.card := by positivity
  rw [vtwo hs,vtwo z.gs, Nat.gcd_comm z.W, (Nat.prime_two.coprime_iff_not_dvd.mpr z.wodd).gcd_eq_one] at size
  simp only [Nat.gcd_self,mul_one] at size
  have h2 : d ≥ 2 := by
    by_contra! hd
    simp only [if_neg (by omega : ¬d≥2), Nat.gcd_one_left, one_mul, Nat.gcd_comm t, (Nat.prime_two.coprime_iff_not_dvd.mpr (hod hd)).gcd_eq_one, mul_one] at size
    omega
  rw [if_pos h2,Nat.gcd_self] at size
  have H (r : ℕ) : V r s * t.gcd r = V r z.S * z.W.gcd r := by
    have h := inv r; rw [if_pos h2, mul_assoc,mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left r (by decide : 0<2)) h
  rw [min_eq_right h2] at hk
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right t 2) with h|h
  · rw [h,mul_one] at size
    have hcard : s.card = z.S.card := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2^s.card = 2^z.S.card by omega)
    have hseq := eq_of_subset_of_card_le sub hcard.ge
    subst s
    have he := H 0; simp only [Nat.gcd_zero_right] at he
    have htW := Nat.eq_of_mul_eq_mul_left (vpos 0 z.gs) he
    have hnot : 2∉z.S := fun hh => (z.gs _ hh).2 rfl
    exact ⟨2,z.p2,by simpa [idx,erase_eq_of_notMem hnot,htW] using hk⟩
  · have hcard : s.card+1 = z.S.card := by
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      change 2^(s.card+1)=2^z.S.card
      rw [pow_succ]; rw [h] at size; omega
    obtain ⟨p,hp,hS⟩ := exists_eq_insert_iff.mpr ⟨sub,hcard⟩
    have hpS : p ∈ z.S := hS ▸ mem_insert_self ..
    have pp := z.gs p hpS
    have hp1 := predpos pp.1
    have HH (r : ℕ) : t.gcd r = (p-1).gcd r * z.W.gcd r := by
      have hh := H r; rw [← hS, V, V, prod_insert hp] at hh
      apply Nat.eq_of_mul_eq_mul_left (vpos r hs); change _ = (∏ p ∈ s, (p-1).gcd r)*_
      convert hh using 1 ; ring
    have ht' : t = (p-1)*z.W := by simpa using HH 0
    have hc : (p-1).Coprime z.W := by
      have ha := HH (p-1)
      rw [ht',Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right _ _),Nat.gcd_self,Nat.gcd_comm z.W] at ha
      exact Nat.eq_of_mul_eq_mul_left hp1 (by simpa using ha.symm : (p-1)*((p-1).gcd z.W) = (p-1)*1)
    have hn : ¬p ∣ z.W := by
      intro hd; have := hts (Nat.mem_primeFactors.mpr ⟨pp.1,ht' ▸ dvd_mul_of_dvd_right hd _,ht⟩); simp [pp.2,hp] at this
    exact ⟨p,z.back p hpS hn hc,by simpa [idx,← hS, hp, ht'] using hk⟩
lemma gErase (z : Config) (p : ℕ) : Good (z.S.erase p) := fun q h => z.gs q (mem_erase.mp h).2
lemma idxpos (z : Config) {p : ℕ} (hp : p ∈ z.P) : 0 < idx z p := by
  have h := posrad (gErase z p); have := z.wp
  have : 0 < p-1 := predpos (by rcases z.ps p hp with rfl | h; exact Nat.prime_two; exact (z.gs _ h).1)
  unfold idx; positivity
lemma dvdIdx (z : Config) {p q : ℕ} (hp : p∈z.P) (hp2 : p≠2) (hq : q∈z.P) : p ∣ idx z q ↔ p ≠ q := by
  have hS := (z.ps p hp).resolve_left hp2
  have pr := (z.gs p hS).1
  constructor
  · rintro hd rfl
    have h1 := predpos pr
    have hd' : p ∣ 4 ∨ p ∣ rad (z.S.erase p) ∨ p ∣ p-1 ∨ p ∣ z.W := by simpa only [idx,pr.dvd_mul,or_assoc] using hd
    rcases hd' with h|h|h|h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow (show p ∣ 2^2 from h)))
    · simpa using (primeRad (gErase z p) pr).mp h
    · have := Nat.le_of_dvd h1 h; omega
    · exact (z.ok p hp hp2).1 h
  · intro he; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((primeRad (gErase z q) pr).mpr (mem_erase.mpr ⟨he,hS⟩)) _) _
lemma idxinj (z : Config) {p q : ℕ} (hp : p∈z.P) (hq : q∈z.P) (h : idx z p = idx z q) : p=q := by
  by_contra he
  have aux {a b : ℕ} (ha : a∈z.P) (hb : b∈z.P) (hh : idx z a = idx z b) (hn : a≠b) (h2 : a≠2) := (dvdIdx z ha h2 ha).mp (hh ▸ (dvdIdx z ha h2 hb).mpr hn) rfl
  by_cases h2 : p=2
  · exact aux hq hp h.symm (Ne.symm he) (by omega)
  · exact aux hp hq h he h2
lemma validIdx (z : Config) {p : ℕ} (hp : p∈z.P) : u (idx z p) = c 2 * grp z.S * c z.W := by
  by_cases hh : p=2
  · subst p; have hn : 2 ∉ z.S := fun h => (z.gs _ h).2 rfl
    simpa [idx,erase_eq_of_notMem hn] using evaluate z.gs z.wp.ne' (z.sw.trans (subset_insert ..))
  obtain ⟨hn,hc,hs⟩ := z.ok p hp hh
  have hS := (z.ps p hp).resolve_left hh
  have ht := predpos (z.gs p hS).1
  have sup : ((p-1)*z.W).primeFactors ⊆ insert 2 (z.S.erase p) := by
    intro q hq; rcases Nat.mem_primeFactors.mp hq with ⟨qq,hd,_⟩; rcases qq.dvd_mul.mp hd with ha | hb
    · exact hs (Nat.mem_primeFactors.mpr ⟨qq,ha,ht.ne'⟩)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hn (he ▸ hb),z.sw (Nat.mem_primeFactors.mpr ⟨qq,hb,z.wp.ne'⟩)⟩)
  rw [idx,evaluate (gErase z p) (Nat.mul_ne_zero ht.ne' z.wp.ne') sup,cmul hc]
  unfold grp; rw [← mul_prod_erase z.S (fun p => c (p-1)) hS]; ac_rfl
lemma complete (z : Config) {k : ℕ} (hk : 0 < k) (eqn : u k = c 2 * grp z.S * c z.W) : ∃ p∈z.P, k=idx z p := by
  obtain ⟨s,d,t,hs,ht,hts,hod,he,hu⟩ := normalize hk.ne'
  have h := hu.symm.trans eqn
  have ha : ann z.E (c 2 * grp z.S * c z.W) := by
    simp only [amul,grp,aprod,acyc]; exact ⟨⟨z.de,fun p hp => ((z.se p).mp hp).2.2⟩,z.we⟩
  rw [← h,amul,amul] at ha
  have sub : s ⊆ z.S := by
    intro p hp; exact (z.se _).mpr ⟨(hs p hp).1,(hs p hp).2,acyc.mp ((aprod _ _).mp ha.1.2 p hp)⟩
  apply classify z hs sub ht hts hod he
  intro r; obtain ⟨R,hr⟩ := roots r
  have hv {a : Finset ℕ} (hga : Good a) : R (grp a) = V r a := by unfold grp V; rw [map_prod]; exact prod_congr rfl fun p hp => hr _ (predpos (hga _ hp).1)
  have hh := congrArg R h
  simpa only [map_mul,hv hs,hv z.gs,hr _ z.wp,hr t (Nat.pos_of_ne_zero ht),hr 2 (by decide),hr (if d≥2 then 2 else 1) (by split <;> decide)] using hh
end UF
open UF

theorem OMA.solution : type_of% @OMA.S_oeis_a317993.main := by
  intro m hm
  obtain ⟨z,hz⟩ := config m hm
  let n := idx z 2
  have hn := validIdx z z.p2
  let F := {k : ℕ // 1 ≤ k ∧ Nonempty (U k ≃* U n)}
  let f (p : ↥z.P) : F := ⟨idx z p,idxpos z p.2, eqcl.mp ((validIdx z p.2).trans hn.symm)⟩
  have hb : Function.Bijective f := by
    constructor
    · intro p q he; exact Subtype.ext (idxinj z p.2 q.2 (congrArg Subtype.val he))
    · intro k; obtain ⟨p,hp,he⟩ := complete z k.2.1 ((eqcl.mpr k.2.2).trans hn)
      exact ⟨⟨p,hp⟩,Subtype.ext he.symm⟩
  refine ⟨n,idxpos z z.p2,?_⟩
  change Nat.card F = m
  exact (Nat.card_congr (Equiv.ofBijective f hb).symm).trans (by simpa [Nat.card_eq_fintype_card] using hz)