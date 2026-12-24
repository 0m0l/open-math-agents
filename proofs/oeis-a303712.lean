/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @claude (upstream commit 2a67cd09af49a926acde3cfc67c11cccd0c46b92).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a303712.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a303712

namespace A303
abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev U (n : ℕ) := (ZMod n)ˣ
abbrev I (G H : Type) [Mul G] [Mul H] := Nonempty (G ≃* H)
lemma I.tr {G H J : Type} [Mul G] [Mul H] [Mul J] (x : I G H) (y : I H J) : I G J := ⟨x.some.trans y.some⟩
lemma I.sy {G H : Type} [Mul G] [Mul H] (x : I G H) : I H G := ⟨x.some.symm⟩
lemma I.pr {G H J K : Type} [MulOneClass G] [MulOneClass H] [MulOneClass J] [MulOneClass K] (x : I G H) (y : I J K) : I (G × J) (H × K) := ⟨x.some.prodCongr y.some⟩
lemma I.rf (G : Type) [Mul G] : I G G := ⟨MulEquiv.refl G⟩
lemma copC {a b : ℕ} (h : Nat.Coprime a b) : I (C (a*b)) (C a × C b) := by
  exact ⟨(ZMod.chineseRemainder h).toAddEquiv.toMultiplicative.trans (MulEquiv.prodMultiplicative ..)⟩
lemma copU {a b : ℕ} (h : Nat.Coprime a b) : I (U (a*b)) (U a × U b) := by
  exact ⟨(Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits⟩
lemma cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := by simp [C, Nat.card_eq_fintype_card]
lemma oddPower (p a : ℕ) (hp : p.Prime) (ho : p ≠ 2) : I (U (p^(a+1))) (C (p-1) × C (p^a)) := by
  have ht := hp.two_le
  have pp := hp.pos
  have : 0 < p-1 := by omega
  have : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero ((p-1)*p^a) := ⟨by positivity⟩
  have : IsCyclic (U (p^(a+1))) := ZMod.isCyclic_units_of_prime_pow p hp ho _
  have h : Nat.card (U (p^(a+1))) = Nat.card (C ((p-1)*p^a)) := by
    rw [cardC, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp, Nat.mul_comm]
  have hcop : Nat.Coprime (p-1) p := (Nat.coprime_self_sub_left (show 1 ≤ p by omega)).mpr (by simp)
  exact ⟨(mulEquivOfCyclicCardEq h).trans (copC (hcop.pow_right a)).some⟩
lemma twoPower (a : ℕ) : I (U (2^(a+2))) (C 2 × C (2^a)) := by
  let h5 : Nat.Coprime 5 (2^(a+2)) := (show Nat.Coprime 5 2 by decide).pow_right _
  let g : U (2^(a+2)) := ZMod.unitOfCoprime 5 h5
  let A := Subgroup.zpowers g
  let B := Subgroup.zpowers (-1 : U (2^(a+2)))
  let f : A × B →* U (2^(a+2)) := A.subtype.coprod B.subtype
  have hA : Nat.card A = Nat.card (C (2^a)) := by
    rw [cardC, Nat.card_zpowers, ← orderOf_injective _ Units.coeHom_injective g, Units.coeHom_apply]
    exact ZMod.orderOf_five a
  have hd : 4 ∣ 2^(a+2) := by rw [pow_add]; exact dvd_mul_left ..
  let red := ZMod.unitsMap hd
  have hr : red g = 1 := by apply Units.ext; change (ZMod.castHom hd (ZMod 4)) (5 : ZMod (2^(a+2))) = 1; rw [map_ofNat]; decide
  have hn : red (-1) = -1 := by apply Units.ext; change (ZMod.castHom hd (ZMod 4)) (-1) = -1; rw [map_neg, map_one]
  have hn4 : (-1 : U 4) ≠ 1 := by decide
  have hB : Nat.card B = Nat.card (C 2) := by
    rw [cardC, Nat.card_zpowers]
    apply orderOf_eq_prime
    · simp
    · intro h
      apply hn4
      rw [← hn, h, map_one]
  have dis : Disjoint A B := by
    rw [Subgroup.disjoint_def]
    intro x hx hy
    obtain ⟨i,rfl⟩ := hx
    have hi : red (g^i) = 1 := by simp [hr]
    obtain ⟨j,hj⟩ := hy
    change (-1)^j = g^i at hj
    rw [← hj, map_zpow, hn] at hi
    change g^i = 1
    rw [← hj]
    rcases Int.even_or_odd j with h | h
    · simp [h.neg_one_zpow]
    · simp [h.neg_one_zpow, hn4] at hi
  have hf : Function.Bijective f := by
    apply Subgroup.isComplement'_of_card_mul_and_disjoint _ dis
    rw [hA, hB, cardC, cardC, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]; ring
  exact ⟨(MulEquiv.ofBijective f hf).symm.trans ((MulEquiv.prodComm ..).trans ((mulEquivOfCyclicCardEq hB).prodCongr (mulEquivOfCyclicCardEq hA)))⟩

def base (p : ℕ) := if p = 2 then 4 else p
def size (p : ℕ) := if p = 2 then 2 else p-1
lemma loc {p a : ℕ} (hp : p.Prime) : I (U (base p * p^a)) (C (size p) × C (p^a)) := by
  by_cases ht : p=2
  · subst p; change I (U (4 * 2^a)) (C 2 × C (2^a)); rw [show 4*2^a = 2^(a+2) by ring]; exact twoPower a
  · rw [base,size,if_neg ht,if_neg ht,← pow_succ']; exact oddPower p a hp ht

def Supported (s : Finset ℕ) (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → p ∈ s
abbrev Primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p
abbrev V (s : Finset ℕ) (d : ℕ) := U (s.prod base) × C d
lemma base_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : p ∣ base q ↔ p = q := by
  by_cases h : q = 2
  · subst q; change p ∣ 2^2 ↔ _; exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h), by rintro rfl; decide⟩
  · simp [base,h,Nat.prime_dvd_prime_iff_eq hp hq]
lemma prod_eq {s : Finset ℕ} (hs : Primes s) {p : ℕ} (hp : p.Prime) : p ∣ s.prod base ↔ p ∈ s := by
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩; rwa [(base_dvd hp (hs q hq)).mp h]
  · intro h; exact ⟨p,h,(base_dvd hp hp).mpr rfl⟩
lemma supported_split {s : Finset ℕ} {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (h : Supported (insert p s) d) : ∃ a r, r ≠ 0 ∧ d = p^a * r ∧ Nat.Coprime p r ∧ Supported s r := by
  let a := d.factorization p
  let r := d / p^a
  have hde : d = p^a*r := (Nat.mul_div_cancel' (d.ordProj_dvd p)).symm
  have hc : Nat.Coprime p r := Nat.coprime_ordCompl hp hd
  refine ⟨a,r,fun hz => hd (by simpa [hz] using hde),hde,hc,?_⟩
  intro q hq hqr
  have ht := Finset.mem_insert.mp (h q hq (hqr.trans (hde ▸ dvd_mul_left ..)))
  exact ht.resolve_left fun he => (hp.coprime_iff_not_dvd.mp hc) (he ▸ hqr)
lemma basecop {p b : ℕ} (h : p.Coprime b) : (base p).Coprime b := by
  by_cases ht : p = 2
  · subst p; exact h.pow_left 2
  · simpa [base,ht]
lemma localZero {p : ℕ} (hp : p.Prime) : I (U (base p)) (C (size p)) := by
  have h := loc (a := 0) hp
  rw [pow_zero,mul_one] at h
  exact h.tr ⟨MulEquiv.prodUnique⟩
lemma normV {s : Finset ℕ} (hs : Primes s) {d : ℕ} (hd : d ≠ 0) (hsd : Supported s d) : I (U (s.prod base * d)) (V s d) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have he : d = 1 := by
      by_contra h
      obtain ⟨p,hp,hpd⟩ := d.exists_prime_and_dvd h
      exact Finset.notMem_empty _ (hsd p hp hpd)
    subst d
    exact ⟨MulEquiv.prodUnique.symm⟩
  | @insert p s hn ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hs' : Primes s := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hc := hp.coprime_iff_not_dvd.mpr (mt (prod_eq hs' hp).mp hn)
    obtain ⟨a,r,hr,rfl,hpr,hsr⟩ := supported_split hp hd hsd
    unfold V
    rw [Finset.prod_insert hn, show base p * s.prod base * (p^a*r) = (base p*p^a)*(s.prod base*r) by ring]
    have H := hc.mul_right hpr
    have hcrt := copU ((basecop H).mul_left (H.pow_left a))
    have ha := loc (a := a) hp
    have hb := localZero hp
    apply hcrt.tr ((ha.pr (ih hs' hr hsr)).tr _)
    apply I.tr ⟨MulEquiv.prodProdProdComm ..⟩
    exact ((hb.sy.pr (I.rf _)).tr (copU (basecop hc)).sy).pr (copC (hpr.pow_left a)).sy
lemma ins {s : Finset ℕ} {p : ℕ} (hs : Primes s) (hp : p.Prime) (hn : p ∉ s) : I (U ((insert p s).prod base)) (C (size p) × U (s.prod base)) := by
  rw [Finset.prod_insert hn]
  exact (copU (basecop (hp.coprime_iff_not_dvd.mpr (mt (prod_eq hs hp).mp hn)))).tr ((localZero hp).pr (I.rf _))
lemma rep {k : ℕ} (hk : k ≠ 0) : ∃ (s : Finset ℕ) (d u : ℕ), Primes s ∧ Supported s d ∧ d ≠ 0 ∧ (u = 1 ∨ (u = 2 ∧ 2 ∉ s)) ∧ k = s.prod base * d * u := by
  induction k using Nat.recOnPrimePow with
  | zero => contradiction
  | one => exact ⟨∅,1,1,by simp [Primes],fun q h h' => (h.not_dvd_one h').elim,by decide,Or.inl rfl,by simp⟩
  | prime_pow_mul k p n hp hn ha ih =>
    have hk' : k ≠ 0 := by rintro rfl; simp at hk
    obtain ⟨s,d,u,hs,hd,hd0,hu,he⟩ := ih hk'
    have hns : p ∉ s := fun h => hn (he ▸ ((prod_eq hs hp).mpr h).trans (by exact dvd_mul_of_dvd_left (dvd_mul_right ..) _))
    have hnu : ¬ p ∣ u := fun h => hn (he ▸ h.trans (dvd_mul_left ..))
    by_cases h1 : p=2 ∧ n=1
    · obtain ⟨rfl,rfl⟩ := h1
      have hu1 : u = 1 := by rcases hu with h|⟨h,-⟩; exact h; simp_all
      exact ⟨s,d,2,hs,hd,hd0,Or.inr ⟨rfl,hns⟩,by rw [he,hu1]; ring⟩
    have := hp.pos
    let a := if p=2 then n-2 else n-1
    have hpa : p^n = base p * p^a := by
      by_cases hh : p=2
      · subst p; have h : n = n-2+2 := by omega
        change 2^n = 4 * 2^(n-2)
        conv_lhs => rw [h,pow_add]
        ring
      · simp only [base,a,if_neg hh]; rw [← pow_succ']; congr 1; omega
    have hsup : Supported (insert p s) (p^a * d) := by
      intro q hq hqd
      rcases hq.dvd_mul.mp hqd with h|h
      · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)))
      · exact Finset.mem_insert_of_mem (hd q hq h)
    refine ⟨insert p s,p^a*d,u,?_,hsup,by positivity,?_,?_⟩
    · intro q h; rcases Finset.mem_insert.mp h with rfl|h <;> tauto
    · rcases hu with hu|⟨hu,h2⟩
      · exact Or.inl hu
      · exact Or.inr ⟨hu,by simp [h2]; rintro rfl; exact hnu (hu ▸ dvd_rfl)⟩
    · rw [Finset.prod_insert hns, he,hpa]; ring
lemma repV {k : ℕ} (hk : k ≠ 0) : ∃ (s : Finset ℕ) (d u : ℕ), Primes s ∧ Supported s d ∧ d ≠ 0 ∧ (u = 1 ∨ (u = 2 ∧ 2 ∉ s)) ∧ k = s.prod base * d * u ∧ I (U k) (V s d) := by
  obtain ⟨s,d,u,hs,hd,h0,hu,he⟩ := rep hk
  refine ⟨s,d,u,hs,hd,h0,hu,he,?_⟩
  rcases hu with rfl|⟨rfl,h2⟩
  · rw [he,mul_one]; exact normV hs h0 hd
  · have hc : (s.prod base*d).Coprime 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => h2 ((Nat.prime_two.dvd_mul.mp h).elim (prod_eq hs Nat.prime_two).mp (hd 2 Nat.prime_two))))
    rw [he]
    exact ⟨(copU hc).some.trans (MulEquiv.prodUnique.trans (normV hs h0 hd).some)⟩

abbrev K (e : ℕ) (G : Type) [Group G] := ∀ g : G, g^e=1
abbrev T (G : Type) [Group G] := {g : G // g^2=1}
lemma kill_iso {G H : Type} [Group G] [Group H] (i : I G H) {e : ℕ} : K e G ↔ K e H := by
  obtain ⟨f⟩ := i
  constructor
  · intro h y; obtain ⟨x,rfl⟩ := f.surjective y; rw [← map_pow, h, map_one]
  · intro h x; apply f.injective; rw [map_pow,h,map_one]
lemma tors_iso {G H : Type} [Group G] [Group H] (i : I G H) : Nat.card (T G) = Nat.card (T H) := by
  obtain ⟨f⟩ := i
  apply Nat.card_congr (f.toEquiv.subtypeEquiv _)
  intro x; change _ ↔ (f x)^2=1; rw [← map_pow, ← map_one f, f.injective.eq_iff]
lemma kill_prod {G H : Type} [Group G] [Group H] {e : ℕ} : K e (G × H) ↔ K e G ∧ K e H := by
  constructor
  · intro h; exact ⟨fun g => congrArg Prod.fst (h (g,1)), fun g => congrArg Prod.snd (h (1,g))⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩; exact Prod.ext (a x) (b y)
lemma tors_prod (G H : Type) [Group G] [Group H] : Nat.card (T (G × H)) = Nat.card (T G) * Nat.card (T H) := by
  rw [← Nat.card_prod]; apply Nat.card_congr
  exact { toFun := fun x => (⟨x.1.1,congrArg Prod.fst x.2⟩, ⟨x.1.2,congrArg Prod.snd x.2⟩), invFun := fun y => ⟨(y.1.1,y.2.1),Prod.ext y.1.2 y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
lemma killC {n e : ℕ} [NeZero n] : K e (C n) ↔ n ∣ e := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (C n))
  rw [cardC] at hg
  exact ⟨fun h => hg ▸ orderOf_dvd_of_pow_eq_one (h g), fun h x => orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans ((cardC n).symm ▸ h))⟩
lemma torsC (n : ℕ) [NeZero n] : Nat.card (T (C n)) = n.gcd 2 := by
  exact (IsCyclic.card_powMonoidHom_ker (C n) 2).trans (by rw [cardC])
lemma sizeProp {p : ℕ} (hp : p.Prime) : 0 < size p ∧ 2 ∣ size p := by
  by_cases h : p=2
  · simp [size,h]
  · obtain ⟨j,hj⟩ := hp.odd_of_ne_two h; have := hp.two_le; simp only [size,if_neg h]; omega
lemma emptyS (e : ℕ) : Nat.card (T (U 1)) = 1 ∧ K e (U 1) := by
  have : Nonempty (T (U 1)) := ⟨1,by simp⟩
  exact ⟨Nat.card_unique,fun _ => Subsingleton.elim ..⟩
lemma stats {s : Finset ℕ} (hs : Primes s) (e : ℕ) : Nat.card (U (s.prod base)) = s.prod size ∧ Nat.card (T (U (s.prod base))) = 2^s.card ∧ (K e (U (s.prod base)) ↔ ∀ p ∈ s, size p ∣ e) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,iff_true]
    exact ⟨Nat.card_unique,emptyS e⟩
  | @insert p s hn ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hs' : Primes s := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨ha,hb,hc⟩ := ih hs'
    have h := ins hs' hp hn
    have : NeZero (size p) := ⟨(sizeProp hp).1.ne'⟩
    rw [Nat.card_congr h.some.toEquiv,Nat.card_prod,cardC,ha,Finset.prod_insert hn,tors_iso h,tors_prod,torsC,hb,Nat.gcd_eq_right (sizeProp hp).2,Finset.card_insert_of_notMem hn, pow_succ,kill_iso h,kill_prod,killC,hc,Finset.forall_mem_insert]
    simp [Nat.mul_comm]
lemma statsV {s : Finset ℕ} (hs : Primes s) {d : ℕ} (hd : d ≠ 0) (e : ℕ) : Nat.card (V s d) = s.prod size * d ∧ Nat.card (T (V s d)) = 2^s.card * d.gcd 2 ∧ (K e (V s d) ↔ (∀ p ∈ s, size p ∣ e) ∧ d ∣ e) := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨a,b,c⟩ := stats hs e
  unfold V
  rw [Nat.card_prod,cardC,a,tors_prod,torsC,b,kill_prod,c,killC]; simp

def pool (e : ℕ) := (e+1).primesLE.filter fun p => size p ∣ e
def tags (b : ℕ) := (pool b.factorial).filter fun p => b < p
abbrev D (b : ℕ) := (tags b).prod id
abbrev E (b : ℕ) := b.factorial * D b
abbrev S (b : ℕ) := pool (E b)
lemma mem_pool {p e : ℕ} (he : 0 < e) : p ∈ pool e ↔ p.Prime ∧ size p ∣ e := by
  simp only [pool,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · tauto
  · rintro ⟨hp,h⟩; have := Nat.le_of_dvd he h
    refine ⟨⟨?_,hp⟩,h⟩; by_cases hh : p=2 <;> simp_all [size] ; omega
lemma Dpos (b : ℕ) : 0 < D b := by
  apply Finset.prod_pos; intro p h; exact ((mem_pool b.factorial_pos).mp (Finset.mem_filter.mp h).1).1.pos
lemma Epos (b : ℕ) : 0 < E b := Nat.mul_pos b.factorial_pos (Dpos b)
lemma sPr (b : ℕ) : Primes (S b) := fun _ h => ((mem_pool (Epos b)).mp h).1
lemma basePos {s : Finset ℕ} (hs : Primes s) : 0 < s.prod base := by
  apply Finset.prod_pos; intro p h; simp [base]; split <;> first | decide | exact (hs p h).pos
lemma small {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hpb : p ≤ b) : size p ∣ b.factorial := by
  apply Nat.dvd_factorial
  · have := hp.two_le; unfold size; split <;> omega
  · unfold size; split <;> omega
lemma dmem {p b : ℕ} (hp : p.Prime) : p ∣ D b ↔ p ∈ tags b := by
  rw [D,hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,h,hq⟩; have hqp := ((mem_pool b.factorial_pos).mp (Finset.mem_filter.mp h).1).1
    exact (Nat.prime_dvd_prime_iff_eq hp hqp).mp hq ▸ h
  · intro h; exact ⟨p,h,dvd_rfl⟩
lemma smallmem {p b : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hle : p ≤ b) : p ∈ S b := (mem_pool (Epos _)).mpr ⟨hp,(small hb hp hle).trans (dvd_mul_right ..)⟩
lemma Dsup (b : ℕ) : Supported (S b) (D b) := by
  intro p hp h
  have := ((mem_pool b.factorial_pos).mp (Finset.mem_filter.mp ((dmem hp).mp h)).1).2
  exact (mem_pool (Epos _)).mpr ⟨hp,this.trans (dvd_mul_right ..)⟩
lemma Dcop {b t : ℕ} (ht : t ≤ b) (ht0 : t ≠ 0) : t.Coprime (D b) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have := (Finset.mem_filter.mp ((dmem hp).mp h2)).2
  have := Nat.le_of_dvd ht0.bot_lt h1
  omega
lemma classV {s : Finset ℕ} (hs : Primes s) {d : ℕ} (hd : d ≠ 0) (hsd : Supported s d) {b : ℕ} (hb : 2 ≤ b) (i : I (V s d) (V (S b) (D b))) : (s = S b ∧ d = D b) ∨ ∃ p ∈ b.primesLE, p ≠ 2 ∧ s = (S b).erase p ∧ d = size p * D b := by
  obtain ⟨cs,ts,ks⟩ := statsV hs hd (E b)
  obtain ⟨cS,tS,kS⟩ := statsV (sPr b) (Dpos b).ne' (E b)
  obtain ⟨hps,hde⟩ := ks.mp ((kill_iso i).mpr (kS.mpr ⟨fun _ h => ((mem_pool (Epos b)).mp h).2, dvd_mul_left ..⟩))
  have sub : s ⊆ S b := fun p h => (mem_pool (Epos b)).mpr ⟨hs p h,hps p h⟩
  have card := Nat.card_congr i.some.toEquiv
  rw [cs,cS] at card
  have t := tors_iso i
  rw [ts,tS,(Dcop hb (by decide)).symm.gcd_eq_one,mul_one] at t
  have pos : 0 < s.prod size := Finset.prod_pos fun p h => (sizeProp (hs p h)).1
  by_cases he : s = S b
  · left; refine ⟨he,?_⟩; rw [← he] at card; exact Nat.eq_of_mul_eq_mul_left pos card
  right
  have lt : s.card < (S b).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,he⟩)
  have ht : d.gcd 2 = 2 := by
    have h2 := Nat.gcd_dvd_right d 2
    have := (Nat.dvd_prime Nat.prime_two).mp h2
    rcases this with h|h
    · rw [h,mul_one] at t; have := Nat.pow_lt_pow_right (by decide : 1 < 2) lt; omega
    · exact h
  rw [ht,← pow_succ] at t
  have hc : s.card + 1 = (S b).card := Nat.pow_right_injective (by decide : 2 ≤ 2) t
  obtain ⟨p,hp,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have hp' := sPr b p hp
  have hsb : s = (S b).erase p := Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hx),sub hx⟩) (by rw [Finset.card_erase_of_mem hp]; omega)
  have hi : insert p s = S b := by rw [hsb,Finset.insert_erase hp]
  rw [← hi,Finset.prod_insert hn] at card
  have heq : d = size p * D b := Nat.eq_of_mul_eq_mul_left pos (card.trans (by ring))
  have hp2 : p ≠ 2 := by rintro rfl; apply hn (hsd _ hp' _); exact ht ▸ Nat.gcd_dvd_left d 2
  have hdv : size p ∣ b.factorial := Nat.dvd_of_mul_dvd_mul_right (Dpos b) (heq ▸ hde)
  have hpb : p ≤ b := by
    by_contra! h
    apply hn (hsd p hp' _)
    rw [heq]; apply dvd_mul_of_dvd_right _ _
    exact (dmem hp').mpr (Finset.mem_filter.mpr ⟨(mem_pool b.factorial_pos).mpr ⟨hp',hdv⟩,h⟩)
  exact ⟨p,Nat.mem_primesLE.mpr ⟨hpb,hp'⟩,hp2,hsb,heq⟩

def R (b p : ℕ) := if p = 2 then S b else (S b).erase p
def A (b p : ℕ) := if p = 2 then D b else size p * D b
abbrev f (b p : ℕ) := (R b p).prod base * A b p
abbrev m (b : ℕ) := (S b).prod base * D b
lemma Rmem {b p q : ℕ} : q ∈ R b p ↔ q ∈ S b ∧ (p = 2 ∨ q ≠ p) := by by_cases h : p=2 <;> simp [R,h,and_comm]
lemma Rprime (b p : ℕ) : Primes (R b p) := fun _ h => sPr b _ (Rmem.mp h).1
lemma Apos {b p : ℕ} (hp : p.Prime) : 0 < A b p := by unfold A; split <;> first | exact Dpos b | exact Nat.mul_pos (sizeProp hp).1 (Dpos b)
lemma Asup {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hle : p ≤ b) : Supported (R b p) (A b p) := by
  by_cases h2 : p=2
  · simpa only [A,R,if_pos h2] using Dsup b
  intro q hq hd
  rw [A,if_neg h2] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · have hqp := Nat.le_of_dvd (sizeProp hp).1 h
    rw [size,if_neg h2] at hqp
    have hlt : q < p := by have := hp.two_le; omega
    exact Rmem.mpr ⟨smallmem hb hq (by omega),Or.inr hlt.ne⟩
  · exact Rmem.mpr ⟨Dsup b q hq h,Or.inr (fun he => hp.coprime_iff_not_dvd.mp (Dcop hle hp.ne_zero) (he ▸ h))⟩
lemma fIso {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hle : p ≤ b) : I (U (f b p)) (U (m b)) := by
  by_cases h2 : p=2
  · subst p; exact I.rf _
  have i := (normV (Rprime b p) (Apos hp).ne' (Asup hb hp hle))
  apply i.tr
  apply I.tr _ (normV (sPr b) (Dpos b).ne' (Dsup b)).sy
  have hc := Dcop (show size p ≤ b by rw [size,if_neg h2]; omega) (sizeProp hp).1.ne'
  have hi := ins (p := p) (Rprime b p) hp (fun h => (Rmem.mp h).2.elim h2 (fun hn => hn rfl))
  rw [show insert p (R b p) = S b by rw [R,if_neg h2,Finset.insert_erase (smallmem hb hp hle)]] at hi
  change I (U ((R b p).prod base) × C (A b p)) (U ((S b).prod base) × C (D b))
  rw [A,if_neg h2]
  apply ((I.rf _).pr (copC hc)).tr
  apply I.tr ⟨(MulEquiv.prodAssoc ..).symm⟩
  exact ((I.tr ⟨MulEquiv.prodComm ..⟩ hi.sy).pr (I.rf _))
lemma fDvd {b p q : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hle : p ≤ b) (hq : q.Prime) : q ∣ f b p ↔ q ∈ R b p := by
  rw [f,hq.dvd_mul,prod_eq (Rprime b p) hq]; exact or_iff_left_of_imp (Asup hb hp hle q hq)
lemma fInj {b : ℕ} (hb : 2 ≤ b) : Set.InjOn (f b) (b.primesLE : Set ℕ) := by
  intro p hp q hq he
  obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqe,hq'⟩ := Nat.mem_primesLE.mp hq
  by_contra hn
  have aux : ∀ t ∈ S b, t ∈ R b p ↔ t ∈ R b q := by
    intro t ht; rw [← fDvd hb hp' hle (sPr b t ht),← fDvd hb hq' hqe (sPr b t ht),he]
  have ap := aux p (smallmem hb hp' hle)
  have aq := aux q (smallmem hb hq' hqe)
  simp [Rmem,hn,Ne.symm hn,smallmem hb hp' hle,smallmem hb hq' hqe] at ap aq
  omega
abbrev F (b : ℕ) := {k : ℕ // 0 < k ∧ I (U k) (U (m b))}
lemma count {b : ℕ} (hb : 2 ≤ b) : Nat.card (F b) = b.primeCounting := by
  let g : ↥b.primesLE → F b := fun p => ⟨f b p, Nat.mul_pos (basePos (Rprime b p)) (Apos (Nat.mem_primesLE.mp p.2).2), fIso hb (Nat.mem_primesLE.mp p.2).2 (Nat.mem_primesLE.mp p.2).1⟩
  have gi : Function.Injective g := fun p q h => Subtype.ext (fInj hb p.2 q.2 (congrArg Subtype.val h))
  have gs : Function.Surjective g := by
    rintro ⟨k,hk,ik⟩
    obtain ⟨s,d,u,hs,hd,hd0,hu,he,ii⟩ := repV hk.ne'
    have ic := ii.sy.tr (ik.tr (normV (sPr b) (Dpos b).ne' (Dsup b)))
    have h2 := smallmem hb Nat.prime_two hb
    have hx : ∃ p ∈ b.primesLE, s = R b p ∧ d = A b p := by
      rcases classV hs hd0 hd hb ic with ⟨rfl',h⟩|⟨p,hp,h2',hs',hd'⟩
      · exact ⟨2,Nat.mem_primesLE.mpr ⟨hb,Nat.prime_two⟩,rfl',h⟩
      · exact ⟨p,hp,by simpa [R,h2'] using hs',by simpa [A,h2'] using hd'⟩
    obtain ⟨p,hp,rfl,rfl⟩ := hx
    have ht : 2 ∈ R b p := Rmem.mpr ⟨h2,by by_cases hh : p=2 <;> tauto⟩
    have hu' := hu.resolve_right fun h => h.2 ht
    refine ⟨⟨p,hp⟩,Subtype.ext ?_⟩
    change f b p = k
    rw [he,hu',mul_one]
  rw [Nat.card_congr (Equiv.ofBijective g ⟨gi,gs⟩).symm]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.primesLE_card_eq_primeCounting]
end A303

theorem OMA.solution : type_of% @OMA.S_oeis_a303712.main := by
  intro n hn
  obtain ⟨b,hb⟩ := Nat.surjective_primeCounting n
  have h : 2 ≤ b := by
    by_contra! ht
    have := Nat.primeCounting_eq_zero_iff.mpr (show b ≤ 1 by omega)
    omega
  refine ⟨A303.m b, Nat.mul_pos (A303.basePos (A303.sPr b)) (A303.Dpos b), ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (A303.count h).trans hb
