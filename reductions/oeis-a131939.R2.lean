import OMAStatements.S_oeis_a131939

-- Reduction oeis-a131939.R2 of recurring gaps between consecutive three-almost-primes.
-- Credit: @vick33

open Finset
open OMA.S_oeis_a131939

namespace OMA.R_oeis_a131939_R2

/-- Each half of a recurrent positive even gap occurs at least once. -/
def H1 : Prop := ∀ n : ℕ, 0<n →
    (∀ M, ∃ x≥M, IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+2*n) ∧
       ∀ j, x<j → j<x+2*n → ¬IsThreeAlmostPrime j) →
    ∃ x, IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+n) ∧
       ∀ j, x<j → j<x+n → ¬IsThreeAlmostPrime j

/-- The published Goldston–Graham–Pintz–Yıldırım admissible-triple theorem,
restricted to the conclusion needed here. -/
def H2 : Prop := ∀ U V : Fin 3 → ℕ,
    (∀ i, 0<U i) → (∀ i, 0<V i) →
    (∀ i j, i≠j → U i*V j≠U j*V i) →
    (∀ p, p.Prime → ∃ t, ∀ i, ¬p∣U i*t+V i) →
    ∀ B, ∃ t≥B, ∃ i j : Fin 3, i≠j ∧
      (U i*t+V i).primeFactorsList.length=2 ∧
      (U j*t+V j).primeFactorsList.length=2

/-- A protected interval with two occupied marked sites yields an actual adjacent pair. -/
theorem isolated_pair (x a b : ℕ)
    (h : (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a)) ∨
         (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a+b)) ∨
         (IsThreeAlmostPrime (x+a) ∧ IsThreeAlmostPrime (x+a+b)))
    (hs : ∀ j, 0<j → j<a+b → j≠a → ¬ IsThreeAlmostPrime (x+j)) :
    (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a) ∧ ∀ y, x<y → y<x+a → ¬IsThreeAlmostPrime y) ∨ (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+(a+b)) ∧ ∀ y, x<y → y<x+(a+b) → ¬IsThreeAlmostPrime y) ∨ (IsThreeAlmostPrime (x+a) ∧ IsThreeAlmostPrime ((x+a)+b) ∧ ∀ y, (x+a)<y → y<(x+a)+b → ¬IsThreeAlmostPrime y) := by
  have left (h0 : IsThreeAlmostPrime x) (h1 : IsThreeAlmostPrime (x+a)) : (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a) ∧ ∀ y, x<y → y<x+a → ¬IsThreeAlmostPrime y) := by
    refine ⟨h0,h1,?_⟩
    intro y hy hb
    simpa [show x+(y-x)=y by omega] using hs (y-x) (by omega) (by omega) (by omega)
  rcases h with hh | hh | hh
  · exact Or.inl (left hh.1 hh.2)
  · by_cases mid : IsThreeAlmostPrime (x+a)
    · exact Or.inl (left hh.1 mid)
    · refine Or.inr (Or.inl ⟨hh.1,by simpa [Nat.add_assoc] using hh.2,?_⟩)
      intro y hy hb
      by_cases ye : y=x+a
      · simpa [ye] using mid
      · simpa [show x+(y-x)=y by omega] using hs (y-x) (by omega) (by omega) (by omega)
  · refine Or.inr (Or.inr ⟨hh.1,hh.2,?_⟩)
    intro y hy hb
    simpa [show x+(y-x)=y by omega] using hs (y-x) (by omega) (by omega) (by omega)

/-- Infinitely many protected intervals produce a *fixed* recurring gap among the three. -/
theorem recurring_of_protected (a b : ℕ) (H : ∀ M, ∃ x≥M,
    ((IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a)) ∨
     (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a+b)) ∨
     (IsThreeAlmostPrime (x+a) ∧ IsThreeAlmostPrime (x+a+b))) ∧
    ∀ j, 0<j → j<a+b → j≠a → ¬ IsThreeAlmostPrime (x+j)) :
    let recurring := fun d : ℕ => ∀ M, ∃ z ≥ M, IsThreeAlmostPrime z ∧
      IsThreeAlmostPrime (z+d) ∧ ∀ y, z<y → y<z+d → ¬IsThreeAlmostPrime y
    recurring a ∨ recurring b ∨ recurring (a+b) := by
  by_contra h
  obtain ⟨ha,hbc⟩ := not_or.mp h
  obtain ⟨hb,hc⟩ := not_or.mp hbc
  obtain ⟨A,hA⟩ := not_forall.mp ha
  obtain ⟨B,hB⟩ := not_forall.mp hb
  obtain ⟨C,hC⟩ := not_forall.mp hc
  obtain ⟨x,hx,h,hs⟩ := H (max A (max B C))
  rcases isolated_pair x a b h hs with hh|hh|hh
  · exact hA ⟨x,by omega,hh⟩
  · exact hC ⟨x,by omega,hh⟩
  · exact hB ⟨x+a,by omega,hh⟩

private theorem residue_table : ∀ a b : Fin 36, ∃ c : Fin 36,
    (¬4∣c.val ∧ ¬9∣c.val ∧ ¬6∣c.val) ∧ (¬4∣(c.val+a.val) ∧ ¬9∣(c.val+a.val) ∧ ¬6∣(c.val+a.val)) ∧ (¬4∣(c.val+b.val) ∧ ¬9∣(c.val+b.val) ∧ ¬6∣(c.val+b.val)) := by
  decide +kernel

theorem lowOK_congr {x y : ℕ} (h : x ≡ y [MOD 36]) : (¬4∣x ∧ ¬9∣x ∧ ¬6∣x) ↔ (¬4∣y ∧ ¬9∣y ∧ ¬6∣y) := by
  have eqd (p : ℕ) (hp : p∣36) : (p∣x ↔ p∣y) := h.dvd_iff hp
  simp only [eqd 4 (by decide),eqd 9 (by decide),eqd 6 (by decide)]

theorem small_choice (u v : ℕ) : ∃ c<36, (¬4∣c ∧ ¬9∣c ∧ ¬6∣c) ∧ (¬4∣(c+u) ∧ ¬9∣(c+u) ∧ ¬6∣(c+u)) ∧ (¬4∣(c+v) ∧ ¬9∣(c+v) ∧ ¬6∣(c+v)) := by
  obtain ⟨c,hc,hu,hv⟩ := residue_table ⟨u%36,Nat.mod_lt _ (by decide)⟩ ⟨v%36,Nat.mod_lt _ (by decide)⟩
  exact ⟨c,c.isLt,hc,(lowOK_congr ((Nat.mod_modEq _ _).add_left c.val)).mp hu,
     (lowOK_congr ((Nat.mod_modEq _ _).add_left c.val)).mp hv⟩

/-- Select a residue avoiding three specified shifts once the modulus exceeds three. -/
theorem avoid_three (p : ℕ) (hp : 3<p) (h : Fin 3 → ℕ) :
    ∃ r : ℕ, ∀ i, ¬p∣r+h i := by
  let : NeZero p := ⟨by omega⟩
  let B : Finset (ZMod p) := univ.image (fun i : Fin 3 => -(h i : ZMod p))
  have hc : B.card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    have := card_image_le (s:=univ) (f:=fun i : Fin 3 => -(h i : ZMod p))
    simp only [card_univ,Fintype.card_fin] at this
    exact this.trans_lt hp
  have hev : ∃ z, z∉B := by
    by_contra! he
    have hb : B=univ := eq_univ_of_forall he
    simp [hb] at hc
  obtain ⟨z,hz⟩ := hev
  refine ⟨z.val,?_⟩
  intro i hi
  have hh : ((z.val+h i : ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hi
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at hh
  exact hz (mem_image.mpr ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left hh).symm⟩)

theorem e3_mul {p u : ℕ} (hp : p.Prime) (hu : u.primeFactorsList.length=2) :
    OMA.S_oeis_a131939.IsThreeAlmostPrime (p*u) := by
  have h0 : u≠0 := by rintro rfl;simp at hu
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero h0).length_eq
  simpa [OMA.S_oeis_a131939.IsThreeAlmostPrime,Nat.primeFactorsList_prime hp,hu] using h

theorem fourth_blocks {p x : ℕ} (hp : p.Prime) (hx : x≠0) (hdiv : p^4∣x) :
    ¬OMA.S_oeis_a131939.IsThreeAlmostPrime x := by
  obtain ⟨c,rfl⟩ := hdiv
  have hc : c≠0 := by rintro rfl;simp at hx
  have h := (Nat.perm_primeFactorsList_mul (pow_ne_zero 4 hp.ne_zero) hc).length_eq
  simp [hp.primeFactorsList_pow] at h
  unfold OMA.S_oeis_a131939.IsThreeAlmostPrime
  omega



theorem large_primes (s:ℕ) : ∃ q:ℕ→ℕ, StrictMono q ∧ (∀ j, (q j).Prime) ∧ ∀ j,s+6<q j := by
  let q (j:ℕ) := Nat.nth Nat.Prime (s+7+j)
  have he : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨q,fun i j h => (Nat.nth_lt_nth he).mpr (by omega),fun j => ?_,fun j => ?_⟩
  · exact Nat.nth_mem_of_infinite he _
  · dsimp [q]
    have h := Nat.le_nth (p:=Nat.Prime) (n:=s+7+j) (fun hf => False.elim (he hf))
    omega

/-- Assemble the 36-condition and the independently chosen large-prime fourth powers. -/
theorem assemble_moduli {s c : ℕ} (q J W : ℕ→ℕ)
    (qi : Function.Injective q) (qp : ∀j,(q j).Prime) (hq : ∀j,s+6<q j)
    (hJ : ∀j ≤ s,J j ≤ s+1) :
    ∃ D R : ℕ, 0<D ∧ 36∣D ∧ R ≡ c [MOD 36] ∧
      (∀ j ≤ s, q j^4 ∣ D ∧ R+J j ≡ W j [MOD q j^4]) ∧
      (∀ p, p.Prime → p∣D → p=2 ∨ p=3 ∨ ∃ j ≤ s, p=q j) := by
  let I := range (s+1)
  let P := ∏ j ∈ I, q j^4
  have cop (i j : ℕ) (hij : i≠j) : (q i^4).Coprime (q j^4) :=
    (((Nat.coprime_primes (qp i) (qp j)).mpr (qi.ne hij)).pow_left 4).pow_right 4
  have h36 (j : ℕ) : Nat.Coprime 36 (q j ^ 4) := by
    have h2 := (Nat.coprime_primes Nat.prime_two (qp j)).mpr (by have := hq j;omega)
    have h3 := (Nat.coprime_primes (show Nat.Prime 3 by decide) (qp j)).mpr (by have := hq j;omega)
    exact ((h2.mul_left h2).mul_left (h3.mul_left h3)).pow_right 4
  let r (j : ℕ) := W j + q j^4 - J j
  let z := Nat.chineseRemainderOfFinset r (fun j => q j^4) I
    (fun j _ => pow_ne_zero _ (qp j).ne_zero) (fun i _ j _ hij => cop i j hij)
  have hP : Nat.Coprime 36 P := Nat.coprime_prod_right_iff.mpr (fun j _ => h36 j)
  let R := Nat.chineseRemainder hP c z.val
  have ppos : 0<P := Finset.prod_pos (fun j _ => pow_pos (qp j).pos 4)
  refine ⟨36*P,R.val,by positivity,dvd_mul_right _ _,R.property.1,?_,?_⟩
  · intro j hj
    have hjm : j∈I := mem_range.mpr (by omega)
    have div : q j^4∣P := Finset.dvd_prod_of_mem _ hjm
    have hl := ((R.property.2.of_dvd div).trans (z.property j hjm)).add_right (J j)
    have hle : J j ≤ W j + q j^4 := by
      have h := hJ j hj
      have h' := hq j
      have hp := Nat.le_self_pow (a:=q j) (n:=4) (by decide)
      omega
    refine ⟨div.trans (dvd_mul_left _ _),?_⟩
    simpa [r,Nat.sub_add_cancel hle,Nat.ModEq] using hl
  · intro p hp h
    rcases hp.dvd_mul.mp h with h | h
    · have h' : p∣(2:ℕ)*2*(3*3) := h
      simp only [hp.dvd_mul,or_self] at h'
      rcases h' with ha|hb
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ha)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hb))
    · obtain ⟨j,hj,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      exact Or.inr (Or.inr ⟨j,by have := mem_range.mp hj;omega,
        (Nat.prime_dvd_prime_iff_eq hp (qp j)).mp (hp.dvd_of_dvd_pow hdiv)⟩)

theorem shift_surjective {p D : ℕ} (hp : p.Prime) (hd : ¬p∣D) (R v : ℕ) :
    ∃ t, D*t+R ≡ v [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hD : (D : ZMod p)≠0 := by simpa [ZMod.natCast_eq_zero_iff] using hd
  let t : ZMod p := ((v:ZMod p)-(R:ZMod p))/(D:ZMod p)
  refine ⟨t.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [t]
  field_simp
  ring




private theorem low_profile (n : ℕ) (ok : (¬4∣n ∧ ¬9∣n ∧ ¬6∣n)) :
    ((if 2∣n then 2 else if 3∣n then 3 else 1)=1 ∧ ¬2∣n ∧ ¬3∣n) ∨
    ((if 2∣n then 2 else if 3∣n then 3 else 1)=2 ∧ 2∣n ∧ ¬4∣n ∧ ¬3∣n) ∨
    ((if 2∣n then 2 else if 3∣n then 3 else 1)=3 ∧ 3∣n ∧ ¬9∣n ∧ ¬2∣n) := by
  by_cases h : 2∣n
  · right;left;simp [h];omega
  · by_cases h' : 3∣n <;> simp [*]

/-- CRT certificate. Each marked endpoint has exactly one assigned local prime,
and every other site in the interval has a forced fourth power divisor. -/
theorem certificate (s c : ℕ) (A : Finset ℕ)
    (bound : ∀k∈A,k ≤ s) (good : ∀k∈A,(¬4∣(c+k) ∧ ¬9∣(c+k) ∧ ¬6∣(c+k))) :
    ∃ D R : ℕ, ∃ E : ℕ→ℕ, 0<D ∧ 36∣D ∧
     (∀k∈A, (E k).Prime ∧ E k∣D ∧ E k∣R+k ∧
       ∀p,p.Prime → p∣D → ¬p∣(R+k)/E k) ∧
     ∀j ≤ s, j∉A → ∃ q, q.Prime ∧ q^4∣D ∧ q^4∣R+j := by
  let small (n : ℕ) := if 2∣n then 2 else if 3∣n then 3 else 1
  have localProfile (k : ℕ) (hk : k∈A) :
      (small (c+k)=1 ∧ ¬2∣c+k ∧ ¬3∣c+k) ∨
      (small (c+k)=2 ∧ 2∣c+k ∧ ¬4∣c+k ∧ ¬3∣c+k) ∨
      (small (c+k)=3 ∧ 3∣c+k ∧ ¬9∣c+k ∧ ¬2∣c+k) := low_profile (c+k) (good k hk)
  obtain ⟨q,qi,qp,qbig⟩ := large_primes s
  let E (k : ℕ) := if small (c+k)=1 then q k else small (c+k)
  let J (j : ℕ) := if j∈A ∧ small (c+j)≠1 then s+1 else j
  let W (j : ℕ) := if j∈A ∧ small (c+j)=1 then q j else 0
  have jbound (j) (hj : j ≤ s) : J j ≤ s+1 := by dsimp [J];split <;> omega
  obtain ⟨D,R,dpos,d36,rc,rj,dprime⟩ := assemble_moduli (c:=c) q J W qi.injective qp qbig jbound
  have qdvd (j) (hj : j ≤ s) : q j∣R+J j := by
    have := (rj j hj).2.dvd_iff (dvd_pow_self _ (by decide : 4≠0))
    apply this.mpr
    dsimp [W];split <;> simp
  have qspec (j) (hj : j ≤ s) (k) (hk:k∈A) :
      q j∣R+k ↔ j=k ∧ small (c+k)=1 := by
    constructor
    · intro hd
      have hh := Nat.ModEq.add_left_cancel' R
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (qdvd j hj)).symm)
      have hklt : k < q j := by have := qbig j;have := bound k hk;omega
      have hjlt : J j < q j := by have := qbig j;have := jbound j hj;omega
      change k%q j=J j%q j at hh
      rw [Nat.mod_eq_of_lt hklt,Nat.mod_eq_of_lt hjlt] at hh
      dsimp [J] at hh
      split at hh
      · have := bound k hk;omega
      · next h => subst k;exact ⟨rfl,by tauto⟩
    · rintro ⟨rfl,h1⟩
      simpa [J,hk,h1] using qdvd j hj
  have qsq (k) (hk:k∈A) (s1 : small (c+k)=1) : ¬q k^2 ∣ R+k := by
    have hh := ((rj k (bound k hk)).2.dvd_iff (pow_dvd_pow (q k) (by decide : 2≤4)))
    simp [J,W,hk,s1] at hh
    intro hd
    have hl := Nat.le_of_dvd (qp k).pos (hh.mp hd)
    have hq := (qp k).two_le
    nlinarith
  refine ⟨D,R,E,dpos,d36,?_,?_⟩
  · intro k hk
    have hb := bound k hk
    have hq := qbig k
    have h36 := rc.add_right k
    have wd (p : ℕ) (hp : p∣36) : (p∣R+k) ↔ p∣c+k := h36.dvd_iff hp
    have low (p : ℕ) (hp : p=2 ∨ p=3) :
        (p∣R+k ↔ p=E k) ∧ ¬p^2∣R+k := by
      have ok := good k hk
      have H := localProfile k hk
      rcases hp with rfl|rfl <;> rw [wd _ (by decide),wd _ (by decide)] <;>
        rcases H with ⟨h,_,_⟩|⟨h,_,_,_⟩|⟨h,_,_,_⟩ <;> simp [E, *] <;> omega
    have spec (j) (hj : j ≤ s) : (q j∣R+k ↔ q j=E k) ∧ (q j=E k → ¬q j^2∣R+k) := by
      by_cases h1 : small (c+k)=1
      · simp only [E,h1,if_true,qspec j hj k hk,and_true,qi.injective.eq_iff]
        exact ⟨trivial,fun e => by subst j;exact qsq k hk h1⟩
      · have H := localProfile k hk
        have hsmall : small (c+k)=2 ∨ small (c+k)=3 := by tauto
        rcases hsmall with hs|hs <;>
          simp [E,hs,qspec j hj k hk,show q j≠2 by have := qbig j;omega,
              show q j≠3 by have := qbig j;omega]
    have H := localProfile k hk
    have ee : E k=q k ∨ E k=2 ∨ E k=3 := by
      rcases H with ⟨h,_,_⟩|⟨h,_,_,_⟩|⟨h,_,_,_⟩ <;> simp [E,h]
    have ep : (E k).Prime ∧ E k∣D ∧ E k∣R+k := by
      rcases ee with hh|hh|hh
      · rw [hh]
        exact ⟨qp k,(dvd_pow_self _ (by decide : 4≠0)).trans (rj k hb).1,(spec k hb).1.mpr hh.symm⟩
      · rw [hh]
        exact ⟨Nat.prime_two,(by decide : 2∣36).trans d36,(low 2 (Or.inl rfl)).1.mpr hh.symm⟩
      · rw [hh]
        exact ⟨by decide,(by decide : 3∣36).trans d36,(low 3 (Or.inr rfl)).1.mpr hh.symm⟩
    refine ⟨ep.1,ep.2.1,ep.2.2,?_⟩
    intro p hp hpd hbad
    have hmul := Nat.mul_dvd_mul_left (E k) hbad
    rw [Nat.mul_div_cancel' ep.2.2] at hmul
    have hpdiv : p∣R+k := (dvd_mul_left _ _).trans hmul
    rcases dprime p hp hpd with hp2|hp3|⟨j,hj,rfl⟩
    · have h := low p (Or.inl hp2)
      have he := h.1.mp hpdiv
      exact h.2 (by simpa only [←he,pow_two] using hmul)
    · have h := low p (Or.inr hp3)
      have he := h.1.mp hpdiv
      exact h.2 (by simpa only [←he,pow_two] using hmul)
    · have h := spec j hj
      have he := h.1.mp hpdiv
      exact h.2 he (by simpa only [←he,pow_two] using hmul)
  · intro j hj nj
    refine ⟨q j,qp j,(rj j hj).1,Nat.modEq_zero_iff_dvd.mp ?_⟩
    simpa [J,W,nj] using (rj j hj).2


private theorem pair_at_three (x a b : ℕ) {i j : Fin 3} (hne : i≠j)
    (hi : IsThreeAlmostPrime (x+ ![0,a,a+b] i))
    (hj : IsThreeAlmostPrime (x+ ![0,a,a+b] j)) :
   (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a)) ∨
   (IsThreeAlmostPrime x ∧ IsThreeAlmostPrime (x+a+b)) ∨
   (IsThreeAlmostPrime (x+a) ∧ IsThreeAlmostPrime (x+a+b)) := by
  fin_cases i <;> fin_cases j <;> simp [Nat.add_assoc] at * <;> tauto

/-- Each positive pair supplies an infinitely recurring actual gap among
a, b and a+b. All CRT, local and adjacency arguments are internal. -/
theorem recurring_triple (gg : H2) : ∀ a b, 0<a → 0<b →
    let recurring := fun d : ℕ => ∀ M, ∃ z ≥ M, IsThreeAlmostPrime z ∧
      IsThreeAlmostPrime (z+d) ∧ ∀ y, z<y → y<z+d → ¬IsThreeAlmostPrime y
    recurring a ∨ recurring b ∨ recurring (a+b) := by
  intro a b ha hb
  let h : Fin 3 → ℕ := ![0,a,a+b]
  have hi : Function.Injective h := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp [h] at * <;> omega
  let A : Finset ℕ := {0,a,a+b}
  have hm (i : Fin 3) : h i∈A := by fin_cases i <;> simp [h,A]
  have bound : ∀j∈A,j≤a+b := by
    intro j hmem
    simp [A] at hmem
    omega
  obtain ⟨c,_,hc,h1,h2⟩ := small_choice a (a+b)
  have ok : ∀j∈A,(¬4∣(c+j) ∧ ¬9∣(c+j) ∧ ¬6∣(c+j)) := by
    intro j hj
    simp [A] at hj
    rcases hj with rfl|rfl|rfl <;> simp [*]
  obtain ⟨D,R,E,dpos,d36,ends,blocked⟩ := certificate (a+b) c A bound ok
  let U (i:Fin 3) := D / E (h i)
  let V (i:Fin 3) := (R+h i) / E (h i)
  have eu (i) : E (h i)*U i=D := Nat.mul_div_cancel' (ends _ (hm i)).2.1
  have ev (i) : E (h i)*V i=R+h i := Nat.mul_div_cancel' (ends _ (hm i)).2.2.1
  have lin (i t) : E (h i)*(U i*t+V i)=D*t+R+h i := by
    rw [Nat.mul_add,←Nat.mul_assoc,eu,ev,Nat.add_assoc]
  have up (i) : 0<U i := by
    by_contra! hz
    have := eu i
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at this
    omega
  have vp (i) : 0<V i := by
    have H := (ends _ (hm i)).2.2.2 2 Nat.prime_two ((by decide : 2∣36).trans d36)
    change ¬2∣V i at H
    exact Nat.pos_of_ne_zero (fun hz => H (hz ▸ dvd_zero _))
  have det (i j) (ne : i≠j) : U i*V j≠U j*V i := by
    intro bad
    have hprod : D*(R+h j)=D*(R+h i) := calc
      D*(R+h j) = (E (h i)*E (h j))*(U i*V j) := by
        rw [←eu i,←ev j];ring
      _ = (E (h i)*E (h j))*(U j*V i) := by rw [bad]
      _ = D*(R+h i) := by rw [←eu j,←ev i];ring
    exact ne (hi (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left dpos hprod)).symm)
  have adm (p : ℕ) (hp : p.Prime) : ∃ t, ∀i, ¬p∣U i*t+V i := by
    by_cases hpd : p∣D
    · exact ⟨0,fun i => by simpa [V] using (ends _ (hm i)).2.2.2 p hp hpd⟩
    · have hp4 : 3<p := by
        have hno : ¬p∣36 := fun h => hpd (h.trans d36)
        have hh := hp.two_le
        by_contra! hle
        interval_cases p <;> norm_num at hno
      obtain ⟨r,hr⟩ := avoid_three p hp4 h
      obtain ⟨t,htt⟩ := shift_surjective hp hpd R r
      refine ⟨t,fun i hd => hr i ?_⟩
      apply ((htt.add_right (h i)).dvd_iff (dvd_refl _)).mp
      rw [←lin i t]
      exact (dvd_mul_of_dvd_right hd _)
  apply recurring_of_protected
  intro M
  obtain ⟨t,ht,i,j,hij,fi,fj⟩ := gg U V up vp det adm M
  have wt (k : Fin 3) (fk : (U k*t+V k).primeFactorsList.length=2) :
      IsThreeAlmostPrime (D*t+R+h k) := by
    rw [←lin]
    exact e3_mul (ends _ (hm k)).1 fk
  refine ⟨D*t+R,by nlinarith, pair_at_three _ _ _ hij (wt i fi) (wt j fj),?_⟩
  intro j hj hjs hjn
  have nj : j∉A := by simp [A];omega
  obtain ⟨q,qp,qd,qr⟩ := blocked j hjs.le nj
  apply fourth_blocks qp (by omega)
  rw [Nat.add_assoc]
  exact dvd_add (dvd_mul_of_dvd_left qd _) qr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131939.main := by
  intro half gg n hn
  have H := recurring_triple gg n n hn hn
  rcases H with h|h|h
  · obtain ⟨x,_,hx⟩ := h 0
    exact ⟨x,hx⟩
  · obtain ⟨x,_,hx⟩ := h 0
    exact ⟨x,hx⟩
  · exact half n hn (by simpa [two_mul] using h)

end OMA.R_oeis_a131939_R2
