import OMAStatements.S_oeis_a317851

/-! Ordowski's eventual least pseudoprime conjecture. The two inputs isolate the
prime reservoir and the finite group identity-product bound used in Alford,
Granville and Pomerance, There are infinitely many Carmichael numbers.
The proof discards primes dividing the varying base before selecting factors. -/
namespace OMA.R_oeis_a317851_R1
open Finset

/-- Quantitative reservoir at each target scale, prior to deleting any primes. -/
def H1 : Prop := ∃ B : ℕ, ∀ p : ℕ, B≤p → ∃ L k x : ℕ, ∃ P : Finset ℕ,
  1<L ∧ k.Coprime L ∧ 1≤x ∧ x^(2*(⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1))<p ∧
  2*(⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1)+(p+1).primeFactors.card≤P.card ∧
  ∀ r∈P, Nat.Prime r ∧ r≤x ∧ r.Coprime L ∧ r≡1 [MOD k] ∧ r-1∣k*L

/-- Finite abelian group identity-product bound for the units modulo L.
Different integers may represent the same residue class. -/
def H2 : Prop := ∀ L : ℕ, 1<L → ∀ S : Finset ℕ, S.card=(⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1) →
  (∀ r∈S, Nat.Coprime r L) → ∃ T⊆S, T.Nonempty ∧ (∏ r∈T,r) ≡ 1 [MOD L]

theorem mod_product (S : Finset ℕ) (a b : ℕ)
    (pr : ∀ q∈S, Nat.Prime q) (h : ∀ q∈S, a≡b [MOD q]) :
    a≡b [MOD ∏ q∈S,q] := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (Nat.modEq_one : a ≡ b [MOD 1])
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have qq := pr q (mem_insert_self ..)
    apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).1
    · exact ⟨h q (mem_insert_self ..),ih (fun r hr=>pr r (mem_insert_of_mem hr)) (fun r hr=>h r (mem_insert_of_mem hr))⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes qq (pr r (mem_insert_of_mem hr))).mpr (fun e=>hq (e ▸ hr))

theorem product_one {k : ℕ} (S : Finset ℕ) (h : ∀ r∈S,r≡1 [MOD k]) :
    (∏ r∈S,r) ≡ 1 [MOD k] := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; rfl
  | @insert q S hq ih =>
    rw [prod_insert hq]
    simpa only [mul_one] using (h q (mem_insert_self ..)).mul (ih (fun r hr => h r (mem_insert_of_mem hr)))

theorem pick {L : ℕ} (hL : 1<L) (hyp : H2) (S : Finset ℕ)
    (hs : 2*(⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1)≤S.card) (units : ∀ r∈S, Nat.Coprime r L) :
    ∃ A B : Finset ℕ, A⊆S ∧ B⊆S ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      A.card+B.card≤2*(⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1) ∧ (∏ r∈A,r)≡1 [MOD L] ∧ (∏ r∈B,r)≡1 [MOD L] := by
  obtain ⟨a,as,ac⟩ := exists_subset_card_eq (by omega : (⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1)≤S.card)
  have bs : (⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1)≤(S\a).card := by rw [card_sdiff_of_subset as,ac];omega
  obtain ⟨b,ba,bc⟩ := exists_subset_card_eq bs
  have bS : b⊆S := ba.trans sdiff_subset
  obtain ⟨A,Aa,An,AP⟩ := hyp L hL a ac (fun r hr => units r (as hr))
  obtain ⟨B,Bb,Bn,BP⟩ := hyp L hL b bc (fun r hr => units r (bS hr))
  refine ⟨A,B,Aa.trans as,Bb.trans bS,Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (ba (Bb hb))).2 (Aa ha)),An,Bn,?_,AP,BP⟩
  have ca := card_le_card Aa
  have cb := card_le_card Bb
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317851.main := by
  rintro ⟨B,pools⟩ zero
  refine ⟨B,?_⟩
  intro p _ hp
  obtain ⟨L,k,x,P,hL,hk,hx,small,hcard,hP⟩ := pools p hp
  let S:=P\(p+1).primeFactors
  have big : 2*(⌈(ArithmeticFunction.carmichael L:ℝ)*(1+Real.log L)⌉₊+1)≤S.card := by
    have z := card_sdiff_add_card_inter P (p+1).primeFactors
    have h := card_le_card (inter_subset_right (s₁:=P) (s₂:=(p+1).primeFactors))
    dsimp [S];omega
  have orig {r} (hr:r∈S) := (hP r (mem_sdiff.mp hr).1)
  obtain ⟨a,b,ha,hb,dis,an,bn,cards,ap,bp⟩ := pick hL zero S big (fun _ hr => (orig hr).2.2.1)
  let T:=a∪b
  have ts : T⊆S := union_subset ha hb
  let N:=∏ r∈T,r
  have abprod : N=(∏ r∈a,r)*(∏ r∈b,r) := prod_union dis
  have large (U : Finset ℕ) (h : U⊆S) (hu : U.Nonempty) : 1<∏ r∈U,r := by
    obtain ⟨r,hr⟩ := hu
    exact (orig (h hr)).1.one_lt.trans_le (Nat.le_of_dvd (Finset.prod_pos (fun v hv => (orig (h hv)).1.pos)) (Finset.dvd_prod_of_mem _ hr))
  have lA := large a ha an
  have lB := large b hb bn
  have hN : 1<N := by rw [abprod];nlinarith
  have comp : ¬ Nat.Prime N := by
    rw [abprod]
    exact Nat.not_prime_mul (by omega) (by omega)
  have cls : N≡1 [MOD k*L] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hk).1
    refine ⟨product_one T (fun r hr => (orig (ts hr)).2.2.2.1),?_⟩
    rw [abprod]
    simpa only [mul_one] using ap.mul bp
  have div := (Nat.modEq_iff_dvd' hN.le).mp cls.symm
  have fermat : (p+1)^(N-1)≡1 [MOD N] := by
    apply mod_product T _ _ (fun r hr => (orig (ts hr)).1)
    intro r hr
    have pr := (orig (ts hr)).1
    have cop : Nat.Coprime (p+1) r := by
      apply Nat.Coprime.symm
      apply pr.coprime_iff_not_dvd.mpr
      intro bad
      exact (mem_sdiff.mp (ts hr)).2 (Nat.mem_primeFactors.mpr ⟨pr,bad,by omega⟩)
    have flt := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime pr] at flt
    obtain ⟨j,hj⟩ := (orig (ts hr)).2.2.2.2.trans div
    rw [hj,pow_mul]
    simpa using flt.pow j
  have nsmall : N<p := by
    have upper : N≤∏ _r∈T,x := Finset.prod_le_prod' (fun r hr => (orig (ts hr)).2.1)
    rw [prod_const] at upper
    exact (upper.trans (Nat.pow_le_pow_right (by omega) (by simpa only [T,card_union_of_disjoint dis] using cards))).trans_lt small
  exact lt_of_le_of_lt (Nat.sInf_le (s:={d : ℕ | 1<d ∧ ¬ d.Prime ∧ (p+1)^(d-1)≡1 [MOD d]}) ⟨hN,comp,fermat⟩) nsmall
end OMA.R_oeis_a317851_R1
