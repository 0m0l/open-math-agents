import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R3_H3_R1

/-! Shifted prime powers. A proper divisor-subproduct lies strictly between one and two times the corresponding prime-power product. Thus every nonempty proper cut has an incoming edge. We count vertices of the repeated odd support using entrances, branching, and simple chains. -/

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R3.H3.R1.H4.R1 of step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R3.H3.R1.H4
-- Credit: @minimumnz

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R3_H3_R1_H4_R1

open Nat Finset Erdos1052 OMA.R_Erdos1052_erdos_1052_R2

lemma incoming {n : ℕ} (h : IsUnitaryPerfect n)
    (U : Finset ℕ) (hu : U ⊆ n.primeFactors) (hne : U.Nonempty)
    (hrest : (n.primeFactors \ U).Nonempty) :
    ∃ q ∈ n.primeFactors \ U, ∃ p ∈ U, p ∣ 1 + q^n.factorization q := by
  obtain ⟨hn,hφ⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod hn.ne',← prod_sdiff hu] at hφ
  let P (p : ℕ) := p^n.factorization p
  let V := n.primeFactors \ U
  let X := ∏ p ∈ U, P p
  let Y := ∏ p ∈ V, P p
  let A := ∏ p ∈ U, (1+P p)
  let B := ∏ p ∈ V, (1+P p)
  have hn' : Y * X = n := (prod_sdiff (f:=P) hu).trans (prod_primeFactors_pow_self hn.ne')
  have hbal : B*A = 2*(Y*X) := by rw [hn'];exact hφ
  have hpos (p) (hp : p ∈ n.primeFactors) : 0 < P p :=
    pow_pos (mem_primeFactors.mp hp).1.pos _
  have hx : 0 < X := prod_pos fun p hp => hpos p (hu hp)
  have hxa : X < A := prod_lt_prod_of_nonempty (fun p hp => hpos p (hu hp))
    (fun p _ => show P p < 1+P p by omega) hne
  have hyb : Y < B := prod_lt_prod_of_nonempty (fun p hp => hpos p (mem_sdiff.mp hp).1)
    (fun p _ => show P p < 1+P p by omega) hrest
  have halt : A < 2*X := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    rw [hbal,show 2*(Y*X) = Y*(2*X) by ring]
    exact Nat.mul_lt_mul_of_pos_right hyb (by omega)
  by_contra! hno
  have hc : X.Coprime B := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    exact (mem_primeFactors.mp (hu hp)).1.coprime_iff_not_dvd.mpr (hno q hq p hp)
  have hd : X ∣ A := hc.dvd_of_dvd_mul_left (by rw [hbal,← mul_assoc];exact dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hd
  have hk1 : 1 < k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=X)
    rwa [mul_one,← hk]
  have hle := Nat.mul_le_mul_left X hk1
  omega
open Finset

lemma expand (R E : Finset ℕ) (N : ℕ → Finset ℕ) (b : ℕ)
    (he : E ⊆ R) (hn : ∀ q ∈ R, N q ⊆ R) (hb : ∀ q ∈ R, (N q).card ≤ b)
    (k : ℕ) :
    ∃ W : Finset ℕ, E ⊆ W ∧ W ⊆ R ∧ W.card ≤ E.card*(1+b)^k ∧
      ∀ q ∈ W, ∀ x ∈ N q, x ∉ W →
        ∃ f : ℕ → ℕ, f 0 = q ∧ (∀ i ≤ k, f i ∈ W) ∧
          (∀ i < k, f i ∈ N (f (i+1))) ∧
          (∀ i j, i < j → j ≤ k → f i ≠ f j) := by
  induction k with
  | zero =>
    refine ⟨E,Subset.rfl,he,by simp,fun q hq _ _ _ => ?_⟩
    exact ⟨fun _ => q,rfl,fun _ _ => hq,fun _ hi => by omega,fun _ _ hi hj => by omega⟩
  | succ k ih =>
    obtain ⟨W,hE,hR,hsize,hpath⟩ := ih
    let Z := W ∪ W.biUnion N
    have hw : W ⊆ Z := subset_union_left
    refine ⟨Z,hE.trans hw,union_subset hR (biUnion_subset.mpr fun q hq => hn q (hR hq)),?_,?_⟩
    · calc
        Z.card ≤ W.card + (W.biUnion N).card := card_union_le _ _
        _ ≤ W.card + ∑ q ∈ W, (N q).card := Nat.add_le_add_left card_biUnion_le _
        _ ≤ W.card + ∑ _q ∈ W, b :=
          Nat.add_le_add_left (sum_le_sum fun q hq => hb q (hR hq)) _
        _ = W.card * (1+b) := by simp [mul_add]
        _ ≤ _ := by rw [pow_succ,← mul_assoc];exact Nat.mul_le_mul_right _ hsize
    · intro q hq x hx hout
      have hnew : q ∉ W := fun h => hout (mem_union_right _ (mem_biUnion.mpr ⟨q,h,hx⟩))
      obtain ⟨r,hr,hrq⟩ := mem_biUnion.mp ((mem_union.mp hq).resolve_left hnew)
      obtain ⟨f,h0,hf,hstep,hinj⟩ := hpath r hr q hrq hnew
      let g (i : ℕ) : ℕ := Nat.casesOn i q f
      refine ⟨g,rfl,?_,?_,?_⟩
      · rintro (_|i) hi
        · exact hq
        · exact hw (hf i (by omega))
      · rintro (_|i) hi
        · change q ∈ N (f 0)
          rwa [h0]
        · exact hstep i (by omega)
      · rintro i (_|j) hi hj
        · omega
        cases i with
        | zero =>
          change q ≠ f j
          exact fun h => hnew (h.symm ▸ hf j (by omega))
        | succ i => exact hinj i j (by omega) (by omega)
open Finset

/-- How many repeated odd prime bases receive a contribution from the
2-part or from a simple odd prime? -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (5 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
      12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (R.filter fun p => ∃ q ∈ n.primeFactors \ R, p ∣ 1 + q^n.factorization q).card ≤ K

/-- Bound the internal outdegree of just one repeated prime. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (5 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
      12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    ∀ q ∈ R, (R.filter fun p => p ∣ 1 + q^n.factorization q).card ≤ K

/-- Bound the length of a simple chain of shifted divisibilities.
The chain is indexed from its last vertex back to its first. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (5 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
      12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    ∀ (m : ℕ) (f : ℕ → ℕ), (∀ i ≤ m, f i ∈ R) →
      (∀ i < m, f i ∣ 1 + f (i+1)^n.factorization (f (i+1))) →
      (∀ i j, i < j → j ≤ m → f i ≠ f j) → m ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R3_H3_R1.H4 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  refine ⟨a*(1+b)^(c+1),?_⟩
  intro n hn h1 h2 h3 S R hs he h4 h5 h6 h7 h8 h9
  specialize ha n hn h1 h2 h3 hs he h4 h5 h6 h7 h8 h9
  specialize hb n hn h1 h2 h3 hs he h4 h5 h6 h7 h8 h9
  specialize hc n hn h1 h2 h3 hs he h4 h5 h6 h7 h8 h9
  let E := R.filter fun p => ∃ q ∈ n.primeFactors \ R, p ∣ 1 + q^n.factorization q
  let N := fun q : ℕ => R.filter fun p => p ∣ 1 + q^n.factorization q
  obtain ⟨W,hE,hR,hw,hpath⟩ := expand R E N b (filter_subset _ _)
    (fun _ _ => filter_subset _ _) hb (c+1)
  suffices R ⊆ W from (card_le_card this).trans (hw.trans (Nat.mul_le_mul_right _ ha))
  by_contra hnot
  obtain ⟨r,hr,hrw⟩ := not_subset.mp hnot
  have hh : R \ W ⊆ n.primeFactors := sdiff_subset.trans (filter_subset _ _)
  have hout : (n.primeFactors \ (R \ W)).Nonempty := by
    obtain ⟨s,hs'⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨hsn,_,hs1⟩ := mem_filter.mp hs'
    exact ⟨s,mem_sdiff.mpr ⟨hsn,fun h =>
      (mem_filter.mp (mem_sdiff.mp h).1).2.2 hs1⟩⟩
  obtain ⟨q,hq,p,hp,hdiv⟩ := incoming hn _ hh ⟨r,mem_sdiff.mpr ⟨hr,hrw⟩⟩ hout
  obtain ⟨hpR,hpw⟩ := mem_sdiff.mp hp
  obtain ⟨hqn,hqout⟩ := mem_sdiff.mp hq
  have hqw : q ∈ W := by
    by_contra ho
    have hqr : q ∉ R := fun hm => hqout (mem_sdiff.mpr ⟨hm,ho⟩)
    exact hpw (hE (mem_filter.mpr ⟨hpR,q,mem_sdiff.mpr ⟨hqn,hqr⟩,hdiv⟩))
  obtain ⟨f,_,hf,hd,hi⟩ := hpath q hqw p (mem_filter.mpr ⟨hpR,hdiv⟩) hpw
  exact Nat.not_succ_le_self c (hc _ f (fun i h => hR (hf i h))
    (fun i h => (mem_filter.mp (hd i h)).2) hi)
end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R3_H3_R1_H4_R1
