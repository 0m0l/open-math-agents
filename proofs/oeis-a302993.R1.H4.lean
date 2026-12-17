import OMAReductions.R_oeis_a302993_R1

/-
Majorize the filtered prime product by a periodic score using capped valuations.
The Chinese remainder theorem makes the valuation weights independent.
For the primes above 256 bound the score tail by its fourth-base exponential
moment. Rounded finite convolutions handle the remaining primes.
The certified strict margin absorbs the final incomplete period.
-/

open Finset

namespace A302993CRT

/-- A truncated valuation, with zero in the last divisibility class. -/
def cappedVal (p cap n : ℕ) : Fin (cap + 1) :=
  ⟨if n = 0 then cap else min cap (n.factorization p), by split <;> omega⟩

/-- The number of representatives of one capped valuation in a prime-power period. -/
def stateCount (p cap e : ℕ) : ℕ :=
  if e < cap then (p - 1) * p ^ (cap - e - 1) else 1

theorem cappedVal_dvd_iff {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) (n : ℕ) :
    k ≤ (cappedVal p cap n).val ↔ p ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn, cappedVal, hk]
  · simp [cappedVal, hn, hk, hp.pow_dvd_iff_le_factorization hn]

theorem cappedVal_mod {p cap M : ℕ} (hp : p.Prime) (hM : p ^ cap ∣ M) (n : ℕ) :
    cappedVal p cap (n % M) = cappedVal p cap n := by
  apply Fin.ext
  have h (k : ℕ) (hk : k ≤ cap) :
      p ^ k ∣ n % M ↔ p ^ k ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd n ((Nat.pow_dvd_pow p hk).trans hM)]
  apply Nat.le_antisymm
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← h _ (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt)]
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      h _ (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt)]

theorem factorization_eq_of_cappedVal_lt {p cap n : ℕ}
    (hn : n ≠ 0) (h : (cappedVal p cap n).val < cap) :
    n.factorization p = (cappedVal p cap n).val := by
  simp only [cappedVal, if_neg hn] at h ⊢
  omega

private theorem count_multiples {a : ℕ} (ha : 0 < a) (b : ℕ) :
    ((range (a * b)).filter (fun x => a ∣ x)).card = b := by
  have hinj : Function.Injective (fun x : ℕ => a * x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  have hset : (range (a * b)).filter (fun x => a ∣ x) = (range b).image (fun x => a * x) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, y, rfl⟩
      exact ⟨y, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
    · rintro ⟨y, hlt, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hlt ha, dvd_mul_right a y⟩
  rw [hset, card_image_of_injective _ hinj, card_range]

private theorem count_pow_multiples {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) :
    ((range (p ^ cap)).filter (fun x => p ^ k ∣ x)).card = p ^ (cap - k) := by
  rw [← Nat.sub_add_cancel hk, pow_add, mul_comm]
  simpa only [Nat.add_sub_cancel] using count_multiples (pow_pos hp.pos k) (p ^ (cap - k))

/-- Switch between a finite residue type and the equivalent range of naturals. -/
theorem card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {x : Fin n // P x.val} = ((range n).filter P).card := by
  let e : {x : Fin n // P x.val} ≃ ↥((range n).filter P) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.isLt, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, mem_range.mp (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem card_cappedVal {p cap : ℕ} (hp : p.Prime) (e : Fin (cap + 1)) :
    Fintype.card {x : Fin (p ^ cap) // cappedVal p cap x.val = e} = stateCount p cap e.val := by
  rw [card_fin_filter (p ^ cap) (fun x => cappedVal p cap x = e)]
  by_cases he : e.val < cap
  · have he' : e.val ≤ cap := Nat.le_of_lt he
    have he'' : e.val + 1 ≤ cap := he
    let big := (range (p ^ cap)).filter (fun x => p ^ e.val ∣ x)
    let small := (range (p ^ cap)).filter (fun x => p ^ (e.val + 1) ∣ x)
    have hs : small ⊆ big := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx₁, (Nat.pow_dvd_pow p (Nat.le_succ e.val)).trans hx₂⟩
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) = big \ small := by
      ext x
      simp only [big, small, mem_filter, mem_sdiff, ← cappedVal_dvd_iff hp he',
        ← cappedVal_dvd_iff hp he'']
      constructor
      · rintro ⟨hx, h⟩
        simp [hx, h]
      · rintro ⟨⟨hx, hl⟩, hu⟩
        refine ⟨hx, Fin.ext ?_⟩
        have hnot : ¬ e.val + 1 ≤ (cappedVal p cap x).val := fun h => hu ⟨hx, h⟩
        omega
    rw [hset, card_sdiff_of_subset hs, count_pow_multiples hp he', count_pow_multiples hp he'',
      stateCount, if_pos he]
    rw [show cap - e.val = (cap - (e.val + 1)) + 1 by omega, pow_succ', Nat.sub_mul, Nat.add_sub_cancel, one_mul]
  · have heq : e.val = cap := by have := e.isLt; omega
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) =
        (range (p ^ cap)).filter (fun x => p ^ cap ∣ x) := by
      ext x
      simp only [mem_filter, ← cappedVal_dvd_iff hp le_rfl]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, h.symm ▸ heq.ge⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, Fin.ext ?_⟩
        have := (cappedVal p cap x).isLt
        omega
    rw [hset, count_pow_multiples hp le_rfl, Nat.sub_self, pow_zero, stateCount, if_neg he]

section CRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chinese remainder equivalence with coordinates equal to ordinary remainders. -/
noncomputable def crt (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) :
    Fin (∏ i, q i) ≃ (∀ i, Fin (q i)) := by
  classical
  let f (x : Fin (∏ i, q i)) (i : ι) : Fin (q i) := ⟨x.val % q i, Nat.mod_lt _ (hq i)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨?_, by simp⟩)
  intro a
  let z := Nat.chineseRemainderOfFinset (fun i => (a i).val) q univ
    (fun i _ => (hq i).ne') (fun _ _ _ _ h => hcop h)
  have hz : z.val < ∏ i, q i := Nat.chineseRemainderOfFinset_lt_prod ..
  refine ⟨⟨z.val, hz⟩, funext fun i => Fin.ext ?_⟩
  change z.val % q i = (a i).val
  have hzmod : z.val % q i = (a i).val % q i := z.property i (mem_univ i)
  exact hzmod.trans (Nat.mod_eq_of_lt (a i).isLt)

theorem crt_apply_val (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (x : Fin (∏ i, q i)) (i : ι) :
    (crt q hq hcop x i).val = x.val % q i := rfl

theorem card_good (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    Fintype.card {x : Fin (∏ i, p i ^ cap i) // Good (fun i => cappedVal (p i) (cap i) x.val)} =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val := by
  classical
  let q : ι → ℕ := fun i => p i ^ cap i
  let qpos (i : ι) : 0 < q i := pow_pos (hp i).pos _
  let qcop : Pairwise (fun i j => (q i).Coprime (q j)) := fun {i j} hij =>
    Nat.coprime_pow_primes (cap i) (cap j) (hp i) (hp j) (hd.ne hij)
  let val (a : ∀ i, Fin (q i)) (i : ι) : Fin (cap i + 1) := cappedVal (p i) (cap i) (a i).val
  have hval (x : Fin (∏ i, q i)) :
      (fun i => cappedVal (p i) (cap i) x.val) = val (crt q qpos qcop x) := by
    funext i
    simp only [val, crt_apply_val]
    exact (cappedVal_mod (hp i) (dvd_refl (q i)) x.val).symm
  let e : {x : Fin (∏ i, q i) // Good (fun i => cappedVal (p i) (cap i) x.val)} ≃
      {a : (∀ i, Fin (q i)) // Good (val a)} :=
    (crt q qpos qcop).subtypeEquiv fun x => by rw [hval]
  rw [Fintype.card_congr e, Fintype.card_subtype]
  let s := univ.filter (fun a => Good (val a))
  have hmaps : (s : Set (∀ i, Fin (q i))).MapsTo val (univ.filter Good) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro v hv
  have hgood : Good v := (mem_filter.mp hv).2
  have hfiber : s.filter (fun a => val a = v) = univ.filter (fun a => val a = v) := by
    ext a
    simp only [s, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hgood, h⟩⟩
  rw [hfiber, ← Fintype.card_subtype]
  let e' : {a : (∀ i, Fin (q i)) // val a = v} ≃
      {a : (∀ i, Fin (q i)) // ∀ i, cappedVal (p i) (cap i) (a i).val = v i} :=
    Equiv.subtypeEquivRight fun _ => funext_iff
  let e'' := Equiv.subtypePiEquivPi
    (p := fun i (a : Fin (q i)) => cappedVal (p i) (cap i) a.val = v i)
  rw [Fintype.card_congr (e'.trans e''), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_cappedVal (hp i) (v i)

/-- Count good residue classes directly in one period of natural numbers. -/
theorem card_good_range (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    ((range (∏ i, p i ^ cap i)).filter (fun n => Good (fun i => cappedVal (p i) (cap i) n))).card =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val :=
  (card_fin_filter _ _).symm.trans (card_good p cap hp hd Good)

omit [DecidableEq ι] in
/-- A condition on all capped valuations is periodic modulo the joint period. -/
theorem good_mod_iff (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) (n : ℕ) :
    Good (fun i => cappedVal (p i) (cap i) (n % (∏ j, p j ^ cap j))) ↔
      Good (fun i => cappedVal (p i) (cap i) n) := by
  have h i : p i ^ cap i ∣ ∏ j, p j ^ cap j := Finset.dvd_prod_of_mem _ (mem_univ i)
  simp only [cappedVal_mod (hp _) (h _)]

end CRT

section Weighted

/-- Evaluate a function over tuples, weighted by the product of the coordinate multiplicities. -/
def mass {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℕ) (f : (∀ i, α i) → ℕ) :=
  ∑ v, (∏ i, w i (v i)) * f v

/-- Splitting the last coordinate gives the same order as a left fold through the prime rows. -/
theorem mass_snoc {n : ℕ} {α : Fin (n+1) → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℕ) (f : (∀ i, α i) → ℕ) :
    mass w f = ∑ a : α (Fin.last n), w (Fin.last n) a *
      mass (fun i : Fin n => w i.castSucc) (fun v => f (Fin.snoc v a)) := by
  classical
  unfold mass
  rw [← (Fin.snocEquiv α).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

/-- Total weight of the state vectors whose scores sum to at least the threshold. -/
def thresholdMass {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) : ℕ :=
  mass w (fun v => if k ≤ ∑ i, s i (v i) then 1 else 0)

theorem thresholdMass_zero {α : Fin 0 → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) :
    thresholdMass w s k = if k = 0 then 1 else 0 := by
  classical
  simp [thresholdMass, mass]

/-- Turning a threshold into a remaining threshold gives the convolution used by the
certificate's finite table. This identity never enumerates a whole period. -/
theorem thresholdMass_snoc {n : ℕ} {α : Fin (n+1) → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) :
    thresholdMass w s k = ∑ a : α (Fin.last n), w (Fin.last n) a *
      thresholdMass (fun i : Fin n => w i.castSucc) (fun i : Fin n => s i.castSucc)
        (k - s (Fin.last n) a) := by
  classical
  unfold thresholdMass
  rw [mass_snoc]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  funext v
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Nat.sub_le_iff_le_add]

/-- Count a threshold depending on the head valuations, with the tail certified by
a sum of integer scores. The right side matches the two stages of the certificate. -/
theorem card_threshold_range {h t : ℕ} (p cap : Fin h ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (need : (∀ i : Fin h, Fin (cap (.inl i) + 1)) → ℕ)
    (score : ∀ i : Fin t, Fin (cap (.inr i) + 1) → ℕ) :
    ((range (∏ j, p j ^ cap j)).filter (fun n =>
      need (fun i => cappedVal (p (.inl i)) (cap (.inl i)) n) ≤
        ∑ i, score i (cappedVal (p (.inr i)) (cap (.inr i)) n))).card =
    mass (fun (i : Fin h) (e : Fin (cap (.inl i) + 1)) =>
      stateCount (p (.inl i)) (cap (.inl i)) e.val) (fun head =>
        thresholdMass (fun (i : Fin t) (e : Fin (cap (.inr i) + 1)) =>
          stateCount (p (.inr i)) (cap (.inr i)) e.val) score (need head)) := by
  classical
  let α (j : Fin h ⊕ Fin t) := Fin (cap j + 1)
  let G (v : ∀ j, α j) := need (fun i => v (.inl i)) ≤ ∑ i, score i (v (.inr i))
  rw [card_good_range p cap hp hd G, Finset.sum_filter]
  rw [← (Equiv.sumPiEquivProdPi α).symm.sum_comp, Fintype.sum_prod_type]
  unfold thresholdMass mass
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Fintype.prod_sum_type, Equiv.sumPiEquivProdPi, mul_ite]

/-- The product valuation weights partition all residue classes in the period. -/
theorem total_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) :
    (∑ v : ∀ i, Fin (cap i + 1), ∏ i, stateCount (p i) (cap i) (v i).val) =
      ∏ i, p i ^ cap i := by
  simpa using (card_good_range p cap hp hd (fun _ => True)).symm

/-- Multiplying row polynomials packs the weighted tuple scores as digits. The offset may
depend on the complete head tuple, whereas each tail score depends on its own coordinate. -/
theorem packed_weight {H T : Type*} [Fintype H] [Fintype T] [DecidableEq H] [DecidableEq T]
    (α : H ⊕ T → Type*) [∀ i, Fintype (α i)] (w : ∀ i, α i → ℕ)
    (offset : (∀ i : H, α (.inl i)) → ℕ) (score : ∀ i : T, α (.inr i) → ℕ) (B : ℕ) :
    (∑ v : ∀ i, α i, (∏ i, w i (v i)) *
      B ^ (offset (fun i => v (.inl i)) + ∑ i, score i (v (.inr i)))) =
    (∑ head : ∀ i : H, α (.inl i), (∏ i, w (.inl i) (head i)) * B ^ offset head) *
      (∏ i : T, ∑ e : α (.inr i), w (.inr i) e * B ^ score i e) := by
  classical
  rw [← (Equiv.sumPiEquivProdPi α).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul,
    Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Fintype.prod_sum_type, Equiv.sumPiEquivProdPi, pow_add, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, mul_assoc, mul_left_comm, mul_comm]

end Weighted

end A302993CRT

/- The periodic sieve follows the certificate in the team proof of A180481.R1.H1. -/
namespace A302993Prime

private def periodMask (d : ℕ) := (2^(d*(50001/d+1))-1)/(2^d-1)
private def periods := (List.range 222).map (fun i => i+2)
private def checks (d : ℕ) := decide (0 < d ∧
  periodMask d % 2^d = 1 ∧
  (periodMask d >>> d) % 2^(50001-d) = periodMask d % 2^(50001-d))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem allPeriods : periods.all checks = true := by decide +kernel

private theorem marks (d : ℕ) (hd : d ∈ periods) (n : ℕ) (hn : n < 50001) :
    (periodMask d).testBit n = true ↔ d ∣ n := by
  obtain ⟨hp, hlow, hshift⟩ : 0 < d ∧ periodMask d % 2^d = 1 ∧
      (periodMask d >>> d) % 2^(50001-d) = periodMask d % 2^(50001-d) :=
    of_decide_eq_true (List.all_eq_true.mp allPeriods d hd)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n < d
    · have h := congrArg (fun w : ℕ => w.testBit n) hlow
      simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and] at h
      rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hv
        by_contra hn'
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hv
        omega
    · have hb : n-d < 50001-d := by omega
      have h := congrArg (fun w : ℕ => w.testBit (n-d)) hshift
      simp only [Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_sub_of_le (show d ≤ n by omega)] at h
      rw [h, ih (n-d) (by omega) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]

private def unionMask : List ℕ → ℕ
  | [] => 0
  | d :: ds => periodMask d ||| unionMask ds

private theorem union_spec (ds : List ℕ) (n : ℕ) :
    (unionMask ds).testBit n = true ↔ ∃ d ∈ ds, (periodMask d).testBit n = true := by
  induction ds with
  | nil => simp [unionMask]
  | cons d ds ih => simp [unionMask, ih]

def primeBits : ℕ := 0x828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem sieve_eq : primeBits >>> 224 =
    (((2^50001-1) ^^^ (unionMask periods % 2^50001)) >>> 224) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem primeBits_spec (n : ℕ) (hb : n ≤ 50000) : primeBits.testBit n = true ↔ n.Prime := by
  have hb' : n < 50001 := by omega
  by_cases h : n < 224
  · have ht : ∀ i : Fin 224, primeBits.testBit i.val = true ↔ i.val.Prime := by decide +kernel
    exact ht ⟨n,h⟩
  have he := congrArg (fun w : ℕ => w.testBit (n-224)) sieve_eq
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le (show 224 ≤ n by omega),
    Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hb', decide_true,
    Bool.true_and, Bool.true_xor] at he
  rw [he, Bool.not_eq_true']
  have hperiod (d : ℕ) : d ∈ periods ↔ 2 ≤ d ∧ d ≤ 223 := by
    simp only [periods, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      omega
    · rintro ⟨hx,hy⟩
      exact ⟨d-2, by omega, by omega⟩
  constructor
  · intro hv
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hle hdiv
    have hroot : n.sqrt < 224 := Nat.sqrt_lt.mpr (by omega)
    have hm := (hperiod d).mpr ⟨hd,by omega⟩
    have ht := (union_spec periods n).mpr ⟨d,hm,(marks d hm n hb').mpr hdiv⟩
    simp_all
  · intro hp
    cases hv : (unionMask periods).testBit n with
    | false => rfl
    | true =>
      obtain ⟨d,hd,hh⟩ := (union_spec periods n).mp hv
      have hl := (hperiod d).mp hd
      have h1 := Nat.prime_def_lt.mp hp |>.2 d (by omega) ((marks d hd n hb').mp hh)
      omega

end A302993Prime

open Filter Finset

namespace A302993Upper

/-- Every integer counted by the original predicate maps to its residue and block number. -/
theorem count_le_blocks (good residue : ℕ → Prop) [DecidablePred good] [DecidablePred residue]
    {M X : ℕ} (hgood : ∀ a, good a → residue (a % M)) (hm : 0 < M) :
    ((range X).filter good).card ≤ ((range M).filter residue).card * (X / M + 1) := by
  let pair : ℕ → ℕ × ℕ := fun a => (a % M, a / M)
  rw [← card_range (X / M + 1), ← card_product]
  apply card_le_card_of_injOn pair
  · intro a ha
    obtain ⟨haX, hg⟩ := mem_filter.mp ha
    apply mem_product.mpr
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), hgood _ hg⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp haX).le))⟩
  · intro a _ b _ h
    have hm' : a % M = b % M := congrArg Prod.fst h
    have hd : a / M = b / M := congrArg Prod.snd h
    calc
      a = a % M + M * (a / M) := (Nat.mod_add_div a M).symm
      _ = b % M + M * (b / M) := by rw [hm', hd]
      _ = b := Nat.mod_add_div b M

/-- A strict upper bound on the residue fraction absorbs the incomplete final period. -/
theorem eventually_pow_upper (good residue : ℕ → Prop)
    [DecidablePred good] [DecidablePred residue] {M : ℕ} {c : ℝ}
    (hgood : ∀ a, good a → residue (a % M)) (hm : 0 < M)
    (hc : (((range M).filter residue).card : ℝ) / M < c) :
    ∀ᶠ n : ℕ in atTop, (((range (10 ^ n)).filter good).card : ℝ) ≤ c * (10 : ℝ) ^ n := by
  let A := ((range M).filter residue).card
  let d : ℝ := (A : ℝ) / M
  have hd : 0 < c - d := sub_pos.mpr hc
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((A : ℝ) / (c - d)) (by norm_num : (1 : ℝ) < 10)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hδ : (A : ℝ) ≤ 10 ^ n * (c - d) :=
    (div_le_iff₀ hd).mp (hN.le.trans (pow_le_pow_right₀ (by norm_num) hn))
  have hcount : (((range (10 ^ n)).filter good).card : ℝ) ≤
      (A : ℝ) * (((10 ^ n / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast count_le_blocks good residue (X := 10 ^ n) hgood hm
  have hdiv : (((10 ^ n / M : ℕ) : ℝ)) ≤ (10 : ℝ)^n / M := by
    apply (le_div_iff₀ hm').mpr
    exact_mod_cast Nat.div_mul_le_self (10^n) M
  calc
    _ ≤ (A : ℝ) * (((10^n / M : ℕ) : ℝ) + 1) := hcount
    _ ≤ (A : ℝ) * ((10 : ℝ)^n / M + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hdiv 1) (by positivity)
    _ = d * (10 : ℝ)^n + A := by dsimp [d]; ring
    _ ≤ _ := by linarith only [hδ]

end A302993Upper

namespace A302993Upper

open Finset A302993CRT

noncomputable def factor (p e : ℕ) : ℝ := if e = 0 then 1 else 1 + 1 / (p : ℝ)^e

theorem one_le_factor (p e : ℕ) : 1 ≤ factor p e := by
  unfold factor
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (by positivity)

/-- At each actual prime divisor of m the capped factor dominates its true factor. -/
theorem product_le_capped (m bound : ℕ) (primes : Finset ℕ) (cap : ℕ → ℕ)
    (hm : 0 < m) (hc : ∀ p ∈ primes, 0 < cap p)
    (hcover : ∀ p, p.Prime → p ≤ bound → p ∈ primes) :
    (∏ p ∈ m.primeFactors.filter (fun p => p ≤ bound), (1 + 1 / (p : ℝ)^m.factorization p)) ≤
      ∏ p ∈ primes, factor p (cappedVal p (cap p) m).val := by
  classical
  let small := m.primeFactors.filter (fun p => p ≤ bound)
  have hsub : small ⊆ primes := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact hcover p (Nat.prime_of_mem_primeFactors h1) h2
  calc
    _ ≤ ∏ p ∈ small, factor p (cappedVal p (cap p) m).val := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have hf := (mem_filter.mp hp).1
      have hp1 := Nat.prime_of_mem_primeFactors hf
      have hfact := hp1.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hf)
      have hcap := hc p (hsub hp)
      have he : (cappedVal p (cap p) m).val = min (cap p) (m.factorization p) := by
        simp only [cappedVal, if_neg hm.ne']
      have hmin : 0 < min (cap p) (m.factorization p) := lt_min hcap hfact
      rw [he, factor, if_neg hmin.ne']
      apply add_le_add_right
      apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast hp1.pos) _)
      exact pow_le_pow_right₀ (by exact_mod_cast hp1.one_le) (min_le_right ..)
    _ ≤ _ := prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => zero_le_one.trans (one_le_factor p _))
      (fun p _ _ => one_le_factor p _)

/-- A strict product inequality forces the certified integral score past the head threshold. -/
theorem scores_reach_threshold {m bound threshold : ℕ} {base : ℝ}
    (head tail : Finset ℕ) (disjoint : Disjoint head tail) (cap score : ℕ → ℕ)
    (hm : 0 < m) (hbase : 1 ≤ base) (hc : ∀ p ∈ head ∪ tail, 0 < cap p)
    (hcover : ∀ p, p.Prime → p ≤ bound → p ∈ head ∪ tail)
    (hrow : ∀ p ∈ tail, factor p (cappedVal p (cap p) m).val ≤ base ^ score p)
    (hhead : 0 < threshold →
       (∏ p ∈ head, factor p (cappedVal p (cap p) m).val) * base ^ (threshold - 1) ≤ 199/100)
    (hexceeds : (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ bound),
        (1 + 1 / (p : ℝ)^m.factorization p)) : threshold ≤ ∑ p ∈ tail, score p := by
  by_contra! hlt
  have ht := (hexceeds.trans_le (product_le_capped m bound (head ∪ tail) cap hm hc hcover))
  rw [prod_union disjoint] at ht
  have ht' : (∏ p ∈ tail, factor p (cappedVal p (cap p) m).val) ≤
      base ^ (threshold - 1) := by
    calc
      _ ≤ ∏ p ∈ tail, base ^ score p :=
        prod_le_prod (fun p _ => zero_le_one.trans (one_le_factor p _)) hrow
      _ = base ^ (∑ p ∈ tail, score p) := prod_pow_eq_pow_sum ..
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  have hpos : 0 ≤ ∏ p ∈ head, factor p (cappedVal p (cap p) m).val :=
    prod_nonneg fun p _ => zero_le_one.trans (one_le_factor p _)
  exact (not_lt_of_ge (hhead (by omega))) (ht.trans_le (mul_le_mul_of_nonneg_left ht' hpos))

end A302993Upper

namespace A302993UpperNumeric

structure Row where
  p : Nat
  extras : List Nat
  deriving Inhabited

def Row.cap (r : Row) : Nat := r.extras.length + 1

def Row.score (r : Row) (e : Nat) : Nat :=
  if e = 0 then 0 else r.extras[e-1]?.getD 1

def Row.q (r : Row) : Nat := r.p ^ r.cap

def smallRows : Array Row :=

#[
  ⟨7, [35, 6]⟩, ⟨11, [23, 3]⟩, ⟨13, [20, 2]⟩, ⟨17, [15]⟩, ⟨19, [14]⟩,
  ⟨23, [11]⟩, ⟨29, [9]⟩, ⟨31, [9]⟩, ⟨37, [7]⟩, ⟨41, [7]⟩,
  ⟨43, [6]⟩, ⟨47, [6]⟩, ⟨53, [5]⟩, ⟨59, [5]⟩, ⟨61, [5]⟩,
  ⟨67, [4]⟩, ⟨71, [4]⟩, ⟨73, [4]⟩, ⟨79, [4]⟩, ⟨83, [4]⟩,
  ⟨89, [3]⟩, ⟨97, [3]⟩, ⟨101, [3]⟩, ⟨103, [3]⟩, ⟨107, [3]⟩,
  ⟨109, [3]⟩, ⟨113, [3]⟩, ⟨127, [3]⟩, ⟨131, [2]⟩, ⟨137, [2]⟩,
  ⟨139, [2]⟩, ⟨149, [2]⟩, ⟨151, [2]⟩, ⟨157, [2]⟩, ⟨163, [2]⟩,
  ⟨167, [2]⟩, ⟨173, [2]⟩, ⟨179, [2]⟩, ⟨181, [2]⟩, ⟨191, [2]⟩,
  ⟨193, [2]⟩, ⟨197, [2]⟩, ⟨199, [2]⟩, ⟨211, [2]⟩, ⟨223, [2]⟩,
  ⟨227, [2]⟩, ⟨229, [2]⟩, ⟨233, [2]⟩, ⟨239, [2]⟩, ⟨241, [2]⟩,
  ⟨251, [2]⟩]

def primes0 : Array Nat := #[
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]

def primes1 : Array Nat := #[
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
  1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
  1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399,
  1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559]

def primes2 : Array Nat := #[
  1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
  2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]

def primes3 : Array Nat := #[
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473,
  2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
  2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061]

def primes4 : Array Nat := #[
  3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467,
  3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643,
  3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851]

def primes5 : Array Nat := #[
  3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049,
  4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243,
  4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457,
  4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657]

def primes6 : Array Nat := #[
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
  4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077,
  5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297,
  5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501]

def primes7 : Array Nat := #[
  5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693,
  5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879,
  5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
  6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317]

def primes8 : Array Nat := #[
  6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551,
  6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761,
  6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961,
  6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187]

def primes9 : Array Nat := #[
  7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433,
  7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603,
  7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
  7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069]

def primes10 : Array Nat := #[
  8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273,
  8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521,
  8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713,
  8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929]

def primes11 : Array Nat := #[
  8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151,
  9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349,
  9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547,
  9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781]

def primes12 : Array Nat := #[
  9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007,
  10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223,
  10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453,
  10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667]

def primes13 : Array Nat := #[
  10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903,
  10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149,
  11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383,
  11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621]

def primes14 : Array Nat := #[
  11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863,
  11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073,
  12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289,
  12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511]

def primes15 : Array Nat := #[
  12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713,
  12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953,
  12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163,
  13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411]

def primes16 : Array Nat := #[
  13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669,
  13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873,
  13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087,
  14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389]

def primes17 : Array Nat := #[
  14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593,
  14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797,
  14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053,
  15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269]

def primes18 : Array Nat := #[
  15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461,
  15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679,
  15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907,
  15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139]

def primes19 : Array Nat := #[
  16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417,
  16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651,
  16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903,
  16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123]

def primes20 : Array Nat := #[
  17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383,
  17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581,
  17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839,
  17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059]

def primes21 : Array Nat := #[
  18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269,
  18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493,
  18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773,
  18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073]

def primes22 : Array Nat := #[
  19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319,
  19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507,
  19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763,
  19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997]

def primes23 : Array Nat := #[
  20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219,
  20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443,
  20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731,
  20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963]

def primes24 : Array Nat := #[
  20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187,
  21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407, 21419, 21433,
  21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647,
  21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871]

def primes25 : Array Nat := #[
  21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109,
  22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349,
  22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619,
  22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817]

def primes26 : Array Nat := #[
  22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057,
  23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297,
  23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567,
  23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789]

def primes27 : Array Nat := #[
  23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007,
  24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203,
  24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499,
  24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793]

def primes28 : Array Nat := #[
  24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037,
  25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303,
  25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561,
  25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771]

def primes29 : Array Nat := #[
  25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017,
  26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261,
  26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497,
  26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729]

def primes30 : Array Nat := #[
  26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959,
  26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211, 27239, 27241,
  27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487, 27509, 27527,
  27529, 27539, 27541, 27551, 27581, 27583, 27611, 27617, 27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767]

def primes31 : Array Nat := #[
  27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983,
  27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277,
  28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351, 28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517,
  28537, 28541, 28547, 28549, 28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663, 28669, 28687, 28697]

def primes32 : Array Nat := #[
  28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933,
  28949, 28961, 28979, 29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167, 29173, 29179, 29191, 29201,
  29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303, 29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429,
  29437, 29443, 29453, 29473, 29483, 29501, 29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683, 29717]

def primes33 : Array Nat := #[
  29723, 29741, 29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983, 29989, 30011,
  30013, 30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197, 30203, 30211, 30223, 30241,
  30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389, 30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509,
  30517, 30529, 30539, 30553, 30557, 30559, 30577, 30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727, 30757, 30763, 30773]

def primes34 : Array Nat := #[
  30781, 30803, 30809, 30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869, 30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019,
  31033, 31039, 31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181, 31183, 31189, 31193, 31219, 31223, 31231, 31237,
  31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337, 31357, 31379, 31387, 31391, 31393, 31397, 31469, 31477, 31481, 31489, 31511,
  31513, 31517, 31531, 31541, 31543, 31547, 31567, 31573, 31583, 31601, 31607, 31627, 31643, 31649, 31657, 31663, 31667, 31687, 31699, 31721, 31723, 31727, 31729, 31741]

def primes35 : Array Nat := #[
  31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849, 31859, 31873, 31883, 31891, 31907, 31957, 31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057,
  32059, 32063, 32069, 32077, 32083, 32089, 32099, 32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251, 32257, 32261, 32297,
  32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377, 32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491,
  32497, 32503, 32507, 32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609, 32611, 32621, 32633, 32647, 32653, 32687, 32693, 32707, 32713, 32717]

def primes36 : Array Nat := #[
  32719, 32749, 32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939, 32941, 32957, 32969, 32971,
  32983, 32987, 32993, 32999, 33013, 33023, 33029, 33037, 33049, 33053, 33071, 33073, 33083, 33091, 33107, 33113, 33119, 33149, 33151, 33161, 33179, 33181, 33191, 33199,
  33203, 33211, 33223, 33247, 33287, 33289, 33301, 33311, 33317, 33329, 33331, 33343, 33347, 33349, 33353, 33359, 33377, 33391, 33403, 33409, 33413, 33427, 33457, 33461,
  33469, 33479, 33487, 33493, 33503, 33521, 33529, 33533, 33547, 33563, 33569, 33577, 33581, 33587, 33589, 33599, 33601, 33613, 33617, 33619, 33623, 33629, 33637, 33641]

def primes37 : Array Nat := #[
  33647, 33679, 33703, 33713, 33721, 33739, 33749, 33751, 33757, 33767, 33769, 33773, 33791, 33797, 33809, 33811, 33827, 33829, 33851, 33857, 33863, 33871, 33889, 33893,
  33911, 33923, 33931, 33937, 33941, 33961, 33967, 33997, 34019, 34031, 34033, 34039, 34057, 34061, 34123, 34127, 34129, 34141, 34147, 34157, 34159, 34171, 34183, 34211,
  34213, 34217, 34231, 34253, 34259, 34261, 34267, 34273, 34283, 34297, 34301, 34303, 34313, 34319, 34327, 34337, 34351, 34361, 34367, 34369, 34381, 34403, 34421, 34429,
  34439, 34457, 34469, 34471, 34483, 34487, 34499, 34501, 34511, 34513, 34519, 34537, 34543, 34549, 34583, 34589, 34591, 34603, 34607, 34613, 34631, 34649, 34651, 34667]

def primes38 : Array Nat := #[
  34673, 34679, 34687, 34693, 34703, 34721, 34729, 34739, 34747, 34757, 34759, 34763, 34781, 34807, 34819, 34841, 34843, 34847, 34849, 34871, 34877, 34883, 34897, 34913,
  34919, 34939, 34949, 34961, 34963, 34981, 35023, 35027, 35051, 35053, 35059, 35069, 35081, 35083, 35089, 35099, 35107, 35111, 35117, 35129, 35141, 35149, 35153, 35159,
  35171, 35201, 35221, 35227, 35251, 35257, 35267, 35279, 35281, 35291, 35311, 35317, 35323, 35327, 35339, 35353, 35363, 35381, 35393, 35401, 35407, 35419, 35423, 35437,
  35447, 35449, 35461, 35491, 35507, 35509, 35521, 35527, 35531, 35533, 35537, 35543, 35569, 35573, 35591, 35593, 35597, 35603, 35617, 35671, 35677, 35729, 35731, 35747]

def primes39 : Array Nat := #[
  35753, 35759, 35771, 35797, 35801, 35803, 35809, 35831, 35837, 35839, 35851, 35863, 35869, 35879, 35897, 35899, 35911, 35923, 35933, 35951, 35963, 35969, 35977, 35983,
  35993, 35999, 36007, 36011, 36013, 36017, 36037, 36061, 36067, 36073, 36083, 36097, 36107, 36109, 36131, 36137, 36151, 36161, 36187, 36191, 36209, 36217, 36229, 36241,
  36251, 36263, 36269, 36277, 36293, 36299, 36307, 36313, 36319, 36341, 36343, 36353, 36373, 36383, 36389, 36433, 36451, 36457, 36467, 36469, 36473, 36479, 36493, 36497,
  36523, 36527, 36529, 36541, 36551, 36559, 36563, 36571, 36583, 36587, 36599, 36607, 36629, 36637, 36643, 36653, 36671, 36677, 36683, 36691, 36697, 36709, 36713, 36721]

def primes40 : Array Nat := #[
  36739, 36749, 36761, 36767, 36779, 36781, 36787, 36791, 36793, 36809, 36821, 36833, 36847, 36857, 36871, 36877, 36887, 36899, 36901, 36913, 36919, 36923, 36929, 36931,
  36943, 36947, 36973, 36979, 36997, 37003, 37013, 37019, 37021, 37039, 37049, 37057, 37061, 37087, 37097, 37117, 37123, 37139, 37159, 37171, 37181, 37189, 37199, 37201,
  37217, 37223, 37243, 37253, 37273, 37277, 37307, 37309, 37313, 37321, 37337, 37339, 37357, 37361, 37363, 37369, 37379, 37397, 37409, 37423, 37441, 37447, 37463, 37483,
  37489, 37493, 37501, 37507, 37511, 37517, 37529, 37537, 37547, 37549, 37561, 37567, 37571, 37573, 37579, 37589, 37591, 37607, 37619, 37633, 37643, 37649, 37657, 37663]

def primes41 : Array Nat := #[
  37691, 37693, 37699, 37717, 37747, 37781, 37783, 37799, 37811, 37813, 37831, 37847, 37853, 37861, 37871, 37879, 37889, 37897, 37907, 37951, 37957, 37963, 37967, 37987,
  37991, 37993, 37997, 38011, 38039, 38047, 38053, 38069, 38083, 38113, 38119, 38149, 38153, 38167, 38177, 38183, 38189, 38197, 38201, 38219, 38231, 38237, 38239, 38261,
  38273, 38281, 38287, 38299, 38303, 38317, 38321, 38327, 38329, 38333, 38351, 38371, 38377, 38393, 38431, 38447, 38449, 38453, 38459, 38461, 38501, 38543, 38557, 38561,
  38567, 38569, 38593, 38603, 38609, 38611, 38629, 38639, 38651, 38653, 38669, 38671, 38677, 38693, 38699, 38707, 38711, 38713, 38723, 38729, 38737, 38747, 38749, 38767]

def primes42 : Array Nat := #[
  38783, 38791, 38803, 38821, 38833, 38839, 38851, 38861, 38867, 38873, 38891, 38903, 38917, 38921, 38923, 38933, 38953, 38959, 38971, 38977, 38993, 39019, 39023, 39041,
  39043, 39047, 39079, 39089, 39097, 39103, 39107, 39113, 39119, 39133, 39139, 39157, 39161, 39163, 39181, 39191, 39199, 39209, 39217, 39227, 39229, 39233, 39239, 39241,
  39251, 39293, 39301, 39313, 39317, 39323, 39341, 39343, 39359, 39367, 39371, 39373, 39383, 39397, 39409, 39419, 39439, 39443, 39451, 39461, 39499, 39503, 39509, 39511,
  39521, 39541, 39551, 39563, 39569, 39581, 39607, 39619, 39623, 39631, 39659, 39667, 39671, 39679, 39703, 39709, 39719, 39727, 39733, 39749, 39761, 39769, 39779, 39791]

def primes43 : Array Nat := #[
  39799, 39821, 39827, 39829, 39839, 39841, 39847, 39857, 39863, 39869, 39877, 39883, 39887, 39901, 39929, 39937, 39953, 39971, 39979, 39983, 39989, 40009, 40013, 40031,
  40037, 40039, 40063, 40087, 40093, 40099, 40111, 40123, 40127, 40129, 40151, 40153, 40163, 40169, 40177, 40189, 40193, 40213, 40231, 40237, 40241, 40253, 40277, 40283,
  40289, 40343, 40351, 40357, 40361, 40387, 40423, 40427, 40429, 40433, 40459, 40471, 40483, 40487, 40493, 40499, 40507, 40519, 40529, 40531, 40543, 40559, 40577, 40583,
  40591, 40597, 40609, 40627, 40637, 40639, 40693, 40697, 40699, 40709, 40739, 40751, 40759, 40763, 40771, 40787, 40801, 40813, 40819, 40823, 40829, 40841, 40847, 40849]

def primes44 : Array Nat := #[
  40853, 40867, 40879, 40883, 40897, 40903, 40927, 40933, 40939, 40949, 40961, 40973, 40993, 41011, 41017, 41023, 41039, 41047, 41051, 41057, 41077, 41081, 41113, 41117,
  41131, 41141, 41143, 41149, 41161, 41177, 41179, 41183, 41189, 41201, 41203, 41213, 41221, 41227, 41231, 41233, 41243, 41257, 41263, 41269, 41281, 41299, 41333, 41341,
  41351, 41357, 41381, 41387, 41389, 41399, 41411, 41413, 41443, 41453, 41467, 41479, 41491, 41507, 41513, 41519, 41521, 41539, 41543, 41549, 41579, 41593, 41597, 41603,
  41609, 41611, 41617, 41621, 41627, 41641, 41647, 41651, 41659, 41669, 41681, 41687, 41719, 41729, 41737, 41759, 41761, 41771, 41777, 41801, 41809, 41813, 41843, 41849]

def primes45 : Array Nat := #[
  41851, 41863, 41879, 41887, 41893, 41897, 41903, 41911, 41927, 41941, 41947, 41953, 41957, 41959, 41969, 41981, 41983, 41999, 42013, 42017, 42019, 42023, 42043, 42061,
  42071, 42073, 42083, 42089, 42101, 42131, 42139, 42157, 42169, 42179, 42181, 42187, 42193, 42197, 42209, 42221, 42223, 42227, 42239, 42257, 42281, 42283, 42293, 42299,
  42307, 42323, 42331, 42337, 42349, 42359, 42373, 42379, 42391, 42397, 42403, 42407, 42409, 42433, 42437, 42443, 42451, 42457, 42461, 42463, 42467, 42473, 42487, 42491,
  42499, 42509, 42533, 42557, 42569, 42571, 42577, 42589, 42611, 42641, 42643, 42649, 42667, 42677, 42683, 42689, 42697, 42701, 42703, 42709, 42719, 42727, 42737, 42743]

def primes46 : Array Nat := #[
  42751, 42767, 42773, 42787, 42793, 42797, 42821, 42829, 42839, 42841, 42853, 42859, 42863, 42899, 42901, 42923, 42929, 42937, 42943, 42953, 42961, 42967, 42979, 42989,
  43003, 43013, 43019, 43037, 43049, 43051, 43063, 43067, 43093, 43103, 43117, 43133, 43151, 43159, 43177, 43189, 43201, 43207, 43223, 43237, 43261, 43271, 43283, 43291,
  43313, 43319, 43321, 43331, 43391, 43397, 43399, 43403, 43411, 43427, 43441, 43451, 43457, 43481, 43487, 43499, 43517, 43541, 43543, 43573, 43577, 43579, 43591, 43597,
  43607, 43609, 43613, 43627, 43633, 43649, 43651, 43661, 43669, 43691, 43711, 43717, 43721, 43753, 43759, 43777, 43781, 43783, 43787, 43789, 43793, 43801, 43853, 43867]

def primes47 : Array Nat := #[
  43889, 43891, 43913, 43933, 43943, 43951, 43961, 43963, 43969, 43973, 43987, 43991, 43997, 44017, 44021, 44027, 44029, 44041, 44053, 44059, 44071, 44087, 44089, 44101,
  44111, 44119, 44123, 44129, 44131, 44159, 44171, 44179, 44189, 44201, 44203, 44207, 44221, 44249, 44257, 44263, 44267, 44269, 44273, 44279, 44281, 44293, 44351, 44357,
  44371, 44381, 44383, 44389, 44417, 44449, 44453, 44483, 44491, 44497, 44501, 44507, 44519, 44531, 44533, 44537, 44543, 44549, 44563, 44579, 44587, 44617, 44621, 44623,
  44633, 44641, 44647, 44651, 44657, 44683, 44687, 44699, 44701, 44711, 44729, 44741, 44753, 44771, 44773, 44777, 44789, 44797, 44809, 44819, 44839, 44843, 44851, 44867]

def primes48 : Array Nat := #[
  44879, 44887, 44893, 44909, 44917, 44927, 44939, 44953, 44959, 44963, 44971, 44983, 44987, 45007, 45013, 45053, 45061, 45077, 45083, 45119, 45121, 45127, 45131, 45137,
  45139, 45161, 45179, 45181, 45191, 45197, 45233, 45247, 45259, 45263, 45281, 45289, 45293, 45307, 45317, 45319, 45329, 45337, 45341, 45343, 45361, 45377, 45389, 45403,
  45413, 45427, 45433, 45439, 45481, 45491, 45497, 45503, 45523, 45533, 45541, 45553, 45557, 45569, 45587, 45589, 45599, 45613, 45631, 45641, 45659, 45667, 45673, 45677,
  45691, 45697, 45707, 45737, 45751, 45757, 45763, 45767, 45779, 45817, 45821, 45823, 45827, 45833, 45841, 45853, 45863, 45869, 45887, 45893, 45943, 45949, 45953, 45959]

def primes49 : Array Nat := #[
  45971, 45979, 45989, 46021, 46027, 46049, 46051, 46061, 46073, 46091, 46093, 46099, 46103, 46133, 46141, 46147, 46153, 46171, 46181, 46183, 46187, 46199, 46219, 46229,
  46237, 46261, 46271, 46273, 46279, 46301, 46307, 46309, 46327, 46337, 46349, 46351, 46381, 46399, 46411, 46439, 46441, 46447, 46451, 46457, 46471, 46477, 46489, 46499,
  46507, 46511, 46523, 46549, 46559, 46567, 46573, 46589, 46591, 46601, 46619, 46633, 46639, 46643, 46649, 46663, 46679, 46681, 46687, 46691, 46703, 46723, 46727, 46747,
  46751, 46757, 46769, 46771, 46807, 46811, 46817, 46819, 46829, 46831, 46853, 46861, 46867, 46877, 46889, 46901, 46919, 46933, 46957, 46993, 46997, 47017, 47041, 47051]

def primes50 : Array Nat := #[
  47057, 47059, 47087, 47093, 47111, 47119, 47123, 47129, 47137, 47143, 47147, 47149, 47161, 47189, 47207, 47221, 47237, 47251, 47269, 47279, 47287, 47293, 47297, 47303,
  47309, 47317, 47339, 47351, 47353, 47363, 47381, 47387, 47389, 47407, 47417, 47419, 47431, 47441, 47459, 47491, 47497, 47501, 47507, 47513, 47521, 47527, 47533, 47543,
  47563, 47569, 47581, 47591, 47599, 47609, 47623, 47629, 47639, 47653, 47657, 47659, 47681, 47699, 47701, 47711, 47713, 47717, 47737, 47741, 47743, 47777, 47779, 47791,
  47797, 47807, 47809, 47819, 47837, 47843, 47857, 47869, 47881, 47903, 47911, 47917, 47933, 47939, 47947, 47951, 47963, 47969, 47977, 47981, 48017, 48023, 48029, 48049]

def primes51 : Array Nat := #[
  48073, 48079, 48091, 48109, 48119, 48121, 48131, 48157, 48163, 48179, 48187, 48193, 48197, 48221, 48239, 48247, 48259, 48271, 48281, 48299, 48311, 48313, 48337, 48341,
  48353, 48371, 48383, 48397, 48407, 48409, 48413, 48437, 48449, 48463, 48473, 48479, 48481, 48487, 48491, 48497, 48523, 48527, 48533, 48539, 48541, 48563, 48571, 48589,
  48593, 48611, 48619, 48623, 48647, 48649, 48661, 48673, 48677, 48679, 48731, 48733, 48751, 48757, 48761, 48767, 48779, 48781, 48787, 48799, 48809, 48817, 48821, 48823,
  48847, 48857, 48859, 48869, 48871, 48883, 48889, 48907, 48947, 48953, 48973, 48989, 48991, 49003, 49009, 49019, 49031, 49033, 49037, 49043, 49057, 49069, 49081, 49103]

def primes52 : Array Nat := #[
  49109, 49117, 49121, 49123, 49139, 49157, 49169, 49171, 49177, 49193, 49199, 49201, 49207, 49211, 49223, 49253, 49261, 49277, 49279, 49297, 49307, 49331, 49333, 49339,
  49363, 49367, 49369, 49391, 49393, 49409, 49411, 49417, 49429, 49433, 49451, 49459, 49463, 49477, 49481, 49499, 49523, 49529, 49531, 49537, 49547, 49549, 49559, 49597,
  49603, 49613, 49627, 49633, 49639, 49663, 49667, 49669, 49681, 49697, 49711, 49727, 49739, 49741, 49747, 49757, 49783, 49787, 49789, 49801, 49807, 49811, 49823, 49831,
  49843, 49853, 49871, 49877, 49891, 49919, 49921, 49927, 49937, 49939, 49943, 49957, 49991, 49993, 49999]

def blocks : Array (Array Nat) := #[
  primes0, primes1, primes2, primes3, primes4, primes5, primes6, primes7, primes8, primes9, primes10, primes11, primes12, primes13, primes14, primes15, primes16, primes17, primes18, primes19, primes20, primes21, primes22, primes23,
  primes24, primes25, primes26, primes27, primes28, primes29, primes30, primes31, primes32, primes33, primes34, primes35, primes36, primes37, primes38, primes39, primes40, primes41, primes42, primes43, primes44, primes45, primes46, primes47,
  primes48, primes49, primes50, primes51, primes52]

def bigRows : Array Row := blocks.flatten.map fun p => ⟨p, []⟩

def rows : Array Row := bigRows ++ smallRows

def thresholds : Array Nat := #[
  177, 130, 167, 175, 177, 177, 103, 56, 93, 101, 103, 103, 150, 103, 140, 148, 150, 150, 168, 121, 158, 166, 167, 168,
  174, 127, 164, 172, 173, 174, 176, 129, 166, 174, 176, 176, 177, 130, 167, 175, 176, 177, 177, 130, 167, 175, 176, 177,
  73, 26, 63, 71, 73, 73, 0, 0, 0, 0, 0, 0, 46, 0, 36, 44, 46, 46, 64, 17, 54, 62, 63, 64,
  70, 23, 60, 68, 69, 70, 72, 25, 62, 70, 72, 72, 73, 26, 63, 71, 72, 73, 73, 26, 63, 71, 72, 73,
  120, 73, 110, 118, 119, 120, 46, 0, 36, 44, 46, 46, 93, 46, 83, 91, 92, 93, 110, 64, 100, 108, 110, 110,
  117, 70, 107, 115, 116, 117, 119, 72, 109, 117, 118, 119, 119, 73, 109, 117, 119, 119, 120, 73, 110, 118, 119, 120,
  147, 100, 137, 145, 146, 147, 73, 26, 63, 71, 73, 73, 120, 73, 110, 118, 119, 120, 137, 91, 127, 135, 137, 137,
  144, 97, 134, 142, 143, 144, 146, 99, 136, 144, 145, 146, 146, 100, 136, 144, 146, 146, 147, 100, 137, 145, 146, 147,
  161, 115, 151, 159, 161, 161, 88, 41, 78, 86, 87, 88, 134, 88, 124, 132, 134, 134, 152, 105, 142, 150, 152, 152,
  158, 112, 148, 156, 158, 158, 160, 114, 150, 158, 160, 160, 161, 114, 151, 159, 161, 161, 161, 115, 151, 159, 161, 161,
  169, 122, 159, 167, 169, 169, 95, 49, 85, 93, 95, 95, 142, 95, 132, 140, 142, 142, 160, 113, 150, 158, 159, 160,
  166, 119, 156, 164, 166, 166, 168, 121, 158, 166, 168, 168, 169, 122, 159, 167, 168, 169, 169, 122, 159, 167, 169, 169,
  173, 126, 163, 171, 173, 173, 99, 52, 89, 97, 99, 99, 146, 99, 136, 144, 146, 146, 164, 117, 154, 162, 163, 164,
  170, 123, 160, 168, 169, 170, 172, 125, 162, 170, 172, 172, 173, 126, 163, 171, 172, 173, 173, 126, 163, 171, 173, 173,
  175, 128, 165, 173, 175, 175, 101, 54, 91, 99, 101, 101, 148, 101, 138, 146, 148, 148, 166, 119, 156, 164, 165, 166,
  172, 125, 162, 170, 171, 172, 174, 127, 164, 172, 174, 174, 175, 128, 165, 173, 174, 175, 175, 128, 165, 173, 174, 175,
  176, 129, 166, 174, 176, 176, 102, 55, 92, 100, 102, 102, 149, 102, 139, 147, 149, 149, 167, 120, 157, 165, 166, 167,
  173, 126, 163, 171, 172, 173, 175, 128, 165, 173, 175, 175, 176, 129, 166, 174, 175, 176, 176, 129, 166, 174, 175, 176,
  177, 130, 166, 174, 176, 176, 103, 56, 93, 101, 102, 103, 149, 103, 139, 147, 149, 149, 167, 120, 157, 165, 167, 167,
  173, 127, 163, 171, 173, 173, 175, 129, 165, 173, 175, 175, 176, 129, 166, 174, 176, 176, 176, 130, 166, 174, 176, 176]

def threshold (a b c : Nat) : Nat := thresholds[(a * 8 + b) * 6 + c]!

end A302993UpperNumeric

namespace A302993UpperNumeric

def precision : Nat := 2 ^ 35

def initialEntry (k : Nat) : Nat :=
  min precision ((15 * precision + 2 * 4^k - 1) / (2 * 4^k))

def initial : Array Nat := (Array.range 178).map initialEntry

def weight (p c e : Nat) : Nat := if e < c then (p-1) * p^(c-e-1) else 1

def entry (r : Row) (v : Array Nat) (k : Nat) : Nat :=
  let total := ((List.range (r.cap+1)).map fun e =>
    weight r.p r.cap e * v[k - r.score e]!).sum
  (total + r.q - 1) / r.q

def step (v : Array Nat) (r : Row) : Array Nat :=
  v.mapIdx fun k _ => entry r v k

def solve (rs : Array Row) : Array Nat := rs.foldl step initial

def largeProd (offset : Nat) : Nat :=
  (blocks.toList.map fun ps => (ps.toList.map fun p => p+offset).prod).prod

def headSum (u : Array Nat) : Nat :=
  ((List.range 10).map fun a => weight 2 9 a *
    ((List.range 8).map fun b => weight 3 7 b *
      ((List.range 6).map fun c => weight 5 5 c *
        u[threshold a b c]!).sum).sum).sum

end A302993UpperNumeric

namespace A302993UpperNumeric

def packed : Array Nat := #[
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000400000000f00000003c0000000f00000003c0000000f00000003c0000000f00000003c0000000f00000003c0000000f00000003c0000000f00000003c0000000f00000003c0000000800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000300000000900000001f0000000770000001d800000075a000001d6500000758e00001d6360000758d20001d6345000758d11001d6344000758d0fc01d6343ec0758d0fae0fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d80fac687d90fac687dc0fac687e80fac6881b0fac688e70fac68c160fac698d60fac6cbd30fac797c90facac79f0fad786fa0fb0a84630fbd67a080ff06509c10bc5aaeb11f6a432d121dbcd4012ba1f58e152ba96c41ef1d1b9e45b6db6dc800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000400000000b00000002800000009d00000026f0000009b90000026de000009b72000026dc300009b70900026dc200009b707c0026dc1eb009b707a6014b9a9e9014b9a9e9014b9a9e9014b9a9e9014b9a9e9014b9a9e9014b9a9ea014b9a9ec014b9a9f4014b9aa12014b9aa8d014b9ac79014b9b425014b9d2d9014ba4da7014bc38e1014c3e5c6014e2995f0155d67c201748a14b01d4f7cd503169f5ce081a9a5720fac6e1bf0fac7ef720facc263d0fadd016a0fb206e200fc2e20f60fdcdb7100fe01699d0fed033d21020b5ca610ef7fff61423c045418f4e742818f4e742818f4e742918f4e742e18f4e743f18f4e748618f4e75a218f4e7a1218f4e8bd418f4ed2da18f4feef518f545f5e18f66210418fad279a1908cf74b19379c9e519f270cd51b14e2a8c1b4b580e61c248cddf1ecf3502727b95a3ba4b03531e0800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000400000000d00000002e0000000b20000002c4000000b0b000002c2800000b09a00002c2620000b09820002c2603000b0980700178bbc900178bbc900178bbc900178bbca00178bbca00178bbca00178bbcc00178bbd400178bbf200178bc6a00178be4b00178c5ce00178e3da001795c0b0017b3cd000182bfe3001a0cc3100218fd66003e066d300abe5ab701555b8e4016c326f801c75e0210250f6e410250f81680250fce0202511006a02515ca0902528f0840254672f60254a1f2e02558d00d0259393850267ea16a02a22ffbe02f9deb5002fa5b05b02fc4c48b0303ec72b03221074c03823c1bc04b650c5f09586920510552d0f510553e704105583f3d10569a023105ab8466106a9fc081083aa5c8108a426b710a49bcd910ed86e7911b762b8c14bc8651a195f4ab2a1a01566e01c82cd97e2045f9ae52045f9af62045f9b3e2045f9c5d2045fa0db2045fb2d52045ffabb204611a532046598b4204773de9204bcfef82059c425a2086a3926213386a7d2240d70b42276efdfc234c35fe325f4bce792e7d8929d4f16c2e0a800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000400000000b00000002900000009e0000002730000009c800000271d000009c6f0000271ba00009c6e000014db7500014db7500014db7500014db7700014db8000014db9f00014dc1d00014de1800014e6010001505a800015843f000177e9d0001f68140003f0df0000bc81630017949bf0017af39e001819b1a0019ad1a9001fc2525002924163002a67ca4002f73f2b0037121f200371237400371297d0037141a000371a22d0037324610037691c30037df2620039b74e2004116867005d1208100c84abee016cb7b6701828e4cf01d8f25f6025adf493025c8b9ce0261e3360027303ee602b4f7a01031921d49031adf5ff031b1b580031c0b381031fc7828032eb02e203673922b03ba1d59903bc0985103c1edc2303d462bbb041be3c1604b92c28405e834d320a6e3bfd411371a54b11372aed911376d50f113876aaf113c6505b114b733eb11630ad97116957f221182691d411c7cc9731288b34cc15653d5b119c53df151a698c00e1cd785a1f2065083272070d6ef2209684113210f794c122dd7e8842592b74092592bb8b32592ccb5b2593115b225941eef9259845b6325a58f8ab25d06461a26740a8d32771b34eb27a55a6be28706fb4b2af87e011331da616751f74e00a800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000300000000900000002100000007e0000001f50000007cf000001f36000007cce000010a3e000010a3e000010a3e000010a3e000010a41000010a49000010a6c000010af5000010d1c0000115b700001382400001c1d500003e89e0000c76cc0001d376900026a12300026b65f000270b51000284d2f0002d279f00034a42f00035a85400039b6c60003fe8ed0004062550004247f600049de780006837b0000dfa9fb00192afac00194a6040019c7e67001ba87dc0022d7962003114793003a7d899004061d82004be81e3005262a5a0052785da0052be00800539e6a10056ff47a005c321da005cb9772005e80fd400659cafa00809ae2000e761d5701860882d019f1831501f164efc026cc7aa4026f4cd4c0277f94ff029039ab902de17de60376bb6a803cefc02803cf3650803d01f86203d3c149703e23b5980418c587904687b65c046aa245f0471843060486a8e6904d474551058ed2fa606e8f62f90b3f0b68d11cb8301c11f8ec64e11f9c2bdd11fca1d5e12066ddf9122bcb73c1264ba4ec126ac47e81282b5fab12c4fec0b137dd349916371e9261a5d4abcc1afccecc01d54ba01c20bf0c56720ccea06820fb118f4218f40d0b23aed898627c95f0c02a14fd68c2a150ddca2a154fa452a1651fa32a1a4a3db2a26ff66a2a500731a2aebc449c2bdc37f2f2c0db71fd2ccfe7b1a2f3ba0f673708eadbe54638d440800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000400000000800000001700000005600000014f000000533000000b15000000b15000000b15000000b16000000b1c000000b33000000b8e000000cfe0000012b90000029a40000084dd0000111e10000128c90000183df00002363a000029a74000029b5d000029f0700002acee00002e2ad000033aae0000366b000004169f000066b900000ea7ac0001ec69400028185b000296fef0002eb97b0003761aa0003c1e99000439bd900045d66f0004e82790005de93900064a1460006a6119000795cf70009aedcb0010d93ae001b90010001bb79b0001c548c7001e5b115002546b8a0032fca21003c4b7bd0043132b700526285f005f2e10000604dc880063fd0560069f6efd006d4f8be0072a51ef007429a3b00791dd1c00865088200a3ff99d01069dcc6019e7472601b6bbae202064a3ab027e957fd028453730028cc208902a4636b802f009e2603857171b03e19c0c003f039696041f44bd704687d98d04785465404acaf03404f90d48004fb87d730503b5322051a725b705657664b0619611520769528780b99ff23a11faa8a5c1252456931259b61d512756d06b12a33a91912c7a76db13000ae6a130c0718b1339a985c13a51a635146fa7354170ca40271b04f1a9e1b9eb34e51dde5a89121233749f213245cf021652d68421fdf25622409f30ab27fffc8002a4bd45542a9ef45582bd7b851a2da8ffac32dacd1e692db90d7982de097f2b2e7603f732f5c1b3f12f8bd179c3046bc888329b4a8f43a1ff25625648f66da800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000300000000300000000300000000500000000e00000002f0000000610000000610000000610000000630000000670000000760000000b60000001b40000005a9000000c1a000000f230000013d500000149a0000017a8000001dae00000215d0000022ca000002878000003f2b000009934000012450000013c01000019a04000025a3700003012d000038b7500003de7100003f75e00004586e00004f73d000054a520000634bb000088a9700010ccd400020e3880002a1cb70002b9b0f0003138470003ab392000431a20000500b030005249a90005b01700006af67d0007524bd000820419000957b41000b9a34600130b11d001dd05df001e005e7001eb7ebb0020e19a50027b0dbb00351e097003e29b820044e46fd005421066006178f530065d86b0006e7718d00750c343007aeefa00084173670085c0c83008ad51dd009865c3800b7b198b011c10db901b1c414b01c9c9c6d02184f9d8028ee6d020294fba41029ee535002b857ec30301a52ef0392479cd03ec0add803fcb4e93043034b4804821b50b04b52cd52051e2c057056ad3a23056d7a372057652860058de42d305d7bf3af0687bc8f507cdc51cd0bdcea87e1208f5fb312644df9d1281cb57812be71afc12efd47b813263b5c313788d7091384ae0ed13b290377141fa060214f56efae179e526cd1b8755ac71c1f3dbc91e5673d65218df75b6219cb106d21ce6e0632263dee3f2463fc23c283f6a2592a78acb442acf8741a2c11ec7462e133de172f06f5e3a30765cf18309cb7d9a312d42df4320b798753239c379b32eef2167353137d6e3c7c13f9d57b9348d3800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000300000000300000000300000000300000000300000000400000000500000000500000000500000000600000000700000000700000000b00000001c00000005b0000000bf0000000d70000000fd0000001050000001210000001600000001bc0000002be0000006c1000000db3000001374000001c57000001dd40000023ba000002f8f000003856000003e0a000004626000005cfd00000b74b0000142e6000015c8400001bf04000028bda000036f9200004760e00005101900005344100005bf3800006a4c400007388c0000883700000ada260001322240002335f70002c74be0002e4f1f000345c100003eac3e0004a88510005c70250005eb68e000678646000780ed000085532400098822f000afe6dc000d6607a001516155001fed1f500203eb6a002135ceb0023840c3002a4daee003797937004067a300047176f500564628d00642b2cd006b8af6100789090a007fb0dc10087d8feb009469ca800963795e009b74cdc00a96923e00ca1711a012fe533701c397f1e01db715b3022929e79029e7deb102a5fb49e02b2e0e0a02cdf991403152535c03a17bd6003f91a9df040b96ff7044301c70049c7f33d04ee777b705857b39805d28483405d6033bb05e07d78905f8ead74064245a2206ef7e5c7082c783ea0c1d2beb41219bf3031278d964812aab4d3a1304b33ef13394ab07137fbb35f13e91df7713f55c56914236e2241491dce1a157177e2c18244262f1bfee903d1c9537d481ec50db7721f20acd02207f3d6e2243b611022d60fc8924cb32245288e4d64c2ab6bc0712b10c72ad2c5b5c1cc2e86a6c97304c92fdc32f20ac0b33174f6cd33a36bff2347a83ee334a77fe2c3557705493788fffb63e9ee508d5905cfc28800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000300000000300000000300000000300000000300000000300000000300000000400000000400000000400000000400000000400000000500000000600000000800000000a00000000c00000000e00000000e0000000130000000250000000650000000cd0000000ff0000001530000001820000001d90000002200000002a20000003ed000000811000000efa0000014cb000001e0b0000021df000002b4a00000377b00000429e000004d8f000005b740000078a500000d4a9000015d76000017a1d00001e02300002ab7d0000391f200004a131000056ed900005fe5c00006c3fa00007afe60000868a900009f0790000c88640001512a100024c8430002e02bc0003040ba000367f0b000410b3b0004d36140005fa5740006519d2000723f40000827a350008fce4b000a37552000bd1a6f000e8382d00163bba40020f4d6f0021aa9d10022f8ff700256a327002c5f04500397e965004249d5a004922cc30057f737b0065a0bef006d2de2d007ab6b86008454946009028ebd009d03aa600a0d12b700a90297a00b6cee9100d704973013ae45f001cc7cc6e01e7707530235730de02a81921302b0da27902bfc604702dc585a40325aa6f003b04d0e90405a895e0417f5f5e044e967d804a7a5e3304fc1160d05976486c05fcdff63062895a2b06354c2b7064e6de1a06984b5cc074272e670879727850c52c70e1122652c4712841a6cf12b7952781315100ae135a7321c13b9020cf142381cd2143e2cd7e14807583814eca57fc15c848dcd186cf98eb1c3a3f54e1ce63a6c61f160dcf7222f7427c224d8239422965c88423310f252252b2af4828d5a0bdf2af2e13372b506325b2c939f7df2eb4dd70a307dc80f73340aa7133416c3f4635a5a3b463676f3d6036a2d9731374e719873972270ba405bf5cf55a137e096800000000800000000,
  0x100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000300000000300000000300000000300000000300000000300000000300000000400000000400000000400000000400000000400000000400000000400000000500000000500000000500000000500000000500000000600000000700000000b00000000f00000001200000001600000001700000001e0000000320000000730000000e100000012b0000001a70000001f80000002850000002e200000039a00000052800000097700000107900000167b000002034000002622000003295000003f2b000004c77000005bfd000006f0b00000920800000f0c70000179ad000019a640000203a900002ce9600003b8e800004d17500005ce3500006ba0800007b32f00008a71f0000981a40000b408c0000e13b000016db4c0002651790002fa2bf00032368f00038a0b10004364960004fe27e00062e63c0006b2af20007c15e60008c32c000099b5ea000add42b000c985ba000f8a824001749ba30021e9b4b0022f595200248f6870027206ae002e3e3f9003b47cc40044253d7004b2402c0059b514a00673c5cc006ef0777007cea7750088ae79f0097b1d2e00a4e110c00aa7347f00b52e0b300c2de70600e2b51c20144e981901d4b792f01f25b5cd0240904bd02b0db56e02bab4be902cb664f902e953aab0334a33b703be5b6b70412af08a0424dfe4b045ad1fe104b3841f0050a04abf05a903ec406237e9ee0671a33ad0680497bb069a131de06e476bf7078c4de6208be8db1c0c8345df012332140412903af8d12c5158a513258d440137967a4c13ece12ad1458e3a6714804483c14d3e0dff153e45e151616b0b0518af22c631c70d0bcf1d2f43fd41f5ec9cd52267146ce228c22f4722e04756f23826077f2581852b4291a81f122b341ae752b948146e2cd139cec2ee98630130b4bff283390a233234fe67f6b376ab185d3836ed68b3861db1113909973483b20fe56e41e38d3495b004902f800000000800000000,
  0x100000000100000000100000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000200000000300000000300000000300000000300000000300000000300000000300000000400000000400000000400000000400000000400000000400000000400000000500000000500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000700000000800000000c00000001200000001700000001d0000000210000000290000000400000000820000000f10000001430000001d500000024d0000002fa00000038d000000464000000631000000ab10000011d70000018110000022000000028980000036e900000465200000540f0000065a0000007cdd00000a46a0000107670000192e000001b83e0000224d600002f0b500003dab200004f70200005fe6f0000717f700008655d0000989ee0000a6e980000c48cd0000f4af100018290f00027b30c00030fd4900033e5050003a8826000455c4200052076a000653c230006e640e00081bd4c0009558a4000a2ef81000b72ec4000d330c200103e1d800181c7ef0022b0ea10023df75d0025c4d0e002896333002fb8439003cc6b2a0045b4bf9004ce3311005b6c14a0068c448b00708ada6007e82dfe008abc0f1009ba2ea500abc8aa400b1e78e100be2b1c200ce1b67800ed7b652014ddc1d801db042c501f9b843b02494bfc602b8e638202c2f114202d47d19702f3c67b1033f5fc3d03c98c4a3041eb49b30432470a404675971004be9d73f0514e19a705b40f3910632b06920694efb3c06c4542b906dfabf5907299f4cc07cfea94408fd784ce0caf2a16b123fab02e129b86c3912d11a3951331c9ed81388ab8ca14089c5321487f96cf14b2cee6f15113ddc8158ae992f165f7f6d118eaec2de1c9a05c521d5ff4f671f97ceb7b229a46fa322c0b51bc231a2cbd623c4f62eb25c325b942957a1c562b6d167aa2bd981c7d2d13ca98e2f20d757a30e597d2d33bcd0d7e3549ba1f23839ba65639d862ad13a0267fbd3aa687a483cb26add0435034f375bdc8ec17800000000800000000,
  0x200000000200000000200000000200000000200000000200000000200000000200000000300000000300000000300000000300000000300000000300000000300000000400000000400000000400000000400000000400000000400000000400000000500000000500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000900000000e00000001500000001c00000002400000002b00000003500000004f00000009300000010400000015e0000002050000002a000000036b000000430000000526000000736000000bf00000013390000019b00000023e6000002b2e000003b43000004d41000005b7c000006ef30000089f500000b595000011c7300001aa7500001d4f10000246420000313fe00003fde4000051e26000063022000077319000090c600000a5c580000b4bd80000d3fb1000106c34000195f5b00028fc2b0003244f30003584c60003c6d880004750920005424e200067875d00071833a0008714820009dcd08000ab8106000bff6f6000dc56650010e6d450018e12df00236bb6a0024ba5350026e32a10029ed2a5003113576003e26294004725910004e88ae3005d1a075006a4b13a00722a4a400802c9c3008ccc6ea009f5ae1a00b219e1d00b8bc88700c6675ad00d8576a000f74d37501560ee2701e0e06f602008986002515954e02c05ad1b02ca9959802dce457d02fd5d478034936aec03d3cd0920429cad60043f049040473fca6a04ca011a705200c0cb05bf5bd4d06419e3c306b57d4e507018cb7e071e41d5e0767d3434080cbb24e09361b1d30cd6fd02e124be08be12a6b284512dd24c7c133e5889b1397dd0921422b465814b30453414e11a9c115496879515d0a16af16a1c9b831921a48661cc0529ed1d8ced44e1fcc210b822c954f7922f13e1e4234f6da7d2401befa525feeb6e0298f4a2612ba1b5b0e2c1b9fbbb2d58180e22f5b0d6ed3119eb11a33ecc1d883594d5d3e38f7e38403b4e64cbb3b77983ea3c1876aaa3e19f8aa14496914bd5ca165974800000000800000000,
  0x200000000200000000200000000300000000300000000300000000300000000300000000300000000300000000400000000400000000400000000400000000400000000400000000400000000500000000500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000a00000000f00000001700000001f00000002900000003100000003e00000005b0000000a100000011400000017000000021e0000002cd0000003b60000004960000005b80000007e1000000cd100000144d000001ae900000254b000002cf1000003d890000051190000061b200000759700000923300000c0d9000012a2700001bad500001e9a1000025edc00003305f000041c2e000053b870000651b6000079dc50000959dc0000aed900000c04b80000dfed3000113d900001a3a8100029c98d0003341a600036a1b80003dd04e00048eb9b00055c4a8000692b61000737f710008997ff000a240f3000b2d3e6000c74cb3000e3cb6600115e267001954ce60023ea7fe00255da2b00279f541002ae056d003223b0d003f1d7d10048347f0004fb1157005e55358006ba018600737a02000817a950008e3420100a0fd5fa00b5237cf00be3933f00cc39af500df54e4f00ffcbd9d015d0106e01e58da2602053f0cc0255fa17902c5751b502d11b57302e3758610304538c5035062db403d9fb67a04314ec560448901be047eb54e304d48a92905298c7b405c74345a064a288e406c160273071d34d1d075341e8b079d2d6b5084015e660965facb30cf77d8c71254a019a12b06c41d12e6bacd513480f84113a2711b5142e9632c14c80993c15067258215709e5a61600031f716db9dce11950779581cdf7aa341dabba7d01fe9c6aac22e971ec1231a7491c23792f2e6242e2d5e1262b99fad29b337d722bc90e0952c48a1c7b2d8f5d6f82f93d889f314b4cdbe3413a133a35bd855de392f2b38c3bec556d53cbc6ec5e3d5a72f783f52dbf6f45b2508715d4c3d086800000000800000000,
  0x300000000300000000300000000300000000300000000400000000400000000400000000400000000400000000400000000400000000500000000500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000b00000001000000001900000002200000002d0000000370000000470000000660000000af0000001230000001830000002370000002f80000003fd0000004f600000063f000000880000000da2000001551000001c180000026a3000002ea3000003fbb0000054b9000006774000007bcd0000099e400000cb450000136c200001c9ca00001fc7600002754c000034aba00004395800005588e00006728d00007c6f300009a1f80000b71460000cac3c0000eac6600011fc5a0001b02d00002a85d90003427dd00037a5df0003f145c0004a69990005753060006abda60007560100008bf037000a64edf000b96dca000cdf2cd000ea938d0011cb8a90019bf67000245e9f70025f268100284a7b3002bbc5bb003319d91003ffd8070049295840050bccd2005f72820006cda3d40074b9ddb0082ba584008f8f8dc00a2933f500b7f02d200c325f1d00d17243300e5954f3010761c5401633e40601e9cafc4020985042025a2e65802ca1176802d6fafb802e96b257030aa71b80356e4a0e03df992ac0438140f1045122cd604885fe3b04de4eadb0532d1e4505cf214aa06528e43806ccacebe07362fa32078238a9707cc76f8e086d99da7099065e2e0d14536eb125c8c81512b95ce2212efd127113514b10f13ac92702143a0b6ff14db63e951527f38fc1593c4a6d162a5bf47170f3678c197a7bba01cfbb0ff31dc7a8d802004af9d7230669e53233f83e72239ed0f88245654f4d2653fca8729d3c377a2bec7522f2c710ff7d2dc11888d2fc8a1bb5317c4f497343b522cb35e6a6c653964bd9db3c7ac04093ddb637113e76df19c40673373b46acbd7e55de2cf862800000000800000000,
  0x400000000400000000400000000400000000400000000400000000400000000500000000500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000c00000001100000001b00000002500000003100000003d0000000500000000710000000bd0000001330000001970000002510000003250000004450000005560000006c500000091e000000e72000001658000001d5000000280400000305f0000041fd000005860000006d2d00000820300000a19200000d59d00001433a00001d87e000020ee9000028b500000364f80000457380000576e100006949a00007f13800009e9d50000bf1a80000d4f5b0000f55c500012b71e0001bc78d0002b3f7300035096e00038a5310004052690004be5d300058e9540006c57e700077456a0008e47af000aa463b000bfd3dd000d46ce7000f133c70012372b7001a28ca30024d0bf5002683ee60028f1adc002c9253800340920f0040d7d27004a177ef0051c1249006088876006e10baa0075fe8cd0084002be0090f3f4c00a434d6f00bab414d00c7e732f00d67bdcc00eb99b0c010eac7d201694602d01edec5f0020daffdd025e4944f02ce8bf9602dcadcfe02ef3a5180310d4122035d3dc2f03e51788f043ea60f904596df5b0491c13d204e800bf0053c65e7c05d760d3e065b47cd806d81d9ab074e6d95e07af0a7da07f99b6fe08990edd009b8e6ca60d2fe969c126445f4e12c22e96c12f90112e135aa53ef13b6e4e841445c7f9c14ee7ce5315484a43515b5ab338165317ab71740c5bba19a30d8511d1724e2c1de2e1b26201ef068a232281fb423635a56723c347762247d57779267b4285529f3855fc2c0ec9c992c98333822df1480572ffd27f2531af911bf3465ace0536123e695399bc6e713d04bec0f3eec76a613f8587ef8416e27ca1479af8a315e71fa493800000000800000000,
  0x400000000400000000400000000500000000500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000d00000001200000001c0000000270000000340000000410000000550000000790000000c700000013f0000001a600000026200000033c00000046c00000059700000071a000000993000000ef30000016fd000001e2f000002909000003194000004367000005a3900000705400000870e00000a6f500000dc13000014b4900001e1e6000021bc3000029a8e000037624000046c42000058f5500006ae03000080d290000a0b140000c2d570000dc0280000fe3de0001346660001c51fa0002bbae60003590aa0003968370004121e50004ce06c0005a1cad0006d92c000078a5590008fbd9d000ac0f8b000c32a64000d9f819000f6ba4200128d2b9001a6eb2f00250a21a0026e729f00296ea64002d1eb410034b157b0041828f7004abd2d200527f1b100613f8bb006edcf60007701f600085007c70091fac2600a542d7100bbf0e3300ca4768400da98d7000efdf8a40113a0db3016e8e4e201f170d3c0211057df0260efae402d0a5dd002e09215d02f42ab6e0315ad3d60361ceb6903e8eb262044262aad045f0ec6b04988039204ef50dc9054439b4d05de57a0406616664806debe1c707578af2807c3c58bc0820d981f08bf5d90509dbea9970d476b8a2126945d6112c7e49651300662901361ec85013be6f8b3144d8acc814f73ed321558b451d15d17be9c166f9b47117624924719c6ff9c91d2ee4a501df920ac4202f8dedd232f1e618237c13bcf23e28aadc249bf609e26978a3e82a0a5db152c240085f2cb5a52162e0ffe5d1302175b2d31da6057d348d64245363603eda39b9695f93d2cb37fb3f6323f54407853f57425a02fb24870892435ef22fdd2800000000800000000,
  0x500000000500000000500000000500000000500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000e00000001300000001d00000002900000003700000004500000005a0000000800000000d000000014b0000001b50000002730000003530000004920000005d500000076d000000a04000000f6f00000179c000001f05000002a070000032c50000044cb000005c08000007360000008be100000ac2500000e24c00001530600001eaf100002280f00002a91700003868200004804c00005a6ea00006c7380000829210000a2c010000c66cf0000e2ad70001069f800013ce6a0001cd59f0002c313b0003612c80003a220d00041e7d60004dceca0005b40fb0006ec3950007a007e000912d28000adcc3b000c6552e000df2d6f000fbf46f0012dee88001ab1ab5002541def002745e060029e53cc002da3f4d00355061b00422440b004b5af0600533364e0061ed784006f9ec050077f7b820085f76a30092fde2000a64d3a100bd2954d00cc9037500de792b000f3e53c101184655701737fb2401f4c480902143104b026377dbf02d2aab1502e43ecc302f8d0836031a440190366260b103ec9479c0445f8b4c046464367049edcd7004f636577054ba249605e51be910667a35fe06e570c9c07608318707d76478b08456f6d808e316bea09fc972040d5d60baa126e076cb12cd509a0130766a811368ec86f13c5d69bc14552898214ffdc5ea15687ab2f15ebb24a5168a72c2a1781b24a819e89c6571d45558ad1e0e41660203f6e71e233b3f9dd23936701e23ffed21524b8db73826b2459042a201f5732c385670f2cd197f4c2e2d10bf23043a6a183202c28bc34b3fdf82365aa9c0439d84178f3d54dbdd53fd361d5c415a4356b433578bbc4937300625f695e102800000000800000000,
  0x500000000600000000600000000600000000600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000f00000001400000001e00000002b00000003a00000004900000005f0000000870000000d90000001570000001c400000028500000036b0000004b80000006130000007bf000000a73000000fea000001839000001fd9000002b060000033fb000004632000005dda0000076670000090a100000b14a00000e877000015aab00001f3e400002342d00002b7600000396970000493f800005be5100006e0d80000845c60000a4d700000c9fbc0000e92cd00010ec6400014536a0001d56950002ca5fa0003693940003ad87700042aa700004eb8740005c5f6c0006ff3020007b5f8e000929fdc000af889a000c96da7000e438bf001010cc700132eec2001af3b580025798140027a2efa002a59260002e263d30035eb4ee0042c1ff4004bf59f30053e3b0d006297d4c00705c4910078e7b850086ec38d009403e3100a75ab5100be6537000ced279800e23cc3b00f7cc24c011cc440601784487a01f80251e02174b9730265f576802d4a9a6202e7d211c02fd52727031ebd7e8036a661eb03f02f8ab044983355046999afd04a50cefa04fceb5890552dcc8b05ebdda62066e1e07106ec597a207698f90007ea84771086899f6309056f8290a1c072920d7287aff1272b12c612d29eb48130e3c2c2136fda5d213cd4b593145cd406515088d62215781201e16052625016a47cb8d17a00bbb51a0904abe1d5b2df341e22eb871204f0cf2d23473fe5823aa13ad7241c64c6224d4f4eec26cc4ea492a3574b802c4c653892cecede7e2e4973c8f3064df346322a0ba1634da8adb33680df4df39f8cfde03d7e156074040b4807423309a824408066fe49f5be27e5fdba66b2800000000800000000,
  0x600000000600000000600000000700000000700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000001000000001500000001f00000002d00000003c00000004d00000006400000008e0000000e20000001620000001d20000002960000003820000004dc00000064e00000080d000000adc00000105e0000018cd0000020a0000002bf800000352500000478a000005f9700000794300000951300000b62300000ee450000161d800001fc4d000023f8600002c4bb00003a59f00004a65500005d46100006f9860000861890000a6d9b0000cd54b0000ef32000011650100014cf070001dcea40002d1366000370caf0003b82b100043605e0004f92460005d6a4d0007111c40007caff900094025a000b12e13000cc4e02000e8de2200105c5760013795b7001b319000025ae3530027f9d26002ac4d7e002e9f4e800367ac4c00435447a004c85c0200548793100633685700710c9690079c6a0d0087d2cce0094fef3800a85d07800bf93d4100d0f168f00e5b660400fb658180120e5405017ca474801fb02e09021a2ec9002684935b02d68983902eb20c8c03017aa840322e32e3036e5a54f03f38f040044cd5822046e6ffa204aac6eb705031ffe7055991d2205f244d0b067477b1f06f315036077235fe407fc3c26c0888bf5e10924d70a80a38c9b330d85e60bb12770a0ed12d78e6a413149421e13765ea0213d46a1471464267a71510dccc01586b3d41161ca56a516bc810ad17bbed83d1a26ba4581d6f64fcb1e361fdf0205da4d66235286df723bf08b8824369e79c24eeeed4626e4685712a4954c7e2c5f3050f2d0659ec52e63d3c6f308396bea324e6681c34ff14cde36a66f8573a192432c3da61609040a5e7d1842f8d7dc944c82323f4aa38aa286043ce704800000000800000000,
  0x700000000700000000700000000700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001100000001600000002000000002f00000003e0000000510000000690000000950000000eb00000016d0000001e00000002a7000000399000000500000000687000000858000000b420000010cf00000195c000002161000002ce400000364a0000048dc00000614b000007c0900000995b00000bad400000f3e30000168c500002046e000024a7500002d19500003b41600004b7fc00005e9c40000711e1000087d140000a8d540000d09190000f4f0400011d7e000015454c0001e41b10002d7ce30003781c20003c2630000440f750005063550005e6a470007228360007dfa7c000955e17000b2c8a4000cf0e57000ed46ba0010a46ab0013c0a0b001b6d27b0025e17ba00284d46b002b2bd6f002f131be0037038e90043dff03004d0ff180055246bf0063cebba0071b5770007a9bd910088b21920095f5a0e00a95ae8a00c0bd04e00d2fd61500e90429100fed0c9b0124ce4700180c727501fddfb6d021cf27d1026a85ea102d858e3702ee4761b03056d9880326d846c0372237b703f6cdd80045009a4604731002a04b03cdde05090a79b055ffabc705f8802d4067ad259f06f9c9836077ab0604080d213ea08a707faf09426e9220a53e776d0d982e340127b3640912dc492cc131aa498e137cac0b413db63adc146b5247d15190298c1594d155a1632fc0b916d351ac717d651e7c1a42cbaba1d82a782f1e487e562206babfe8235d6ba9423d2fb0b3244f8190d2507a971426fb6170e2a5c629ab2c714bd5a2d1eb15ff2e7d1391b30a0dc33e3271102463522a5baa36cc1c5c43a39d3fdb3dcdc7d1841065579043b2df98c457ccda3a4b46f232560a5b0314800000000800000000,
  0x700000000800000000800000000800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001200000001700000002100000003000000003f00000005300000006c0000000990000000f00000001740000001e90000002b30000003a70000005120000006a5000000889000000b820000011200000019af0000021d2000002d7a0000037110000049c200000624b000007d5f000009baa00000be8000000f7b6000016ccd00002093c00002516200002da6a00003bdb200004c2bf00005f7000000722e500008908b0000aa2260000d20980000f799d00012269c00015a6f60001e97340002dbd6900037c8ad0003c87e70004492f600050e5730005f073500072e0660007ee1d5000965910000b3c264000d04547000ef84e10010e0ebf0013fb51f001b9a45d0025fbb5a002877361002b72399002f68a73003759a9100443b0e1004d786e400558f74200643818700721cda4007b21410008951eac0096a3d4b00aa10b8e00c16e29700d3e6c8b00eab47d00101a76c6012792fc4018363fce02004e134021f485a5026c4206e02d938d9f02efbf26803081d2b7032a27f3a0375027bd03f8e01df045218f070475b3cca04b3e5584050d28f9305648d31905fccebdc067f4ea7506fe927c6077fc547e08139fadb08b51b320095cb1ab50a6c470f50da8021c7127e15a0d12df20ba0131e654ed138143d4813e04fca6147067d6c151df0900159b40e98163e8e89e16e65d3a617e8bb3171a546b5381d93548651e585251c2076d497b23622bba423dbfa3a22460bca97251ccea08270cf257e2a683125d2c7d390ed2d2ddf6562e900cafa30b276baa32874a05d353b5ae2436e94f2d73a54e2a143de3bcd9141239437b44054362f462367a7a4bdd95c7960ffdf1c9800000000800000000,
  0x800000000800000000800000000900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001300000001800000002200000003100000004000000005500000006f00000009d0000000f500000017a0000001f20000002be0000003b40000005230000006c10000008b6000000bbd00000116b0000019fc00000223b000002e050000037ca000004a9900000633d000007ea0000009dce00000c1e200000fb4100001708d000020db20000257c800002e29100003c69800004ccb700006033a00007329500008a2a70000ab5da0000d36ed0000fa12b000126ec500016005b0001ee5d20002df954000380a660003ce23b000450c3d000515df30005f983e000738a330007fb70e0009742c7000b4af06000d16933000f195a600111821800143107f001bc3f0300261465800289e2ba002bb311b002fb763a0037a8eb400448edbf004dd85c00055f1fba00649961400727c819007b9c3be0089e4d680097445f600aaba31e00c2166a300d4c1f4700ec43ec2010441986012a1c7d70185c7a0e0202857fa02216af2d026ddc15202da0cdc802f11be46030a92f51032d2efa40377a48b603facb0930454028270478255ba04b742e150510f229e0568c04c00600c506e0683722d807030f7010784a70310819c4f5e08c20cdca0974923ef0a826ee000db66856d1280bd3d512e1c23431321dade713857c4f213e4d8a93147523af315229c23515a1490d416493edce16f7d405617f99b8171a6487cbe1da28576b1e66c8477208121df92366b331823e453bc72470813ba2530209b3271d0bb482a731a6962c883b9512d3be1e752ea186faa30c2beb8a329bbe822355203b3837041dd5c3a6e4a1423df95f162413facc444451034ca46bab18f74c665561b6151aff21800000000800000000,
  0x900000000900000000900000000900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f0000000100000000100000000100000000110000000110000000110000000120000000120000000120000000130000000140000000190000000230000000320000000410000000570000000720000000a10000000fa0000001800000001fb0000002c90000003c10000005340000006dc0000008e2000000bf60000011b3000001a480000022a1000002e8b00000387d000004b6b00000642c000007fda000009fe000000c52500000feaf000017432000021207000025df600002ea7100003cf3500004d660000060f0c0000741b800008b4420000ac94c0000d4d0a0000fc78e00012b3fa0001656010001f31740002e337d000384a140003d398c00045813900051d29f000602471000742dfd0008084ab000982631000b598b2000d2873b000f3930b00114cdf70014647b7001bec2f500262ca4e0028c3ff2002bf18dd00300332d0037f53ef0044df805004e34841005650df90064f75260072d909e007c12d5e008a7231e0097df2cd00ab5f40b00c2bcf0000d598beb00edc5c730106c0a38012c8b6ba0188112d50204a327f022376148026f6814e02dade11602f26e26d030ceeab7033014bae037a2b8ba03fca63f20455dd901047a82c1304ba800d2051496289056cc9ce8060495b880687711290707746ff0789874aa081fd4bcb08ce805bb098b4d9370a97864090dc420fe812834e08512e44e021132530d2c13898b76313e937a0b1479bec70152738d8f15a72fcf61653918121708958911809cbb321a73f315a1db102f1e1e749d15d208b148b0236b3249623ec6ceee247f9b3e625429b35b272c7d34b2a7da61512c92dcb7d2d4967af02eb25e3f530d27d53832af716f43567c6297371de1b4d3a872fd6f3e0f6cda2415bbc6804499db736474a8f6324ce85a334619f73e81800000000800000000,
  0x900000000900000000a00000000a00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001500000001a0000000240000000330000000420000000590000000750000000a50000000ff0000001860000002030000002d40000003ce0000005450000006f700000090d000000c2e0000011fb000001a93000002306000002f1000000392e000004c3c00000651c00000811300000a1ec00000c85a0000102130000177cf00002165100002640e00002f23300003d7b800004dfec000061ab70000750a200008c5ba0000adcd80000d63570000fed9100012f7bf00016a9ca0001f7bbc0002e6d1700038890b0003d8fb100045f4670005245e700060aec700074cf4c000814f180009907ee000b683bb000d3a4ee000f587f4001180534001496cef001c13dd6002644ebe0028e9777002c2f02f00304db4200384047200452eb7a004e8ee690056ae290006553e81007334638007c87993008afd12200987791d00ac033fa00c364cc100d66f55800ef4225a010932707012eed5dd018a4d9490206b32f902257553b0270ee64d02dbb05f902f3bce37030f3d8900332e99c9037ca5a0803fe7bae30457b3dec047cd89e404bdaeaa30518291330570c03ef060856302068b61554070bd795d078e7b79a0825ebbe408dab9db409a1673660aac0798a0dd17bb031285d5d3812e6d1c28132879743138d87f5013ed84c87147e51300152bdcb7015ad12dd9165dbdf341718fedc41819a61831a830496b1dbf206531e821f5932094e2717236fbdb0723f47072c248e5fb292554a739f273b9d6f22a880d15e2c9d561b72d56ba0362ec2ee70830e206f7132c2cfe90357d1e21537372bf773aa0108eb3e2639a0041783d93944e15a94b47d645f344d669b30061eaf4062800000000800000000,
  0xa00000000a00000000a00000000a00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001600000001b00000002500000003400000004300000005b0000000780000000a900000010400000018c00000020b0000002de0000003db000000556000000712000000937000000c65000001241000001adc000002368000002f910000039d9000004d0800000660800000824600000a3e800000cb7300001055d000017b54000021a7c0000269f500002f9b500003dff900004e930000062606000075f1000008d6bc0000af01d0000d79620001012810001338e900016fa450001fc35c0002ea51600038c6290003de3200004663bc00052b5b60006134c9000756b4f0008212c600099e3d5000b76b7d000d4bcda000f76b8e0011b19e30014c7250001c3a44400265cc3700290de56002c6a5ae003095971003888b0800457b1de004ee5f0c0057083270065ad7ab00738cea5007cf876e008b830fd00990ae1700aca327a00c40aab100d741a1600f0b2355010b8c205013137ba9018c72fd10208acb1402275fee5027267ffe02dc7fa5302f5020020311756090335a1388037f07c3a040042d9404597cdb7047f1c29804c0c0649051b9ae85057491fd2060bf5d3c068f314100710239df0793693b0082beb2b608e68233709b680b0b0abf9b0ac0dde3e9c4128848ff412e941de4132ba5efd13916022c13f1accca1482c562215307069315b2d5ae216679588e1728c6ed81828e416f1a917a05e1dcca12b71e8f13f99209e5e66a23743dfa523fc38dfb249c8db762565f5b7f274a292552a921f9cf2ca7781bc2d639c2582ed2ec72330f11417d32d5834303591aeebd374f8d5393ab8731813e3d42c0341949871e45263e59b485b835bf4ddefe4a16232ecf56800000000800000000,
  0xa00000000b00000000b00000000b00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001700000001c00000002600000003500000004400000005d00000007b0000000ad0000001090000001920000002130000002e80000003e800000056700000072d000000961000000c9b000001286000001b250000023ca000003010000003a82000004dd30000066f500000837800000a5df00000ce8000001089e000017ed2000021e9e000026fc800003011d00003e82200004f25b000063132000076d4c00008e79d0000b03730000d8f8e0001037160001378cf00017491c0002009c80002edc900003902a00003e358000046d17100053243e00061b92100076052c00082d3a80009abe1f000b85416000d5d42c000f947910011e1c820014f67d6001c6027d0026749be002931fdb002ca4c630030dc4de0038cff0a0045c63e7004f3b689005760cc7006605d250073e45d8007d67b3b008c06e7000999c14500ad4209900c4b17b500d81386900f21d3c8010dd9fc1013376856018e8ccb1020a9a48f0229401260273dc69902dd4f96b02f643cd80313a1de6033849fa703815e774040204b61045b4164e048158c8104c3c5194051efd89605785300d060f879750692f47a607146d081079865a410831ee55108f2161c309cb0c6f90ad2ab07d0deaaf1f0128ab3f8f12ebaa9e8132ec69a213952818813f5c527b14873152a153508da915b893c3b16714a1c81738402241837d59001a9fa03c91dd9ce10b1e9bbffb520a7b8be82378c722a2403ece4824aa702cb2576e2b8027586cdb62a9c10d3a2cb1766232d704fc7b2ee2aa6e330fff0c4c32e7ec91d35a5e5a7e3767861ef3ad0cb51d3e54e0e5a41b1460a74569e9c6f48dd1dc9c4e5415cfb6278eac8e800000000800000000,
  0xb00000000b00000000c00000000c00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001800000001d00000002700000003600000004500000005f00000007e0000000b100000010e00000019800000021b0000002f20000003f5000000578000000747000000989000000cd00000012c9000001b6c00000242900000308c000003b27000004e9a0000067df0000084a400000a7c700000d174000010bc70000182390000222a300002756e00003084b00003f00f00004fb45000063c0c000077b1a00008f8130000b167f0000da572000105aaf00013b664000179503000204dd40002f1290000393d680003e856b000473bae000538f9c000623992000769a52000838e830009b92fe000b9393a000d6e5e1000fb14040012100a500152411b001c84e3000268c072002955209002cdd49d003120a94003914d5700460ed86004f8de3c0057b67ac00665b6f90074393fb007dd3722008c866a6009a28bd000addd1eb00c55624800d8e140400f37d0f301101246a0135a03f60190922f2020c74082022b0dea502754548802de1c5ff02f77cbdd0315b9e29033ad8ca703839fd3d0403b98eb045cf9ab2048384af904c6afdfa0522428d2057bf36230612fc62b06969ae070718a03c0079d581e50837d8c6408fd43ffe09deb6ba00ae4e9b300df699ea7128d0c38c12ee017bf1331ce0581398cfdc713f9bc548148b814a515399060715be32e14167ab179817472902f18463b4181aad3bf8d1de6711411ea7ee91320b0c8a10237d43573240b6a77824b7ccfe8258727ba927662c3d32aa5b56092cbb25c1a2d7c9df2d2ef1e4a7c310e5c22a32f9bd5d335b96e3cd377eb18d03ae8a98193e6c9861d41cdb8b5a45ab3b4ec495907ef24ec405ffb62bbcfc96800000000800000000,
  0xc00000000c00000000c00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001900000001e0000000280000000370000000460000000610000000810000000b400000011200000019d0000002220000002fb00000040100000058700000075f0000009ad000000cff000001305000001bac00000247f0000030fb000003bbb000004f4d0000068b30000085b300000a97d00000d418000010e9d000018548000022640000027a7c000030eb700003f72a0000503440000645c60000787750000906e10000b27c90000db95c000107aa300013ed2c00017d877000208a7f0002f430b0003972220003eccf6000479a9c00053efd400062ac96000771fc30008435910009c5276000ba093f000d7dd27000fcaf0c0012390e300154c913001ca5bc10026a13b6002974ade002d0fbd800315da310039524c800464f972004fd75a8005802ef00066a7fcb007485448007e33bfb008cf83f7009aa67c200ae68bbc00c5ebe9d00d99b27700f4b7a8a01120b9ac01378c84801925d857020e17ce8022ca7ef1027687d6a02ded63cf02f8957a7031796713033d1e2ac0385a19df040540dfd045e84d3404857696004c949e2305252c9e7057f2f1480616132470699df5f5071c6b8f707a1dd3d0083d35f4909073a17609f01747e0af50819c0e0122cc4128f2541812f019fca13348303a139c12da213fd47839148f625e4153dad9c015c345db6168319ab317546b69b1853083731ab94ffa51df1a19d61eb2bda1920b8e1e842381595102412229c424c3abe9a25959716827726621e2aae5613b2cc3cf1d62d879df1d2eff7c17e311b4465c3309a620535cadb7c237935d26c3afe3c9663e827ea3641e7b49b845e56a7e549c66a26d4f26cd86162f6ce269800000000800000000,
  0xc00000000d00000000d00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001a00000001f0000000290000000380000000470000000620000000830000000b60000001150000001a000000022600000030000000040800000059000000076a0000009c0000000d1c000001328000001bd60000024ad000003136000003c13000004fb700000693200000864c00000aa4200000d5710000110be000018726000022805000027d6100003128600003fba800005082b000064b23000078e840000910060000b32260000dc56e0001088fa0001405b200018060200020bb040002f6155000398dac0003ef61500047cf4b00054344a00062eded000776819000849e500009cc660000ba8af1000d87083000fd5a7c00124d51500156e494001cbeb900026adbf400298412a002d279480031865fd00397e2a30046720f2005003b8600583a7080066d5db30074b4d37007e6b236008d394ce009afab1e00aebcdaf00c646f5200da0902a00f539b3901130503401392def101938a948020ee2cbf022e029430277859ab02df44ad902f91ad8f03186c686033ea35e303874820704063ad74045f547680486ad52904caac00205270122b0581558b3061811deb069be1462071e9d98e07a49495208408452f090afb30f09f7fe0d60b03d1ccb0e0ac56fe12906764e12f168828133609e76139dec26613ffb70971491ba0d0154026aff15c652a7a1686a07c5175b043d1185df73a31ac1115aa1df707cfb1ebc17db020bf6afd52383cc8cf241514a4a24c8e2cd3259f80785277cc2a3d2ab3e450c2cc826acf2d8e934132f0759ae33124621d733127d89b35d4f836a37a0dcae03b0bb183b3e90dea1e41f706efa45f76c36a49f757ecd4f85d446b632f8c16b800000000800000000,
  0xd00000000d00000000d00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001b00000002000000002a0000000390000000480000000630000000850000000b80000001170000001a300000022a00000030500000040f0000005980000007750000009d2000000d38000001349000001bfe0000024d900000316f000003c6700000501d0000069ac0000086e000000ab0100000d6bc0000112c60000188f10000229ba00002802900003162c00003fff5000050cdf00006504b00007954a0000918ca0000b3c170000dd1110001096eb000141d5300018317400020e9430002f7e6000039a8310003f1d9c0004801c50005475cb000632cb300077ad990008502ac0009d3576000bb0749000d8feb9000fe011e001260bb600158e616001cd68c40026b9cc7002992faa002d3e86e0031ad4a50039a81e60046932d200502e2a200586f770006701caa0074e2701007ea051e008d77a7d009b4b47f00af0d7e000c69e50a00da7315f00f5b82930113f3f01013abb9620194aacc5020fa5517022f4c64102787764702dfaf0d402f99c41d03193a91803401698a0388da9f404072a52804601c1dc0487d7a7304cc001800528c189a058363b700619faaef069dce11d0720b92f107a72f88a0843b64d1090ea6e2c09ff900860b11dd4340e13ec8b912919bf7212f2a97491337816cd139fb1bc014020b6de1493f8de21542861f115c943f95168a0db42176155b15186861dc21ac87ed4a1dfc33f591ec4fcd3920c5a42c62386298f52417f2bc924cde923425a8f32b42786a014d2ab936f942ccc545c92d953ee752f0ee137b312d1be91331afac3435deaa5d237adc70f33b18939563e9ea4d8d4205ec7b346093432e4a26336a34fe005792636563d35800000000800000000,
  0xd00000000e00000000e00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001c00000002100000002b00000003a0000000490000000640000000870000000ba0000001190000001a600000022e00000030a0000004160000005a00000007800000009e4000000d5400000136a000001c260000025050000031a8000003cbb000005082000006a2400000877300000abc000000d8030000114c6000018ab8000022b6c0000282e90000319c7000040434000051185000065567000079bfd0000921730000b45eb0000ddc9f00010a4df0001434c7000185c2d0002116b40002f9b1300039c2810003f44c200048339d00054b663000636ad700077f2660008565c40009da32d000bb8226000d98c1a000fea7d9001273e680015addf0001cedf770026c5c160029a1d7f002d554820031d39b90039d17950046b3f610050580310058a3ad300672d29b00750f842007ed4ef6008db53fb009b9ac2b00af5d27a00c6f4b3700dadc97300f636c040114dfcd8013c4215b0195c72ad02106566502308fe08027964e5a02e0189d702fa1d8b1031a07300034183917038a65e2d040816c8b0460e1eb10488fec8804cd50a55052a7bcf405856a19b061bdcda1069fb50c00722cf08207a9c2e220846e48f809125821c0a07094200b1f9dacd0e1ce368e1292cc96c12f3e6c0d1338f524c13a171b1b1404575a1149630b761544dec9815cc30ac7168d7b2b517679213418729ca781acfd3a351e014f2011ecdb531e20cbc0465238882c59241ad25eb24d2e5f7725b23bb0427904ed492abe788342cd078e3b2d9bd5db22f164ee2f3135b778f332360eaa35e83ed6e37ba839c03b254a0f63eac3fdd44214d5d4c461b3fc014a5470a0c5038467b8639a12125800000000800000000,
  0xe00000000e00000000e00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001d00000002200000002c00000003b00000004a0000000650000000880000000bc00000011b0000001a900000023200000030f00000041c0000005a800000078a0000009f5000000d6e000001389000001c4b00000252e0000031dd000003d090000050e1000006a950000087fd00000ac7400000d9350000116a3000018c62000022d0400002857d000031d2600004082c0000515df000065a3100007a24300009298d0000b4f1e0000de77b00010b215000144ad00001883f30002140fa0002fb5ec00039db370003f697500048623500054f2b000063a5120007832e100085c2640009e09c4000bbf517000da1121000ff45af001285d140015cb204001d03c220026d0fc20029afdef002d6aa400031f753d0039f81080046d2aec00507f12e0058d4590006755b17007539b12007f0635c008deed89009be4f8b00afa7a8f00c74594a00db3fe8e00f6aea440115bc3e3013dad2650196d0bbf021118f590231bc482027a41c1802e07bc8002fa97c26031ac76990342d74b8038bd55f60408f3cc504619b6e4048a132a604ce8be70052c18cb105874d97e061d9f1d006a17c9a90724c30e407ac2c1000849e3b420915db6070a0e055580b2c5d4770e25331071293e945e12f50fb74133a5170e13a31484114067c0ba149843c5f15471126d15cef0f5d1690b99a7176d65bcf187c1f97f1ad6acff11e0614bde1ed5cd6ba20d16df52238ab84b8241d8bc6d24d7958f825bade85527994e27d2ac3622d42cd45c3092da1ff7e52f1d3f01a313dc1636332b3e90a35f134d3e37c6678fc3b312a99d3eb8f990d4222f55b2462c8e9fa4a7fa3054508a0a3bd63cadcb05800000000800000000,
  0xe00000000f00000000f00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001e00000002300000002d00000003c00000004b0000000660000000890000000be00000011d0000001ac0000002360000003140000004220000005b0000000794000000a06000000d880000013a7000001c70000002557000003212000003d5600000513f000006b0500000888700000ad2800000da6400001187a000018e08000022e9a00002880a00003207b000040c18000051a2e000065ef100007a8780000931900000b58380000df24600010bf4b0001460b100018ab1d000216a930002fd07b00039f3bf0003f8dd4000489043000552e3900063dec20007872c3000861df10009e6f33000bc66cc000da9569000ffe37c0012978630015e7e04001d1935e0026dc2200029bddb2002d7fd4f00321a8b1003a1e25f0046f11de0050a5a1600590455500677dbee00756369c007f36ffb008e27cb9009c2e3f300aff158400c795a6900dba2b7300f7268de011696147013f123670197d70390211ca6db0232e3655027b1b0a002e0de40802fb11cbf031b8642f034425c2e038d3ecd30409ce40f0462535a9048b24cd304cfc41bb052db093f05892a845061f5bc2206a33f3660726b23e307ae8ef5c084cdf71e09196258c0a14ec2410b38de2e70e2d5a6da1295029da12f63590a133baa76213a4b28e7140899964149a50f5215493dddd15d1ad2311693f7a9c1773277f718857a64b1add713c91e0acbd191eddc05da20d70364e238cea885242045f5524dc3ca4b25c35ded427a22666f2ac83d4ea2cd83786d2da8177c42f24194043145b1b4733330867335fa1182137d224bd13b3ce6cb13ec59002042311627e463e0fe1a4aaa4d8c250da2fc4063faaf25e800000000800000000,
  0xf00000000f00000000f00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001f00000002400000002e00000003d00000004c00000006700000008a0000000c000000011f0000001af00000023a0000003190000004280000005b800000079e000000a16000000da10000013c4000001c9400000257f000003245000003da1000005199000006b7100000890d00000add700000db88000011a3e000018f9f000023023000028a810000323b1000040fdf000051e5600006638800007ae7600009394a0000b61000000dfcb900010cc2b0001475dd00018d0b500021927a0002fea170003a0b7b0003fb0f600048bca300055678400064167600078b0730008676260009ed0f7000bcd474000db159c001007d320012a894d0016036b7001d2dcbd0026e6eb80029cb717002d9452f00323c637003a42c8700470e80b0050cabab0059327360067a453b00758ba48007f66159008e5eaec009c74c6500b03861900c7e2ecc00dc0283300f79b67d011767ea60140688a40198d37cf02127566f0233fe06a027beb6bf02e13d8ef02fb8888b031c3eeec034566c39038e99534040aa0b9a046305178048c2cde904d0f1777052f3913a058af519c062107c8f06a4f1ac307289046707b0dc733084fc4747091cd58130a1b91d3d0b44d2b3b0e3526a2e129611a3812f750fd7133cf795813a6418ae140aa299a149c4b3c7154b571f115d4538c31697200ab1778b2db8188e7276f1ae3f541c1e0f566a61ee55c7c320dc5d999238f0b5872422eeebb24e0bd3c825cb84a2427aaa03672acceb0262cdbf22a12dadf714e2f2ab22f8314d56240333a8ca6236029c88837dd70d0f3b48346c23ed1b3b57423edb768464f4c4584ad3616e05126c5fae64285fc3d800000000800000000,
  0xf00000001000000001000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000002000000002500000002f00000003e00000004d00000006800000008b0000000c20000001210000001b200000023e00000031e00000042e0000005bf0000007a8000000a26000000db90000013e0000001cb60000025a5000003277000003de90000051f0000006bd900000898f00000ae8100000dca2000011bf10000191290000231a1000028ce30000326cb00004138400005225a0000667f900007b4400000940bf0000b697c0000e06db00010d8b8000148a6000018f4d900021b8d10003002d10003a22780003fd2f100048e774000559ebc000644c5100078ec1900086cb400009f2f54000bd3e5b000db91fd0010113050012b909000161dd9c001d419510026f15ee0029d8a7e002da829f00325cf72003a6613500472ae990050ee7a300595ed6f0067c98b20075b27c8007f9395b008e93a7f009cb8c1a00b07cf6100c82d9b500dc5f7db00f80d5950118325330141b14350199c6dc902131a57602350d252027cb397b02e199ea102fbfc26b031cf1d3303469b52c038fe6178040b6bca30463b111d048d2c09304d214ba50530b366f058caeb450622a468d06a695232072a5e60907b3161cd08529424d0920359170a21fb0030b5045ee90e3c9ee4412971717112f862ba4133e39a1213a7c28df140c98990149e33fac154d5e54715d6e5974169a33dbf177e0bbda18970f6201aea3da4e1e13b7b2f1eeca892620e18130723911be262425877dc24e519d0f25d35968b27b2c2e6c2ad16e8e92cdf8e4cc2db3a24cb2f310e93d3154b43a23341d0261360adbb6237e85415b3b531bb833edd6d5e5424c4a140466043b284afafb91a5170154a964541a12c800000000800000000,
  0x1000000001000000001100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002100000002600000003000000003f00000004e00000006900000008c0000000c40000001230000001b50000002410000003230000004340000005c60000007b2000000a35000000dd00000013fc000001cd80000025cb0000032a8000003e30000005245000006c3f000008a0e00000af2900000ddb6000011d9a0000192ab000023318000028f380000329d3000041714000052648000066c5300007b9eb00009480b0000b71cb0000e10cf00010e51d000149e8100019180f00021de26000301b020003a39070003ff43d00049115000055d4aa000648112000792688000871e720009f8b9e000bda5fe000dc0c3a00101a6e60012c91de0016378e3001d54db00026fba0c0029e5ab2002dbb9f600327cbd8003a88870004746bd200511161a00598a2290067edeb90075d87cd007fc021f008ec7756009cfb27a00b0c00c700c876bd900dcbae6d00f87dda90118f82790142f1297019ab49360213bb8f4023614ba0027d7677b02e1f494d02fc6e28c031da15e90347c7e49039129f24040c324f1046459a82048e25d8a04d331ee7053224e7f058e5da0b06243779a06a82f7b2072c22fbd07b543ef408555824609238d55a0a283eb1a0b5b634720e43df8df129816a7f12f96e98a133f750ea13a93affc140e82b6814a0120e6154f5ac0015d96c28c169d3d5321783456d4189f713331af0611561e17ff6c11ef3c013920e68165d2393234fa24281830b24e9618ac25daf94b627baace512ad5d839c2ce31898d2db92d79d2f3745763315be6a313348ecbf63612ec97937f2f61293b5dc437a3ee8e75e542598e80446712983c4b21aa92051b734b6c647e85390800000000800000000,
  0x1100000001100000001100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002200000002700000003100000004000000004f00000006a00000008d0000000c60000001250000001b800000024400000032700000043a0000005cd0000007bc000000a44000000de7000001417000001cf90000025ef0000032d7000003e74000005298000006ca2000008a8a00000afcc00000dec1000011f3400001942000002348400002917a000032cc2000041a85000052a1600006708b00007bf67000094f1a0000b79d60000e1a7a00010f13600014b2090001939fe00022021b00030326a0003a4eeb0004014810004939ca0005608c100064b42d000795f24000876ee10009fe4e3000be0a4d000dc830400102372f0012d8a95001650486001d676cd0027059570029f256e002dce7ee00329b64f003aa9ca3004761b120051331690059b3e7100681115e0075fd414007feb440008ef98f1009d3b4be00b100f4900c8bd92c00dd13c3a00f8ebaa10119b762201442516b019b9a33b02145767c023712339027e321fb02e24c9a402fcdd4cd031e4bb460348e97d9039261b31040cf23fd0464fd175048f17b5f04d4461cb053389d5f058ffd86f0625bce3106a9bc7bf072dd969c07b76030c085808d140926d2f910a2e4c7e20b660f5e10e4ad6ab912990db9612fa71d521340a695013aaa705314105bfd114a1e090515514725e15dbe059716a033cb917885245b18a782ca61af64f79c1e1c2261a1efa915c520eb51a4923951c193242a99a5124ed88c9b25e25101d27c24a51d2ada1c6fc2ce68787c2dbe8a09e2f3d46a6a3162daa53334fcf8a2361ab9f6837fd3b2d23b68123363ef403c8d426682ea44681c9c664b47095fa51fb75f5b64a738fc0800000000800000000,
  0x1100000001200000001200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002300000002800000003200000004100000005000000006b00000008e0000000c80000001270000001bb00000024700000032b0000004400000005d40000007c5000000a53000000dfd000001431000001d19000002612000003305000003eb60000052e8000006d02000008b0300000b06b00000dfc40000120c000001958a0000235e60000293ab000032f99000041dda000052dc60000674a300007c4b80000955f00000b81a20000e23e000010fd0600014c502000195abb0002224c80003049160003a642e0004033cd0004960f9000563b2100064e5bc00079960a00087bcbd000a03b57000be6b81000dcf68f00102c40c0012e7b440016681a0001d7957000270f41a0029feafe002de0d180032b9010003ac9f1300477bd39005153ad70059dc3ef0068331e7007620de400801512e008f2a117009d7954f00b13fd3500c90241a00dd6a39f00f956e8a011a7071801454de15019c784560214ee3a0023806496027ee711b02e2a224002fd49b87031ef123e034a00df803938e331040dac0b404659bb1f04900222804d551d6f0534e306705918f6aa0627358e206ab3d03e072f8295a07b96c0d1085aa744f092a072a70a3427e1e0b705259d0e518987b1299fcdaf12fb6cfe11341ced3e13ac076e41412258e014a3a087215532493d15de433e416a31832f178d3539418af49c201afc0c4761e2022f791f01216d020eff551f239707204242d0c8ea24f19179c25e9658f727c9a09282ade3da5b2ce9dcc7c2dc3bb03a2f4315b6331699464b33567c3253622483423807299a03b720bc793efec901542732b3fe4692256ce4b6b2dd1b523d0e2bb64ce55450800000000800000000,
  0x1200000001200000001300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002400000002900000003300000004200000005100000006c00000008f0000000ca0000001290000001be00000024a00000032f0000004450000005db0000007ce000000a61000000e1300000144b000001d38000002635000003332000003ef8000005338000006d62000008b7b00000b10a00000e0c50000122470000196f10000237460000295d700003326900004212700005316e0000678b300007c9fe000095cb70000b895e0000e2d390001108d200014d7db000197b0e000224700000305f8e0003a794f0004052dc0004987c8000566cf90006516e700079cc820008809d8000a09100000becbe0000dd69840010350ae0012f698e00167f948001d8b06b002718dec002a0afe6002df30410032d644c003ae9be1004795c05005173ea8005a041e5006854d1f00764429100803e885008f5a1f5009db6b8700b17e21e00c94665400ddc047400f9c2040011b27ac5014672993019d540210215838e50238f6cf8027f999db02e2f72d102fdb5e34031f957fe034b14aa70394b69a8040e640e50466392780490ea96204d65b5b305363896905931cc7d0628aa56f06acba1370731286c207bb73c62085d42e51092d3c4560a39f3fcb0b7a6b4170e58215cd129ae9aa112fc65f1a1342f4b2613ad647ce1413ea30614a55c7351554fe32915e0a2ed716a5fb55517920b9f918b6f57861b01ba04d1e241930e1f079870320f488c8e2398efb9a242f7f17224f59376c25f06201a27d0dc75b2ae254ae82ced2c21f2dc8df8412f48d59bd31703c589335d1a9a73629c491c3810fd3183b7becffa3f0977b9a427fd0f2946a2985c94b8ef0d9a527d90f9864f4cb9af800000000800000000,
  0x1300000001300000001300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002500000002a00000003400000004300000005200000006d0000000900000000cc00000012b0000001c000000024d00000033300000044a0000005e20000007d7000000a6f000000e28000001463000001d5600000265700000335d000003f37000005384000006dbd000008bed00000b1a200000e1b90000123ba0000198460000238960000297e80000335150000424490000534e7000067c9100007cf000000963270000b90b80000e362200011141c00014e9cd0001999a400022675d0003074e50003a8d6d00040706500049ac9e000569c3e0006545a60007a004c000885307000a0e257000bf2773000ddd71d00103d733001304ba6001695c2c001d9bc2600272206e002a16bf1002e0455c0032f1fd1003b07e230047ae6510051927ae005a29e28006874cd1007665ad6008065ee2008f87be3009df0f0800b1b94f100c9872e700de1258300fa28801011bd589601478749f019e245c40216113fd0239d9f8002804274c02e3482fb02fe1d487032031f91034c1996c0395cecbe040f12b3a0466cef620491c779604d757b2405377c7d90594954e4062a0be9e06ae23f670732b985107bd61f0b085fbfed109304fb6a0a3f73c460b83f0ff00e5e5954b129bca66612fd526cd13440c0c513aeafd2b1415974d614a70209e1556c07bd15e2e62ce16a8be4601796a28e118be35b921b071cc531e27db57a1f0db2f9e20f8dc1e0239ac19f32431d6fab24f9643e825f6fd43327d7b256c2ae6366152cf05288f2dcdc15392f4e49cca31768c785336364c4c3630e0263381a4e92a3b854dd613f139f609428bec75746b26fb924bb0da34852ba5fa2165190adfe800000000800000000,
  0x1300000001400000001400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002600000002b00000003500000004400000005300000006e0000000910000000ce00000012d0000001c200000025000000033700000044f0000005e90000007e0000000a7d000000e3d00000147b000001d74000002678000003388000003f750000053cf000006e17000008c5f00000b23900000e2ab0000125290000199990000239e40000299f50000337bb00004276300005385900006806800007d3f80000969890000b98040000e3eff000111f6200014fba300019b7dd000228754000308a0e0003aa16c000408db700049d12000056cb0c00065740c0007a33b5000889b8d000a132fc000bf824c000de442e001045d78001312ba00016aba52001dac4b200272b219002a2275c002e158aa00330d681003b25b710047c6d9f0051b0bc6005a4f3d20068947d5007686e9100808d049008fb4f66009e2a97400b1f3fde00c9c77e200de6409500fa8ed37011c81c900148986c5019ef2a6c02169d9f2023aba0670280e935702e398bfc02fe846c60320cd788034d1b5f70396e36ad040fbfc74046763c060492a29c904d85211f0538bd339059609dcd062b6a14006af8acac073447b0f07bf4c84208623a5a20933638ab0a44e5fd10b8d521fc0e6479c91129ca917f12fe3cf4113452149113aff834014174017214a8a414d15587f71b15e52682e16ab7fd87179b2e6c218c55e2d31b0c722fc1e2b9452c1f13b7b4a20fd215a5239c9157824342e4e324fd2ef0e25fd8374827de713d22aea0f1cb2cf373a912dd2981e02f53b0aa8317cccf263369a248f3637ebf293823886753b8e997713f1db3aee429804bd246c258a5b4bd26d34752f63d11f653cb9e80800000000800000000,
  0x1400000001400000001500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002700000002c00000003600000004500000005400000006f0000000920000000d000000012f0000001c400000025300000033b0000004540000005ef0000007e9000000a8a000000e51000001493000001d910000026990000033b2000003fb2000005419000006e70000008ccf00000b2ce00000e398000012690000019ae6000023b2d000029bf8000033a54000042a6e000053bbb00006842e00007d8da000096fcd0000b9f2f0000e47ba000112a86000150d2f00019d56e00022a695000309ed40003ab51900040aa8800049f4f200056f8ed00065a1a30007a663900088e2b2000a18224000bfdb87000deaf9f00104e21c0013207470016c1058001dbc77c002734179002a2e041002e2676b003328412003b42f1c0047dee0b0051ce630005a73d0b0068b392d0076a78820080b3686008fe155b009e631bc00b22d9a300ca06b1d00deb488300faf3f1c011d2ab900149a35b1019fbcd8c02172749e023b94d1d02818c41702e3e80f402feea4200321666f8034e178300397f1c900410699420467f60b8049379d3904d947fde0539f7922059776cd9062cc164c06b0eb0560735cefee07c12eaa20864abc6509366f94e0a4a3ce820b96779f80e6a73a29129d838d012ff2335a134631a7713b13a6411418e063a14aa3e749155a36aa715e75e25f16ae38d5b179fa3c5e18cc5d1421b11acc8f1e2f3abeb1f1997cae21014de6a239e5a3cc24367eea42500e9d4c2603e461c27e5087392aedd52872cf6878572dd757a932f58fc9c83182ee0d3336fc34bf363ed629b382c9381c3b97b885d3f279b4b342a3fa1ee46d2281084bf3553b0533096b6b655f8115a800000000800000000,
  0x1500000001500000001500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002800000002d0000000370000000460000000550000000700000000930000000d20000001310000001c600000025600000033f0000004590000005f50000007f2000000a97000000e650000014ab000001dae0000026ba0000033dc000003fee000005462000006ec8000008d3f00000b36300000e4840000127f3000019c31000023c75000029df8000033ce7000042d72000053f160000687ee00007ddb20000976040000ba64d0000e506a0001135a5000151e9f00019f2a800022c57700030b36f0003ac8a800040c7250004a187400057265e00065cee60007a9860000892938000a1d0a5000c03414000df1a8c00105667900132e0ee0016d61f2001dcc74e00273d00c002a39885002e37473003342d1c003b5fe1f0047f6b9e0051ebbf8005a980150068d261e0076c7e290080d980e00900d543009e9b17d00b266bff00ca4574000df04a9e00fb58e15011dd2230014aaaf7201a08517f0217afb4a023c6cb9002822d5b802e436f1b02ff4fd310321fe752034f10b6a0398fcd19041111e6d0468875f504944f61904da3c0b7053b2eefc0598e0053062e1581f06b2485ea0737538d007c30d79608671aa4109397ba010a4f86f960b9f7b0660e705795b129e5c1651300079e813474003513b279cb1141a7ca1414abd5805155beac7415e992f7c16b0f051b17a40eb1918d345bd91b16dac331e32d87e11f1f638f721056d53123a0210c22438cecbd25049ed5a260a319d927eb8a3a02af192c0a2cf9965722ddc0ccbb2f5e3c0833189007063375d84ea3645b17b73835888163ba0c3ceb3f317110242afeba8546e2057c04c13eb75c536a0fd756581c20b4800000000800000000,
  0x1500000001600000001600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002900000002e0000000380000000470000000560000000710000000940000000d40000001330000001c800000025900000034300000045e0000005fb0000007fa000000aa4000000e780000014c1000001dc90000026d90000034040000040270000054a7000006f1c000008da900000b3f100000e563000012942000019d6a000023dac000029fdc000033f5600004304c000054242000068b7a00007e246000097be40000bad080000e58a7000114038000152f230001a0e2f00022e28b00030c6e80003adb2f00040e2370004a39fe00057514100065f9b60007ac7d2000896bd4000a21ad4000c087d0000df7fee00105e44c00133ae6d0016e9f7a001ddb840002745722002a44779002e4732500335bdd7003b7b2e200480d479005207739005aba1fa0068ef7a10076e67560080fd85b009036e3e009ecfef100b29cc3500ca80d5300df50a9800fbb8dc2011e70377014ba305f01a14209802183081c023d37bbd0282c506202e481b3202ffb053f03228e677034ffb6730399f81e90411b0e13046910ed204951949404db22cdf053c54c86059a34af0062f568da06b3928290738c32c107c4d28cb086969a1a093c62a380a54850800ba7f1b150e75dfbe6129f289661300df81813483fb3d13b3a77f2141c0199714ad56310155d8762315ebaa6bf16b3856d117a83a6eb18d9c61b01b1bbe2541e36426261f24d64fe21094e93b23a1d0655243b01ee62508216dd26102047827f1a94402af51b20e2cfc7b6d32de07f3c02f63303b9318ebb9f5337b986a1364c2bee1383dfc7933ba94f3b73f3abf4e542bb48b6046f12ee7a4c32ab05153a00108765a1e6bc6800000000800000000,
  0x1600000001600000001700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002a00000002f0000000390000000480000000570000000720000000950000000d60000001350000001ca00000025c000000347000000463000000601000000802000000ab0000000e8a0000014d6000001de30000026f600000342a00000405d0000054e9000006f6b000008e0e00000b47800000e636000012a7f000019e93000023ed300002a1a70000341a40000432ff000054544000068ed800007e69e0000981760000bb36b0000e607c000114a4e000153ed20001a283300022fe0300030d95e0003aecc800040fbe70004a59c60005779dc0006622540007af4d700089aaf0000a26127000c0d73e000dfe056001065c3a00134710f0016fcb26001de9bf300274d781002a4ee0b002e564fd0033738e4003b95038004822ac7005221acb005ada64e00690b0a200770370c00811faea00905e46d009f01f7b00b2cff9500cab930600df98f2b00fc145e3011f05f46014c8d3be01a1f4e2b0218aa804023df74680283544a002e4c8c0903000c44f0323171b70350d9294039ae569d04124781c0469938410495d8c4004dbfdaa8053d6afb9059b7701b06308691f06b4cb79b073a200ed07c6809a6086b9bf8b093f282240a593f28d0bafeb4e90e7b1657c129fea5531301ac30d13493242513b4c5612141d71cb714aec2e55155f0ef4b15eda783116b5fb88917ac2db7518dfe99ab1b205ee431e397defa1f29f9e57210cf87e823a36aae5243d1b1ca250b76ce52615bab4e27f7706e72af873f242cff3b1b92de4b60b62f67e13f8319428eb433810c8ae36524fc303845fd3ca3bb1686f73f43945fd42c61fc9446ffb468c4c4fc611553d2cf5b265c02bba7800000000800000000,
  0x1700000001700000001700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002900000002a00000002b00000003000000003a0000000490000000580000000730000000960000000d80000001370000001cc00000025f00000034b00000046800000060700000080a000000abc000000e9c0000014eb000001dfd00000271300000344f00000409200000552a000006fb9000008e7200000b4fd00000e706000012bb6000019fb7000023ff700002a36b0000343e90000435a700005483a00006922900007eae50000986f10000bb9b50000e6836000115448000154e480001a41b90002318f400030eb890003afe220004115340004a790900057a1c5000664a550007b212e00089e902000a2a65a000c12574000e03f7a00106d2d600135306b00170f0cd001df7b5e00275561e002a5929f002e6535600338ad1e003bae64f004837bd400523b716005afa15300692625800771ff570081414fb00908505d009f3326400b30260700caf0b5900dfe04da00fc6ee50011f9930e014d72d5c01a2a4a3f021922724023eb2ebd0283e0ce402e50ed810300672a403239dd9d0351b2b5f039bce1060412dba9a046a1432f04969542c04dcd5226053e7c686059cb39ed0631b170406b5ff73e073b77bf907c828535086dc74580941e70260a5de49700bb7b8ec20e803074a12a0a8e28130275a2a134a211a513b5de95c141edb9ec14b029d1f156090b1d15ef9ddbb16b86ab3817b01000c18e5ee3641b24eb5941e3cab7131f2f0261321109021423a4ffb35243f2ecab250ebff1c261b3964d27fd1a2a62afbbea832d01f09cc2de8db4222f6c7e00e31997e99733866afac36585a2ea384ddae963bb96044a3f4c4818042d0da9b9470e216374c6c5fa5154047ff2a65ddc609b800000000800000000,
  0x1700000001800000001800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002900000002a00000002a00000002b00000002c00000003100000003b00000004a0000000590000000740000000970000000da0000001390000001ce00000026200000034f00000046d00000060d000000812000000ac8000000eae000001500000001e160000027300000034740000040c700000556a000007007000008ed500000b58200000e7d4000012ceb00001a0d900002411900002a52c00003462900004384a000054b2b00006957500007ef24000098c630000bbff60000e6fe8000115e3d000155da80001a5afe00023339e00030fd930003b0f65000412e590004a981000057c95a0006672150007b4d3e0008a269c000a2eb10000c17329000e09e3500107492d00135ee4000172132b001e0589500275d41d002a636ab002e740570033a1df3003bc78e300484caaf005254fe2005b197b40069410ba00773c45f008162b710090ab7b7009f63ee300b3346e700cb27e5f00e0275df00fcc93d001202b454014e55f5401a352e9a021999701023f6c6ba02846be1102e5549b50300c1d20032423d9203528a106039cb43b904136eb39046a9423c0497507bc04ddab2a7053f8b901059ded6fd0632d9e5c06b731400073ccd5da07c9cd929086ff07e60944a56640a62802f80bbf6d4460e853a57712a165fc613033dac3134b0e66813b6f5ae214204265a14b18e3d71562101b815f191f8016bad86f717b3ea61918ebe23ae1b296e2dd1e3fd255b1f33fbca521141e0b423a693171244141a662512046a02620a960a2802b3f612aff02f702d04a233c2decf88dd2f7111503319ec92b6338bc0378365e5949e3855a7f863bc14966e3f54eec8c42db9167f471c958424c88bab1d54358a53f65fafd118800000000800000000,
  0x1800000001900000001900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002900000002a00000002a00000002b00000002b00000002c00000002d00000003200000003c00000004b00000005a0000000750000000980000000dc00000013b0000001d000000026500000035300000047100000061300000081a000000ad4000000ebf000001514000001e2f00000274d0000034990000040fb0000055a9000007054000008f3700000b60500000e89f000012e1a00001a1f700002423800002a6e6000034860000043ae2000054e110000698b500007f3530000991bf0000bc61f0000e7781000116817000156cd10001a73cc000234dc9000310f560003b206b0004147200004ab69900057f04700066993e0007b78a80008a633a000a32eb5000c1bfb6000e0fbb900107be3900136a8f8001732fdc001e131c100276506d002a6d8c8002e829ff0033b8853003be049700486148500526e1c6005b3854300695b82e0077582570081839cc0090d1553009f93e7400b365b7f00cb5e4af00e06d88e00fd229ed0120baf8b014f34ba901a3fe3e3021a0e7ab0240223f60284f45bf02e59973103011b74f0324a7f6b03535d703039d9604d0413ff641046b12424049808dbf04de7df540540962f1059f21d790633fd78a06b85e4db073e1e09b07cb6ccf3087212ebe09475d3210a67081350bc6f834b0e8a2969f12a2200d71304029f9134bf827213b8085401421a322614b2ed2ae156389f9b15f37f98316bd3f62517b7b49a518f1b91421b2dddb441e42ebdd11f38dbab721179ab8823a8216cc24434f1a325153d2052625ff275280831fe62b0239dbf2d074a0d02df1051a52f759163331a3fd510339100c2d366440374385d53c023bc912e9f3f5d75e6b42e62c8c6472af02fa4ca49a8a2546587fd56617939ad800000000800000000,
  0x1900000001a00000001a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002900000002a00000002a00000002b00000002b00000002c00000002c00000002d00000002e00000003300000003d00000004c00000005b0000000760000000990000000de00000013d0000001d2000000268000000356000000475000000619000000822000000adf000000ed0000001528000001e470000027690000034bd00000412e0000055e700000709f000008f9700000b68600000e966000012f4200001a30f00002435100002a896000034a8a000043d6a0000550e5000069be300007f7690000996fb0000bcc250000e7ef10001171c2000157ba50001a8bf40002367420003120af0003b3113000415f570004ad46700058163f00066bf830007ba3150008a9e64000a370c4000c20a83000e1574900108310a001375f240017444c0001e2054000276ca15002a777ac002e90e7a0033ce97d003bf86670048756c60052869b1005b566420069755730077735cf0081a3bf90090f6489009fc2b3900b395db900cb9378900e0b240600fd7a52101214730e01500d7aa01a4a551c021a80ac30240d30cc02857938402e5dcd510301735b303252929a03542b3e0039e71baf04148c9e4046b8d92e0498bcf5f04df4be0805419a3bc05a04e7d4063519edc06b9844ab073f6727107cd02d1408742a391094a08b800a6b735f40bce4b8230e8ef453e12a2d5a7c1304c2f76134cdc8bb13b9146ac1422fb24314b443e581564fb5ec15f562d8316bf9a9a717bb673b518f7679001b32313671e45f1f291f3d98c06211aff77623a9a78ff244552e6b2518639f2262b30783280d89c082b055d0272d09e2d9c2df4f8ed72f79f566c31a910d95339622313366a0354f3864cf4043bd0ad7e63f65cc8fc42f0961fd473912c544cbfc89e554941eb79663353ca6800000000800000000,
  0x1a00000001b00000001b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002900000002a00000002a00000002b00000002b00000002c00000002c00000002d00000002d00000002e00000002f00000003400000003e00000004d00000005c00000007700000009a0000000e000000013f0000001d400000026b00000035900000047900000061f00000082a000000aea000000ee100000153c000001e5f0000027850000034e10000041610000056250000070ea000008ff700000b70600000ea2b00001306700001a42500002446800002aa43000034cb0000043fed0000553b5000069f0c00007fb79000099c2f0000bd2220000e8659000117b68000158a650001aa3e200023807c0003131ea0003b41a50004177690004af1ff000583beb00066e58d0007bcd410008ad921000a3b262000c254dc000e1b27700108a3940013813ee0017556b5001e2d6c600277432d002a8160d002e9f1b80033e479a003c1050b00488970400529ee75005b7431500698efb700778e6510081c3add00911af98009ff123700b3c5aef00cbc85a100e0f6b2000fdd1d430121d25cc0150e402a01a54b0cc021af1ffc024181ef70285fccab02e61fe9b0301cb0410325a9aae0354f7137039f4b38c041518d5e046c0835d04996fe6f04e0187ba05429c3b605a1789e606363437106baa84f10740ae65407ce969cf08763f8ed094cb383d0a6fd5b6e0bd5884710e93b0c5312a389f2713058207e134dbf86813ba1e98a14245067b14b5985e215666aacc15f74402a16c1f45a017bf12b3018fd073001b367bf851e48f20621f4248625211e5b8aa23ab2c314244755cbd251b85c522630549bc2812d343a2b087a5d02d0c780d22df8e59112f7e50e4331ae1a596339b3b3b9366fbc31b386c3bcb93bd83aed53f6e17b0242fafb628474739c964cdabdcf654c221589664ebb8ae800000000800000000,
  0x1b00000001c00000001c00000001d00000001d00000001e00000001e00000001f00000001f00000002000000002000000002100000002100000002200000002200000002300000002300000002400000002400000002500000002500000002600000002600000002700000002700000002800000002800000002900000002900000002a00000002a00000002b00000002b00000002c00000002c00000002d00000002d00000002e00000002e00000002f00000003000000003500000003f00000004e00000005d00000007800000009b0000000e10000001410000001d600000026e00000035c00000047d000000624000000831000000af5000000ef100000154f000001e760000027a000000350300000419200000566000000713200000905300000b78200000eae900001318000001a53000002457500002abe0000034ec100004425700005566900006a21700007ff6100009a1300000bd7e60000e8d7d0001184ba00015989a0001abad50002398ac00031427d0003b519c000418e940004b0e7200058601c000670a290007bf5d80008b1198000a3f17e000c29c69000e20a6000109123200138c1a6001765d2b001e39fc100277b7e0002a8aee5002eacc8d0033f97af003c2747e00489cb250052b63dc005b90cc50069a7a100077a86400081e265c00913e40600a01dc1400b3f3b0600cbfb44c00e138b3000fe265d10122581c20151b19cb01a5ea383021b5ee5302422970f02867af3802e66092303021fa710326256b70355ba8e803a01baf704159fa0a046c7e4c8049a1c0b904e0dd53405439412e05a296de406374374d06bbc128f0741e972b07d01b777087842087094f47d150a740bd460bdc74c2a0e9838db012a43740e130639ccd134e99ef213bb1e7dc14259834a14b6dfdb81567cc4ff15f913de816c43982617c29979619026aeb61b3a9b6391e4bd3f3c1f46c51bf212193fff23aca3049244947686251e8a3ce26354261a2817e42ec2b0b78cf52d0ef4c882dfcab6822f8280c7131b2f14b133a022bb036753cb5938735da8b3bdf7e6013f76145f8430507b294754f13664cf4a158c54ee210146668efd4d800000000800000000]

def prob (i k : Nat) : Nat :=
  (packed[i]! >>> (36*k)) % (2^36)

def rowNumerator (i k : Nat) : Nat :=
  let r := smallRows[i]!
  ((List.range (r.cap+1)).map fun e => weight r.p r.cap e * prob i (k - r.score e)).sum

def cellOK (i k : Nat) : Bool :=
  decide (rowNumerator i k ≤ (smallRows[i]!).q * prob (i+1) k)

def rowOK (i : Nat) : Bool := (List.range 178).all (cellOK i)

def headTotal : Nat :=
  ((List.range 10).map fun a => weight 2 9 a *
    ((List.range 8).map fun b => weight 3 7 b *
      ((List.range 6).map fun c => weight 5 5 c *
        prob 51 (threshold a b c)).sum).sum).sum

end A302993UpperNumeric

open A302993UpperNumeric

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem certifiedRows : (List.range 51).all rowOK = true := by decide +kernel

open A302993UpperNumeric

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_checked : 2 * largeProd 3 < 15 * largeProd 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem initial_checked : (List.range 178).all (fun k => decide (initialEntry k ≤ prob 0 k)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem head_checked : 125 * headTotal < 9 * precision * (2^9 * 3^7 * 5^5) := by decide +kernel

open Finset A302993CRT

namespace A302993UpperDP

/-- Rounding a natural numerator up after division always majorizes the original numerator. -/
theorem le_mul_round_up (a q : ℕ) (hq : 0 < q) : a ≤ q * ((a + q - 1) / q) := by
  have h := Nat.div_add_mod (a + q - 1) q
  have hm := Nat.mod_lt (a + q - 1) hq
  omega

/-- A finite dynamic-programming table may round each update upwards.
Its entry bounds the exact weighted threshold count divided by the joint period.
Only thresholds up to the declared cutoff are needed. -/
theorem thresholdMass_le_of_rows {D T : ℕ} (u : ℕ → ℕ → ℕ)
    (hbase : ∀ k ≤ T, (if k = 0 then D else 0) ≤ u 0 k)
    {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (q : Fin n → ℕ) (w s : ∀ i, α i → ℕ)
    (hrow : ∀ i : Fin n, ∀ k ≤ T,
      (∑ a, w i a * u i.val (k - s i a)) ≤ q i * u (i.val + 1) k)
    (k : ℕ) (hk : k ≤ T) :
    D * thresholdMass w s k ≤ (∏ i, q i) * u n k := by
  induction n generalizing k with
  | zero =>
    simpa [thresholdMass_zero, mul_ite] using hbase k hk
  | succ n ih =>
    let Q := ∏ i : Fin n, q i.castSucc
    let i := Fin.last n
    rw [thresholdMass_snoc, Fin.prod_univ_castSucc, Finset.mul_sum]
    calc
      _ ≤ ∑ a : α i, w i a * (Q * u n (k - s i a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_left_comm]
        apply Nat.mul_le_mul_left
        apply ih (fun j => q j.castSucc) (fun j => w j.castSucc) (fun j => s j.castSucc)
        · exact fun j => hrow j.castSucc
        · exact (Nat.sub_le _ _).trans hk
      _ = Q * (∑ a : α i, w i a * u n (k - s i a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ac_rfl
      _ ≤ Q * (q i * u (n + 1) k) := Nat.mul_le_mul_left _ (hrow i k hk)
      _ = _ := (Nat.mul_assoc ..).symm

/-- Integrating the conditional tail bound against the head valuation weights preserves it. -/
theorem scale_mass_le {h D Q : ℕ} {α : Fin h → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℕ) (f g : (∀ i, α i) → ℕ) (hf : ∀ v, D * f v ≤ Q * g v) :
    D * mass w f ≤ Q * mass w g := by
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm D, mul_left_comm Q]
  exact Nat.mul_le_mul_left _ (hf v)

end A302993UpperDP

open Finset A302993CRT A302993UpperDP

namespace A302993UpperDP

/-- Product of the local exponential moments bounds the mass above a score threshold. -/
theorem exponential_moment {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) {b : ℕ} (hb : 0 < b) (k : ℕ) :
    b ^ k * thresholdMass w s k ≤ ∏ i, ∑ a, w i a * b ^ s i a := by
  classical
  unfold thresholdMass mass
  rw [Finset.mul_sum, Fintype.prod_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only
  by_cases h : k ≤ ∑ i, s i (v i)
  · rw [if_pos h, mul_one, Nat.mul_comm (b ^ k)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h)
  · simp [h]

/-- The same fibers have total mass equal to the product of the local total weights. -/
theorem thresholdMass_le_total {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) : thresholdMass w s k ≤ ∏ i, ∑ a, w i a := by
  classical
  unfold thresholdMass mass
  rw [Fintype.prod_sum]
  apply Finset.sum_le_sum
  intro v _
  dsimp only
  split <;> simp

/-- Integer-valued Markov bound for the whole group of large primes. -/
theorem markov_rows {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) {b den num : ℕ} (hb : 0 < b) (hden : 0 < den)
    (Q : ℕ) (htotal : (∏ i, ∑ a, w i a) ≤ Q)
    (hmom : den * (∏ i, ∑ a, w i a * b ^ s i a) ≤ num * Q)
    (D k : ℕ) :
    D * thresholdMass w s k ≤ Q * min D ((num*D + den*b^k - 1)/(den*b^k)) := by
  let scale := den * b^k
  have hpos : 0 < scale := Nat.mul_pos hden (pow_pos hb k)
  rw [← Nat.mul_min_mul_left]
  apply le_min
  · rw [Nat.mul_comm Q]
    exact Nat.mul_le_mul_left _ ((thresholdMass_le_total w s k).trans htotal)
  · apply Nat.le_of_mul_le_mul_left (c := scale) _ hpos
    calc
      _ = D * (den * (b^k * thresholdMass w s k)) := by unfold scale; ring
      _ ≤ D * (den * (∏ i, ∑ a, w i a * b^s i a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (exponential_moment w s hb k))
      _ ≤ D * (num*Q) := Nat.mul_le_mul_left _ hmom
      _ = Q * (num*D) := by ring
      _ ≤ Q * (scale * ((num * D + scale - 1) / scale)) :=
        Nat.mul_le_mul_left _ (le_mul_round_up _ scale hpos)
      _ = _ := by unfold scale; ring

/-- Rows following an already bounded initial block propagate any rounded majorant. -/
theorem extend_tail {α : ℕ → Type*} [∀ i, Fintype (α i)]
    (q : ℕ → ℕ) (w s : ∀ i, α i → ℕ) (u : ℕ → ℕ → ℕ) (D b T n : ℕ)
    (hbase : ∀ k ≤ T, D * thresholdMass (fun i : Fin b => w i.val)
      (fun i => s i.val) k ≤ (∏ i : Fin b, q i.val) * u 0 k)
    (hrow : ∀ i < n, ∀ k ≤ T, (∑ a, w (b+i) a * u i (k - s (b+i) a))
      ≤ q (b+i) * u (i+1) k) (k : ℕ) (hk : k ≤ T) :
    D * thresholdMass (fun i : Fin (b+n) => w i.val) (fun i => s i.val) k ≤
      (∏ i : Fin (b+n), q i.val) * u n k := by
  induction n generalizing k with
  | zero => exact hbase k hk
  | succ n ih =>
    let Q := ∏ i : Fin (b+n), q i.val
    rw [Nat.add_succ b n, thresholdMass_snoc, Fin.prod_univ_castSucc, Finset.mul_sum]
    calc
      _ ≤ ∑ a : α (b+n), w (b+n) a * (Q * u n (k - s (b+n) a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (ih (fun j hj => hrow j (Nat.lt_succ_of_lt hj))
          _ ((Nat.sub_le _ _).trans hk))
      _ = Q * (∑ a : α (b+n), w (b+n) a * u n (k - s (b+n) a)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ac_rfl
      _ ≤ Q * (q (b+n) * u (n+1) k) := Nat.mul_le_mul_left _ (hrow n (Nat.lt_succ_self n) k hk)
      _ = _ := (Nat.mul_assoc ..).symm

end A302993UpperDP

namespace A302993UpperNumeric

open Finset A302993CRT A302993UpperDP

def combined (ps : Array ℕ) (sm : Array Row) : Array Row :=
  ps.map (fun p => ⟨p, []⟩) ++ sm

def coord (rs : Array Row) (i : ℕ) := Fin (rs[i]!.cap+1)
instance (rs : Array Row) (i : ℕ) : Fintype (coord rs i) := inferInstanceAs (Fintype (Fin _))
def weights (rs : Array Row) (i : ℕ) (e : coord rs i) := stateCount rs[i]!.p rs[i]!.cap e.val
def scores (rs : Array Row) (i : ℕ) (e : coord rs i) := rs[i]!.score e.val

theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    (∑ e : Fin n, f e.val) = ((List.range n).map f).sum := by
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

private theorem small_at (ps : Array ℕ) (sm : Array Row) {i : ℕ} (hi : i < sm.size) :
    (combined ps sm)[ps.size+i]! = sm[i]! := by
  have h : ps.size+i < (combined ps sm).size := by simpa [combined] using hi
  rw [getElem!_pos (combined ps sm) _ h, getElem!_pos sm _ hi]
  simp [combined, Array.getElem_append_right, Array.size_map]

private theorem big_at (ps : Array ℕ) (sm : Array Row) (i : Fin ps.size) :
    (combined ps sm)[i.val]! = ⟨ps[i.val], []⟩ := by
  have h : i.val < (combined ps sm).size := by simp [combined]; omega
  have hi : i.val < (ps.map (fun p => Row.mk p [])).size := by simp
  rw [getElem!_pos (combined ps sm) _ h]
  simp only [combined, Array.getElem_append_left hi, Array.getElem_map]

private def rowMoment (r : Row) (t : ℕ) : ℕ :=
  ∑ e : Fin (r.cap+1), stateCount r.p r.cap e.val * t ^ r.score e.val

private theorem moment_local (p t : ℕ) : rowMoment ⟨p, []⟩ t = p-1+t := by
  change (∑ e : Fin 2, stateCount p 1 e.val * t ^ (Row.mk p []).score e.val) = _
  simp [Fin.sum_univ_two, stateCount, Row.score]

private theorem prod_index_map (a : Array ℕ) (f : Fin a.size → ℕ) (g : ℕ → ℕ)
    (hf : ∀ i, f i = g a[i]) : (∏ i, f i) = (a.toList.map g).prod := by
  rw [← Fin.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]
    exact hf ⟨j, by simpa using h₁⟩

private theorem moment_prod (ps : Array ℕ) (sm : Array Row) (t : ℕ) :
    (∏ i : Fin ps.size, ∑ e, weights (combined ps sm) i.val e * t ^ scores (combined ps sm) i.val e) =
      (ps.toList.map (fun p => p-1+t)).prod := by
  apply prod_index_map ps
  intro i
  change rowMoment ((combined ps sm)[i.val]!) t = _
  rw [big_at]; exact moment_local _ _

private theorem large_period (ps : Array ℕ) (sm : Array Row) :
    (∏ i : Fin ps.size, ((combined ps sm)[i.val]!).q) = (ps.toList.map (·+0)).prod := by
  apply prod_index_map ps
  intro i
  rw [big_at]; simp [Row.q, Row.cap]

private theorem moment_four (ps : Array ℕ) (sm : Array Row) (hp : ∀ p ∈ ps.toList, 0 < p) :
    (∏ i : Fin ps.size, ∑ e, weights (combined ps sm) i.val e * 4 ^ scores (combined ps sm) i.val e) =
      (ps.toList.map (·+3)).prod := by
  rw [moment_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hmem
  have := hp p hmem
  omega

private theorem moment_one (ps : Array ℕ) (sm : Array Row) (hp : ∀ p ∈ ps.toList, 0 < p) :
    (∏ i : Fin ps.size, ∑ e, weights (combined ps sm) i.val e) = (ps.toList.map (·+0)).prod := by
  have h := moment_prod ps sm 1
  simp only [one_pow, mul_one] at h
  rw [h]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hmem
  have := hp p hmem
  omega

def nextNumerator (r : Row) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((List.range (r.cap+1)).map fun e => weight r.p r.cap e * u (k - r.score e)).sum

private def nextMass (r : Row) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ e : Fin (r.cap+1), weight r.p r.cap e.val * u (k - r.score e.val)

private theorem next_eq (r : Row) (u : ℕ → ℕ) (k : ℕ) : nextMass r u k = nextNumerator r u k :=
  sum_range_list _ (fun e => weight r.p r.cap e * u (k-r.score e))

theorem array_bound (ps : Array ℕ) (sm : Array Row) (u : ℕ → ℕ → ℕ) (D T : ℕ)
    (hp : ∀ p ∈ ps.toList, 0 < p)
    (hmom : 2 * (ps.toList.map (·+3)).prod ≤ 15 * (ps.toList.map (·+0)).prod)
    (hini : ∀ k ≤ T, min D ((15*D + 2*4^k-1)/(2*4^k)) ≤ u 0 k)
    (hsmall : ∀ i < sm.size, ∀ k ≤ T,
      nextNumerator sm[i]! (u i) k ≤ sm[i]!.q * u (i+1) k) (k : ℕ) (hk : k ≤ T) :
    D * thresholdMass (fun i : Fin (combined ps sm).size => weights (combined ps sm) i.val)
        (fun i => scores (combined ps sm) i.val) k ≤
      (∏ i : Fin (combined ps sm).size, (combined ps sm)[i.val]!.q) * u sm.size k := by
  have hr : (combined ps sm).size = ps.size + sm.size := by simp [combined]
  rw [hr]
  apply extend_tail (α := coord (combined ps sm)) (fun i => (combined ps sm)[i]!.q)
    (weights (combined ps sm)) (scores (combined ps sm)) u D ps.size T sm.size
  · intro l hl
    rw [large_period]
    have h := markov_rows (fun i : Fin ps.size => weights (combined ps sm) i.val)
      (fun i => scores (combined ps sm) i.val) (b := 4) (den := 2) (num := 15)
      (by decide) (by decide) _ (moment_one ps sm hp).le
      (by rw [moment_four ps sm hp]; exact hmom) D l
    exact h.trans (Nat.mul_le_mul_left _ (hini l hl))
  · intro i hi l hl
    change nextMass (combined ps sm)[ps.size+i]! (u i) l ≤ _
    rw [small_at ps sm hi, next_eq]
    exact hsmall i hi l hl
  · exact hk

end A302993UpperNumeric

namespace A302993UpperNumeric

open Finset A302993CRT

def rowAt (i : ℕ) : Row := rows[i]!
abbrev alphaAt := coord rows
abbrev wAt := weights rows
abbrev sAt := scores rows

private theorem prod_blocks (bs : Array (Array ℕ)) (c : ℕ) :
    (bs.toList.map fun ps => (ps.toList.map fun p => p+c).prod).prod =
      (bs.flatten.toList.map (fun p => p+c)).prod := by
  simp [List.map_flatten, List.prod_flatten, Function.comp_def]

private theorem largeProd_spec (c : ℕ) :
    largeProd c = (blocks.flatten.toList.map (fun p => p+c)).prod := prod_blocks blocks c

set_option maxRecDepth 25000 in
private theorem block_pos : blocks.toList.all (fun a => a.toList.all (fun p => decide (0 < p))) = true := by
  decide +kernel

private theorem pos_from_blocks (bs : Array (Array ℕ))
    (h : bs.toList.all (fun a => a.toList.all (fun p => decide (0 < p))) = true) :
    ∀ p ∈ bs.flatten.toList, 0 < p := by
  intro p hp
  rw [Array.toList_flatten] at hp
  obtain ⟨l, hl, hp⟩ := List.mem_flatten.mp hp
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h xs hxs) p hp)

theorem tail_checked (k : ℕ) (hk : k ≤ 177) :
    precision * thresholdMass (fun i : Fin rows.size => wAt i.val)
        (fun i => sAt i.val) k ≤ (∏ i : Fin rows.size, (rowAt i.val).q) * prob 51 k := by
  have hs : smallRows.size = 51 := by decide +kernel
  have h := array_bound blocks.flatten smallRows prob precision 177 (pos_from_blocks blocks block_pos)
    (by rw [← largeProd_spec 3, ← largeProd_spec 0]; exact moment_checked.le)
    (fun l hl => of_decide_eq_true (List.all_eq_true.mp initial_checked l
      (List.mem_range.mpr (Nat.lt_succ_of_le hl))))
    (fun i hi l hl => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp certifiedRows i (List.mem_range.mpr (hs ▸ hi))) l
      (List.mem_range.mpr (Nat.lt_succ_of_le hl)))) k hk
  rw [hs] at h
  exact h

end A302993UpperNumeric

open A302993UpperNumeric A302993Prime
namespace A302993Upper

def maskGood (p : ℕ) : Bool := decide (7 ≤ p) && primeBits.testBit p
def segment (lo len : ℕ) : List ℕ := (List.range' lo len).filter maskGood
theorem segment_join (s a b : ℕ) :
    segment s a ++ segment (s+a) b = segment s (a+b) := by
  unfold segment
  rw [← List.filter_append, List.range'_append_1]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_small : smallRows.toList.map Row.p = segment 0 257 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_0 : primes0.toList = segment 257 620 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_1 : primes1.toList = segment 877 690 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_2 : primes2.toList = segment 1567 742 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_3 : primes3.toList = segment 2309 758 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_4 : primes4.toList = segment 3067 786 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_5 : primes5.toList = segment 3853 810 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_6 : primes6.toList = segment 4663 840 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_7 : primes7.toList = segment 5503 820 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_8 : primes8.toList = segment 6323 870 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_9 : primes9.toList = segment 7193 888 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_10 : primes10.toList = segment 8081 852 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_11 : primes11.toList = segment 8933 854 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_12 : primes12.toList = segment 9787 900 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_13 : primes13.toList = segment 10687 946 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_14 : primes14.toList = segment 11633 884 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_15 : primes15.toList = segment 12517 900 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_16 : primes16.toList = segment 13417 984 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_17 : primes17.toList = segment 14401 870 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_18 : primes18.toList = segment 15271 870 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_19 : primes19.toList = segment 16141 996 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_20 : primes20.toList = segment 17137 924 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_21 : primes21.toList = segment 18061 1018 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_22 : primes22.toList = segment 19079 932 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_23 : primes23.toList = segment 20011 970 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_24 : primes24.toList = segment 20981 900 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_25 : primes25.toList = segment 21881 972 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_26 : primes26.toList = segment 22853 948 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_27 : primes27.toList = segment 23801 998 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_28 : primes28.toList = segment 24799 994 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_29 : primes29.toList = segment 25793 938 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_30 : primes30.toList = segment 26731 1042 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_31 : primes31.toList = segment 27773 930 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_32 : primes32.toList = segment 28703 1020 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_33 : primes33.toList = segment 29723 1058 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_34 : primes34.toList = segment 30781 970 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_35 : primes35.toList = segment 31751 968 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_36 : primes36.toList = segment 32719 928 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_37 : primes37.toList = segment 33647 1026 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_38 : primes38.toList = segment 34673 1080 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_39 : primes39.toList = segment 35753 986 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_40 : primes40.toList = segment 36739 952 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_41 : primes41.toList = segment 37691 1092 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_42 : primes42.toList = segment 38783 1016 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_43 : primes43.toList = segment 39799 1054 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_44 : primes44.toList = segment 40853 998 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_45 : primes45.toList = segment 41851 900 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_46 : primes46.toList = segment 42751 1138 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_47 : primes47.toList = segment 43889 990 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_48 : primes48.toList = segment 44879 1092 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_49 : primes49.toList = segment 45971 1086 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_50 : primes50.toList = segment 47057 1016 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_51 : primes51.toList = segment 48073 1036 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_52 : primes52.toList = segment 49109 892 := by decide +kernel

private theorem join_1_3 : (primes1.toList ++ primes2.toList) = segment 877 1432 := by
  rw [segment_1, segment_2]
  exact segment_join 877 690 742

private theorem join_0_3 : (primes0.toList ++ (primes1.toList ++ primes2.toList)) = segment 257 2052 := by
  rw [segment_0, join_1_3]
  exact segment_join 257 620 1432

private theorem join_4_6 : (primes4.toList ++ primes5.toList) = segment 3067 1596 := by
  rw [segment_4, segment_5]
  exact segment_join 3067 786 810

private theorem join_3_6 : (primes3.toList ++ (primes4.toList ++ primes5.toList)) = segment 2309 2354 := by
  rw [segment_3, join_4_6]
  exact segment_join 2309 758 1596

private theorem join_0_6 : ((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) = segment 257 4406 := by
  rw [join_0_3, join_3_6]
  exact segment_join 257 2052 2354

private theorem join_7_9 : (primes7.toList ++ primes8.toList) = segment 5503 1690 := by
  rw [segment_7, segment_8]
  exact segment_join 5503 820 870

private theorem join_6_9 : (primes6.toList ++ (primes7.toList ++ primes8.toList)) = segment 4663 2530 := by
  rw [segment_6, join_7_9]
  exact segment_join 4663 840 1690

private theorem join_9_11 : (primes9.toList ++ primes10.toList) = segment 7193 1740 := by
  rw [segment_9, segment_10]
  exact segment_join 7193 888 852

private theorem join_11_13 : (primes11.toList ++ primes12.toList) = segment 8933 1754 := by
  rw [segment_11, segment_12]
  exact segment_join 8933 854 900

private theorem join_9_13 : ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)) = segment 7193 3494 := by
  rw [join_9_11, join_11_13]
  exact segment_join 7193 1740 1754

private theorem join_6_13 : ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList))) = segment 4663 6024 := by
  rw [join_6_9, join_9_13]
  exact segment_join 4663 2530 3494

private theorem join_0_13 : (((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) ++ ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)))) = segment 257 10430 := by
  rw [join_0_6, join_6_13]
  exact segment_join 257 4406 6024

private theorem join_14_16 : (primes14.toList ++ primes15.toList) = segment 11633 1784 := by
  rw [segment_14, segment_15]
  exact segment_join 11633 884 900

private theorem join_13_16 : (primes13.toList ++ (primes14.toList ++ primes15.toList)) = segment 10687 2730 := by
  rw [segment_13, join_14_16]
  exact segment_join 10687 946 1784

private theorem join_17_19 : (primes17.toList ++ primes18.toList) = segment 14401 1740 := by
  rw [segment_17, segment_18]
  exact segment_join 14401 870 870

private theorem join_16_19 : (primes16.toList ++ (primes17.toList ++ primes18.toList)) = segment 13417 2724 := by
  rw [segment_16, join_17_19]
  exact segment_join 13417 984 1740

private theorem join_13_19 : ((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) = segment 10687 5454 := by
  rw [join_13_16, join_16_19]
  exact segment_join 10687 2730 2724

private theorem join_20_22 : (primes20.toList ++ primes21.toList) = segment 17137 1942 := by
  rw [segment_20, segment_21]
  exact segment_join 17137 924 1018

private theorem join_19_22 : (primes19.toList ++ (primes20.toList ++ primes21.toList)) = segment 16141 2938 := by
  rw [segment_19, join_20_22]
  exact segment_join 16141 996 1942

private theorem join_22_24 : (primes22.toList ++ primes23.toList) = segment 19079 1902 := by
  rw [segment_22, segment_23]
  exact segment_join 19079 932 970

private theorem join_24_26 : (primes24.toList ++ primes25.toList) = segment 20981 1872 := by
  rw [segment_24, segment_25]
  exact segment_join 20981 900 972

private theorem join_22_26 : ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList)) = segment 19079 3774 := by
  rw [join_22_24, join_24_26]
  exact segment_join 19079 1902 1872

private theorem join_19_26 : ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList))) = segment 16141 6712 := by
  rw [join_19_22, join_22_26]
  exact segment_join 16141 2938 3774

private theorem join_13_26 : (((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) ++ ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList)))) = segment 10687 12166 := by
  rw [join_13_19, join_19_26]
  exact segment_join 10687 5454 6712

private theorem join_0_26 : ((((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) ++ ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)))) ++ (((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) ++ ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList))))) = segment 257 22596 := by
  rw [join_0_13, join_13_26]
  exact segment_join 257 10430 12166

private theorem join_27_29 : (primes27.toList ++ primes28.toList) = segment 23801 1992 := by
  rw [segment_27, segment_28]
  exact segment_join 23801 998 994

private theorem join_26_29 : (primes26.toList ++ (primes27.toList ++ primes28.toList)) = segment 22853 2940 := by
  rw [segment_26, join_27_29]
  exact segment_join 22853 948 1992

private theorem join_30_32 : (primes30.toList ++ primes31.toList) = segment 26731 1972 := by
  rw [segment_30, segment_31]
  exact segment_join 26731 1042 930

private theorem join_29_32 : (primes29.toList ++ (primes30.toList ++ primes31.toList)) = segment 25793 2910 := by
  rw [segment_29, join_30_32]
  exact segment_join 25793 938 1972

private theorem join_26_32 : ((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) = segment 22853 5850 := by
  rw [join_26_29, join_29_32]
  exact segment_join 22853 2940 2910

private theorem join_33_35 : (primes33.toList ++ primes34.toList) = segment 29723 2028 := by
  rw [segment_33, segment_34]
  exact segment_join 29723 1058 970

private theorem join_32_35 : (primes32.toList ++ (primes33.toList ++ primes34.toList)) = segment 28703 3048 := by
  rw [segment_32, join_33_35]
  exact segment_join 28703 1020 2028

private theorem join_35_37 : (primes35.toList ++ primes36.toList) = segment 31751 1896 := by
  rw [segment_35, segment_36]
  exact segment_join 31751 968 928

private theorem join_37_39 : (primes37.toList ++ primes38.toList) = segment 33647 2106 := by
  rw [segment_37, segment_38]
  exact segment_join 33647 1026 1080

private theorem join_35_39 : ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)) = segment 31751 4002 := by
  rw [join_35_37, join_37_39]
  exact segment_join 31751 1896 2106

private theorem join_32_39 : ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList))) = segment 28703 7050 := by
  rw [join_32_35, join_35_39]
  exact segment_join 28703 3048 4002

private theorem join_26_39 : (((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) ++ ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)))) = segment 22853 12900 := by
  rw [join_26_32, join_32_39]
  exact segment_join 22853 5850 7050

private theorem join_40_42 : (primes40.toList ++ primes41.toList) = segment 36739 2044 := by
  rw [segment_40, segment_41]
  exact segment_join 36739 952 1092

private theorem join_39_42 : (primes39.toList ++ (primes40.toList ++ primes41.toList)) = segment 35753 3030 := by
  rw [segment_39, join_40_42]
  exact segment_join 35753 986 2044

private theorem join_42_44 : (primes42.toList ++ primes43.toList) = segment 38783 2070 := by
  rw [segment_42, segment_43]
  exact segment_join 38783 1016 1054

private theorem join_44_46 : (primes44.toList ++ primes45.toList) = segment 40853 1898 := by
  rw [segment_44, segment_45]
  exact segment_join 40853 998 900

private theorem join_42_46 : ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList)) = segment 38783 3968 := by
  rw [join_42_44, join_44_46]
  exact segment_join 38783 2070 1898

private theorem join_39_46 : ((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) = segment 35753 6998 := by
  rw [join_39_42, join_42_46]
  exact segment_join 35753 3030 3968

private theorem join_47_49 : (primes47.toList ++ primes48.toList) = segment 43889 2082 := by
  rw [segment_47, segment_48]
  exact segment_join 43889 990 1092

private theorem join_46_49 : (primes46.toList ++ (primes47.toList ++ primes48.toList)) = segment 42751 3220 := by
  rw [segment_46, join_47_49]
  exact segment_join 42751 1138 2082

private theorem join_49_51 : (primes49.toList ++ primes50.toList) = segment 45971 2102 := by
  rw [segment_49, segment_50]
  exact segment_join 45971 1086 1016

private theorem join_51_53 : (primes51.toList ++ primes52.toList) = segment 48073 1928 := by
  rw [segment_51, segment_52]
  exact segment_join 48073 1036 892

private theorem join_49_53 : ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList)) = segment 45971 4030 := by
  rw [join_49_51, join_51_53]
  exact segment_join 45971 2102 1928

private theorem join_46_53 : ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList))) = segment 42751 7250 := by
  rw [join_46_49, join_49_53]
  exact segment_join 42751 3220 4030

private theorem join_39_53 : (((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) ++ ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList)))) = segment 35753 14248 := by
  rw [join_39_46, join_46_53]
  exact segment_join 35753 6998 7250

private theorem join_26_53 : ((((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) ++ ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)))) ++ (((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) ++ ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList))))) = segment 22853 27148 := by
  rw [join_26_39, join_39_53]
  exact segment_join 22853 12900 14248

private theorem join_0_53 : (((((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) ++ ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)))) ++ (((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) ++ ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList))))) ++ ((((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) ++ ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)))) ++ (((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) ++ ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList)))))) = segment 257 49744 := by
  rw [join_0_26, join_26_53]
  exact segment_join 257 22596 27148

set_option maxRecDepth 12000 in
private theorem blocks_eq : blocks.toList = [primes0, primes1, primes2, primes3, primes4, primes5, primes6, primes7, primes8, primes9, primes10, primes11, primes12, primes13, primes14, primes15, primes16, primes17, primes18, primes19, primes20, primes21, primes22, primes23, primes24, primes25, primes26, primes27, primes28, primes29, primes30, primes31, primes32, primes33, primes34, primes35, primes36, primes37, primes38, primes39, primes40, primes41, primes42, primes43, primes44, primes45, primes46, primes47, primes48, primes49, primes50, primes51, primes52] := by rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem big_prime_keys : blocks.flatten.toList = segment 257 49744 := by
  rw [← join_0_53, Array.toList_flatten, blocks_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

end A302993Upper

namespace A302993Upper

open A302993UpperNumeric
open A302993Prime

def keys : List ℕ := rows.toList.map Row.p

private theorem keys_eq : keys = segment 257 49744 ++ segment 0 257 := by
  unfold keys rows bigRows
  simp only [Array.toList_append, Array.toList_map, List.map_append, List.map_map,
    Function.comp_def, List.map_id_fun', id_eq, big_prime_keys, segment_small]

private theorem all_eq : segment 0 257 ++ segment 257 49744 =
    (List.range 50001).filter maskGood := by
  rw [List.range_eq_range']
  exact segment_join 0 257 49744

theorem keys_nodup : keys.Nodup := by
  rw [keys_eq]
  apply List.perm_append_comm.nodup
  rw [all_eq]
  exact List.nodup_range.filter _

theorem mem_keys {p : ℕ} : p ∈ keys ↔ 7 ≤ p ∧ p ≤ 50000 ∧ p.Prime := by
  rw [keys_eq, List.perm_append_comm.mem_iff, all_eq]
  simp only [List.mem_filter, List.mem_range, maskGood, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hlo, hb⟩
    exact ⟨hlo, by omega, (primeBits_spec p (by omega)).mp hb⟩
  · rintro ⟨hlo,h,hp⟩
    exact ⟨by omega, hlo, (primeBits_spec p h).mpr hp⟩

theorem large_mem_lower {p : ℕ} (h : p ∈ blocks.flatten.toList) : 257 ≤ p := by
  rw [big_prime_keys] at h
  have h' := List.mem_range'.mp (List.mem_filter.mp h).1
  obtain ⟨i,_,he⟩ := h'
  omega


end A302993Upper

namespace A302993RowIndex

open A302993UpperNumeric

def keyList (xs : Array Row) := xs.toList.map Row.p

def entry (xs : Array Row) (i : Fin xs.size) : Row := xs[i.val]!

def hp : Fin 3 → ℕ := ![2,3,5]
def hc : Fin 3 → ℕ := ![9,7,5]
def idxPrime (xs : Array Row) : Fin 3 ⊕ Fin xs.size → ℕ :=
  Sum.elim hp (fun i => (entry xs i).p)
def idxCap (xs : Array Row) : Fin 3 ⊕ Fin xs.size → ℕ :=
  Sum.elim hc (fun i => (entry xs i).cap)

theorem entry_mem (xs : Array Row) (i : Fin xs.size) : entry xs i ∈ xs.toList := by
  rw [entry,getElem!_pos xs i.val i.isLt]
  exact Array.getElem_mem_toList i.isLt

private theorem get_key (xs : Array Row) (i : Fin xs.size) :
    (keyList xs).get ⟨i.val, by simpa only [keyList,List.length_map,Array.length_toList] using i.isLt⟩ =
      (entry xs i).p := by
  simp [keyList,entry,i.isLt]

theorem p_mem (xs : Array Row) (i : Fin xs.size) : (entry xs i).p ∈ keyList xs :=
  List.mem_map.mpr ⟨_, entry_mem xs i, rfl⟩

theorem p_injective {xs : Array Row} (hxs : (keyList xs).Nodup) :
    Function.Injective (fun i : Fin xs.size => (entry xs i).p) := by
  intro i j h
  change (entry xs i).p = (entry xs j).p at h
  rw [← get_key xs i, ← get_key xs j] at h
  exact Fin.ext (congrArg (fun u : Fin (keyList xs).length => u.val) (hxs.injective_get h))

theorem p_covers {xs : Array Row} {p : ℕ} (h : p ∈ keyList xs) :
    ∃ i : Fin xs.size, (entry xs i).p = p := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  let i : Fin xs.size := ⟨j.val,by simpa only [keyList,List.length_map,Array.length_toList] using j.isLt⟩
  refine ⟨i, ?_⟩
  rw [← get_key xs i]
  exact hj

theorem prime_valid {xs : Array Row}
    (hs : ∀ p ∈ keyList xs, p.Prime) (i : Fin 3 ⊕ Fin xs.size) : (idxPrime xs i).Prime := by
  rcases i with i | i
  · change (hp i).Prime
    fin_cases i <;> decide
  · exact hs _ (p_mem xs i)

theorem cap_pos (xs : Array Row) (i : Fin 3 ⊕ Fin xs.size) : 0 < idxCap xs i := by
  rcases i with i | i
  · change 0 < hc i
    fin_cases i <;> decide
  · exact Nat.succ_pos _

theorem prime_inj {xs : Array Row} (hs : (keyList xs).Nodup)
    (h7 : ∀ p ∈ keyList xs, 7 ≤ p) : Function.Injective (idxPrime xs) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · have hh : Function.Injective hp := by decide
    exact congrArg Sum.inl (hh h)
  · have h' := h7 _ (p_mem xs b)
    change hp a = (entry xs b).p at h
    fin_cases a <;> simp [hp] at h <;> omega
  · have h' := h7 _ (p_mem xs a)
    change (entry xs a).p = hp b at h
    fin_cases b <;> simp [hp] at h <;> omega
  · exact congrArg Sum.inr (p_injective hs h)

theorem prime_cover {xs : Array Row} (hs : ∀ p, 7 ≤ p → p ≤ 50000 → p.Prime → p ∈ keyList xs)
    {p : ℕ} (hpr : p.Prime) (hb : p ≤ 50000) : ∃ i, idxPrime xs i = p := by
  by_cases h : 7 ≤ p
  · obtain ⟨i,hi⟩ := p_covers (hs p h hb hpr)
    exact ⟨.inr i,hi⟩
  · have ht : p < 7 := by omega
    interval_cases p <;> first | exact ⟨.inl 0,rfl⟩ | exact ⟨.inl 1,rfl⟩ | exact ⟨.inl 2,rfl⟩ |
      norm_num at hpr

end A302993RowIndex

namespace A302993Upper

open A302993UpperNumeric A302993RowIndex

abbrev TailIndex := Fin rows.size
abbrev tailRow := entry rows
abbrev headP := hp
abbrev headC := hc
abbrev prime := idxPrime rows
abbrev cap := idxCap rows

theorem tailRow_mem (i : TailIndex) : tailRow i ∈ rows.toList := entry_mem rows i

theorem tailPrime_mem (i : TailIndex) : (tailRow i).p ∈ keys := p_mem rows i

theorem tailPrime_injective : Function.Injective (fun i : TailIndex => (tailRow i).p) :=
  p_injective (xs := rows) keys_nodup

theorem primes_are_prime (i : Fin 3 ⊕ TailIndex) : (prime i).Prime :=
  prime_valid (xs := rows) (fun _ h => (mem_keys.mp h).2.2) i

theorem caps_pos (i : Fin 3 ⊕ TailIndex) : 0 < cap i := cap_pos rows i

theorem prime_injective : Function.Injective prime :=
  prime_inj (xs := rows) keys_nodup (fun _ h => (mem_keys.mp h).1)

theorem prime_covers {p : ℕ} (hp : p.Prime) (hb : p ≤ 50000) : ∃ i, prime i = p :=
  prime_cover (xs := rows) (fun _ h₁ h₂ h₃ => mem_keys.mpr ⟨h₁,h₂,h₃⟩) hp hb

end A302993Upper

namespace A302993Upper

open A302993UpperNumeric

def fnum (p e : ℕ) : ℕ := if e = 0 then 1 else p^e+1
def fden (p e : ℕ) : ℕ := if e = 0 then 1 else p^e

theorem den_pos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < fden p e := by
  unfold fden
  split
  · exact Nat.one_pos
  · exact pow_pos hp _

theorem factor_eq {p : ℕ} (hp : 0 < p) (e : ℕ) :
    factor p e = (fnum p e : ℝ) / (fden p e : ℝ) := by
  by_cases he : e = 0
  · simp [factor, fnum, fden, he]
  · have hq : (p : ℝ)^e ≠ 0 := (pow_pos (by exact_mod_cast hp) _).ne'
    simp only [factor, fnum, fden, if_neg he, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_div,
      div_self hq]

def checkRow (r : Row) : Bool := (List.range (r.cap + 1)).all fun e =>
  decide (0 < r.p ∧ fnum r.p e * 256 ^ r.score e ≤ fden r.p e * 257 ^ r.score e)

private theorem big_checked {p : ℕ} (hp : 257 ≤ p) : checkRow ⟨p, []⟩ = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he' : e < 2 := List.mem_range.mp he
  apply decide_eq_true
  constructor
  · change 0 < p
    omega
  · interval_cases e <;> simp [Row.score, fnum, fden]
    omega

private theorem small_checked : smallRows.toList.all checkRow = true := by decide +kernel

theorem rows_upper : rows.toList.all checkRow = true := by
  apply List.all_eq_true.mpr
  intro r hr
  simp only [rows, Array.toList_append, List.mem_append] at hr
  rcases hr with hb | hs
  · simp only [bigRows, Array.toList_map, List.mem_map] at hb
    obtain ⟨p,hp,rfl⟩ := hb
    exact big_checked (large_mem_lower hp)
  · exact List.all_eq_true.mp small_checked r hs

theorem row_upper {r : Row} (hr : r ∈ rows.toList) {e : ℕ} (he : e ≤ r.cap) :
    factor r.p e ≤ (257/256 : ℝ) ^ r.score e := by
  have h1 : checkRow r = true := List.all_eq_true.mp rows_upper _ hr
  obtain ⟨hp, h⟩ := of_decide_eq_true (List.all_eq_true.mp h1 e (List.mem_range.mpr (by omega)))
  have hd : (0 : ℝ) < fden r.p e := by exact_mod_cast den_pos hp e
  rw [factor_eq hp, div_pow, div_le_div_iff₀ hd (by positivity)]
  calc
    _ ≤ (fden r.p e : ℝ) * 257 ^ r.score e := by exact_mod_cast h
    _ = _ := mul_comm _ _

private def checkHead (a b c : ℕ) : Bool :=
  let k := threshold a b c
  k == 0 || decide
    (100 * (fnum 2 a * fnum 3 b * fnum 5 c) * 257^(k-1) ≤
     199 * (fden 2 a * fden 3 b * fden 5 c) * 256^(k-1))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1400000 in
private theorem all_heads :
    ∀ a : Fin 10, ∀ b : Fin 8, ∀ c : Fin 6, checkHead a b c = true := by decide +kernel

private theorem head_algebra (a b c k : ℕ)
    (hn : 100 * (fnum 2 a * fnum 3 b * fnum 5 c) * 257^k ≤
        199 * (fden 2 a * fden 3 b * fden 5 c) * 256^k) :
    (factor 2 a * factor 3 b * factor 5 c) * (257/256 : ℝ) ^ k ≤ 199/100 := by
  have hda : (0:ℝ) < fden 2 a := by exact_mod_cast den_pos (by decide : 0 < 2) a
  have hdb : (0:ℝ) < fden 3 b := by exact_mod_cast den_pos (by decide : 0 < 3) b
  have hdc : (0:ℝ) < fden 5 c := by exact_mod_cast den_pos (by decide : 0 < 5) c
  rw [factor_eq (by decide : 0 < 2), factor_eq (by decide : 0 < 3), factor_eq (by decide : 0 < 5),
    div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = 100 * ((fnum 2 a:ℝ) * fnum 3 b * fnum 5 c) * 257^k := by ring
    _ ≤ 199 * ((fden 2 a:ℝ) * fden 3 b * fden 5 c) * 256^k := by exact_mod_cast hn
    _ = _ := by ring

theorem head_upper (a : Fin 10) (b : Fin 8) (c : Fin 6) (h : 0 < threshold a b c) :
    (factor 2 a * factor 3 b * factor 5 c) * (257/256 : ℝ) ^ (threshold a b c-1) ≤ 199/100 := by
  have ha := all_heads a b c
  simp only [checkHead, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  exact head_algebra _ _ _ _ (ha.resolve_left h.ne')

end A302993Upper

namespace A302993Upper

open Finset Filter A302993CRT A302993UpperNumeric A302993RowIndex

def headVal (m : ℕ) (i : Fin 3) : ℕ := (cappedVal (headP i) (headC i) m).val
def needAt (m : ℕ) : ℕ := threshold (headVal m 0) (headVal m 1) (headVal m 2)

def blockTailVal (xs : Array Row) (m : ℕ) (i : Fin xs.size) : ℕ :=
  (cappedVal (entry xs i).p (entry xs i).cap m).val

def blockScore (xs : Array Row) (m : ℕ) (i : Fin xs.size) : ℕ :=
  (entry xs i).score (blockTailVal xs m i)

def blockAccepts (xs : Array Row) (m : ℕ) : Prop := needAt m ≤ ∑ i, blockScore xs m i
instance (xs : Array Row) (m : ℕ) : Decidable (blockAccepts xs m) :=
  inferInstanceAs (Decidable (_ ≤ _))

def blockPeriod (xs : Array Row) : ℕ := ∏ i, idxPrime xs i ^ idxCap xs i

abbrev tailVal := blockTailVal rows
abbrev scoreAt := blockScore rows
abbrev accepts := blockAccepts rows
abbrev period := blockPeriod rows

private theorem block_accepts_of_product (xs : Array Row)
    (hprime : Function.Injective (idxPrime xs))
    (htail : Function.Injective (fun i : Fin xs.size => (entry xs i).p))
    (hcover : ∀ p : ℕ, p.Prime → p ≤ 50000 → ∃ i, idxPrime xs i = p)
    (hbound : ∀ (i : Fin xs.size) (e : ℕ), e ≤ (entry xs i).cap →
      factor (entry xs i).p e ≤ (257/256 : ℝ)^((entry xs i).score e))
    (m : ℕ) (hm : 0 < m)
    (h : (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
       (1 + 1 / (p : ℝ)^m.factorization p)) : blockAccepts xs m := by
  classical
  let hp : Finset ℕ := univ.image headP
  let tp : Fin xs.size → ℕ := fun i => (entry xs i).p
  let ts : Finset ℕ := univ.image tp
  let C : ℕ → ℕ := Function.extend (idxPrime xs) (idxCap xs) (fun _ => 1)
  let S : ℕ → ℕ := Function.extend tp (blockScore xs m) (fun _ => 0)
  have cin (i) : C (idxPrime xs i) = idxCap xs i := hprime.extend_apply _ _ _
  have ch (i) : C (headP i) = headC i := cin (.inl i)
  have ct (i) : C (tp i) = (entry xs i).cap := cin (.inr i)
  have st (i) : S (tp i) = blockScore xs m i := htail.extend_apply _ _ _
  have hhi : Function.Injective headP := by decide
  have hti : Function.Injective tp := htail
  have disc : Disjoint hp ts := by
    rw [Finset.disjoint_left]
    intro p hh ht
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    obtain ⟨j,_,hj⟩ := mem_image.mp ht
    have ha : idxPrime xs (.inl i) = idxPrime xs (.inr j) := hi.trans hj.symm
    have := hprime ha
    contradiction
  have hs := scores_reach_threshold (base:=257/256) (threshold:=needAt m) hp ts disc C S hm
    (by norm_num) (bound:=50000)
  have hCap : ∀ p ∈ hp ∪ ts, 0 < C p := by
    intro p hp'
    rcases mem_union.mp hp' with hh | ht
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      rw [ch]; exact cap_pos xs (.inl i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      rw [ct]; exact cap_pos xs (.inr i)
  have covers : ∀ p, p.Prime → p ≤ 50000 → p ∈ hp ∪ ts := by
    intro p pp hb
    obtain ⟨i,hi⟩ := hcover p pp hb
    rcases i with i | i
    · exact mem_union_left ts (mem_image.mpr ⟨i,mem_univ i,hi⟩)
    · exact mem_union_right hp (mem_image.mpr ⟨i,mem_univ i,hi⟩)
  have hrow : ∀ p ∈ ts, factor p (cappedVal p (C p) m).val ≤ (257/256 : ℝ)^S p := by
    intro p hmem
    obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
    rw [ct, st]
    exact hbound i _ (Nat.le_of_lt_succ (cappedVal _ _ _).isLt)
  have hhead : 0 < needAt m →
       (∏ p ∈ hp, factor p (cappedVal p (C p) m).val) * (257/256 : ℝ)^(needAt m-1) ≤ 199/100 := by
    intro hh
    dsimp only [hp]
    rw [prod_image hhi.injOn]
    rw [Fin.prod_univ_three, ch 0, ch 1, ch 2]
    exact head_upper (cappedVal 2 9 m) (cappedVal 3 7 m) (cappedVal 5 5 m) hh
  have hfinal := hs hCap covers hrow hhead h
  dsimp only [ts] at hfinal
  rw [sum_image hti.injOn] at hfinal
  simpa only [blockAccepts,st] using hfinal

theorem accepts_of_product (m : ℕ) (hm : 0 < m)
    (h : (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
       (1 + 1 / (p : ℝ)^m.factorization p)) : accepts m :=
  block_accepts_of_product rows prime_injective tailPrime_injective (fun _ => prime_covers)
    (fun i _ => row_upper (tailRow_mem i)) m hm h

private theorem block_mod (xs : Array Row) (hp : ∀ i, (idxPrime xs i).Prime) (m : ℕ) :
    blockAccepts xs (m % blockPeriod xs) ↔ blockAccepts xs m :=
  good_mod_iff (idxPrime xs) (idxCap xs) hp
    (fun e => threshold (e (.inl 0)).val (e (.inl 1)).val (e (.inl 2)).val ≤
      ∑ i : Fin xs.size, (entry xs i).score (e (.inr i)).val) m

theorem accepts_mod (m : ℕ) : accepts (m % period) ↔ accepts m :=
  block_mod rows primes_are_prime m

theorem period_pos : 0 < period :=
  Finset.prod_pos (fun i _ => pow_pos (primes_are_prime i).pos _)

theorem h4_of_residue_count
    (hr : (((range period).filter accepts).card : ℝ) / period < 0.072) :
    OMA.R_oeis_a302993_R1.H4 := by
  classical
  exact eventually_pow_upper
    (fun m : ℕ => 0 < m ∧ (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
      (1 + 1 / (p : ℝ)^m.factorization p)) accepts
    (fun m h => (accepts_mod m).mpr (accepts_of_product m h.1 h.2)) period_pos hr

end A302993Upper

namespace A302993Upper

open Finset A302993CRT A302993UpperDP A302993UpperNumeric A302993RowIndex

abbrev HE := (i : Fin 3) → Fin (headC i + 1)
def need (v : HE) : ℕ := threshold (v 0).val (v 1).val (v 2).val
def wh (i : Fin 3) (e : Fin (headC i + 1)) := stateCount (headP i) (headC i) e.val
def blockTailPeriod (xs : Array Row) := ∏ i : Fin xs.size, (entry xs i).q

theorem need_le (v : HE) : need v ≤ 177 := by
  have h : ∀ a : Fin 10, ∀ b : Fin 8, ∀ c : Fin 6, threshold a b c ≤ 177 := by decide +kernel
  exact h (v 0) (v 1) (v 2)

private def tri : HE ≃ Fin 10 × (Fin 8 × Fin 6) where
  toFun v := (v 0, v 1, v 2)
  invFun t := Fin.cases t.1 (Fin.cases t.2.1 (Fin.cases t.2.2 (fun i => Fin.elim0 i)))
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a,b,c⟩; rfl

set_option maxRecDepth 4096 in
theorem head_total :
    mass wh (fun v => prob 51 (need v)) = headTotal := by
  unfold mass
  rw [← tri.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_three]
  unfold headTotal
  simp_rw [← sum_range_list, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  change stateCount 2 9 a.val * stateCount 3 7 b.val * stateCount 5 5 c.val *
      prob 51 (threshold a.val b.val c.val) =
    weight 2 9 a.val * (weight 3 7 b.val * (weight 5 5 c.val * prob 51 (threshold a.val b.val c.val)))
  simp only [stateCount, weight, Nat.mul_assoc]

private theorem scaled_fraction_bound {D C T H B P : ℕ}
    (hs : D * C ≤ T * H) (hsmall : 125 * H < 9 * D * B)
    (ht : 0 < T) (hb : 0 < B) (hp : P = B * T) : (C : ℝ) / P < 0.072 := by
  have hP : 0 < P := hp ▸ Nat.mul_pos hb ht
  have hn : 125 * C < 9 * P := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc
      D * (125 * C) = 125 * (D * C) := by ac_rfl
      _ ≤ 125 * (T * H) := Nat.mul_le_mul_left _ hs
      _ = T * (125 * H) := by ac_rfl
      _ < T * (9 * D * B) := Nat.mul_lt_mul_of_pos_left hsmall ht
      _ = D * (9 * P) := by rw [hp]; ac_rfl
  apply (div_lt_iff₀ (by exact_mod_cast hP)).mpr
  have hr : 125 * (C : ℝ) < 9 * (P : ℝ) := by exact_mod_cast hn
  linarith

private theorem block_count_bound (xs : Array Row)
    (hp : ∀ i, (idxPrime xs i).Prime) (hi : Function.Injective (idxPrime xs))
    (ht : ∀ k, k ≤ 177 →
      precision * thresholdMass (fun i : Fin xs.size => weights xs i.val)
        (fun i => scores xs i.val) k ≤ blockTailPeriod xs * prob 51 k) :
    (((range (blockPeriod xs)).filter (blockAccepts xs)).card : ℝ) / blockPeriod xs < 0.072 := by
  let C := ((range (blockPeriod xs)).filter (blockAccepts xs)).card
  have hcard : C = mass wh (fun v => thresholdMass (fun i : Fin xs.size => weights xs i.val)
      (fun i => scores xs i.val) (need v)) := by
    exact card_threshold_range (idxPrime xs) (idxCap xs) hp hi need
      (fun i e => (entry xs i).score e.val)
  have hscaled : precision * C ≤ blockTailPeriod xs * headTotal := by
    rw [hcard, ← head_total]
    apply scale_mass_le
    exact fun v => ht (need v) (need_le v)
  have hpos : 0 < blockTailPeriod xs := by
    apply Finset.prod_pos
    intro i _
    exact pow_pos (hp (.inr i)).pos _
  have hperiod : blockPeriod xs = (2^9 * 3^7 * 5^5) * blockTailPeriod xs := by
    unfold blockPeriod
    rw [Fintype.prod_sum_type, Fin.prod_univ_three]
    rfl
  exact scaled_fraction_bound hscaled head_checked hpos (by decide) hperiod

theorem count_bound : (((range period).filter accepts).card : ℝ) / period < 0.072 :=
  block_count_bound rows primes_are_prime prime_injective tail_checked

end A302993Upper

theorem OMA.solution : OMA.R_oeis_a302993_R1.H4 :=
  A302993Upper.h4_of_residue_count A302993Upper.count_bound
