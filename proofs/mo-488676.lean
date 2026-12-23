import OMAStatements.S_mo_488676

/-!
# Constant multiplicity for subset sums

The proof of MO 488676 by FelixGraeber (PR 97838) gives multiplicity two.
We adapt its finite counting lemmas to arbitrary positive multiplicity.
The key step in this extension is to study the least period after one deletion.
Two terms with the same 2-adic valuation force either deletion to halve the
multiplicity, with no extra delay once we are past zero and the original threshold.
-/

namespace OMA.MO488676
open Finset OMA.S_mo_488676
noncomputable section
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L20-L21 (via LTS Wiki)
def witnesses (A : Set ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (((Finset.range (n+1)).filter (· ∈ A)).powerset).filter (fun T => ∑ x ∈ T, x = n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L22-L31 (via LTS Wiki)
@[simp] theorem mem_witnesses {A : Set ℕ} {n : ℕ} {T : Finset ℕ} :
    T ∈ witnesses A n ↔ (↑T : Set ℕ) ⊆ A ∧ ∑ x ∈ T, x = n := by
  simp only [witnesses, mem_filter, mem_powerset, and_congr_left_iff]
  intro hn
  constructor
  · intro h x hx
    exact (mem_filter.mp (h hx)).2
  · intro h x hx
    have hl : x ≤ ∑ z ∈ T, z := Finset.single_le_sum (fun i _ => Nat.zero_le i) hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h hx⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L33-L44 (via LTS Wiki)
theorem R_eq (A : Set ℕ) (n : ℕ) (hn : 0 < n) : R A n = (witnesses A n).card := by
  rw [R, ← Set.ncard_coe_finset]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, mem_coe, mem_witnesses]
  constructor
  · rintro ⟨h,_,hs⟩
    exact ⟨h,hs⟩
  · rintro ⟨h,hs⟩
    refine ⟨h,?_,hs⟩
    by_contra! hempty
    simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L46-L88 (via LTS Wiki)
theorem remove_rec {A : Set ℕ} {a : ℕ} (ha : a ∈ A) (n : ℕ) :
    (witnesses A (n + a)).card =
      (witnesses (A \ {a}) (n+a)).card + (witnesses (A \ {a}) n).card := by
  let W := witnesses A (n+a)
  let B := A \ {a}
  have hp : W.filter (a ∈ ·) = (witnesses B n).image (insert a) := by
    ext T
    constructor
    · intro ht
      obtain ⟨ht, hat⟩ := mem_filter.mp ht
      obtain ⟨hsub,hsum⟩ := mem_witnesses.mp ht
      apply mem_image.mpr
      refine ⟨T.erase a, mem_witnesses.mpr ⟨?_,?_⟩, insert_erase hat⟩
      · intro i hi
        exact ⟨hsub (mem_erase.mp hi).2, (mem_erase.mp hi).1⟩
      · have := sum_erase_add T (fun x => x) hat
        omega
    · intro ht
      obtain ⟨U, hu, rfl⟩ := mem_image.mp ht
      obtain ⟨hs,he⟩ := mem_witnesses.mp hu
      have haU : a ∉ U := fun h => (hs h).2 rfl
      refine mem_filter.mpr ⟨mem_witnesses.mpr ⟨?_,?_⟩, mem_insert_self ..⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact ha
        · exact (hs h).1
      · simp [sum_insert haU, he, Nat.add_comm]
  have hn : W.filter (a ∉ ·) = witnesses B (n+a) := by
    ext T
    simp only [mem_filter, W, mem_witnesses]
    constructor
    · rintro ⟨⟨hs,he⟩, hn⟩
      exact ⟨fun i hi => ⟨hs hi, fun (h : i = a) => hn (h ▸ hi)⟩, he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨fun _ hi => (hs hi).1, he⟩, fun h => (hs h).2 rfl⟩
  have hinj : Set.InjOn (fun T : Finset ℕ => insert a T) (witnesses B n : Set (Finset ℕ)) := by
    intro T hT U hU he
    have ht : a ∉ T := fun h => ((mem_witnesses.mp hT).1 h).2 rfl
    have hu : a ∉ U := fun h => ((mem_witnesses.mp hU).1 h).2 rfl
    simpa [Finset.erase_insert ht, Finset.erase_insert hu] using congrArg (Finset.erase · a) he
  have hcard := Finset.card_filter_add_card_filter_not (s := W) (p := fun T => a ∈ T)
  rw [hp, hn, Finset.card_image_of_injOn hinj] at hcard
  exact hcard.symm.trans (Nat.add_comm ..)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L161-L205 (via LTS Wiki)
theorem repeated (A : Set ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (M : ℕ) (hM : 0 < M) (hm : 1 < R A M) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a.factorization 2 = b.factorization 2 := by
  classical
  by_contra! hu
  have har : 1 < (witnesses A M).card := by rwa [← R_eq _ _ hM]
  obtain ⟨T,U,hT,hU,hTU⟩ := Finset.one_lt_card_iff.mp har
  obtain ⟨hsT,hvT⟩ := mem_witnesses.mp hT
  obtain ⟨hsU,hvU⟩ := mem_witnesses.mp hU
  let P := T \ U
  let Q := U \ T
  have hpq : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hq).1
  have hpqsum : ∑ x ∈ P, x = ∑ x ∈ Q, x := by
    exact sum_sdiff_eq_sum_sdiff_iff.mpr (hvT.trans hvU.symm)
  have hnon : (P ∪ Q).Nonempty := by
    by_contra! he
    apply hTU
    ext x
    have hh : x ∉ P ∪ Q := by simp [he]
    simp only [P,Q,mem_union,mem_sdiff,not_or] at hh
    tauto
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (P ∪ Q) (fun x => x.factorization 2) hnon
  have hSA : ∀ x ∈ P ∪ Q, x ∈ A := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hsT (mem_sdiff.mp h).1
    · exact hsU (mem_sdiff.mp h).1
  let d := 2^(a.factorization 2 + 1)
  have hd (y : ℕ) (hy : y ∈ P ∪ Q) (hne : y ≠ a) : d ∣ y := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (hpos _ (hSA _ hy)).ne').mpr
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin _ hy) (hu _ (hSA _ ha) _ (hSA _ hy) hne.symm))
  apply Nat.pow_succ_factorization_not_dvd (hpos _ (hSA _ ha)).ne' Nat.prime_two
  have eliminate (V W : Finset ℕ) (hv : a ∈ V) (hw : a ∉ W)
      (vsub : V ⊆ P ∪ Q) (wsub : W ⊆ P ∪ Q) (he : ∑ x ∈ V, x = ∑ x ∈ W, x) : d ∣ a := by
    have dv : d ∣ ∑ x ∈ V.erase a, x :=
      Finset.dvd_sum fun y hy => hd _ (vsub (mem_erase.mp hy).2) (mem_erase.mp hy).1
    have dw : d ∣ ∑ x ∈ W, x := Finset.dvd_sum fun y hy => hd _ (wsub hy) (fun h => hw (h ▸ hy))
    rw [← he, ← sum_erase_add V (fun x => x) hv] at dw
    exact (Nat.dvd_add_right dv).mp dw
  rcases mem_union.mp ha with h|h
  · exact eliminate P Q h (Finset.disjoint_left.mp hpq h) Finset.subset_union_left Finset.subset_union_right hpqsum
  · exact eliminate Q P h (Finset.disjoint_right.mp hpq h) Finset.subset_union_right Finset.subset_union_left hpqsum.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L207-L227 (via LTS Wiki)
private theorem two_part_add {a b t : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : a.factorization 2 = b.factorization 2) (ht : 2^t ∣ 2*a) :
    2^t ∣ a+b := by
  let v := a.factorization 2
  have htv : t ≤ v+1 := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) ha)).mp ht
    simpa [v, Nat.factorization_mul (by decide : 2 ≠ 0) ha, Nat.prime_two.factorization, add_comm] using h
  have hw (u : ℕ) (hu : u ≠ 0) (he : u.factorization 2 = v) : ∃ s : ℕ, u = 2^v*(2*s+1) := by
    have hd : 2^v ∣ u := (Nat.prime_two.pow_dvd_iff_le_factorization hu).mpr he.ge
    obtain ⟨c,hc⟩ := hd
    have hodd : ¬ 2 ∣ c := by
      intro hd
      obtain ⟨w,hw⟩ := hd
      apply Nat.pow_succ_factorization_not_dvd hu Nat.prime_two
      rw [he, pow_succ]
      exact ⟨w, by simpa [hw,mul_assoc] using hc⟩
    exact ⟨c/2, by convert hc using 2; omega⟩
  obtain ⟨u,hu⟩ := hw a ha rfl
  obtain ⟨w,hw⟩ := hw b hb hv.symm
  apply (pow_dvd_pow 2 htv).trans
  exact ⟨u+w+1, by rw [hu,hw,pow_succ]; ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L314-L314 (via LTS Wiki)
private def weight (E : Finset ℕ) : ℕ := ∑ e ∈ E, e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L319-L342 (via LTS Wiki)
private theorem expand (E : Finset ℕ) (B : Set ℕ) (hd : ∀ a ∈ E, a ∉ B) (n : ℕ) :
    (witnesses (B ∪ E) (n + weight E)).card =
      ∑ U ∈ E.powerset, (witnesses B (n + weight U)).card := by
  induction E using Finset.induction_on generalizing n with
  | empty => simp [weight]
  | @insert a E ha ih =>
    have haB : a ∉ B := hd a (by simp)
    have hE : ∀ e ∈ E, e ∉ B := fun e he => hd e (mem_insert_of_mem he)
    have hdiff : ((B ∪ (↑(insert a E) : Set ℕ)) \ {a}) = B ∪ E := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, mem_coe, mem_insert]
      grind
    have hrec := remove_rec (A := B ∪ (↑(insert a E) : Set ℕ)) (a := a)
      (Or.inr (mem_insert_self ..)) (n + weight E)
    rw [hdiff, show n + weight E + a = n + a + weight E by omega, ih hE, ih hE] at hrec
    rw [show n + weight (insert a E) = n + a + weight E by simp [weight,ha,add_assoc],
      hrec, sum_powerset_insert ha, add_comm]
    congr 1
    apply sum_congr rfl
    intro T hT
    have hat : a ∉ T := fun h => ha (mem_powerset.mp hT h)
    simp [weight,hat,add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L344-L350 (via LTS Wiki)
private theorem all_div_zero {B : Set ℕ} {q v : ℕ}
    (hB : ∀ x ∈ B, q ∣ x) (h : ¬ q ∣ v) : (witnesses B v).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hsub,hs⟩ := mem_witnesses.mp hT
  exact h (hs ▸ Finset.dvd_sum (fun x hx => hB x (hsub hx)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L352-L352 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L354-L370 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L373-L395 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-488676.lean#L397-L437 (via LTS Wiki)
/-- Any eventual common divisor of the summands divides a power of two. -/
private theorem tail_divisor {A : Set ℕ} {N c d : ℕ} (hd : 0 < d) (hc : 0 < c)
    (h : ∀ n ≥ N, R A n = c) (hf : {a | a ∈ A ∧ ¬ d ∣ a}.Finite) :
    ∃ k, d ∣ 2 ^ k := by
  let : NeZero d := ⟨hd.ne'⟩
  let E := hf.toFinset
  let B : Set ℕ := {a | a ∈ A ∧ d ∣ a}
  have he (a : ℕ) : a ∈ E ↔ a ∈ A ∧ ¬ d ∣ a := hf.mem_toFinset
  have hE : ∀ a ∈ E, a ∉ B := fun a ha hb => (he a |>.mp ha).2 hb.2
  have hA : B ∪ (E : Set ℕ) = A := by
    ext a
    simp [he,B]
    tauto
  let F (r : ZMod d) := E.powerset.filter fun U => (weight U : ZMod d) = r
  have count (r s : ZMod d) (n : ℕ) (hn : N < n) (hz : (n : ZMod d) + r + s = 0) :
      (F r).card * c =
        ∑ U ∈ F r, ∑ V ∈ F s, (witnesses B (n + weight U + weight V)).card := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro U hU
    have hv := expand E B hE (n + weight U)
    rw [hA, ← R_eq _ _ (by omega), h _ (by omega)] at hv
    rw [hv]
    symm
    apply sum_subset (filter_subset ..)
    intro V hV hnot
    apply all_div_zero (q := d) (fun _ hx => hx.2)
    intro hdiv
    have hh := (ZMod.natCast_eq_zero_iff ..).mpr hdiv
    push_cast at hh
    rw [(mem_filter.mp hU).2] at hh
    exact hnot (mem_filter.mpr ⟨hV, add_left_cancel (hh.trans hz.symm)⟩)
  have uniform (r : ZMod d) : (F r).card = (F 0).card := by
    let n := (N+1)*d + (-r).val
    have hn : N < n := (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_add_right ..)
    have hz : (n : ZMod d) = -r := by simp [n]
    apply Nat.eq_of_mul_eq_mul_right hc
    rw [count r 0 n hn (by simp [hz]), count 0 r n hn (by simp [hz]), sum_comm]
    apply sum_congr rfl
    intro V _
    apply sum_congr rfl
    intro U _
    rw [add_right_comm n]
  have ht := card_eq_sum_card_fiberwise (s := E.powerset) (t := (univ : Finset (ZMod d)))
    (f := fun U => (weight U : ZMod d)) (fun _ _ => mem_univ _)
  change E.powerset.card = ∑ r : ZMod d, (F r).card at ht
  simp_rw [uniform] at ht
  exact ⟨E.card, (F 0).card, by simpa [ZMod.card] using ht⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a011946.lean#L484-L495 (via LTS Wiki)
private theorem least_period (f : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (h : Function.Periodic f m) :
    ∃ d : ℕ, 0 < d ∧ ∀ t : ℕ, Function.Periodic f t ↔ d ∣ t := by
  have ex : ∃ t, 0 < t ∧ Function.Periodic f t := ⟨m, hm, h⟩
  let d := Nat.find ex
  obtain ⟨hd,hp⟩ : 0 < d ∧ Function.Periodic f d := Nat.find_spec ex
  refine ⟨d, hd, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · have hr : Function.Periodic f (t % d) := by
      intro i
      rw [← hp.map_mod_nat (i + t % d), Nat.add_mod_mod, hp.map_mod_nat, ht]
    apply Nat.dvd_of_mod_eq_zero
    by_contra! hne
    exact (Nat.mod_lt _ hd).not_ge (Nat.find_min' ex ⟨Nat.pos_of_ne_zero hne,hr⟩)
  · rintro ⟨k,rfl⟩
    rw [mul_comm]
    simpa using hp.nat_mul k

/-- A summand larger than the target can be adjoined freely. -/
private theorem add_large {B : Set ℕ} {n x : ℕ} (hx : x ∈ B) (hn : n < x) :
    (witnesses B n).card ≤ (witnesses B (n+x)).card := by
  have he : witnesses (B \ {x}) n = witnesses B n := by
    ext T
    rw [mem_witnesses, mem_witnesses]
    refine ⟨fun h => ⟨h.1.trans Set.sdiff_subset,h.2⟩, fun h => ⟨?_,h.2⟩⟩
    intro i hi
    refine ⟨h.1 hi,?_⟩
    have hle : i ≤ ∑ j ∈ T, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    rw [h.2] at hle
    exact (hle.trans_lt hn).ne
  rw [remove_rec hx,he]
  omega

/-- A repeated 2-adic valuation allows either element to be removed.
The argument works for every positive constant multiplicity, even one
(in which case this rules out repeated valuations). -/
theorem halve_exact {A : Set ℕ} {c N a b : ℕ} (hp : ∀ x ∈ A, 0 < x) (hc : 0 < c)
    (h : ∀ n ≥ N, R A n = c) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (hv : a.factorization 2 = b.factorization 2) :
    ∀ n ≥ N, 2 * R (A \ {a}) n = c := by
  have hN : 0 < N := by
    have hn : R A N ≠ 0 := (h N le_rfl).trans_ne hc.ne'
    obtain ⟨T,hT,ht,hv'⟩ := Set.nonempty_of_ncard_ne_zero hn
    rw [← hv']
    exact sum_pos (fun x hx => hp x (hT hx)) ht
  let B := A \ {a}
  let f i := (witnesses B (N+i)).card
  have alt (i : ℕ) : f (i+a) + f i = c := by
    unfold f B
    rw [← add_assoc, ← remove_rec ha, ← R_eq _ _ (by omega), h _ (by omega)]
  have per : Function.Periodic f (2*a) := by
    intro i
    rw [two_mul, ← add_assoc]
    have := alt i
    have := alt (i+a)
    omega
  have ha0 := hp a ha
  obtain ⟨d,hd,hdvd⟩ := least_period f (by positivity) per
  -- All sufficiently large summands act by periods. First compare one whole
  -- period by adjoining the summand, then use the recurrence to get equality.
  have eventual : {x | x ∈ A ∧ ¬ d ∣ x}.Finite := by
    apply (Set.finite_Iic (N+2*a)).subset
    rintro x ⟨hx,hn⟩
    rw [Set.mem_Iic]
    by_contra! hbig
    have hle (i : ℕ) : f i ≤ f (i+x) := by
      have hm := Nat.mod_lt i (by positivity : 0 < 2*a)
      rw [← per.map_mod_nat (i+x), ← Nat.mod_add_mod, per.map_mod_nat, ← per.map_mod_nat i]
      unfold f
      rw [← add_assoc]
      exact add_large (B := B) ⟨hx,by simp; omega⟩ (by omega)
    apply hn
    apply (hdvd x).mp
    intro i
    have := hle i
    have hl := hle (i+a)
    rw [add_right_comm] at hl
    have := alt i
    have := alt (i+x)
    omega
  obtain ⟨k,hk⟩ := tail_divisor hd hc h eventual
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
  have hab : Function.Periodic f (a+b) := by
    apply (hdvd _).mpr
    have hd2 := (hdvd _).mp per
    rw [ht] at hd2 ⊢
    exact two_part_add ha0.ne' (hp b hb).ne' hv hd2
  have alt' (i : ℕ) : f (i+b) + f i = c := by
    have he := alt (i+b)
    rw [add_right_comm, add_assoc, hab, add_comm] at he
    exact he
  -- If the oscillation were nonzero, removing b as well would give
  -- a nonnegative sequence strictly decreasing at steps of 2b.
  let g i := (witnesses (B \ {b}) (N+i)).card
  have split (i : ℕ) : f (i+b) = g (i+b) + g i := by
    unfold f g
    rw [← add_assoc, remove_rec (show b ∈ B from ⟨hb,hne.symm⟩)]
  have ge (i : ℕ) : f (i+b) ≤ f i := by
    by_contra! hlt
    have ex : ∃ k, ∃ j, g j = k ∧ f j < f (j+b) := ⟨_,i,rfl,hlt⟩
    obtain ⟨j,hj,hl⟩ := Nat.find_spec ex
    have := alt' j
    have := alt' (j+b)
    have := alt' (j+b+b)
    have hmin := Nat.find_min' ex (m := g (j+b+b)) ⟨j+b+b,rfl,by omega⟩
    have := split j
    have := split (j+b)
    omega
  intro n hn
  rw [R_eq _ _ (by omega)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  change 2 * f i = c
  have := ge i
  have := ge (i+b)
  have := alt' i
  have := alt' (i+b)
  omega

theorem halve {A : Set ℕ} {c N a b : ℕ} (hp : ∀ x ∈ A, 0 < x) (hc : 0 < c)
    (h : ∀ n ≥ N, R A n = c) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (hv : a.factorization 2 = b.factorization 2) :
    ∀ n ≥ N+1, 2 * R (A \ {a}) n = c := by
  exact fun n hn => halve_exact hp hc h ha hb hne hv n (by omega)

/-- Remove a finite set of summands to get uniqueness without changing
the threshold. Its cardinality determines the original multiplicity. -/
theorem peel {A : Set ℕ} {c N : ℕ} (hp : ∀ x ∈ A, 0 < x) (hc : 0 < c)
    (h : ∀ n ≥ N, R A n = c) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ A ∧ c = 2^F.card ∧ ∀ n ≥ N, R (A \ (↑F : Set ℕ)) n = 1 := by
  induction c using Nat.strong_induction_on generalizing A with
  | h c ih =>
    by_cases hc1 : c = 1
    · exact ⟨∅,by simp,by simp [hc1],by simpa [hc1] using h⟩
    obtain ⟨a,ha,b,hb,hn,hv⟩ := repeated A hp (N+1) (by omega) (by rw [h _ (by omega)]; omega)
    have hh := halve_exact hp hc h ha hb hn hv
    have he := hh _ (le_refl _)
    obtain ⟨F,hF,hcF,hu⟩ := ih (c/2) (by omega) (A := A \ {a})
      (fun x hx => hp x hx.1) (by omega) (by intro n hN; have := hh n hN; omega)
    have haF : a ∉ F := fun hx => (hF hx).2 rfl
    refine ⟨insert a F, ?_, ?_, ?_⟩
    · rw [coe_insert]
      exact Set.insert_subset ha (hF.trans Set.sdiff_subset)
    · rw [card_insert_of_notMem haF, pow_succ, ← hcF]
      omega
    · rw [show A \ (↑(insert a F) : Set ℕ) = (A \ {a}) \ ↑F by ext; simp; tauto]
      exact hu

/-- Every positive eventual multiplicity is a power of two. -/
theorem power {A : Set ℕ} {c N : ℕ} (hp : ∀ x ∈ A, 0 < x) (hc : 0 < c)
    (h : ∀ n ≥ N, R A n = c) : ∃ k : ℕ, c = 2^k := by
  obtain ⟨F,_,hF,_⟩ := peel hp hc h
  exact ⟨F.card,hF⟩

end
end OMA.MO488676

open OMA.MO488676 in
theorem OMA.solution : type_of% @OMA.S_mo_488676.main := by
  rintro A hp ⟨N,h⟩
  obtain ⟨a,ha,b,hb,hn,hv⟩ := repeated A hp (N+1) (by omega) (by rw [h _ (by omega)]; decide)
  refine ⟨a,ha,N+1,fun n hN => ?_⟩
  have := halve hp (by decide) h ha hb hn hv n hN
  omega
