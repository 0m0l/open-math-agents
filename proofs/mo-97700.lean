import OMAStatements.S_mo_97700

/-!
The reversed, permuted digit prefix identifies one residue class in each
coordinate. The Chinese remainder theorem combines these classes, and a
base-adic partition of an anchored box gives the discrepancy estimate.
The residue argument follows C. J. Price and C. P. Price in
"Recycling primes in Halton sequences," Section 2.
-/

open Filter Finset
open scoped BigOperators Topology

namespace OMA.HaltonProof

open OMA.S_mo_97700

private def numerator (b : ℕ) (p : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => b * numerator b p n e + p e (n / b ^ e % b)

private def Cell (b a e : ℕ) (y : ℝ) : Prop :=
  (a : ℝ) / (b : ℝ) ^ e ≤ y ∧ y < ((a : ℝ) + 1) / (b : ℝ) ^ e

private lemma numerator_lt {b : ℕ} (hb : 0 < b) {p : ℕ → ℕ → ℕ}
    (hp : ∀ j x, x < b → p j x < b) (n e : ℕ) : numerator b p n e < b ^ e := by
  induction e with
  | zero => simp [numerator]
  | succ e ih =>
    have hd := hp e (n / b ^ e % b) (Nat.mod_lt _ hb)
    have hmul := Nat.mul_le_mul_left b (show numerator b p n e + 1 ≤ b ^ e from ih)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [numerator, pow_succ, Nat.mul_comm (b ^ e)]
    omega

private lemma sum_digits {b : ℕ} (hb : 0 < b) (p : ℕ → ℕ → ℕ) (n e : ℕ) :
    (∑ j ∈ range e, (p j (n / b ^ j % b) : ℝ) / (b : ℝ) ^ (j + 1)) =
      (numerator b p n e : ℝ) / (b : ℝ) ^ e := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  induction e with
  | zero => simp [numerator]
  | succ e ih =>
    rw [sum_range_succ, ih, numerator]
    push_cast
    rw [pow_succ]
    field_simp

private lemma halton_eq_numerator {d : ℕ} {base : Fin d → ℕ}
    {perm : Fin d → ℕ → ℕ → ℕ} {n e : ℕ} (i : Fin d) (hb : 2 ≤ base i)
    (hzero : ∀ j, perm i j 0 = 0) (hn : n < base i ^ e) :
    halton base perm n i = (numerator (base i) (perm i) n e : ℝ) / (base i : ℝ) ^ e := by
  have hb' : 1 < base i := hb
  have hlen := (Nat.digits_length_le_iff hb' n).mpr hn
  rw [halton, ← sum_digits (by omega : 0 < base i)]
  refine sum_subset (range_mono hlen) ?_
  intro j hj hj'
  have hj'' : (Nat.digits (base i) n).length ≤ j := by simpa using hj'
  have hjn : n < base i ^ j := (Nat.digits_length_le_iff hb' n).mp hj''
  simp [Nat.div_eq_of_lt hjn, hzero]

private lemma halton_cell {d : ℕ} {base : Fin d → ℕ}
    {perm : Fin d → ℕ → ℕ → ℕ} (hb : ∀ i, 2 ≤ base i)
    (hp : ValidDigitMaps base perm) (n : ℕ) (i : Fin d) (e : ℕ) :
    Cell (base i) (numerator (base i) (perm i) n e) e (halton base perm n i) := by
  let b := base i
  let p := perm i
  have hb' : 0 < b := by dsimp [b]; specialize hb i; omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb'
  let lo (j : ℕ) := (numerator b p n j : ℝ) / (b : ℝ) ^ j
  let hi (j : ℕ) := ((numerator b p n j : ℝ) + 1) / (b : ℝ) ^ j
  have hlo : Monotone lo := monotone_nat_of_le_succ fun j => by
    dsimp [lo]
    rw [← sum_digits hb' p n j, ← sum_digits hb' p n (j + 1), sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  have hhi : Antitone hi := antitone_nat_of_succ_le fun j => by
    dsimp [hi]
    have hd : p j (n / b ^ j % b) < b := (hp i j).2.mapsTo (Nat.mod_lt _ hb')
    have hdR : (p j (n / b ^ j % b) : ℝ) + 1 ≤ b := by exact_mod_cast hd
    rw [numerator]
    push_cast
    rw [pow_succ, mul_comm ((b : ℝ) ^ j), div_mul_eq_div_div,
      div_le_div_iff_of_pos_right (pow_pos hbR j)]
    apply (div_le_iff₀ hbR).2
    nlinarith
  let m := max e (Nat.digits b n).length
  have hm : n < b ^ m :=
    (Nat.digits_length_le_iff (hb i) n).mp (le_max_right _ _)
  have hh : halton base perm n i = lo m :=
    halton_eq_numerator i (hb i) (fun j => (hp i j).1) hm
  have hlt : lo m < hi m := by
    dsimp [lo, hi]
    exact div_lt_div_of_pos_right (lt_add_one _) (pow_pos hbR _)
  exact ⟨hh ▸ hlo (le_max_left _ _), hh ▸ hlt.trans_le (hhi (le_max_left _ _))⟩

private lemma cell_unique {b a c e : ℕ} (hb : 0 < b) {x : ℝ}
    (ha : Cell b a e x) (hc : Cell b c e x) : a = c := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hac := (div_lt_div_iff_of_pos_right (pow_pos hbR e)).mp (ha.1.trans_lt hc.2)
  have hca := (div_lt_div_iff_of_pos_right (pow_pos hbR e)).mp (hc.1.trans_lt ha.2)
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast hac))
    (Nat.lt_succ_iff.mp (by exact_mod_cast hca))

private lemma halton_unit {d : ℕ} {base : Fin d → ℕ}
    {perm : Fin d → ℕ → ℕ → ℕ} (hb : ∀ i, 2 ≤ base i)
    (hp : ValidDigitMaps base perm) (n : ℕ) (i : Fin d) :
    halton base perm n i ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [Cell, numerator] using halton_cell hb hp n i 0

private lemma numerator_eq_iff {b : ℕ} (hb : 0 < b) {p : ℕ → ℕ → ℕ}
    (hp : ∀ j, Set.BijOn (p j) (Set.Iio b) (Set.Iio b)) (n m e : ℕ) :
    numerator b p n e = numerator b p m e ↔ n ≡ m [MOD b ^ e] := by
  induction e with
  | zero => simp [numerator, Nat.ModEq, Nat.mod_one]
  | succ e ih =>
    have hdig (x : ℕ) : x / b ^ e % b < b := Nat.mod_lt _ hb
    have hdiv (x : ℕ) : numerator b p x (e + 1) / b = numerator b p x e := by
      rw [numerator, Nat.mul_add_div hb, Nat.div_eq_of_lt ((hp e).mapsTo (hdig x))]
      simp
    have hmod (x : ℕ) : numerator b p x (e + 1) % b = p e (x / b ^ e % b) := by
      rw [numerator, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ((hp e).mapsTo (hdig x))]
    constructor
    · intro h
      have h₁ := congrArg (fun v : ℕ => v / b) h
      simp only [hdiv] at h₁
      have h₂ := congrArg (fun v : ℕ => v % b) h
      simp only [hmod] at h₂
      have hd := (hp e).injOn (hdig n) (hdig m) h₂
      change n % (b ^ (e + 1)) = m % (b ^ (e + 1))
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih.mp h₁, hd]
    · intro h
      have h₁ := h.of_dvd (by rw [pow_succ]; exact dvd_mul_right _ _ :
        b ^ e ∣ b ^ (e + 1))
      have h₂ := congrArg (fun v : ℕ => v / b ^ e) (show n % _ = m % _ from h)
      rw [show b ^ (e + 1) = b ^ e * b from pow_succ _ _, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_div_self] at h₂
      rw [numerator, numerator, ih.mpr h₁, h₂]

/- The product congruence uses the finite Chinese remainder argument adapted from `periodCount`
   in Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H1.R1.H1.lean. -/
private lemma modEq_prod {ι : Type*} [Fintype ι] {q : ι → ℕ} {n m : ℕ}
    (hq : Pairwise fun i j => Nat.Coprime (q i) (q j))
    (hm : ∀ i, n ≡ m [MOD q i]) : n ≡ m [MOD ∏ i, q i] := by
  classical
  have hl : (univ : Finset ι).toList.Pairwise (fun i j => Nat.Coprime (q i) (q j)) :=
    univ.nodup_toList.pairwise_of_forall_ne fun i _ j _ hij => hq hij
  rw [← Finset.prod_map_toList univ q]
  exact (Nat.modEq_list_map_prod_iff hl).mpr fun i _ => hm i

private lemma elementary_residue {d : ℕ} {base : Fin d → ℕ} {perm : Fin d → ℕ → ℕ → ℕ}
    (hb : ∀ i, 2 ≤ base i) (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hp : ValidDigitMaps base perm) {r L : ℕ} (hcop : ∀ i, Nat.Coprime (base i) L)
    (a e : Fin d → ℕ) (ha : ∀ i, a i < base i ^ e i) :
    ∃ c : Fin (∏ i, base i ^ e i), ∀ k,
      InElementaryBox base a e (leaped base perm r L k) ↔
        k % (∏ i, base i ^ e i) = c.val := by
  classical
  let q (i : Fin d) := base i ^ e i
  let M := ∏ i, q i
  have hpos (i : Fin d) : 0 < base i := by have := hb i; omega
  have hM : 0 < M := Finset.prod_pos fun i _ => pow_pos (hpos i) _
  let f (k : ℕ) (i : Fin d) : Fin (q i) :=
    ⟨numerator (base i) (perm i) (r + L * k) (e i),
      numerator_lt (hpos i) (fun j _ hx => (hp i j).2.mapsTo hx) _ _⟩
  have hf (k l : ℕ) : f k = f l ↔ k ≡ l [MOD M] := by
    have hcoord (i : Fin d) : f k i = f l i ↔ k ≡ l [MOD q i] := by
      change Fin.mk _ _ = Fin.mk _ _ ↔ _
      rw [Fin.mk.injEq, numerator_eq_iff (hpos i) (fun j => (hp i j).2)]
      exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime ((hcop i).pow_left (e i))
        (h.add_left_cancel' r), fun h => (h.mul_left L).add_left r⟩
    exact ⟨fun h => modEq_prod (fun i j hij => (hpair i j hij).pow (e i) (e j))
        (fun i => (hcoord i).mp (congrFun h i)),
      fun h => funext fun i => (hcoord i).mpr
        (h.of_dvd (Finset.dvd_prod_of_mem q (mem_univ i)))⟩
  let g : Fin M → (∀ i, Fin (q i)) := fun k => f k.val
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun k l h => Fin.ext (((hf k.val l.val).mp h).eq_of_lt_of_lt k.isLt l.isLt),
      by simp [Fintype.card_pi, M]⟩
  obtain ⟨c, hc⟩ := hg.2 (fun i => ⟨a i, ha i⟩)
  refine ⟨c, fun k => ?_⟩
  have hk (i : Fin d) := halton_cell hb hp (r + L * k) i (e i)
  have hbox : InElementaryBox base a e (leaped base perm r L k) ↔ f k = g c := by
    rw [hc]
    constructor
    · intro h
      exact funext fun i => Fin.ext (cell_unique (hpos i) (hk i) (h i))
    · intro h i
      have hi := congrArg (fun u : ∀ i, Fin (q i) => (u i).val) h
      change numerator (base i) (perm i) (r + L * k) (e i) = a i at hi
      simpa only [hi, Cell, leaped] using hk i
  rw [hbox, show g c = f c.val from rfl, hf k c.val]
  change k % M = c.val % M ↔ k % M = c.val
  rw [Nat.mod_eq_of_lt c.isLt]

private lemma boxCount_le {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) (t : Fin d → ℝ) :
    boxCount x N t ≤ N := by
  classical
  unfold boxCount
  exact (card_filter_le _ _).trans_eq (card_range N)

private lemma boxCount_mono {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) {s t : Fin d → ℝ}
    (h : ∀ i, s i ≤ t i) : boxCount x N s ≤ boxCount x N t := by
  classical
  unfold boxCount
  apply card_le_card
  intro k hk
  obtain ⟨hkN, hks⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hkN, fun i => (hks i).trans_le (h i)⟩

private noncomputable def mark (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

private lemma filter_card_marks {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ k ∈ s, mark (P k) := by
  rw [natCast_card_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : P k <;> simp [mark, h]

private lemma boxCount_sum {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) (t : Fin d → ℝ) :
    (boxCount x N t : ℝ) = ∑ k ∈ range N, mark (∀ i, x k i < t i) := by
  unfold boxCount
  exact filter_card_marks _ _

private lemma discrepancy_bounds {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ)
    (t : Fin d → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    |(boxCount x N t : ℝ) / N - ∏ i, t i| ≤ 1 := by
  have hcount : (boxCount x N t : ℝ) ≤ N := by exact_mod_cast boxCount_le x N t
  have h₀ : 0 ≤ (boxCount x N t : ℝ) / N := by positivity
  have h₁ : (boxCount x N t : ℝ) / N ≤ 1 :=
    div_le_one_of_le₀ hcount (by positivity)
  have hp₀ : 0 ≤ ∏ i, t i := prod_nonneg fun i _ => (ht i).1
  have hp₁ : ∏ i, t i ≤ 1 := prod_le_one (fun i _ => (ht i).1) fun i _ => (ht i).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma discrepancy_le_star {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ)
    (t : Fin d → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    |(boxCount x N t : ℝ) / N - ∏ i, t i| ≤ starDiscrepancy x N := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact discrepancy_bounds x N s hs
  · exact ⟨t, ht, rfl⟩

private lemma star_nonneg {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ starDiscrepancy x N :=
  (abs_nonneg _).trans (discrepancy_le_star x N (fun _ => 0) (fun _ => by simp))

private lemma star_le {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) (C : ℝ)
    (h : ∀ t : Fin d → ℝ, (∀ i, t i ∈ Set.Icc 0 1) →
      |(boxCount x N t : ℝ) / N - ∏ i, t i| ≤ C) : starDiscrepancy x N ≤ C := by
  apply csSup_le
  · exact ⟨_, ⟨fun _ => 0, fun _ => by simp, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht

/- The complete-period counting argument is adapted from `intervalEstimate` in
   Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H1.R1.H1.lean. -/
private lemma residue_count {M : ℕ} (c : Fin M) (N : ℕ) :
    |(Nat.count (fun k => k % M = c.val) N : ℝ) - (N : ℝ) / M| ≤ 1 := by
  let P (k : ℕ) := k % M = c.val
  have hM : 0 < M := Nat.zero_lt_of_lt c.isLt
  have hcount : Nat.count P M = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hs : (range M).filter P = {c.val} := by
      ext k
      simp only [mem_filter, mem_range, mem_singleton]
      exact ⟨fun ⟨hk, hc⟩ => (Nat.mod_eq_of_lt hk).symm.trans hc,
        fun h => h.symm ▸ ⟨c.isLt, Nat.mod_eq_of_lt c.isLt⟩⟩
    rw [hs, card_singleton]
  have hshift (j s : ℕ) : Nat.count (fun k => P (j * M + k)) s = Nat.count P s := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp [P, Nat.mul_comm j M]
  have hfull (j : ℕ) : Nat.count P (j * M) = j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, Nat.count_add, hshift, ih, hcount]
  let q := N / M
  let s := N % M
  have hN : q * M + s = N := Nat.div_add_mod' N M
  have hs : s < M := Nat.mod_lt _ hM
  have hsplit : Nat.count P N = q + Nat.count P s := by
    rw [← hN, Nat.count_add, hshift, hfull]
  have hsmall : Nat.count P s ≤ 1 := (Nat.count_monotone P hs.le).trans_eq hcount
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsR : (s : ℝ) ≤ M := by exact_mod_cast hs.le
  have hs0 : 0 ≤ (s : ℝ) / M := by positivity
  have hs1 : (s : ℝ) / M ≤ 1 := div_le_one_of_le₀ hsR hMR.le
  have hc0 : (0 : ℝ) ≤ Nat.count P s := by positivity
  have hc1 : (Nat.count P s : ℝ) ≤ 1 := by exact_mod_cast hsmall
  have hratio : (N : ℝ) / M = (q : ℝ) + (s : ℝ) / M := by
    nth_rw 1 [← hN]
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hMR.ne']
  change |(Nat.count P N : ℝ) - (N : ℝ) / M| ≤ 1
  rw [hsplit, Nat.cast_add, hratio]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma missed_strip {d : ℕ} {x : ℕ → Fin d → ℝ} {N : ℕ} (i : Fin d)
    (hx : ∀ k j, x k j < 1) {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (huv : u ≤ v) (hmiss : ∀ k, ¬ (u ≤ x k i ∧ x k i < v)) :
    (v - u) / 2 ≤ starDiscrepancy x N := by
  classical
  let t (z : ℝ) (j : Fin d) := if j = i then z else 1
  have ht (z : ℝ) (hz : z ∈ Set.Icc 0 1) (j : Fin d) : t z j ∈ Set.Icc 0 1 := by
    by_cases h : j = i <;> simp [t, h, hz]
  have hprod (z : ℝ) : ∏ j, t z j = z :=
    Fintype.prod_ite_eq' i (fun _ => z)
  have hpoint (z : ℝ) (k : ℕ) : (∀ j, x k j < t z j) ↔ x k i < z := by
    refine ⟨fun h => by simpa [t] using h i, fun hi j => ?_⟩
    by_cases h : j = i
    · simpa [t, h] using hi
    · simpa [t, h] using hx k j
  have hcounts : boxCount x N (t u) = boxCount x N (t v) := by
    unfold boxCount
    congr 1
    ext k
    simp only [mem_filter, hpoint]
    have he : x k i < u ↔ x k i < v :=
      ⟨fun h => h.trans_le huv, fun h => lt_of_not_ge (fun h' => hmiss k ⟨h', h⟩)⟩
    rw [he]
  have h₁ := discrepancy_le_star x N (t u) (ht u hu)
  have h₂ := discrepancy_le_star x N (t v) (ht v hv)
  rw [hprod, hcounts] at h₁
  rw [hprod] at h₂
  have ha := (le_abs_self _).trans h₁
  have hb := (neg_le_abs _).trans h₂
  linarith

private lemma noncoprime_lower {d : ℕ} {base : Fin d → ℕ} {perm : Fin d → ℕ → ℕ → ℕ}
    (hb : ∀ i, 2 ≤ base i) (hp : ValidDigitMaps base perm) (r L : ℕ)
    (i : Fin d) (hbad : ¬ Nat.Coprime (base i) L) (N : ℕ) :
    1 / (2 * (base i : ℝ)) ≤ starDiscrepancy (leaped base perm r L) N := by
  let b := base i
  have hb' : 0 < b := by dsimp [b]; have := hb i; omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb'
  let a := perm i 0 ((r + 1) % b)
  have ha : a < b := (hp i 0).2.mapsTo (Nat.mod_lt _ hb')
  have haR : (a : ℝ) + 1 ≤ b := by exact_mod_cast ha
  have hmiss (k : ℕ) : ¬ Cell b a 1 (leaped base perm r L k i) := by
    intro h
    have hnum := cell_unique hb' (halton_cell hb hp (r + L * k) i 1) h
    have hnum' : perm i 0 ((r + L * k) % b) = perm i 0 ((r + 1) % b) := by
      simpa [numerator, a, b] using hnum
    have hmod : r + L * k ≡ r + 1 [MOD b] :=
      (hp i 0).2.injOn (Nat.mod_lt _ hb') (Nat.mod_lt _ hb') hnum'
    let g := Nat.gcd b L
    have hg : L * k ≡ 0 [MOD g] :=
      Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right b L).trans (dvd_mul_right L k))
    have hone := (hmod.of_dvd (Nat.gcd_dvd_left b L)).add_left_cancel' r
    exact hbad (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp (hone.symm.trans hg)))
  let u := (a : ℝ) / (b : ℝ)
  let v := ((a : ℝ) + 1) / (b : ℝ)
  have hv : v ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one hbR).2 haR⟩
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hbR.le
  have hu : u ∈ Set.Icc 0 1 := ⟨by positivity, huv.trans hv.2⟩
  have hm := missed_strip (x := leaped base perm r L) (N := N) i
    (fun k j => (halton_unit hb hp (r + L * k) j).2)
    hu hv huv (fun k => by simpa [Cell, u, v] using hmiss k)
  have he : (v - u) / 2 = 1 / (2 * (b : ℝ)) := by
    dsimp [u, v]
    field_simp
    ring
  rwa [he] at hm

private lemma mark_split (u v w y : ℝ) (huv : u ≤ v) (hvw : v ≤ w) :
    mark (u ≤ y ∧ y < v) + mark (v ≤ y ∧ y < w) = mark (u ≤ y ∧ y < w) := by
  classical
  by_cases h : y < v
  · simp [mark, h, h.trans_le hvw, not_le.mpr h]
  · have hy : v ≤ y := le_of_not_gt h
    simp [mark, h, hy, huv.trans hy]

private lemma sum_adjacent (q D y : ℝ) (hD : 0 < D) (s : ℕ) :
    (∑ j ∈ range s, mark ((q + j) / D ≤ y ∧ y < (q + j + 1) / D)) =
      mark (q / D ≤ y ∧ y < (q + s) / D) := by
  classical
  induction s with
  | zero =>
    have h : ¬ (q / D ≤ y ∧ y < q / D) := fun hy => hy.2.not_ge hy.1
    simp [mark, h]
  | succ s ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
    exact mark_split _ _ _ _ (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s])
      hD.le) (div_le_div_of_nonneg_right (by linarith) hD.le)

private lemma grid_partition {b : ℕ} (hb : 2 ≤ b) (e a : ℕ) (ha : a ≤ b ^ e) :
    ∃ S : Finset (ℕ × ℕ),
      (∀ u ∈ S, u.1 < b ^ u.2 ∧ u.2 ≤ e) ∧
      (S.card : ℝ) ≤ 1 + ((b : ℝ) - 1) * e ∧
      (∑ u ∈ S, 1 / (b : ℝ) ^ u.2) = (a : ℝ) / (b : ℝ) ^ e ∧
      ∀ y : ℝ, 0 ≤ y →
        (∑ u ∈ S, mark (Cell b u.1 u.2 y)) = mark (y < (a : ℝ) / (b : ℝ) ^ e) := by
  classical
  have hb' : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb'
  induction e generalizing a with
  | zero =>
    have h : a = 0 ∨ a = 1 := by simp only [pow_zero] at ha; omega
    rcases h with rfl | rfl
    · refine ⟨∅, by simp, by simp, by simp, fun y hy => ?_⟩
      simp [mark, not_lt.mpr hy]
    · refine ⟨{(0, 0)}, by simp, by simp, by simp, fun y hy => ?_⟩
      simp [Cell, hy]
  | succ e ih =>
    let q := a / b
    let s := a % b
    have hsum : b * q + s = a := Nat.div_add_mod a b
    have hs : s < b := Nat.mod_lt _ hb'
    have hq : q ≤ b ^ e := by
      apply Nat.le_of_mul_le_mul_left _ hb'
      rw [← pow_succ']
      exact (show b * q ≤ a by omega).trans ha
    obtain ⟨S, hS, hcard, hvol, hind⟩ := ih q hq
    let emb : ℕ ↪ ℕ × ℕ :=
      ⟨fun j => (b * q + j, e + 1), fun j k h => by
        have hh := congrArg Prod.fst h
        exact Nat.add_left_cancel hh⟩
    let T := (range s).map emb
    have hT (u : ℕ × ℕ) (hu : u ∈ T) : ∃ j < s, u = (b * q + j, e + 1) := by
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hu
      exact ⟨j, mem_range.mp hj, rfl⟩
    have hdis : Disjoint S T := disjoint_left.mpr fun u hu hv => by
      obtain ⟨j, hj, he⟩ := hT u hv
      have he' := (hS u hu).2
      rw [he] at he'
      exact Nat.not_succ_le_self e he'
    have hsum_T (f : ℕ × ℕ → ℝ) :
        ∑ u ∈ T, f u = ∑ j ∈ range s, f (b * q + j, e + 1) := sum_map _ _ _
    let D := (b : ℝ) ^ (e + 1)
    have hD : 0 < D := pow_pos hbR _
    have hlo : ((b * q : ℕ) : ℝ) / D = (q : ℝ) / (b : ℝ) ^ e := by
      dsimp [D]
      rw [Nat.cast_mul, pow_succ', mul_div_mul_left _ _ hbR.ne']
    have hhi : (((b * q : ℕ) : ℝ) + (s : ℝ)) / D = (a : ℝ) / D := by
      rw [← Nat.cast_add, hsum]
    refine ⟨S ∪ T, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_union.mp hu with hu | hu
      · exact ⟨(hS u hu).1, (hS u hu).2.trans (Nat.le_succ e)⟩
      · obtain ⟨j, hj, rfl⟩ := hT u hu
        exact ⟨(show b * q + j < a by omega).trans_le ha, le_rfl⟩
    · rw [card_union_of_disjoint hdis, Nat.cast_add, show T.card = s by simp [T]]
      have hsR : (s : ℝ) + 1 ≤ b := by exact_mod_cast hs
      push_cast
      nlinarith
    · change (∑ u ∈ S ∪ T, 1 / (b : ℝ) ^ u.2) = (a : ℝ) / D
      rw [sum_union hdis, hvol, hsum_T]
      simp only [sum_const, card_range, nsmul_eq_mul, ← hlo, mul_one_div]
      change ((b * q : ℕ) : ℝ) / D + (s : ℝ) / D = (a : ℝ) / D
      rw [← add_div, hhi]
    · intro y hy
      change (∑ u ∈ S ∪ T, mark (Cell b u.1 u.2 y)) = mark (y < (a : ℝ) / D)
      rw [sum_union hdis, hind y hy, hsum_T]
      simp only [Cell, Nat.cast_add]
      rw [sum_adjacent _ D _ hD, hlo, hhi]
      have hq0 : 0 ≤ (q : ℝ) / (b : ℝ) ^ e := by positivity
      have hqa : (q : ℝ) / (b : ℝ) ^ e ≤ (a : ℝ) / D := by
        rw [← hlo, ← hhi]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg s)) hD.le
      simpa only [true_and, hy] using mark_split 0 _ _ y hq0 hqa

private lemma prod_marks {ι : Type*} [Fintype ι] (P : ι → Prop) :
    (∏ i, mark (P i)) = mark (∀ i, P i) := by
  classical
  by_cases h : ∀ i, P i
  · simp [mark, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (∏ j, mark (P j)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [mark, hi])
    rw [hz]
    simp [mark, h]

private lemma elementary_error {d : ℕ} (base a e : Fin d → ℕ) (x : ℕ → Fin d → ℝ)
    (N : ℕ) (c : Fin (∏ i, base i ^ e i))
    (hc : ∀ k, InElementaryBox base a e (x k) ↔ k % (∏ i, base i ^ e i) = c.val) :
    |(∑ k ∈ range N, mark (InElementaryBox base a e (x k))) -
      (N : ℝ) * ∏ i, 1 / (base i : ℝ) ^ e i| ≤ 1 := by
  let M := ∏ i, base i ^ e i
  have hcount : (∑ k ∈ range N, mark (InElementaryBox base a e (x k))) =
      (Nat.count (fun k => k % M = c.val) N : ℝ) := by
    rw [Nat.count_eq_card_filter_range, filter_card_marks]
    exact sum_congr rfl fun k _ => congrArg mark (propext (hc k))
  have hvol : (N : ℝ) * (∏ i, 1 / (base i : ℝ) ^ e i) = (N : ℝ) / M := by
    simp [M, Nat.cast_prod, Nat.cast_pow, div_eq_mul_inv, prod_inv_distrib]
  rw [hcount, hvol]
  exact residue_count c N

private lemma grid_error {d : ℕ} (base : Fin d → ℕ) (hb : ∀ i, 2 ≤ base i)
    (x : ℕ → Fin d → ℝ) (hx : ∀ k i, 0 ≤ x k i)
    (hres : ∀ a e : Fin d → ℕ, (∀ i, a i < base i ^ e i) →
      ∃ c : Fin (∏ i, base i ^ e i), ∀ k,
        InElementaryBox base a e (x k) ↔ k % (∏ i, base i ^ e i) = c.val)
    (a e : Fin d → ℕ) (ha : ∀ i, a i ≤ base i ^ e i) (N : ℕ) :
    |(boxCount x N (fun i => (a i : ℝ) / (base i : ℝ) ^ e i) : ℝ) -
      (N : ℝ) * ∏ i, (a i : ℝ) / (base i : ℝ) ^ e i| ≤
      ∏ i, (1 + ((base i : ℝ) - 1) * e i) := by
  classical
  choose S hcell hS hvol hind using fun i => grid_partition (hb i) (e i) (a i) (ha i)
  let G := Fintype.piFinset S
  let w (u : Fin d → ℕ × ℕ) := ∏ i, 1 / (base i : ℝ) ^ (u i).2
  let P (u : Fin d → ℕ × ℕ) (k : ℕ) :=
    InElementaryBox base (fun i => (u i).1) (fun i => (u i).2) (x k)
  have hgvol : (∏ i, (a i : ℝ) / (base i : ℝ) ^ e i) = ∑ u ∈ G, w u := by
    calc
      _ = ∏ i, ∑ v ∈ S i, 1 / (base i : ℝ) ^ v.2 :=
        prod_congr rfl fun i _ => (hvol i).symm
      _ = _ := prod_univ_sum S (fun i (v : ℕ × ℕ) => 1 / (base i : ℝ) ^ v.2)
  have hgmark (k : ℕ) : mark (∀ i, x k i < (a i : ℝ) / (base i : ℝ) ^ e i) =
      ∑ u ∈ G, mark (P u k) := by
    calc
      _ = ∏ i, mark (x k i < (a i : ℝ) / (base i : ℝ) ^ e i) :=
        (prod_marks _).symm
      _ = ∏ i, ∑ v ∈ S i, mark (Cell (base i) v.1 v.2 (x k i)) :=
        prod_congr rfl fun i _ => (hind i (x k i) (hx k i)).symm
      _ = ∑ u ∈ G, ∏ i, mark (Cell (base i) (u i).1 (u i).2 (x k i)) :=
        prod_univ_sum _ _
      _ = _ := sum_congr rfl fun _ _ => prod_marks _
  have hgcount : (boxCount x N (fun i => (a i : ℝ) / (base i : ℝ) ^ e i) : ℝ) =
      ∑ u ∈ G, ∑ k ∈ range N, mark (P u k) := by
    rw [boxCount_sum]
    simp_rw [hgmark]
    exact sum_comm
  have hlocal (u : Fin d → ℕ × ℕ) (hu : u ∈ G) :
      |(∑ k ∈ range N, mark (P u k)) - (N : ℝ) * w u| ≤ 1 := by
    obtain ⟨c, hc⟩ := hres (fun i => (u i).1) (fun i => (u i).2) fun i =>
      (hcell i (u i) (Fintype.mem_piFinset.mp hu i)).1
    exact elementary_error base _ _ x N c hc
  rw [hgcount, hgvol, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ G, |(∑ k ∈ range N, mark (P u k)) - (N : ℝ) * w u| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ G, (1 : ℝ) := sum_le_sum hlocal
    _ = ∏ i, ((S i).card : ℝ) := by
      simp [G, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ _ := prod_le_prod (fun i _ => by positivity) fun i _ => hS i

private lemma grid_round {b : ℕ} (hb : 0 < b) (e : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∃ a c : ℕ, a ≤ b ^ e ∧ c ≤ b ^ e ∧
      (a : ℝ) / (b : ℝ) ^ e ≤ t ∧ t ≤ (c : ℝ) / (b : ℝ) ^ e ∧
      t - (a : ℝ) / (b : ℝ) ^ e ≤ 1 / (b : ℝ) ^ e ∧
      (c : ℝ) / (b : ℝ) ^ e - t ≤ 1 / (b : ℝ) ^ e := by
  let D := (b : ℝ) ^ e
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : 0 < D := pow_pos hbR _
  let a := Nat.floor (t * D)
  let c := Nat.ceil (t * D)
  have ha : (a : ℝ) ≤ t * D := Nat.floor_le (mul_nonneg ht.1 hD.le)
  have hc : t * D ≤ c := Nat.le_ceil _
  have hct : c ≤ b ^ e := Nat.ceil_le.mpr (by
    rw [Nat.cast_pow]
    exact mul_le_of_le_one_left hD.le ht.2)
  have hwidth : (c : ℝ) ≤ (a : ℝ) + 1 := by
    exact_mod_cast Nat.ceil_le_floor_add_one (t * D)
  have hl : (a : ℝ) / D ≤ t := (div_le_iff₀ hD).mpr ha
  have hu : t ≤ (c : ℝ) / D := (le_div_iff₀ hD).mpr hc
  have hgap : (c : ℝ) / D - (a : ℝ) / D ≤ 1 / D := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  exact ⟨a, c, (Nat.floor_le_ceil _).trans hct, hct, hl, hu,
    (sub_le_sub_right hu _).trans hgap, (sub_le_sub_left hl _).trans hgap⟩

private lemma prod_gap {ι : Type*} (S : Finset ι) {l u η : ι → ℝ}
    (h₀ : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i) (h₁ : ∀ i, u i ≤ 1)
    (hη : ∀ i, u i - l i ≤ η i) :
    (∏ i ∈ S, u i) - (∏ i ∈ S, l i) ≤ ∑ i ∈ S, η i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hu : ∏ j ∈ S, u j ≤ 1 := prod_le_one (fun j _ => (h₀ j).trans (hlu j))
      fun j _ => h₁ j
    have hsub : 0 ≤ (∏ j ∈ S, u j) - (∏ j ∈ S, l j) :=
      sub_nonneg.mpr (prod_le_prod (fun j _ => h₀ j) fun j _ => hlu j)
    calc
      _ = (u i - l i) * (∏ j ∈ S, u j) + l i * ((∏ j ∈ S, u j) - (∏ j ∈ S, l j)) := by ring
      _ ≤ (u i - l i) + ((∏ j ∈ S, u j) - (∏ j ∈ S, l j)) :=
        add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (hlu i)) hu)
          (mul_le_of_le_one_left hsub ((hlu i).trans (h₁ i)))
      _ ≤ _ := add_le_add (hη i) ih

private lemma coprime_upper {d : ℕ} {base : Fin d → ℕ} {perm : Fin d → ℕ → ℕ → ℕ}
    (hb : ∀ i, 2 ≤ base i) (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hp : ValidDigitMaps base perm) {r L : ℕ} (hcop : ∀ i, Nat.Coprime (base i) L)
    (N : ℕ) (e : Fin d → ℕ) (hN : 0 < N) :
    starDiscrepancy (leaped base perm r L) N ≤
      (∏ i, (1 + ((base i : ℝ) - 1) * e i)) / N + ∑ i, 1 / (base i : ℝ) ^ e i := by
  let x := leaped base perm r L
  let C := ∏ i, (1 + ((base i : ℝ) - 1) * e i)
  let η (i : Fin d) := 1 / (base i : ℝ) ^ e i
  have hb' (i : Fin d) : 0 < base i := by have := hb i; omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hx (k : ℕ) (i : Fin d) : 0 ≤ x k i := (halton_unit hb hp (r + L * k) i).1
  have hgrid (a : Fin d → ℕ) (ha : ∀ i, a i ≤ base i ^ e i) :
      |(boxCount x N (fun i => (a i : ℝ) / (base i : ℝ) ^ e i) : ℝ) / N -
        ∏ i, (a i : ℝ) / (base i : ℝ) ^ e i| ≤ C / N := by
    have h := grid_error base hb x hx (elementary_residue hb hpair hp hcop) a e ha N
    have hnormalize (A B : ℝ) : A / (N : ℝ) - B = (A - (N : ℝ) * B) / N := by
      rw [sub_div, mul_div_cancel_left₀ B hNR.ne']
    rw [hnormalize, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right h hNR.le
  refine star_le x N _ fun t ht => ?_
  choose a c ha hc hat htc hgap₁ hgap₂ using fun i => grid_round (hb' i) (e i) (t i) (ht i)
  let l (i : Fin d) := (a i : ℝ) / (base i : ℝ) ^ e i
  let u (i : Fin d) := (c i : ℝ) / (base i : ℝ) ^ e i
  have hl₀ (i : Fin d) : 0 ≤ l i := by dsimp [l]; positivity
  have hu₁ (i : Fin d) : u i ≤ 1 := by
    have hbR : (0 : ℝ) < base i := by exact_mod_cast hb' i
    apply (div_le_one (pow_pos hbR _)).mpr
    exact_mod_cast hc i
  have hlvol : (∏ i, t i) - (∏ i, l i) ≤ ∑ i, η i :=
    prod_gap univ hl₀ hat (fun i => (ht i).2) hgap₁
  have huvol : (∏ i, u i) - (∏ i, t i) ≤ ∑ i, η i :=
    prod_gap univ (fun i => (ht i).1) htc hu₁ hgap₂
  have hlcount : (boxCount x N l : ℝ) / N ≤ (boxCount x N t : ℝ) / N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (boxCount_mono x N (s := l) hat)) hNR.le
  have hucount : (boxCount x N t : ℝ) / N ≤ (boxCount x N u : ℝ) / N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (boxCount_mono x N (t := u) htc)) hNR.le
  have hlo : -(C / N) ≤ (boxCount x N l : ℝ) / N - ∏ i, l i :=
    (abs_le.mp (hgrid a ha)).1
  have hhi : (boxCount x N u : ℝ) / N - (∏ i, u i) ≤ C / N :=
    (abs_le.mp (hgrid c hc)).2
  change |(boxCount x N t : ℝ) / N - ∏ i, t i| ≤ C / N + ∑ i, η i
  exact abs_le.mpr ⟨by linarith only [hlo, hlcount, hlvol],
    by linarith only [hhi, hucount, huvol]⟩

private lemma discrepancy_tendsto_iff {d : ℕ} {base : Fin d → ℕ}
    {perm : Fin d → ℕ → ℕ → ℕ} (hb : ∀ i, 2 ≤ base i)
    (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hp : ValidDigitMaps base perm) (r L : ℕ) :
    Tendsto (starDiscrepancy (leaped base perm r L)) atTop (𝓝 0) ↔
      ∀ i, Nat.Coprime (base i) L := by
  have hbR (i : Fin d) : (1 : ℝ) < base i := by
    exact_mod_cast (show 1 < base i from hb i)
  constructor
  · intro hlim i
    by_contra hbad
    have h := ge_of_tendsto' hlim (noncoprime_lower hb hp r L i hbad)
    have hpos : (0 : ℝ) < base i := zero_lt_one.trans (hbR i)
    exact (not_le_of_gt (show (0 : ℝ) < 1 / (2 * (base i : ℝ)) by positivity)) h
  · intro hcop
    have hterm (i : Fin d) :
        Tendsto (fun m : ℕ => 1 / (base i : ℝ) ^ m) atTop (𝓝 0) := by
      have hpos : (0 : ℝ) < base i := (zero_lt_one.trans (hbR i))
      simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ (hbR i))
    have hmesh : Tendsto (fun m : ℕ => ∑ i, 1 / (base i : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [sum_const_zero] using
        tendsto_finsetSum (a := fun _ : Fin d => (0 : ℝ)) univ fun i _ => hterm i
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / 2 := by positivity
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hmesh (ε / 2) hε').exists
    rw [Real.dist_eq, sub_zero] at hm
    let C := ∏ i, (1 + ((base i : ℝ) - 1) * (m : ℝ))
    have hC : Tendsto (fun N : ℕ => C / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    filter_upwards [Metric.tendsto_nhds.mp hC (ε / 2) hε', eventually_gt_atTop (0 : ℕ)]
      with N hsmall hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (star_nonneg _ _)]
    rw [Real.dist_eq, sub_zero] at hsmall
    have h₁ := (le_abs_self _).trans_lt hsmall
    have h₂ := (le_abs_self _).trans_lt hm
    have hD := coprime_upper hb hpair hp (r := r) hcop N (fun _ => m) hN
    change starDiscrepancy (leaped base perm r L) N ≤ C / N + ∑ i, 1 / (base i : ℝ) ^ m at hD
    exact hD.trans_lt (by linarith only [h₁, h₂])

private lemma ordinary_numerator {d : ℕ} {base : Fin d → ℕ} {k e : ℕ} (i : Fin d)
    (hb : 2 ≤ base i) (hn : k + 1 < base i ^ e) :
    ordinary base k i =
      (numerator (base i) (fun _ x => x) (k + 1) e : ℝ) / (base i : ℝ) ^ e := by
  simpa [ordinary, leaped, Nat.add_comm 1 k] using
    (halton_eq_numerator (perm := fun _ _ x => x) i hb (fun _ => rfl) hn)

private lemma ordinary_one_digit {d : ℕ} {base : Fin d → ℕ} {k : ℕ} (i : Fin d)
    (hb : 2 ≤ base i) (hn : k + 1 < base i) :
    ordinary base k i = ((k + 1 : ℕ) : ℝ) / (base i : ℝ) := by
  simpa [numerator, Nat.mod_eq_of_lt hn] using
    ordinary_numerator (k := k) (e := 1) i hb (by simpa using hn)

private lemma ordinary_in_unit {d : ℕ} {base : Fin d → ℕ} (hb : ∀ i, 2 ≤ base i)
    (k : ℕ) (i : Fin d) : ordinary base k i ∈ Set.Ico (0 : ℝ) 1 := by
  exact halton_unit hb (fun _ _ => ⟨rfl, Set.bijOn_id _⟩) (1 + 1 * k) i

private lemma ordinary_projection {d N : ℕ} {base : Fin d → ℕ} {i j : Fin d}
    (hb : ∀ k, 2 ≤ base k) (hN : 0 < N) (hij : i ≠ j)
    (hi : N < base i) (hj : N < base j) :
    (∀ k < N, (base i : ℝ) * ordinary base k i = (base j : ℝ) * ordinary base k j) ∧
      (1 / 4 : ℝ) - 1 / (2 * (N : ℝ)) ≤ starDiscrepancy (ordinary base) N := by
  have hbpos (l : Fin d) : (0 : ℝ) < base l := by
    have : 0 < base l := by have := hb l; omega
    exact_mod_cast this
  constructor
  · intro k hk
    rw [ordinary_one_digit i (hb i) (by omega), ordinary_one_digit j (hb j) (by omega)]
    rw [mul_div_cancel₀ _ (hbpos i).ne', mul_div_cancel₀ _ (hbpos j).ne']
  · classical
    let t (l : Fin d) := if l ∈ ({i, j} : Finset (Fin d)) then (1 / 2 : ℝ) else 1
    have ht (l : Fin d) : t l ∈ Set.Icc 0 1 := by
      by_cases hl : l ∈ ({i, j} : Finset (Fin d))
      · simp only [t, if_pos hl]
        norm_num
      · simp only [t, if_neg hl]
        norm_num
    have hprod : ∏ l, t l = 1 / 4 := by
      rw [show t = fun l => if l ∈ ({i, j} : Finset (Fin d)) then
        (1 / 2 : ℝ) else 1 from rfl, Fintype.prod_ite_mem]
      simp [hij]
      norm_num
    have hcnt : N / 2 ≤ boxCount (ordinary base) N t := by
      rw [← card_range (N / 2)]
      unfold boxCount
      apply card_le_card
      intro k hk
      have hk' := mem_range.mp hk
      have hh (l : Fin d) (hl : N < base l) : ordinary base k l < 1 / 2 := by
        rw [ordinary_one_digit l (hb l) (by omega)]
        apply (div_lt_div_iff₀ (hbpos l) (by norm_num : (0 : ℝ) < 2)).2
        rw [one_mul]
        exact_mod_cast (show (k + 1) * 2 < base l by omega)
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun l => ?_⟩
      by_cases hl : l ∈ ({i, j} : Finset (Fin d))
      · simp only [t, if_pos hl]
        rcases (show l = i ∨ l = j by simpa using hl) with rfl | rfl
        · exact hh _ hi
        · exact hh _ hj
      · simpa only [t, if_neg hl] using (ordinary_in_unit hb k l).2
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hfloor : (N : ℝ) - 1 ≤ 2 * (boxCount (ordinary base) N t : ℝ) := by
      have h : N ≤ 2 * boxCount (ordinary base) N t + 1 := by omega
      have h' : (N : ℝ) ≤ 2 * (boxCount (ordinary base) N t : ℝ) + 1 := by
        exact_mod_cast h
      linarith
    have hstar := discrepancy_le_star (ordinary base) N t ht
    rw [hprod] at hstar
    apply le_trans _ ((le_abs_self _).trans hstar)
    have hratio : (1 / 2 : ℝ) - 1 / (2 * (N : ℝ)) ≤
        (boxCount (ordinary base) N t : ℝ) / N := by
      apply (le_div_iff₀ hN').2
      have hcancel : (1 / (2 * (N : ℝ))) * N = (1 / 2 : ℝ) := by field_simp
      rw [sub_mul, hcancel]
      linarith
    linarith

private lemma ordinary_lt_rational {d : ℕ} {base : Fin d → ℕ} {k e u v : ℕ}
    (i : Fin d) (hb : 2 ≤ base i) (hn : k + 1 < base i ^ e) (hv : 0 < v) :
    ordinary base k i < (u : ℝ) / v ↔
      numerator (base i) (fun _ x => x) (k + 1) e * v < u * base i ^ e := by
  have hb' : (0 : ℝ) < base i := by exact_mod_cast (show 0 < base i by omega)
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [ordinary_numerator i hb hn, div_lt_div_iff₀ (pow_pos hb' _) hv']
  norm_cast

private lemma boxCount_two {b c N u v w z : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hNb : N < b ^ 2) (hNc : N < c ^ 2) (hv : 0 < v) (hz : 0 < z) :
    boxCount (ordinary (fun i : Fin 2 => if i = 0 then b else c)) N
      (fun i => if i = 0 then (u : ℝ) / v else (w : ℝ) / z) =
      Nat.count (fun k =>
        numerator b (fun _ x => x) (k + 1) 2 * v < u * b ^ 2 ∧
        numerator c (fun _ x => x) (k + 1) 2 * z < w * c ^ 2) N := by
  rw [Nat.count_eq_card_filter_range]
  unfold boxCount
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  refine and_congr_right fun hk => ?_
  let base (i : Fin 2) := if i = 0 then b else c
  have hb' : 2 ≤ base 0 := by simpa [base] using hb
  have hc' : 2 ≤ base 1 := by simpa [base] using hc
  have hk0 : k + 1 < base 0 ^ 2 := by
    simpa [base] using (show k + 1 < b ^ 2 by omega)
  have hk1 : k + 1 < base 1 ^ 2 := by
    simpa [base] using (show k + 1 < c ^ 2 by omega)
  rw [Fin.forall_fin_two]
  simpa [base] using and_congr
    (ordinary_lt_rational (u := u) (v := v) 0 hb' hk0 hv)
    (ordinary_lt_rational (u := w) (v := z) 1 hc' hk1 hz)

private lemma count_41_43 :
    boxCount (ordinary (fun i : Fin 2 => if i = 0 then 41 else 43)) 500
      (fun i => if i = 0 then 3 / 4 else 2 / 5) = 190 := by
  have h := @boxCount_two 41 43 500 3 4 2 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  decide +kernel

private lemma count_59_61 :
    boxCount (ordinary (fun i : Fin 2 => if i = 0 then 59 else 61)) 1000
      (fun i => if i = 0 then 7 / 10 else 3 / 10) = 297 := by
  have h := @boxCount_two 59 61 1000 7 10 3 10 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  decide +kernel

end OMA.HaltonProof

theorem OMA.solution : type_of% @OMA.S_mo_97700.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d base perm r L hb hpair hp hL
    refine ⟨?_, ?_, ?_⟩
    · intro hcop
      exact ⟨OMA.HaltonProof.elementary_residue hb hpair hp hcop,
        OMA.HaltonProof.coprime_upper hb hpair hp hcop⟩
    · intro i hi N _
      exact OMA.HaltonProof.noncoprime_lower hb hp r L i hi N
    · exact OMA.HaltonProof.discrepancy_tendsto_iff hb hpair hp r L
  · intro d N base i j hb hN hij hi hj
    exact OMA.HaltonProof.ordinary_projection hb hN hij hi hj
  · exact OMA.HaltonProof.count_41_43
  · exact OMA.HaltonProof.count_59_61
