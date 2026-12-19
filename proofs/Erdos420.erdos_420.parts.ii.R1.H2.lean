import OMAReductions.R_Erdos420_erdos_420_parts_ii_R1
import Mathlib

/-
## A uniform upper sieve to the left of rough anchors in Erdős 420(ii)

Write the left-hand point as k·u − r = d·q, with q prime. Work directly
modulo M·d with an indicator for the two required congruences. Summing that
indicator over r before estimating it avoids any loss from common factors
of k·M and d. Each sieve prime above the upper cut excludes exactly one
residue for each offset and one more for r.

The upper sieve is obtained by squaring a sum of products of centered
periodic functions, restricted to small squarefree periods. On survivors
the test sum equals its diagonal mass. Distinct products have mean zero
against one another by the Chinese remainder theorem. The logarithmic
first moment controls the mass lost in the truncation.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos420.erdos_420.parts.ii.R1.lean
namespace BlockSieve
open Finset Filter

private noncomputable def window (n : ℕ) : ℕ := ⌊Real.log (n : ℝ)⌋₊
private def ModulusOK (b : Finset ℕ) (X M a : ℕ) : Prop :=
  0 < M ∧ a < M ∧ Squarefree M ∧ (M : ℝ) ≤ (X : ℝ) ^ (1 / 64 : ℝ) ∧
    (∀ q ∈ M.primeFactors, (q : ℝ) ≤ Real.log X / 2) ∧
    ∀ j ∈ b, (a + j).Coprime M

private def anchors (X M a : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun u ↦ u % M = a)

private noncomputable def roughAnchors (b : Finset ℕ) (ρ : ℝ) (X M a : ℕ) : Finset ℕ := by
  classical
  exact (anchors X M a).filter (fun u ↦
    ∀ j ∈ b, ∀ p ∈ (u + j).primeFactors, (X : ℝ) ^ ρ < (p : ℝ))

private noncomputable def scale (b : Finset ℕ) (X M : ℕ) : ℝ :=
  (X : ℝ) / ((M : ℝ) * (1 + Real.log X) ^ b.card)

private noncomputable def span (k X : ℕ) : ℕ := window (4 * k * X) + 1

private noncomputable def lowCut (b : Finset ℕ) (X : ℕ) : ℕ :=
  ⌊(Real.log (Real.log (X : ℝ))) ^ (b.card + 3)⌋₊ + 1

private noncomputable def highCut (X : ℕ) : ℕ := ⌊(Real.log (X : ℝ)) ^ 2⌋₊ + 1

private noncomputable def leftWindow (k X u : ℕ) : Finset ℕ :=
  Ioc (k * u - span k X) (k * u)

private def HasCofactor (x d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ x < p ^ 2 ∧ x = d * p

private noncomputable def pairCount (b : Finset ℕ) (ρ : ℝ) (k X M a d : ℕ) : ℕ := by
  classical
  exact ∑ u ∈ roughAnchors b ρ X M a,
    ((leftWindow k X u).filter (fun x ↦ HasCofactor x d)).card

private def Goal : Prop :=
  ∀ (b : Finset ℕ), (∀ j ∈ b, 0 < j) →
    ∀ (k : ℕ), 0 < k → ∀ ρ η : ℝ, 0 < ρ → 0 < η →
      ∀ᶠ X : ℕ in atTop, ∀ M a : ℕ, ModulusOK b X M a →
        ∀ d ∈ Ioc (lowCut b X) (highCut X),
          (pairCount b ρ k X M a d : ℝ) ≤
            η * scale b X M * ((lowCut b X : ℝ) / d + 1 / (1 + Real.log (highCut X)))

/-- The arithmetic estimate at one upper sieve level. -/
private def Core : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (b : Finset ℕ), (∀ j ∈ b, 0 < j) →
  ∀ (k : ℕ), 0 < k → ∀ (ρ : ℝ) (X M a d z : ℕ),
    ModulusOK b X M a → 0 < d → d ≤ highCut X → 0 < X → 2 ≤ z →
    2 * (b.card + 1) ≤ highCut X →
    (∀ j ∈ b, k * j + span k X ≤ highCut X) → k ≤ highCut X →
    (∀ p ∈ M.primeFactors, p ≤ highCut X) →
    (z : ℝ) ≤ (X : ℝ) ^ ρ → d * z + span k X < X →
    (pairCount b ρ k X M a d : ℝ) ≤
      (3 * (X : ℝ) / M * ((span k X : ℝ) / d + 1)) *
        (C * ((1 + Real.log (highCut X)) / Real.log z)) ^ (b.card + 1) +
      (span k X : ℝ) * (M * (d : ℝ)) * ((z : ℝ) ^ (8 * (b.card + 1))) ^ 4

/- An elementary upper bound sieve by orthogonal periodic functions.
The extra periodic factor records the simultaneously required congruences. -/

private def period (s : Finset ℕ) := ∏ p ∈ s, p

private lemma period_pos {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) :
    0 < period s := prod_pos fun p hp ↦ (h p hp).pos

private lemma period_le {s t : Finset ℕ} (hs : 0 < period (s ∩ t)) :
    period (s ∪ t) ≤ period s * period t := by
  unfold period at *
  rw [← prod_union_inter]
  exact Nat.le_mul_of_pos_right _ hs

private lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    (f g : ℕ → ℝ) :
    (∑ t ∈ range (m * n), f (t % m) * g (t % n)) =
      (∑ i ∈ range m, f i) * (∑ j ∈ range n, g j) := by
  let e (t : ℕ) := (t % m, t % n)
  have he : Set.MapsTo e (range (m*n)) (↑(range m ×ˢ range n) : Set (ℕ × ℕ)) := by
    intro t _
    change e t ∈ range m ×ˢ range n
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), mem_range.mpr (Nat.mod_lt _ hn)⟩
  have hi : Set.InjOn e (range (m*n)) := by
    intro a ha b hb hab
    have hc : a ≡ b [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (a := a) (b := b) h).mp
        (And.intro (congrArg Prod.fst hab) (congrArg Prod.snd hab))
    exact hc.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have hsur := surjOn_of_injOn_of_card_le _ he hi (by simp)
  rw [sum_mul_sum, ← sum_product']
  apply sum_bij (fun a _ ↦ e a)
  · exact fun _ ha ↦ he ha
  · exact fun _ ha _ hb ↦ hi ha hb
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := hsur hb
    exact ⟨a, ha, rfl⟩
  · intros; rfl

private noncomputable def tensor (W : ℕ) (g : ℕ → ℝ) (s : Finset ℕ)
    (f : ℕ → ℕ → ℝ) (t : ℕ) :=
  g (t % W) * ∏ p ∈ s, f p (t % p)

private lemma tensor_mod (W : ℕ) (g : ℕ → ℝ) (s : Finset ℕ)
    (f : ℕ → ℕ → ℝ) (t : ℕ) :
    tensor W g s f (t % (W * period s)) = tensor W g s f t := by
  unfold tensor
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right W _)]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h : p ∣ W * period s := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _
  rw [Nat.mod_mod_of_dvd _ h]

private lemma tensor_sum {W : ℕ} (hW : 0 < W) (g : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ p ∈ s, Nat.Coprime p W) :
    ∑ t ∈ range (W * period s), tensor W g s f t =
      (∑ i ∈ range W, g i) * ∏ p ∈ s, ∑ i ∈ range p, f p i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [tensor, period, prod_empty, mul_one]
    exact sum_congr rfl fun t ht ↦ by rw [Nat.mod_eq_of_lt (mem_range.mp ht)]
  | @insert p s hp ih =>
    have hps := hs p (mem_insert_self _ _)
    have hsub : s ⊆ insert p s := subset_insert p s
    have hs' := fun q hq ↦ hs q (hsub hq)
    have hc' := fun q hq ↦ hc q (hsub hq)
    have hcop : p.Coprime (W * period s) := by
      refine (hc p (mem_insert_self _ _)).mul_right (Nat.Coprime.prod_right ?_)
      exact fun q hq ↦ (Nat.coprime_primes hps (hs' q hq)).mpr (by rintro rfl; contradiction)
    have he : W * period (insert p s) = p * (W * period s) := by
      unfold period
      rw [prod_insert hp, mul_left_comm]
    rw [he, prod_insert hp]
    refine Eq.trans ?_ ((crt_sum hps.pos (Nat.mul_pos hW (period_pos hs')) hcop
      (f p) (tensor W g s f)).trans ?_)
    · refine sum_congr rfl (fun t _ ↦ ?_)
      rw [tensor_mod, tensor, tensor, prod_insert hp, mul_left_comm]
    · rw [ih hs' hc', mul_left_comm]

private lemma blocks_le {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ)
    (hper : ∀ i, g (i % m) = g i) (h : ∀ i, g i ≤ 1) (L : ℕ) :
    ∑ t ∈ range L, g t ≤ (↑(L / m) : ℝ) * (∑ t ∈ range m, g t) + m := by
  have hrep (a t : ℕ) : g (m*a + t) = g t := by
    rw [← hper (m*a+t), Nat.mul_add_mod, hper]
  have hblock (a : ℕ) : ∑ t ∈ range (m*a), g t = (a : ℝ) * (∑ t ∈ range m, g t) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp_rw [hrep]
      simp [add_mul]
  conv_lhs => rw [← Nat.div_add_mod L m]
  rw [sum_range_add, hblock]
  refine add_le_add_right ((sum_le_sum (fun i _ ↦ h (m * (L / m) + i))).trans ?_) _
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.mod_lt L hm).le

private def cuts (P : Finset ℕ) (Y : ℕ) :=
  P.powerset.filter fun s ↦ period s ≤ Y

private lemma cuts_sub {P s : Finset ℕ} {Y : ℕ} (h : s ∈ cuts P Y) :
    s ⊆ P := mem_powerset.mp (mem_filter.mp h).1

private lemma cuts_prime {P s : Finset ℕ} {Y : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (h : s ∈ cuts P Y) : ∀ p ∈ s, Nat.Prime p := fun p hq ↦ hp p (cuts_sub h hq)

private lemma cuts_inj {P : Finset ℕ} (Y : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn period (cuts P Y) := by
  intro s hs t ht he
  exact (Nat.primeFactors_prod (cuts_prime hp hs)).symm.trans <|
    (congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (cuts_prime hp ht))

private lemma cuts_card {P : Finset ℕ} (Y : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (cuts P Y).card ≤ Y := by
  have hm : Set.MapsTo period (cuts P Y) (Ioc 0 Y) :=
    fun _ hs ↦ mem_Ioc.mpr ⟨period_pos (cuts_prime hp hs), (mem_filter.mp hs).2⟩
  simpa using card_le_card_of_injOn _ hm (cuts_inj Y hp)

private noncomputable def paired (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (p i : ℕ) :=
  (if p ∈ s then f p i else 1) * (if p ∈ t then f p i else 1)

private lemma paired_sum {s t : Finset ℕ} {w : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (h₁ : ∀ p ∈ s ∪ t, ∑ i ∈ range p, f p i = 0)
    (h₂ : ∀ p ∈ s ∪ t, ∑ i ∈ range p, f p i * f p i = p * w p) :
    (∏ p ∈ s ∪ t, ∑ i ∈ range p, paired s t f p i) =
      if s = t then (period s : ℝ) * ∏ p ∈ s, w p else 0 := by
  split
  · next he =>
    subst t
    rw [union_idempotent, period, Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    simpa only [paired, if_pos hp] using h₂ p (mem_union_left _ hp)
  · next he =>
    obtain ⟨p,hp⟩ : ∃ p, ¬ (p ∈ s ↔ p ∈ t) := by
      by_contra! h
      exact he (Finset.ext h)
    have hpt : p ∈ s ∪ t := by simp only [mem_union]; tauto
    apply prod_eq_zero hpt
    by_cases h : p ∈ s
    · have h' : p ∉ t := fun ht ↦ hp (iff_of_true h ht)
      simpa only [paired, if_pos h, if_neg h', mul_one] using h₁ p hpt
    · have h' : p ∈ t := by tauto
      simpa only [paired, if_pos h', if_neg h, one_mul] using h₁ p hpt

private lemma paired_estimate {P s t : Finset ℕ} {W Y : ℕ}
    (hs : s ∈ cuts P Y) (ht : t ∈ cuts P Y) (hW : 0 < W)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : ∀ p ∈ P, Nat.Coprime p W)
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {g : ℕ → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
    {f : ℕ → ℕ → ℝ}
    (hf : ∀ p ∈ P, ∀ i, |f p i| ≤ 1)
    (h₁ : ∀ p ∈ P, ∑ i ∈ range p, f p i = 0)
    (h₂ : ∀ p ∈ P, ∑ i ∈ range p, f p i * f p i = p * w p)
    (L : ℕ) :
    (∑ i ∈ range L, g (i % W) * ((∏ p ∈ s, f p (i % p)) * (∏ p ∈ t, f p (i % p)))) ≤
      (if s = t then ((L : ℝ) / W) * (∑ i ∈ range W, g i) * (∏ p ∈ s, w p) else 0)
       + (W : ℝ) * Y ^ 2 := by
  have sub : s ∪ t ⊆ P := union_subset (cuts_sub hs) (cuts_sub ht)
  have ps := fun p hu ↦ hp p (sub hu)
  have hf' (i : ℕ) : tensor W g (s ∪ t) (paired s t f) i ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [tensor, abs_mul, Finset.abs_prod, abs_of_nonneg (hg _).1]
    refine mul_le_one₀ (hg _).2 (prod_nonneg fun _ _ ↦ abs_nonneg _) <|
      prod_le_one (fun _ _ ↦ abs_nonneg _) ?_
    intro p hu
    have hu' := hf p (sub hu) (i % p)
    rw [paired, abs_mul]
    exact mul_le_one₀ (by split <;> simp [hu']) (abs_nonneg _) (by split <;> simp [hu'])
  have hb := blocks_le (Nat.mul_pos hW (period_pos ps)) _
    (tensor_mod W g _ (paired s t f)) hf' L
  rw [tensor_sum hW g _ _ ps (fun p hu ↦ hc p (sub hu)),
    paired_sum (fun p hu ↦ h₁ p (sub hu)) (fun p hu ↦ h₂ p (sub hu))] at hb
  simp only [tensor, paired, prod_mul_distrib, prod_ite_mem,
    inter_eq_right.mpr (subset_union_left (s₂ := t) (s₁ := s)),
    inter_eq_right.mpr (subset_union_right (s₂ := t) (s₁ := s))] at hb
  refine hb.trans (add_le_add ?_ ?_)
  · split
    · next he =>
      subst t
      rw [union_idempotent]
      have h' : (↑(L / (W * period s)) : ℝ) * (period s : ℝ) ≤ L / (W : ℝ) := by
        rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm (period s : ℝ)]
        exact_mod_cast Nat.div_mul_le_self L (W * period s)
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h' (sum_nonneg fun i _ ↦ (hg i).1))
        (prod_nonneg fun p hu ↦ hw p (cuts_sub hs hu)))
    · simp
  · have hi : s ∩ t ⊆ P := inter_subset_left.trans (cuts_sub hs)
    have he := (period_le (s := s) (t := t) (period_pos fun p hu ↦ hp p (hi hu))).trans
      (Nat.mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2)
    rw [Nat.cast_mul, sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

private noncomputable def mass (P : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ) :=
  ∑ s ∈ cuts P Y, ∏ p ∈ s, w p

private lemma one_le_mass {P : Finset ℕ} {Y : ℕ} {w : ℕ → ℝ}
    (hY : 0 < Y) (hw : ∀ p ∈ P, 0 ≤ w p) : 1 ≤ mass P Y w := by
  have he : ∅ ∈ cuts P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simpa [period] using (show 1 ≤ Y from hY)⟩
  simpa [mass] using single_le_sum (f := fun s ↦ ∏ p ∈ s, w p)
    (fun s hs ↦ prod_nonneg fun p hu ↦ hw p (cuts_sub hs hu)) he

private lemma upper {P U : Finset ℕ} {W Y L : ℕ}
    (hU : U ⊆ range L) (hW : 0 < W) (hY : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : ∀ p ∈ P, Nat.Coprime p W)
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {g : ℕ → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
    {f : ℕ → ℕ → ℝ}
    (hf : ∀ p ∈ P, ∀ i, |f p i| ≤ 1)
    (h₁ : ∀ p ∈ P, ∑ i ∈ range p, f p i = 0)
    (h₂ : ∀ p ∈ P, ∑ i ∈ range p, f p i * f p i = p * w p)
    (h₃ : ∀ i ∈ U, g (i % W) = 1)
    (h₄ : ∀ i ∈ U, ∀ p ∈ P, f p (i % p) = w p) :
    (U.card : ℝ) ≤ ((L : ℝ) / W) * (∑ i ∈ range W, g i) / mass P Y w
       + (W : ℝ) * Y ^ 4 := by
  let S := cuts P Y
  let h (s : Finset ℕ) (i : ℕ) := ∏ p ∈ s, f p (i % p)
  let A := mass P Y w
  have hA : 1 ≤ A := one_le_mass hY hw
  have ha : 0 < A := zero_lt_one.trans_le hA
  let B := ((L : ℝ) / W) * (∑ i ∈ range W, g i)
  apply (mul_le_mul_iff_left₀ (show 0 < A ^ 2 by positivity)).mp
  calc
    _ = ∑ i ∈ U, g (i % W) * (∑ s ∈ S, h s i) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [h₃ i hi, one_mul]
      congr 1
      exact sum_congr rfl fun s hs ↦ prod_congr rfl fun p hu ↦ (h₄ i hi p (cuts_sub hs hu)).symm
    _ ≤ ∑ i ∈ range L, g (i % W) * (∑ s ∈ S, h s i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hU fun i _ _ ↦ mul_nonneg (hg _).1 (sq_nonneg _)
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ i ∈ range L, g (i % W) * (h s i * h t i) := by
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((if s = t then B * ∏ p ∈ s, w p else 0)
        + (W : ℝ) * Y ^ 2) :=
      sum_le_sum fun _ hs ↦ sum_le_sum fun _ ht ↦ paired_estimate hs ht hW hp hc hw hg hf h₁ h₂ L
    _ = B * A + (S.card : ℝ) ^ 2 * W * (Y : ℝ) ^ 2 := by
      simp_rw [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl (g := fun s ↦ B * ∏ p ∈ s, w p)
        (fun s hs ↦ if_pos hs), ← mul_sum]
      change B * A + _ = _
      ring
    _ ≤ B * A + (W : ℝ) * Y ^ 4 := by
      refine add_le_add_right ?_ _
      have hsc : (S.card : ℝ) ≤ Y := by exact_mod_cast cuts_card Y hp
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsc 2)
          (by positivity)) (by positivity)) (by ring_nf; exact le_rfl)
    _ ≤ (B / A + W * (Y : ℝ) ^ 4) * A ^ 2 := by
      rw [add_mul, show B / A * A ^ 2 = B * A by field_simp]
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)) _

/- Restricting to small squarefree products costs only a bounded factor.
The first moment of their logarithms suffices. -/

private lemma log_weight {P : Finset ℕ} {z : ℕ} (hP : P ⊆ Nat.primesLE z)
    (hz : 1 ≤ z) :
    ∑ p ∈ P, Real.log p / p ≤ 2 * Real.log z := by
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hfac : P ⊆ z.factorial.primeFactors := by
    intro p hp
    obtain ⟨hl, hq⟩ := Nat.mem_primesLE.mp (hP hp)
    exact Nat.mem_primeFactors.mpr ⟨hq, hq.dvd_factorial.mpr hl, z.factorial_ne_zero⟩
  apply (mul_le_mul_iff_right₀ hz').mp
  calc
    _ ≤ 2 * ∑ p ∈ P, (z.factorial.factorization p : ℝ) * Real.log p := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hl, hq⟩ := Nat.mem_primesLE.mp (hP hp)
      have hd : z / p ≤ z.factorial.factorization p := by
        rw [Nat.factorization_factorial hq (by omega : Nat.log p z < Nat.log p z + 2)]
        have h₁ : 1 ∈ Ico 1 (Nat.log p z + 2) := by simp
        simpa using single_le_sum (f := fun i ↦ z / p ^ i) (fun _ _ ↦ Nat.zero_le _) h₁
      have ha := Nat.mod_lt z hq.pos
      have hb := Nat.div_add_mod z p
      have hc : p ≤ z / p * p := by
        simpa using Nat.mul_le_mul_right p (Nat.one_le_div_iff hq.pos |>.mpr hl)
      have hd' := Nat.mul_le_mul_right p hd
      rw [mul_comm p] at hb
      have he : z ≤ 2 * z.factorial.factorization p * p := by rw [mul_assoc]; omega
      have he' : (z : ℝ) ≤ 2 * (z.factorial.factorization p : ℝ) * p := by exact_mod_cast he
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hq.pos)]
      exact (mul_le_mul_of_nonneg_right he' (Real.log_natCast_nonneg p)).trans_eq (by ring)
    _ ≤ 2 * Real.log z.factorial := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hfac fun p _ _ ↦
        mul_nonneg (by positivity) (Real.log_natCast_nonneg p)) (by norm_num)
    _ ≤ 2 * Real.log ((z : ℝ) ^ z) := by
      gcongr
      · exact_mod_cast z.factorial_le_pow
    _ = _ := by rw [Real.log_pow]; ring

private lemma first_moment (P : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, w p) * ∑ p ∈ s, Real.log p) =
      (∏ p ∈ P, (1 + w p)) * (∑ p ∈ P, w p / (1 + w p) * Real.log p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have hp := hw p (mem_insert_self _ _)
    have hne : 1 + w p ≠ 0 := by positivity
    rw [sum_powerset_insert h, prod_insert h, sum_insert h,
      ih (fun q hq ↦ hw q (mem_insert_of_mem hq))]
    have hs (s : Finset ℕ) (hm : s ∈ P.powerset) : p ∉ s :=
      fun ha ↦ h (mem_powerset.mp hm ha)
    have haux : (∑ s ∈ P.powerset, (∏ q ∈ insert p s, w q) *
        ∑ q ∈ insert p s, Real.log q) =
      w p * Real.log p * (∑ s ∈ P.powerset, ∏ q ∈ s, w q) +
        w p * (∑ s ∈ P.powerset, (∏ q ∈ s, w q) * ∑ q ∈ s, Real.log q) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hm ↦ ?_
      rw [prod_insert (hs s hm), sum_insert (hs s hm)]
      ring
    rw [haux, ih (fun q hq ↦ hw q (mem_insert_of_mem hq)), ← prod_one_add]
    field_simp
    ring

private lemma truncated_mass {P : Finset ℕ} {z k : ℕ} {w : ℕ → ℝ}
    (hP : P ⊆ Nat.primesLE z) (hz : 2 ≤ z) (hk : 0 < k)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hw' : ∀ p ∈ P, w p / (1 + w p) ≤ (k : ℝ) / p) :
    ∏ p ∈ P, (1 + w p) ≤ 2 * mass P (z ^ (8 * k)) w := by
  let Y := z ^ (8 * k)
  let A := ∏ p ∈ P, (1 + w p)
  let B := (k : ℝ) * Real.log z
  have hb : 0 < B := mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hz))
  have ha : 0 ≤ A := prod_nonneg fun p hp ↦ add_nonneg zero_le_one (hw p hp)
  have he : (∑ s ∈ P.powerset, (∏ p ∈ s, w p) * ∑ p ∈ s, Real.log p) ≤ A * (2 * B) := by
    rw [first_moment P hw]
    apply mul_le_mul_of_nonneg_left _ ha
    calc
      _ ≤ (k : ℝ) * ∑ p ∈ P, Real.log p / p := by
        rw [mul_sum]
        exact sum_le_sum fun p hp ↦
          (mul_le_mul_of_nonneg_right (hw' p hp) (Real.log_natCast_nonneg p)).trans_eq (by ring)
      _ ≤ k * (2 * Real.log z) := mul_le_mul_of_nonneg_left (log_weight hP (by omega)) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hu : A * (8 * B) ≤ mass P Y w * (8 * B) + A * (2 * B) := by
    refine le_trans ?_ (add_le_add_right he _)
    unfold A mass cuts
    rw [prod_one_add, sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro s hs
    have hsub := mem_powerset.mp hs
    have hp : ∀ p ∈ s, Nat.Prime p := fun p h ↦ (Nat.mem_primesLE.mp (hP (hsub h))).2
    have hpos : 0 ≤ ∏ p ∈ s, w p := prod_nonneg fun p h ↦ hw p (hsub h)
    split
    · exact le_add_of_nonneg_right (mul_nonneg hpos (sum_nonneg fun p _ ↦
        Real.log_natCast_nonneg p))
    · next hn =>
      rw [zero_mul, zero_add]
      apply mul_le_mul_of_nonneg_left _ hpos
      have hlog := Real.log_le_log (x := (Y : ℝ)) (y := (period s : ℝ))
        (by unfold Y; positivity) (by exact_mod_cast le_of_not_ge hn)
      unfold period Y at hlog
      rw [Nat.cast_prod, Real.log_prod (fun p h ↦ Nat.cast_ne_zero.mpr (hp p h).ne_zero),
        Nat.cast_pow, Real.log_pow] at hlog
      push_cast at hlog
      exact le_trans (le_of_eq (by dsimp [B]; ring)) hlog
  have hh : A ≤ 2 * mass P Y w := by
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith only [hu, mul_nonneg ha hb.le]
  exact hh

/- Elementary product estimates, sufficient for arbitrary fixed dimension. -/

private noncomputable def euler (p : ℕ) := (p : ℝ) / (p - 1 : ℝ)
private noncomputable def correction (p : ℕ) := (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)

private lemma euler_ge {p : ℕ} (hp : Nat.Prime p) : 1 ≤ euler p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

private lemma correction_bound (y : ℕ) (hy : 1 ≤ y) :
    ∏ p ∈ Nat.primesLE y, correction p ≤ 2 := by
  have hf (p : ℕ) (hp : p ∈ Icc 2 y) : 1 ≤ correction p := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact (one_le_div (by nlinarith : 0 < (p : ℝ) ^ 2 - 1)).mpr (by linarith)
  have he (n : ℕ) (h : 1 ≤ n) :
      ∏ p ∈ Icc 2 n, correction p = 2 * n / ((n : ℝ) + 1) := by
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [prod_Icc_succ_top (show 2 ≤ n + 1 by omega), ih, correction]
      push_cast
      have h' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < ((n : ℝ) + 1)^2 - 1 := by nlinarith
      field_simp
      ring
  have sub : Nat.primesLE y ⊆ Icc 2 y := fun p hp ↦
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
  refine (prod_le_prod_of_subset_of_one_le sub
    (fun p hp ↦ zero_le_one.trans (hf p (sub hp))) (fun p hp _ ↦ hf p hp)).trans ?_
  rw [he y hy, div_le_iff₀ (by positivity)]
  linarith

private lemma euler_upper (y : ℕ) (hy : 2 ≤ y) :
    ∏ p ∈ Nat.primesLE y, euler p ≤ 32 * (1 + Real.log y) := by
  let P := Nat.primesLE y
  let w (p : ℕ) := (p : ℝ)⁻¹
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hw' (p : ℕ) (_hp : p ∈ P) : w p / (1 + w p) ≤ ((1 : ℕ) : ℝ) / p := by
    rw [Nat.cast_one, one_div]
    exact div_le_self (hw p) (le_add_of_nonneg_right (hw p))
  have hmass (Y : ℕ) : mass P Y w ≤ 1 + Real.log Y := by
    have hpr : ∀ p ∈ P, Nat.Prime p := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
    have him : (cuts P Y).image period ⊆ Icc 1 Y := by
      intro n hn
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨period_pos (cuts_prime hpr hs), (mem_filter.mp hs).2⟩
    calc
      _ = ∑ n ∈ (cuts P Y).image period, w n := by
        rw [sum_image (cuts_inj Y hpr)]
        simp only [mass, w, period, prod_inv_distrib, Nat.cast_prod]
      _ ≤ ∑ n ∈ Icc 1 Y, w n :=
        sum_le_sum_of_subset_of_nonneg him fun n _ _ ↦ hw n
      _ = (harmonic Y : ℝ) := by simp [harmonic_eq_sum_Icc, w]
      _ ≤ _ := harmonic_le_one_add_log Y
  have h₁ := (truncated_mass (P := P) (k := 1) (Subset.refl _) hy Nat.one_pos
    (fun p _ ↦ hw p) hw').trans (mul_le_mul_of_nonneg_left (hmass _) (by norm_num))
  calc
    _ = (∏ p ∈ P, correction p) * ∏ p ∈ P, (1 + w p) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      have ha : 0 < (p : ℝ)^2 - 1 := by nlinarith
      have hb : 0 < (p : ℝ) - 1 := by linarith
      unfold euler correction w
      field_simp
      ring
    _ ≤ 2 * (2 * (1 + Real.log ((↑(y ^ (8 * 1)) : ℝ)))) :=
      mul_le_mul (correction_bound y (by omega)) h₁
        (prod_nonneg fun p _ ↦ add_nonneg zero_le_one (hw p)) (by norm_num)
    _ ≤ _ := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      linarith

private def roughSet (z : ℕ) (P : Finset ℕ) :=
  (Icc 1 z).filter fun n ↦ ∀ p ∈ P, ¬p ∣ n

private noncomputable def harmonicMass (z : ℕ) (P : Finset ℕ) :=
  ∑ n ∈ roughSet z P, (n : ℝ)⁻¹

private lemma harmonic_step (z : ℕ) (P : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    harmonicMass z P ≤ harmonicMass z (insert p P) * euler p := by
  let U := (roughSet z P).filter (p ∣ ·)
  let f (n : ℕ) := n / p
  have hdiv {n : ℕ} (hn : n ∈ U) : p ∣ n := (mem_filter.mp hn).2
  have hs : U.image f ⊆ roughSet z P := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨h, hf⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hpos, hle⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos (hdiv hn)) hp.pos,
      (Nat.div_le_self _ _).trans hle⟩,
      fun q hq hqd ↦ hf q hq (hqd.trans (Nat.div_dvd_of_dvd (hdiv hn)))⟩
  have hi : Set.InjOn f U := by
    intro m hm n hn he
    exact (Nat.eq_mul_of_div_eq_right (hdiv hm) he).trans (Nat.mul_div_cancel' (hdiv hn))
  have ht : (∑ n ∈ U, (n : ℝ)⁻¹) * p ≤ harmonicMass z P := by
    calc
      _ = ∑ n ∈ U.image f, (n : ℝ)⁻¹ := by
        rw [sum_mul, sum_image hi]
        apply sum_congr rfl
        intro n hn
        have hcast : (n : ℝ) = p * (f n : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (hdiv hn)).symm
        have hpn := hp.ne_zero
        rw [hcast, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpn), mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
  have he : harmonicMass z P = (∑ n ∈ U, (n : ℝ)⁻¹) + harmonicMass z (insert p P) := by
    have hset : (roughSet z P).filter (fun n ↦ ¬p ∣ n) = roughSet z (insert p P) := by
      ext n
      simp only [roughSet, mem_filter, forall_mem_insert]
      tauto
    unfold harmonicMass
    rw [← hset]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hpos : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [euler, ← mul_div_assoc, le_div_iff₀ (by linarith)]
  nlinarith only [ht, congrArg (· * (p : ℝ)) he]

private lemma euler_lower (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∏ p ∈ Nat.primesLE z, euler p := by
  have iter (P : Finset ℕ) (h : ∀ p ∈ P, Nat.Prime p) :
      harmonicMass z ∅ ≤ harmonicMass z P * ∏ p ∈ P, euler p := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hp ih =>
      have h' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ h q (mem_insert_of_mem hq)
      rw [prod_insert hp, ← mul_assoc]
      exact (ih h').trans (mul_le_mul_of_nonneg_right
        (harmonic_step z P p (h p (mem_insert_self _ _)))
        (prod_nonneg fun q hq ↦ zero_le_one.trans (euler_ge (h' q hq))))
  have he : roughSet z (Nat.primesLE z) = {1} := by
    ext n
    rw [roughSet, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hn, hu⟩, h⟩
      by_contra ht
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ht
      exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans hu, hp⟩) hd
    · rintro rfl
      exact ⟨⟨le_rfl, hz⟩, fun p hp hd ↦
        (Nat.mem_primesLE.mp hp).2.ne_one (Nat.dvd_one.mp hd)⟩
  have h := iter (Nat.primesLE z) fun _ hp ↦ (Nat.mem_primesLE.mp hp).2
  unfold harmonicMass at h
  rw [he, sum_singleton, Nat.cast_one, inv_one, one_mul] at h
  refine le_trans ?_ h
  simpa [harmonic_eq_sum_Icc, roughSet] using log_le_harmonic_floor z (by positivity)

private def band (y z : ℕ) := Nat.primesLE z \ Nat.primesLE y

private lemma in_band {p y z : ℕ} (h : p ∈ band y z) :
    p.Prime ∧ y < p ∧ p ≤ z := by
  obtain ⟨hl, hr⟩ := mem_sdiff.mp h
  obtain ⟨h₁, h₂⟩ := Nat.mem_primesLE.mp hl
  exact ⟨h₂, lt_of_not_ge (fun h ↦ hr (Nat.mem_primesLE.mpr ⟨h, h₂⟩)), h₁⟩

private noncomputable def freq (k p : ℕ) := (k : ℝ) / ((p : ℝ) - k)

private lemma freq_nonneg {k p : ℕ} (hp : k < p) : 0 ≤ freq k p :=
  div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hp.le))

private lemma euler_pow {k p : ℕ} (h : k < p) (hp : Nat.Prime p) :
    euler p ^ k ≤ 1 + freq k p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (k : ℝ) < p := by exact_mod_cast h
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂ : 0 < (p : ℝ) - k := by linarith
  have h₃ : 0 < (p : ℝ) := by linarith
  have he : 1 + freq k p = ((p : ℝ) / (p-k)) := by unfold freq; field_simp; ring
  have hx : -2 ≤ -((p : ℝ)⁻¹) := by
    have := inv_le_one_of_one_le₀ hp'.le
    linarith
  have hpow := one_add_mul_le_pow hx k
  rw [show (1 : ℝ) + k * -((p : ℝ)⁻¹) = ((p : ℝ)-k)/p by field_simp; ring,
    show (1 : ℝ) + -((p : ℝ)⁻¹) = ((p : ℝ)-1)/p by field_simp; ring] at hpow
  rw [he, euler]
  simpa only [one_div, ← inv_pow, inv_div] using
    one_div_le_one_div_of_le (div_pos h₂ h₃) hpow

private lemma reciprocal_mass {k y z : ℕ} (hk : 0 < k) (hy : 2 * k ≤ y) (hz : 2 ≤ z) :
    1 / mass (band y z) (z ^ (8 * k)) (freq k) ≤
      (64 * ((1 + Real.log y) / Real.log z)) ^ k := by
  let P := band y z
  let A := ∏ p ∈ P, euler p
  let B := mass P (z ^ (8 * k)) (freq k)
  have he : 0 < A := prod_pos fun p hp ↦ zero_lt_one.trans_le (euler_ge (in_band hp).1)
  have hkp (p : ℕ) (hp : p ∈ P) : k < p :=
    lt_of_le_of_lt (by omega : k ≤ y) (in_band hp).2.1
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ freq k p := freq_nonneg (hkp p hp)
  have hw' (p : ℕ) (hp : p ∈ P) : freq k p / (1 + freq k p) ≤ (k : ℝ) / p := by
    have hh : (k : ℝ) < p := by exact_mod_cast hkp p hp
    have hpos : 0 < (p : ℝ) - k := by linarith
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (in_band hp).1.pos
    have hd : 0 < 1 + freq k p := by linarith [hw p hp]
    exact le_of_eq (by rw [div_eq_div_iff hd.ne' hpp.ne']; unfold freq; field_simp; ring)
  have ha : A ^ k ≤ 2 * B := by
    unfold A
    rw [← prod_pow]
    refine le_trans (prod_le_prod (fun p hp ↦ pow_nonneg (zero_le_one.trans
      (euler_ge (in_band hp).1)) _) (fun p hp ↦ euler_pow (hkp p hp) (in_band hp).1)) ?_
    exact truncated_mass sdiff_subset hz hk hw hw'
  have hb : 0 < B := zero_lt_one.trans_le (one_le_mass (by positivity) hw)
  have hlog : Real.log z ≤ A * (32 * (1 + Real.log y)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (euler_upper y (by omega)) he.le)
    refine (euler_lower z (by omega)).trans ?_
    rcases le_total y z with h | h
    · exact le_of_eq (prod_sdiff (f := euler) (Nat.primesLE_mono h)).symm
    · have hP : P = ∅ := sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h)
      unfold A
      rw [hP, prod_empty, one_mul]
      exact prod_le_prod_of_subset_of_one_le (Nat.primesLE_mono h)
        (fun _ hp ↦ zero_le_one.trans (euler_ge (Nat.mem_primesLE.mp hp).2))
        (fun _ hp _ ↦ euler_ge (Nat.mem_primesLE.mp hp).2)
  have hlog' : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hr : 2 / A ≤ 64 * ((1 + Real.log y) / Real.log z) := by
    rw [← mul_div_assoc, div_le_div_iff₀ he hlog']
    linarith
  calc
    _ ≤ (2 / A) ^ k := by
      rw [div_pow, div_le_div_iff₀ hb (pow_pos he k), one_mul]
      exact ha.trans (mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) hb.le)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hr k

/- At shift r the excluded residues of k·u are r and −k·j. -/

private def forbidden (b : Finset ℕ) (k r p : ℕ) :=
  insert r (b.image fun j ↦ p - k*j)

private lemma forbidden_ok {b : Finset ℕ} {k r p : ℕ} (hk : 0 < k)
    (hb : ∀ j ∈ b, 0 < j) (hr : r < p) (h : ∀ j ∈ b, k * j + r < p) :
    forbidden b k r p ⊆ range p ∧ (forbidden b k r p).card = b.card + 1 := by
  constructor
  · intro i hi
    rw [mem_range]
    rcases mem_insert.mp hi with rfl | hi
    · exact hr
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have := Nat.mul_pos hk (hb j hj)
      omega
  · have hn : r ∉ b.image (fun j ↦ p - k * j) := by
      intro hi
      obtain ⟨j, hj, hj'⟩ := mem_image.mp hi
      have := h j hj
      omega
    unfold forbidden
    rw [card_insert_of_notMem hn, card_image_of_injOn]
    intro i hi j hj hij
    have := h i hi
    have := h j hj
    change p - k*i = p - k*j at hij
    exact Nat.eq_of_mul_eq_mul_left hk (by omega)

private lemma local_sum {p k : ℕ} (hp : Nat.Prime p) (hc : Nat.Coprime p k)
    {B : Finset ℕ} (hb : B ⊆ range p) (a c : ℝ) :
    ∑ i ∈ range p, (if (k*i) % p ∈ B then a else c) =
      B.card * a + ((p : ℝ) - B.card) * c := by
  let e (i : ℕ) := (k*i) % p
  have he : Set.MapsTo e (range p) (range p) := fun i _ ↦ mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hi : Set.InjOn e (range p) := by
    intro i h j h' hij
    have ht : k*i ≡ k*j [MOD p] := hij
    exact (ht.cancel_left_of_coprime hc).eq_of_lt_of_lt (mem_range.mp h) (mem_range.mp h')
  have hs := surjOn_of_injOn_of_card_le _ he hi le_rfl
  calc
    _ = ∑ i ∈ range p, (if i ∈ B then a else c) := by
      refine sum_bij (fun i _ ↦ e i) (fun _ h ↦ he h) (fun _ h _ h' ↦ hi h h') ?_ (by intros; rfl)
      intro b h
      obtain ⟨i, hi, rfl⟩ := hs h
      exact ⟨i, hi, rfl⟩
    _ = ∑ i ∈ range p, (c + if i ∈ B then a-c else 0) := by
      exact sum_congr rfl fun _ _ ↦ by split <;> ring
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hb, sum_const, sum_const,
        card_range, nsmul_eq_mul, nsmul_eq_mul]
      ring

private noncomputable def localWt (b : Finset ℕ) (k r p i : ℕ) :=
  if (k*i) % p ∈ forbidden b k (r%p) p then (-1 : ℝ) else freq (b.card+1) p

private lemma local_moments {b : Finset ℕ} {k r p : ℕ} (hp : Nat.Prime p)
    (hk : 0 < k) (hk' : k < p) (hb : ∀ j ∈ b, 0 < j)
    (h : ∀ j ∈ b, k * j + r < p) (hcard : 2 * (b.card+1) < p) :
    (∀ i, |localWt b k r p i| ≤ 1) ∧ (∑ i ∈ range p, localWt b k r p i = 0) ∧
    (∑ i ∈ range p, localWt b k r p i * localWt b k r p i = p * freq (b.card+1) p) := by
  obtain ⟨hsub, hct⟩ := forbidden_ok hk hb (Nat.mod_lt r hp.pos)
    fun j hj ↦ lt_of_le_of_lt (Nat.add_le_add_left (Nat.mod_le r p) _) (h j hj)
  have hc : Nat.Coprime p k :=
    hp.coprime_iff_not_dvd.mpr (fun hd ↦ not_le_of_gt hk' (Nat.le_of_dvd hk hd))
  have hpos : (0 : ℝ) < p - (↑(b.card+1) : ℝ) :=
    sub_pos.mpr (by exact_mod_cast (show b.card + 1 < p by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold localWt
    split
    · norm_num
    · rw [abs_of_nonneg (freq_nonneg (by omega)), freq, div_le_iff₀ hpos]
      have h' : (2 : ℝ) * (↑(b.card+1) : ℝ) < p := by exact_mod_cast hcard
      linarith
  · unfold localWt
    rw [local_sum hp hc hsub, hct, freq]
    field_simp
    ring
  · unfold localWt
    have he (c : Prop) [Decidable c] (a b : ℝ) : (if c then a else b) * (if c then a else b) =
        (if c then a*a else b*b) := by split <;> rfl
    simp_rw [he]
    rw [local_sum hp hc hsub, hct, freq]
    field_simp
    ring

private noncomputable def gate (M a d k r i : ℕ) : ℝ :=
  if i % M = a ∧ (k*i) % d = r % d then 1 else 0

private lemma gate_bounds (M a d k r i : ℕ) : gate M a d k r i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gate
  split <;> simp

private lemma gate_mass (M a d k R : ℕ) (hM : 0 < M) :
    (∑ r ∈ range R, ∑ i ∈ range (M*d), gate M a d k r i) ≤
      ((R : ℝ) / d + 1) * d := by
  let T := (range R ×ˢ range (M*d)).filter
    fun t ↦ t.2 % M = a ∧ (k*t.2) % d = t.1 % d
  let e (t : ℕ × ℕ) := (t.1 / d, t.2 / M)
  have he : Set.MapsTo e T (↑(range (R/d+1) ×ˢ range d) : Set (ℕ × ℕ)) := by
    intro t ht
    obtain ⟨hr, hi⟩ := mem_product.mp (mem_filter.mp ht).1
    have hu : t.1 / d ≤ R / d := Nat.div_le_div_right (mem_range.mp hr).le
    change e t ∈ range (R/d+1) ×ˢ range d
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr (by simpa [mul_comm] using mem_range.mp hi))⟩
  have hi : Set.InjOn e T := by
    rintro ⟨r, i⟩ ht ⟨s, j⟩ ht' hij
    obtain ⟨hi, hr⟩ := (mem_filter.mp ht).2
    obtain ⟨hj, hs⟩ := (mem_filter.mp ht').2
    change (r / d, i / M) = (s / d, j / M) at hij
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
    have hij' : i = j := by
      calc
        i = i % M + M * (i / M) := (Nat.mod_add_div i M).symm
        _ = j % M + M * (j / M) := by rw [h₂, show i % M = j % M from hi.trans hj.symm]
        _ = _ := Nat.mod_add_div j M
    subst j
    have hrs : r = s := by
      calc
        r = r % d + d * (r / d) := (Nat.mod_add_div r d).symm
        _ = s % d + d * (s / d) := by rw [h₁, show r % d = s % d from hr.symm.trans hs]
        _ = _ := Nat.mod_add_div s d
    rw [hrs]
  rw [← sum_product']
  unfold gate
  rw [sum_boole]
  have hcard := card_le_card_of_injOn _ he hi
  rw [card_product, card_range, card_range] at hcard
  calc
    _ ≤ (↑((R/d+1)*d) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (by positivity)

private noncomputable def active (b : Finset ℕ) (ρ : ℝ) (X M a k d r : ℕ) : Finset ℕ := by
  classical
  exact (roughAnchors b ρ X M a).filter fun u ↦ ∃ q : ℕ, q.Prime ∧ k*u = d*q + r

private lemma count_shifts (b : Finset ℕ) (ρ : ℝ) (X M a k d : ℕ) :
    (pairCount b ρ k X M a d : ℝ) ≤
      ∑ r ∈ range (span k X), ((active b ρ X M a k d r).card : ℝ) := by
  classical
  let U := roughAnchors b ρ X M a
  let R := range (span k X)
  let T (u : ℕ) := R.filter fun r ↦ ∃ q : ℕ, q.Prime ∧ k*u = d*q + r
  have hpoint (u : ℕ) :
      ((leftWindow k X u).filter fun x ↦ HasCofactor x d).card ≤ (T u).card := by
    apply card_le_card_of_injOn (fun x ↦ k*u - x)
    · intro x hx
      obtain ⟨hl, ⟨q, hq, _, he⟩⟩ := mem_filter.mp hx
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hl
      change k*u-x ∈ T u
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), q, hq, by omega⟩
    · intro x hx y hy he
      have hh := (mem_Ioc.mp (mem_filter.mp hx).1).2
      have hh' := (mem_Ioc.mp (mem_filter.mp hy).1).2
      dsimp at he
      omega
  calc
    _ ≤ ∑ u ∈ U, ((T u).card : ℝ) := by
      rw [pairCount, Nat.cast_sum]
      exact sum_le_sum fun u _ ↦ Nat.cast_le.mpr (hpoint u)
    _ = _ := by
      unfold T active
      simp_rw [← sum_boole]
      exact sum_comm

private lemma active_weight {b : Finset ℕ} {ρ : ℝ} {k X M a d r u p z : ℕ}
    (hk : 0 < k) (hk' : k ≤ highCut X) (hd : d ≤ highCut X)
    (hj : ∀ j ∈ b, k * j + span k X ≤ highCut X)
    (hz : (z : ℝ) ≤ (X : ℝ) ^ ρ) (hdz : d * z + span k X < X)
    (hr : r < span k X) (hu : u ∈ active b ρ X M a k d r)
    (hp : p ∈ band (highCut X) z) :
    localWt b k r p (u % p) = freq (b.card+1) p := by
  classical
  obtain ⟨hu₁, q, hq, he⟩ := mem_filter.mp hu
  obtain ⟨hu₂, hrough⟩ := mem_filter.mp hu₁
  obtain ⟨hxu, _⟩ := mem_Icc.mp (mem_filter.mp hu₂).1
  obtain ⟨hpp, hpy, hpz⟩ := in_band hp
  have hn : ¬ p ∣ k := fun h ↦ not_le_of_gt (hk'.trans_lt hpy) (Nat.le_of_dvd hk h)
  have he' : (k*(u%p))%p = (k*u)%p := by simp
  rw [localWt, he']
  apply if_neg
  intro hi
  rcases mem_insert.mp hi with hit | hit
  · have hlarge : z < q := by
      by_contra! hsmall
      have := Nat.mul_le_mul_left d hsmall
      have := Nat.le_mul_of_pos_left u hk
      omega
    have hdn : 0 < d := by
      by_contra! hz'
      have hd' : d = 0 := by omega
      have := Nat.le_mul_of_pos_left u hk
      rw [hd', zero_mul] at he
      omega
    have hc : d*q+r ≡ 0+r [MOD p] := by
      rw [zero_add]
      change (d*q+r) % p = r % p
      rw [← he, hit]
    have hzero : p ∣ d*q := Nat.modEq_zero_iff_dvd.mp (hc.add_right_cancel'
      (a := d*q) (b := 0) (c := r))
    rcases hpp.dvd_mul.mp hzero with h | h
    · exact not_le_of_gt (hd.trans_lt hpy) (Nat.le_of_dvd hdn h)
    · exact (hpz.trans_lt hlarge).ne ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h)
  · obtain ⟨j, hj', hij⟩ := mem_image.mp hit
    have hkj := hj j hj'
    have hkd : p ∣ k*(u+j) := by
      rw [Nat.dvd_iff_mod_eq_zero, mul_add, Nat.add_mod, ← hij,
        Nat.mod_eq_of_lt (by omega : k*j < p), Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hpdiv := (hpp.dvd_mul.mp hkd).resolve_left hn
    have hmem : p ∈ (u+j).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, hpdiv, by omega⟩
    exact (hrough j hj' p hmem).not_ge ((Nat.cast_le.mpr hpz).trans hz)

private theorem core : Core := by
  classical
  refine ⟨64, by norm_num, ?_⟩
  intro b hb k hk ρ X M a d z hM hd hd' hx hz hy hj hk' hM' hz' hdz
  let R := span k X
  let l := b.card + 1
  let P := band (highCut X) z
  let Y := z ^ (8*l)
  let A := (64 * ((1 + Real.log (highCut X)) / Real.log z)) ^ l
  let B := (3 * (X : ℝ)) / ((M : ℝ)*d)
  have hM0 := hM.1
  have hw : 0 < M*d := Nat.mul_pos hM0 hd
  have ha : 0 ≤ A := pow_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _))
      (Real.log_natCast_nonneg _))) _
  have hb' : 0 ≤ B := by unfold B; positivity
  have hl : 0 < l := Nat.succ_pos _
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (in_band h).1
  have hc (p : ℕ) (h : p ∈ P) : p.Coprime (M*d) := by
    obtain ⟨hpp, hpy, _⟩ := in_band h
    apply hpp.coprime_iff_not_dvd.mpr
    intro ht
    rcases hpp.dvd_mul.mp ht with h | h
    · exact hpy.not_ge (hM' p (Nat.mem_primeFactors.mpr ⟨hpp, h, hM0.ne'⟩))
    · exact (hd'.trans_lt hpy).not_ge (Nat.le_of_dvd hd h)
  have hfreq (p : ℕ) (h : p ∈ P) : 0 ≤ freq l p :=
    freq_nonneg ((show l ≤ highCut X by dsimp [l]; omega).trans_lt (in_band h).2.1)
  have hshift (r : ℕ) (hr : r ∈ range R) :
      ((active b ρ X M a k d r).card : ℝ) ≤
      B * (∑ i ∈ range (M*d), gate M a d k r i) * A + ((M*d : ℕ) : ℝ) * (Y : ℝ) ^ 4 := by
    have hr' : r < span k X := mem_range.mp hr
    have hU : active b ρ X M a k d r ⊆ range (3 * X) := by
      intro u hu
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1).2
      exact mem_range.mpr (by omega)
    have hgate (i : ℕ) (hi : i ∈ active b ρ X M a k d r) :
        gate M a d k r (i % (M*d)) = 1 := by
      obtain ⟨hi', q, _, he⟩ := mem_filter.mp hi
      have he' := (mem_filter.mp (mem_filter.mp hi').1).2
      rw [gate, if_pos]
      constructor
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
        exact he'
      · rw [← Nat.mul_mod_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),
          Nat.mul_mod_mod, he, Nat.mul_add_mod]
    have hm (p : ℕ) (h : p ∈ P) :=
      local_moments (hp p h) hk (hk'.trans_lt (in_band h).2.1) hb
        (fun j hj' ↦ (Nat.add_le_add_left hr'.le _).trans_lt
          ((hj j hj').trans_lt (in_band h).2.1)) (hy.trans_lt (in_band h).2.1)
    have hh := upper hU hw (show 0 < Y by unfold Y; positivity) hp hc hfreq
      (gate_bounds M a d k r) (f := localWt b k r)
      (fun p h ↦ (hm p h).1) (fun p h ↦ (hm p h).2.1) (fun p h ↦ (hm p h).2.2)
      hgate (fun _ hi _ h ↦ active_weight hk hk' hd' hj hz' hdz hr' hi h)
    push_cast only [Nat.cast_mul, Nat.cast_ofNat] at hh ⊢
    refine hh.trans (add_le_add_left ?_ _)
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (reciprocal_mass hl hy hz)
      (mul_nonneg hb' (sum_nonneg fun _ _ ↦ (gate_bounds _ _ _ _ _ _).1))
  refine (count_shifts b ρ X M a k d).trans ((sum_le_sum hshift).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hgm := gate_mass M a d k R hM0
  have hd0 : 0 < (d : ℝ) := by positivity
  have hB : B * (((R : ℝ) / d + 1) * d) =
      3 * (X : ℝ) / M * ((R : ℝ) / d + 1) := by
    unfold B
    field_simp
  have he := (mul_le_mul_of_nonneg_left hgm hb').trans_eq hB
  have hE : (R : ℝ) * (((M*d : ℕ) : ℝ) * (Y : ℝ) ^ 4) =
      (R : ℝ) * (M * (d : ℝ)) * ((z : ℝ) ^ (8*l)) ^ 4 := by
    unfold Y
    rw [Nat.cast_pow, Nat.cast_mul, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right he ha) hE.le

/-- Any fixed power of the logarithm is dominated by a positive power. -/
private lemma logSlow (n : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ n ≤ c * x ^ r := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0, (isLittleO_log_rpow_rpow_atTop (n : ℝ) hr).def
      (show 0 < c / 2 ^ n by positivity)] with x h hx h'
  have hl : 0 < Real.log x := lt_of_lt_of_le zero_lt_one h
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hl n),
    abs_of_pos (Real.rpow_pos_of_pos hx r)] at h'
  calc
    _ ≤ (2 * Real.log x) ^ n := by gcongr; linarith
    _ = 2 ^ n * Real.log x ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (c / 2 ^ n * x ^ r) := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1500000 in
private lemma mainBound (n : ℕ) {x m d s l u v B T C K η : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hd : 0 < d) (_hs : 0 ≤ s)
    (hu : 0 < u) (hv : 0 < v) (hB : 0 < B) (hT : 0 < T)
    (hC : 0 < C) (hK : 0 < K) (hη : 0 < η)
    (hs' : s ≤ 3 * B) (hu' : u ≤ 4 * T)
    (hl : T ^ (n + 3) ≤ l) (hF : C * (u / v) ≤ K * T / B)
    (ha : 9 * K ^ (n+1) ≤ η * T ^ 2)
    (hb : 24 * K ^ (n+1) * T ^ (n+2) ≤ η * B) :
    (3*x/m*(s/d + 1)) * (C * (u / v)) ^ (n+1) ≤
    η * (x / (m * B ^ n)) * (l / d + 1 / (2 * u)) := by
  have ha' : 9 * (K * T) ^ (n+1) ≤ η * l := by
    calc
      _ = 9 * K ^ (n+1) * T ^ (n+1) := by rw [mul_pow, mul_assoc]
      _ ≤ η * T ^ 2 * T ^ (n+1) := by gcongr
      _ = η * T ^ (n+3) := by rw [mul_assoc, ← pow_add, show 2 + (n+1) = n+3 by omega]
      _ ≤ _ := by gcongr
  have hb' : 6 * (K*T) ^ (n+1) * u ≤ η * B := by
    calc
      _ ≤ 6 * (K*T) ^ (n+1) * (4*T) := by gcongr
      _ = 24 * K ^ (n+1) * T ^ (n+2) := by rw [mul_pow]; ring
      _ ≤ _ := hb
  calc
    _ ≤ (3*x/m*(3*B/d + 1)) * (K*T/B) ^ (n+1) := by gcongr
    _ = x / (m * B ^ n) * (9 * (K*T) ^ (n+1) / d +
        (6 * (K*T) ^ (n+1) * u / B) / (2*u)) := by
          rw [div_pow, pow_succ B]; field_simp; ring
    _ ≤ x / (m * B ^ n) * (η * l / d + η / (2 * u)) := by
          have : 6 * (K*T) ^ (n+1) * u / B ≤ η := (div_le_iff₀ hB).2 hb'
          gcongr
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private lemma errBound (n : ℕ) {x m d s u B z η : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hd : 0 < d) (_hs : 0 ≤ s)
    (hu : 0 < u) (hB : 0 < B) (hz : 0 < z)
    (hs' : s ≤ 3 * B) (hd' : d ≤ B^2) (hu' : u ≤ 4 * B)
    (hm' : m^2 ≤ x ^ (1/4:ℝ))
    (hz' : (z ^ (8 * (n + 1))) ^ 4 ≤ x ^ (1/4:ℝ))
    (herr : 24 * B ^ (n + 4) ≤ η * x ^ (1/2:ℝ)) :
    s * (m * d) * (z ^ (8 * (n + 1))) ^ 4 ≤
    η * (x / (m * B ^ n)) * (1 / (2 * u)) := by
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
  calc
    _ = (2*s*d*u*B^n) * m^2 * (z ^ (8 * (n + 1))) ^ 4 := by ring
    _ ≤ (2*(3*B)*B^2*(4*B)*B^n) * x ^ (1/4:ℝ) * x ^ (1/4:ℝ) := by gcongr
    _ = 24 * B ^ (n + 4) * x ^ (1/2:ℝ) := by
      rw [mul_assoc _ (x ^ (1/4:ℝ)), ← Real.rpow_add hx, show (1/4:ℝ)+1/4=1/2 by norm_num]
      ring
    _ ≤ η * x ^ (1/2:ℝ) * x ^ (1/2:ℝ) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hx, show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]

private lemma shortBlock {x d s B z : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ d)
    (hB : 1 ≤ B) (hs : s ≤ 3*B) (hd' : d ≤ B^2) (hz : z ≤ x ^ (1/2:ℝ))
    (hx' : B^2 ≤ 1/8 * x ^ (1/2:ℝ)) : d*z+s < x := by
  have hx0 : 0 < x := by linarith
  have hp : 1 ≤ x ^ (1/2:ℝ) := Real.one_le_rpow hx (by norm_num)
  calc
    _ ≤ B^2 * x ^ (1/2:ℝ) + 3*B := by
      apply add_le_add _ hs
      exact (mul_le_mul_of_nonneg_left hz hd).trans
        (mul_le_mul_of_nonneg_right hd' (by positivity))
    _ ≤ 4 * B^2 * x ^ (1/2:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg B)]
    _ ≤ 4 * (1/8 * x ^ (1/2:ℝ)) * x ^ (1/2:ℝ) := by gcongr
    _ = 1/2*x := by
      rw [mul_assoc, mul_assoc (1/8:ℝ), ← Real.rpow_add hx0,
        show (1/2:ℝ)+1/2=1 by norm_num, Real.rpow_one]; ring
    _ < x := by linarith

private lemma levelChoice {x e : ℝ} (hx : 1 ≤ x) (he : 0 < e)
    (hL : 1 ≤ Real.log x) (h : 2 ≤ x ^ (e/2)) :
    2 ≤ ⌊x^e⌋₊ ∧ (⌊x^e⌋₊ : ℝ) ≤ x^e ∧
    e / 4 * (1 + Real.log x) ≤ Real.log ⌊x^e⌋₊ := by
  have hx0 : 0 < x := by linarith
  have ha : x^(e/2) ≤ (⌊x^e⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one (x^e)
    have hsq : x^(e/2) * x^(e/2) = x^e := by rw [← Real.rpow_add hx0]; ring_nf
    nlinarith
  refine ⟨by exact_mod_cast h.trans ha, Nat.floor_le (by positivity), ?_⟩
  apply le_trans _ (Real.log_le_log (by positivity) ha)
  rw [Real.log_rpow hx0]
  nlinarith

private lemma logarithmCuts {X k : ℕ} (hk : 0 < k) (hx : 0 < X)
    (h : 2 ≤ Real.log X) (hk' : Real.log (4 * (k:ℝ)) ≤ Real.log X)
    (h' : 1 ≤ Real.log (Real.log X)) :
    (span k X : ℝ) ≤ 3 * (1 + Real.log X) ∧
    (Real.log X)^2 ≤ (highCut X : ℝ) ∧
    (highCut X : ℝ) ≤ (1 + Real.log X)^2 ∧
    0 < 1 + Real.log (highCut X) ∧ 1 + Real.log (highCut X) ≤ 4 * Real.log (Real.log X) := by
  have hspan : (span k X : ℝ) ≤ 3 * (1 + Real.log X) := by
    unfold span window
    push_cast
    have hw : 1 ≤ 4*k*X := by exact Nat.succ_le_of_lt (by positivity)
    have hlog : 0 ≤ Real.log (4 * (k : ℝ) * (X : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast hw)
    have hfloor := Nat.floor_le hlog
    rw [Real.log_mul (by positivity) (by positivity)] at hfloor ⊢
    linarith
  have hlo : Real.log X ^ 2 ≤ (highCut X : ℝ) := by
    unfold highCut
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hil : (highCut X : ℝ) ≤ Real.log X ^ 2 + 1 := by
    unfold highCut
    push_cast
    exact add_le_add_left (Nat.floor_le (sq_nonneg _)) _
  have hx' : 1 ≤ (highCut X : ℝ) := by nlinarith
  refine ⟨hspan, hlo, by linarith, by linarith [Real.log_nonneg hx'], ?_⟩
  have hcube : (highCut X : ℝ) ≤ Real.log X ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.log X - 2 by linarith) (sq_nonneg (Real.log X))]
  have hh := Real.log_le_log (by linarith : 0 < (highCut X : ℝ)) hcube
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

set_option maxHeartbeats 3000000 in
private theorem finalStep (hc : Core) : Goal := by
  obtain ⟨C,hC,hc⟩ := hc
  intro b hb k hk ρ η hρ hη
  let e := min ρ (1 / (128 * ((b.card : ℝ) + 1)))
  have he : 0 < e := by unfold e; positivity
  have he' : e * (128 * ((b.card : ℝ)+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he2 : e ≤ 1/2 := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) b.card)]
  let K := 16 * C / e
  have hK : 0 < K := by unfold K; positivity
  have tx : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tx
  have tt := Real.tendsto_log_atTop.comp tl
  have tj : ∀ᶠ X : ℕ in atTop, ∀ j ∈ b, ((k*j:ℕ) : ℝ) ≤ Real.log X := by
    exact (eventually_all_finset b).2 fun j _ => tl.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop 0, tl.eventually (eventually_ge_atTop 8),
    tl.eventually (eventually_ge_atTop (Real.log (4*(k:ℝ)))), tj,
    tl.eventually (eventually_ge_atTop ((2 * (b.card+1) : ℕ) : ℝ)),
    tl.eventually (eventually_ge_atTop (k : ℝ)), tt.eventually (eventually_ge_atTop 1),
    tt.eventually (eventually_ge_atTop (9 * K ^ (b.card+1) / η)),
    tx.eventually ((tendsto_rpow_atTop (show 0 < e/2 by positivity)).eventually
      (eventually_ge_atTop 2)),
    tl.eventually (logSlow (b.card+2) zero_lt_one
      (show 0 < η / (24 * K ^ (b.card+1)) by positivity)),
    tx.eventually (logSlow (b.card+4) (show (0:ℝ) < 1/2 by norm_num)
      (show 0 < η/24 by positivity)),
    tx.eventually (logSlow 2 (show (0:ℝ) < 1/2 by norm_num)
      (show (0:ℝ) < 1/8 by norm_num))] with X hx h hkl hj hn hkk ht hka hxp hkb her hshort
  simp only [Function.comp_apply, Real.rpow_one] at h hkl hn hkk ht hka hkb
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by positivity
  obtain ⟨hs,hi,hi',hu,hu'⟩ := logarithmCuts hk hx (by linarith) hkl ht
  let z := ⌊(X : ℝ)^e⌋₊
  obtain ⟨hz,hz',hv'⟩ := levelChoice hx1 he (by linarith) hxp
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hlogx : 0 < Real.log X := by linarith
  have hv : 0 < Real.log z := lt_of_lt_of_le (by positivity) hv'
  intro M a hM d hd
  obtain ⟨hd0,hd1⟩ := mem_Ioc.mp hd
  have hd' : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd0
  have hmr : 0 < (M:ℝ) := by exact_mod_cast hM.1
  have hdr : 0 < (d:ℝ) := by positivity
  have hdx : (d:ℝ) ≤ (1 + Real.log X)^2 := (Nat.cast_le.mpr hd1).trans hi'

  have hsml : d*z + span k X < X := by
    have hz2 : (z:ℝ) ≤ (X:ℝ)^(1/2:ℝ) :=
      hz'.trans (Real.rpow_le_rpow_of_exponent_le hx1 he2)
    exact_mod_cast shortBlock hx1 hdr.le (by linarith : 1 ≤ 1 + Real.log X) hs hdx hz2 hshort
  have hj' : ∀ j ∈ b, k*j + span k X ≤ highCut X := by
    intro j hmem
    have hj0 := hj j hmem
    exact_mod_cast (show ((k*j:ℕ):ℝ) + (span k X:ℝ) ≤ (highCut X:ℝ) by nlinarith)
  have hq : ∀ p ∈ M.primeFactors, p ≤ highCut X := by
    intro p hp
    have hpp := hM.2.2.2.2.1 p hp
    exact_mod_cast (show (p:ℝ) ≤ (highCut X:ℝ) by nlinarith)
  apply (hc b hb k hk ρ X M a d z hM hd' hd1 hx hz
    (by exact_mod_cast (show ((2 * (b.card+1) : ℕ) : ℝ) ≤ (highCut X:ℝ) by nlinarith))
    hj' (by exact_mod_cast (show (k:ℝ) ≤ (highCut X:ℝ) by nlinarith)) hq
    (hz'.trans (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _))) hsml).trans
  have hT : 0 < Real.log (Real.log X) := by linarith
  have hB : 0 < 1 + Real.log X := by linarith
  have hlo : Real.log (Real.log X) ^ (b.card+3) ≤ (lowCut b X:ℝ) := by
    unfold lowCut; push_cast; exact (Nat.lt_floor_add_one _).le
  have hf : C * ((1 + Real.log (highCut X)) / Real.log z) ≤
      K * Real.log (Real.log X) / (1 + Real.log X) := by
    calc
      _ ≤ C * ((4 * Real.log (Real.log X)) / (e/4 * (1 + Real.log X))) := by gcongr
      _ = _ := by unfold K; field_simp; ring
  have ha : 9 * K ^ (b.card+1) ≤ η * Real.log (Real.log X)^2 := by
    have hka' := (div_le_iff₀ hη).mp hka
    nlinarith [mul_nonneg hη.le (show 0 ≤ Real.log (Real.log X)^2 - Real.log (Real.log X)
      by nlinarith)]
  have hb' : 24 * K ^ (b.card+1) * Real.log (Real.log X)^(b.card+2) ≤
      η * (1 + Real.log X) := by
    calc
      _ ≤ 24 * K ^ (b.card+1) * (1 + Real.log (Real.log X))^(b.card+2) := by gcongr; linarith
      _ ≤ 24 * K ^ (b.card+1) * (η / (24 * K ^ (b.card+1)) * Real.log X) := by gcongr
      _ = η * Real.log X := by field_simp
      _ ≤ _ := by linarith
  have hm' : (M:ℝ)^2 ≤ (X:ℝ)^(1/4:ℝ) := by
    apply (pow_le_pow_left₀ hmr.le hM.2.2.2.1 2).trans
    rw [← Real.rpow_mul_natCast hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

  have hz4 : ((z:ℝ)^(8 * (b.card+1)))^4 ≤ (X:ℝ)^(1/4:ℝ) := by
    calc
      _ ≤ (((X:ℝ)^e)^(8 * (b.card+1)))^4 := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        push_cast
        linarith
  have hau : 1 + Real.log (highCut X) ≤ 4 * (1 + Real.log X) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log X)]
  have he' : 24 * (1 + Real.log X)^(b.card+4) ≤ η * (X:ℝ)^(1/2:ℝ) := by linarith
  have h1 := mainBound b.card hx0 hmr hdr (Nat.cast_nonneg _) hu hv hB hT
    hC hK hη hs hu' hlo hf ha hb'
  have h2 := errBound b.card hx0 hmr hdr (Nat.cast_nonneg _) hu hB hz0 hs hdx hau hm' hz4 he'
  apply (add_le_add h1 h2).trans
  unfold scale
  have hhalf : (1:ℝ) / (2 * (1 + Real.log (highCut X))) +
      1 / (2 * (1 + Real.log (highCut X))) = 1 / (1 + Real.log (highCut X)) := by
    field_simp
    ring
  exact le_of_eq (by rw [← mul_add, add_assoc, hhalf])

end BlockSieve

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R1.H2 := by
  exact BlockSieve.finalStep BlockSieve.core
