import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2
import Mathlib

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R2.H1.R1 of step CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R2.H1
-- Spectral criterion adapted from proofs/CernyConjecture.cerny_conjecture.R3.H2.R1.H2.lean (@RiverMint78)

/-!
# Circular automata (Dubuc 1998) in the permutation-letter case of Černý `R1.H1.R1.H2.R2.H1`

The step concerns synchronizing automata on `n ≥ 7` states with no letter of rank at most
three, a bijective letter, and no short expansion certificate. We settle the circular case
directly: some letter `b` acts on the states as one full cycle. Dubuc (1998) proved the Černý
bound for circular automata.

The proof transfers the spectral criterion from the merged height-form proof
`CernyConjecture.cerny_conjecture.R3.H2.R1.H2` to deterministic automata. The cycle's
permutation matrix has characteristic polynomial `X^n - 1`, whose quotient by `X - 1` has
positive coefficients. After a small positive perturbation by the sum of all letter
matrices, Cayley–Hamilton forces every proper nonempty set to have a strictly larger
preimage under some word of length at most `n`. Starting from a pair that one letter
collapses, `n - 2` expansions give a reset word of length at most `(n - 1)^2`.

Two hypotheses remain, both with a bijective letter and no circular letter:
* `H1`: words of bijective letters act transitively on the states;
* `H2`: they do not.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H1_R1

open Finset Matrix

theorem stable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i < n, 0 < ∑ j ∈ range (n+1), if i < j then B.charpoly.coeff j else 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ t : ℝ, 0 < t ∧
      ∀ i < n, 0 < ∑ j ∈ range (n+1), if i < j then (B + t • A).charpoly.coeff j else 0 := by
  let P : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.of fun i j => Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)
  have hcoeff (i : ℕ) :
      Continuous (fun t : ℝ => (B + t • A).charpoly.coeff i) := by
    convert (P.charpoly.coeff i).continuous using 1
    funext t
    have hp : B + t • A = P.map (Polynomial.evalRingHom t) := by
      ext j k
      simp [P]
      exact mul_comm _ _
    rw [hp, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hcont (i : ℕ) : Continuous (fun t : ℝ =>
      ∑ j ∈ range (n+1), if i < j then (B + t • A).charpoly.coeff j else 0) := by
    apply continuous_finsetSum
    intro j _
    by_cases hij : i < j
    · simpa [hij] using hcoeff j
    · simp [hij, continuous_const]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i ∈ range n,
      0 < ∑ j ∈ range (n+1), if i < j then (B + t • A).charpoly.coeff j else 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    apply (hcont i).continuousAt.continuousWithinAt.eventually
    exact lt_mem_nhds (by simpa only [zero_smul, add_zero] using hb i (mem_range.mp hi))
  obtain ⟨t, ht, h⟩ := ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).and hev).exists
  exact ⟨t, ht, fun i hi => h i (mem_range.mpr hi)⟩

theorem char_at {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (q : Fin n) :
    ∑ j ∈ range (n+1), B.charpoly.coeff j * ((B^j) *ᵥ x) q = 0 := by
  have hs : ∑ j ∈ range (n+1), B.charpoly.coeff j • B^j = 0 := by
    have h := B.aeval_self_charpoly
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact h
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => (A *ᵥ x) q) hs
  simpa only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.zero_mulVec, Pi.zero_apply] using h

theorem tail_identity {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : ∑ q, x q = 0) (d : ℕ → ℝ)
    (hd : ∀ i, ∑ q, ((B^(i+1)) *ᵥ x) q = ∑ q, ((B^i) *ᵥ x) q + d i) :
    ∑ i ∈ range n, (∑ j ∈ range (n+1), if i < j then B.charpoly.coeff j else 0) * d i = 0 := by
  have step (j : ℕ) : ∑ q, ((B^j) *ᵥ x) q = ∑ i ∈ range j, d i := by
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [hd, ih, sum_range_succ]
  have ch : ∑ j ∈ range (n+1), B.charpoly.coeff j * ∑ q, ((B^j) *ᵥ x) q = 0 := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun q _ => char_at B x q
  refine Eq.trans ?_ ch
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_filter, step, Finset.mul_sum]
  have h : (range n).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    have := mem_range.mp hj
    omega
  rw [h]

theorem letter_act {n : ℕ} (f : Fin n → Fin n) (x : Fin n → ℝ) :
    (Matrix.of fun i j => if f i = j then (1 : ℝ) else 0) *ᵥ x = x ∘ f := by
  ext i
  simp [Matrix.mulVec, dotProduct]

theorem mass_perturb {n : ℕ} (L : Finset (Fin n → Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (f : Fin n → Fin n) (x : Fin n → ℝ) :
    ∑ q, (((B + t • ∑ g ∈ L, Matrix.of fun i j => if g i = j then (1 : ℝ) else 0) *ᵥ x) ∘ f) q =
      ∑ q, ((B *ᵥ x) ∘ f) q + t * ∑ g ∈ L, ∑ q, (x ∘ g ∘ f) q := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    letter_act, sum_add_distrib, ← mul_sum]
  congr 2
  exact sum_comm

theorem reflect_empty {n : ℕ} {L : Finset (Fin n → Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ (x : Fin n → ℝ) (f : Fin n → Fin n),
      (∀ g ∈ L, 0 ≤ ∑ q, (x ∘ g ∘ f) q) → 0 ≤ ∑ q, ((B *ᵥ x) ∘ f) q)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (i : ℕ) (f : Fin n → Fin n)
    (h : ∀ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) → w.length = i →
      0 ≤ ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id ∘ f) q) :
    0 ≤ ∑ q, ((((B + t • ∑ g ∈ L, Matrix.of fun i j => if g i = j then (1 : ℝ) else 0)^i)
        *ᵥ x) ∘ f) q ∧
      (∑ q, ((((B + t • ∑ g ∈ L, Matrix.of fun i j => if g i = j then (1 : ℝ) else 0)^i)
        *ᵥ x) ∘ f) q = 0 →
        ∀ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) → w.length = i →
          ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id ∘ f) q = 0) := by
  induction i generalizing f with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    refine ⟨h [] (by simp) rfl, ?_⟩
    intro hx w _ hw
    rw [List.length_eq_zero_iff.mp hw]
    exact hx
  | succ i ih =>
    set y := ((B + t • ∑ g ∈ L, Matrix.of fun i j => if g i = j then (1 : ℝ) else 0)^i) *ᵥ x
      with hy
    have hr (g) (hg : g ∈ L) := ih (g ∘ f) fun w hw hlen =>
      h (g :: w) (by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hg
        · exact hw k hk) (by simp [hlen])
    have hn : ∀ g ∈ L, 0 ≤ ∑ q, (y ∘ g ∘ f) q := fun g hg => (hr g hg).1
    have hu := hb y f hn
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← hy, mass_perturb]
    refine ⟨add_nonneg hu (mul_nonneg ht.le (sum_nonneg hn)), ?_⟩
    intro he w hw hlen
    have hz : ∑ g ∈ L, ∑ q, (y ∘ g ∘ f) q = 0 := by
      by_contra hne
      have hp := mul_pos ht (lt_of_le_of_ne (sum_nonneg hn) (Ne.symm hne))
      exact (ne_of_gt (add_pos_of_nonneg_of_pos hu hp)) he
    cases w with
    | nil => simp at hlen
    | cons g w =>
      have hg : g ∈ L := hw g List.mem_cons_self
      have hw' : ∀ k ∈ w, k ∈ L := fun k hk => hw k (List.mem_cons_of_mem g hk)
      exact (hr g hg).2 ((sum_eq_zero_iff_of_nonneg hn).mp hz g hg) w hw'
        (Nat.succ.inj hlen)

theorem equal_short {n : ℕ} {L : Finset (Fin n → Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ (x : Fin n → ℝ) (f : Fin n → Fin n),
      (∀ g ∈ L, 0 ≤ ∑ q, (x ∘ g ∘ f) q) → 0 ≤ ∑ q, ((B *ᵥ x) ∘ f) q)
    (htail : ∀ i < n, 0 < ∑ j ∈ range (n+1), if i < j then B.charpoly.coeff j else 0)
    (hstat : ∀ y, ∑ q, (B *ᵥ y) q = ∑ q, y q)
    (x : Fin n → ℝ) (hx : ∑ q, x q = 0)
    (h : ∀ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) → w.length ≤ n →
      0 ≤ ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id) q) :
    ∀ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) → w.length ≤ n →
      ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id) q = 0 := by
  obtain ⟨t,ht,hp⟩ := stable htail (∑ g ∈ L, Matrix.of fun i j => if g i = j then (1 : ℝ) else 0)
  set P := B + t • ∑ g ∈ L, Matrix.of fun i j => if g i = j then (1 : ℝ) else 0 with hP
  set d : ℕ → ℝ := fun i => ∑ q, ((P^(i+1)) *ᵥ x) q - ∑ q, ((P^i) *ᵥ x) q with hdd
  have hd (i : ℕ) : ∑ q, ((P^(i+1)) *ᵥ x) q = ∑ q, ((P^i) *ᵥ x) q + d i := by
    simp [d]
  have hn (i : ℕ) (hi : i ∈ range n) : 0 ≤ d i := by
    have hr := mem_range.mp hi
    have hstep (g : Fin n → Fin n) (hg : g ∈ L) : 0 ≤ ∑ q, (((P^i) *ᵥ x) ∘ g) q :=
      (reflect_empty hb ht x i g fun w hw hlen =>
        h (g :: w) (by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hg
          · exact hw k hk) (by simp [hlen]; omega)).1
    have hu := mass_perturb L B t id ((P^i) *ᵥ x)
    simp only [Function.comp_id, hstat] at hu
    simp only [d]
    rw [pow_succ', ← Matrix.mulVec_mulVec, hu, add_sub_cancel_left]
    exact mul_nonneg ht.le (sum_nonneg hstep)
  have hz (i : ℕ) (hi : i < n) : d i = 0 := by
    have he := tail_identity P x hx d hd
    have hm : ∀ j ∈ range n,
        0 ≤ (∑ k ∈ range (n+1), if j < k then P.charpoly.coeff k else 0) * d j :=
      fun j hj => mul_nonneg (hp j (mem_range.mp hj)).le (hn j hj)
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hm).mp he i
      (mem_range.mpr hi))).resolve_left (hp i hi).ne'
  have hy (i : ℕ) (hi : i ≤ n) : ∑ q, ((P^i) *ᵥ x) q = 0 := by
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [hd, hz _ hi, ih (by omega), add_zero]
  intro w hw hl
  exact (reflect_empty hb ht x w.length id fun v hv hvlen => h v hv (hvlen ▸ hl)).2
    (hy w.length hl) w hw rfl

theorem all_equal {n : ℕ} {L : Finset (Fin n → Fin n)} (x : Fin n → ℝ)
    (h : ∀ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) → w.length ≤ n →
      ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id) q = 0) :
    ∀ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) →
      ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id) q = 0 := by
  let Z : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
  have mem (y : Fin n → ℝ) : y ∈ LinearMap.ker Z ↔ ∑ q, y q = 0 := by
    simp [LinearMap.mem_ker, Z]
  let V (k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ {y | ∃ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) ∧ w.length ≤ k ∧
      y = x ∘ w.foldr (fun g k => k ∘ g) id}
  have gen (w : List (Fin n → Fin n)) (hw : ∀ g ∈ w, g ∈ L) {k} (hk : w.length ≤ k) :
      x ∘ w.foldr (fun g k => k ∘ g) id ∈ V k :=
    Submodule.subset_span ⟨w, hw, hk, rfl⟩
  have mono {j k} (hjk : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, hw, hl, rfl⟩
    exact ⟨w, hw, hl.trans hjk, rfl⟩
  have eq : ∃ i ≤ n, V (i+1) ≤ V i := by
    by_contra! bad
    have hd (i) (hi : i ≤ n+1) : i ≤ Module.finrank ℝ (V i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hs : V i < V (i+1) := lt_of_le_not_ge (mono (by omega)) (bad i (by omega))
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hs)
    have hl := Submodule.finrank_le (V (n+1))
    rw [Module.finrank_pi, Fintype.card_fin] at hl
    exact (Nat.not_succ_le_self n) ((hd _ le_rfl).trans hl)
  obtain ⟨i, hi, he⟩ := eq
  have closed {f} (hf : f ∈ L) : V i ≤ (V i).comap (LinearMap.funLeft ℝ ℝ f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hl, rfl⟩
    have hfw : ∀ g ∈ f :: w, g ∈ L := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hf
      · exact hw k hk
    exact he (gen (f :: w) hfw (by simp [hl]))
  have all (w : List (Fin n → Fin n)) (hw : ∀ g ∈ w, g ∈ L) :
      x ∘ w.foldr (fun g k => k ∘ g) id ∈ V i := by
    induction w with
    | nil => exact gen [] hw (Nat.zero_le _)
    | cons f w ih =>
      exact closed (hw f List.mem_cons_self)
        (ih fun k hk => hw k (List.mem_cons_of_mem f hk))
  have sub : V i ≤ LinearMap.ker Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,hl,rfl⟩
    exact (mem _).mpr (h w hw (hl.trans hi))
  exact fun w hw => (mem _).mp (sub (all w hw))

theorem mass_back {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n)) :
    ∑ q, ((fun r : Fin n => (S.card : ℝ) - if r ∈ S then (n : ℝ) else 0) ∘ f) q =
      n * ((S.card : ℝ) - (univ.filter fun i => f i ∈ S).card) := by
  simp only [Function.comp_apply, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_filter]
  ring

/-- Under the spectral test every proper nonempty set has a strictly larger preimage
under a short word. -/
theorem spectral_expansion {n : ℕ} {L : Finset (Fin n → Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ (x : Fin n → ℝ) (f : Fin n → Fin n),
      (∀ g ∈ L, 0 ≤ ∑ q, (x ∘ g ∘ f) q) → 0 ≤ ∑ q, ((B *ᵥ x) ∘ f) q)
    (htail : ∀ i < n, 0 < ∑ j ∈ range (n+1), if i < j then B.charpoly.coeff j else 0)
    (hstat : ∀ y, ∑ q, (B *ᵥ y) q = ∑ q, y q)
    (hr : ∃ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) ∧
      ∃ q, ∀ i, w.foldr (fun g k => k ∘ g) id i = q)
    {S : Finset (Fin n)} (hS : 0 < S.card) (hSn : S.card < n) :
    ∃ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) ∧ w.length ≤ n ∧
      S.card < (univ.filter fun i => w.foldr (fun g k => k ∘ g) id i ∈ S).card := by
  by_contra! hall
  have hn : (0 : ℝ) < n := by exact_mod_cast hS.trans hSn
  set x : Fin n → ℝ := fun r => (S.card : ℝ) - if r ∈ S then (n : ℝ) else 0 with hxdef
  have hx : ∑ q, x q = 0 := by
    have := mass_back (n := n) id S
    simp only [Function.comp_id, id] at this
    rw [this, filter_mem_eq_inter, univ_inter, sub_self, mul_zero]
  have h (w : List (Fin n → Fin n)) (hw : ∀ g ∈ w, g ∈ L) (hl : w.length ≤ n) :
      0 ≤ ∑ q, (x ∘ w.foldr (fun g k => k ∘ g) id) q := by
    rw [mass_back]
    exact mul_nonneg hn.le (sub_nonneg.mpr (by exact_mod_cast hall w hw hl))
  obtain ⟨w,hw,q,hq⟩ := hr
  have hz := all_equal x (equal_short hb htail hstat x hx h) w hw
  rw [mass_back] at hz
  have he : (S.card : ℝ) = (univ.filter fun i => w.foldr (fun g k => k ∘ g) id i ∈ S).card :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn.ne')
  have he' : S.card = (univ.filter fun i => w.foldr (fun g k => k ∘ g) id i ∈ S).card := by
    exact_mod_cast he
  by_cases hm : q ∈ S
  · simp only [hq, hm, filter_true, card_univ, Fintype.card_fin] at he'
    omega
  · simp only [hq, hm, filter_false, card_empty] at he'
    omega

theorem foldr_append {n : ℕ} (u v : List (Fin n → Fin n)) :
    (u ++ v).foldr (fun g k => k ∘ g) id =
      v.foldr (fun g k => k ∘ g) id ∘ u.foldr (fun g k => k ∘ g) id := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons]; rfl

/-- A synchronizing alphabet resets in quadratic time under the spectral test. -/
theorem spectral_bound {n : ℕ} {L : Finset (Fin n → Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n)
    (hb : ∀ (x : Fin n → ℝ) (f : Fin n → Fin n),
      (∀ g ∈ L, 0 ≤ ∑ q, (x ∘ g ∘ f) q) → 0 ≤ ∑ q, ((B *ᵥ x) ∘ f) q)
    (htail : ∀ i < n, 0 < ∑ j ∈ range (n+1), if i < j then B.charpoly.coeff j else 0)
    (hstat : ∀ y, ∑ q, (B *ᵥ y) q = ∑ q, y q)
    (hr : ∃ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) ∧
      ∃ q, ∀ i, w.foldr (fun g k => k ∘ g) id i = q) :
    ∃ w : List (Fin n → Fin n), (∀ g ∈ w, g ∈ L) ∧ w.length ≤ (n-1)^2 ∧
      ∃ q, ∀ i, w.foldr (fun g k => k ∘ g) id i = q := by
  have expand (k : ℕ) (S : Finset (Fin n)) (hs : 0 < S.card) (hc : n ≤ S.card + k) :
      ∃ u : List (Fin n → Fin n), (∀ g ∈ u, g ∈ L) ∧ u.length ≤ k*n ∧
        ∀ i, u.foldr (fun g k => k ∘ g) id i ∈ S := by
    induction k generalizing S with
    | zero =>
      have he : S = univ := eq_of_subset_of_card_le (subset_univ _)
        (by simpa using hc)
      exact ⟨[], by simp, by simp, by simp [he]⟩
    | succ k ih =>
      by_cases hlt : S.card < n
      · obtain ⟨w,hw,hl,hg⟩ := spectral_expansion hb htail hstat hr hs hlt
        obtain ⟨u,hu,hk,hc'⟩ := ih _ (hs.trans hg) (by omega)
        refine ⟨u ++ w, ?_, ?_, ?_⟩
        · intro f hf
          exact (List.mem_append.mp hf).elim (hu f) (hw f)
        · rw [List.length_append, Nat.succ_mul]
          omega
        · intro i
          rw [foldr_append]
          exact (mem_filter.mp (hc' i)).2
      · have he : S = univ := eq_of_subset_of_card_le (subset_univ _)
          (by simpa using Nat.le_of_not_lt hlt)
        exact ⟨[], by simp, by simp, by simp [he]⟩
  have pair : ∃ f ∈ L, ∃ q, 2 ≤ (univ.filter fun i => f i ∈ ({q} : Finset (Fin n))).card := by
    obtain ⟨w,hw,q,hq⟩ := hr
    have hi : ¬ ∀ f ∈ L, Function.Injective f := by
      intro hin
      have hinj : Function.Injective (w.foldr (fun g k => k ∘ g) id) := by
        clear hq
        induction w with
        | nil => exact Function.injective_id
        | cons f w ih =>
          exact (ih fun k hk => hw k (List.mem_cons_of_mem f hk)).comp
            (hin f (hw f List.mem_cons_self))
      have : Nontrivial (Fin n) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      obtain ⟨a,b,hne⟩ := exists_pair_ne (Fin n)
      exact hne (hinj ((hq a).trans (hq b).symm))
    push Not at hi
    obtain ⟨f,hf,hnot⟩ := hi
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨a,b,hab,hne⟩ := hnot
    refine ⟨f,hf,f a, ?_⟩
    have he : {a,b} ⊆ univ.filter fun i => f i ∈ ({f a} : Finset (Fin n)) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [hab]
    exact le_trans (by simp [hne]) (card_le_card he)
  obtain ⟨f,hf,q,hq⟩ := pair
  obtain ⟨w,hw,hl,hg⟩ := expand (n-2) (univ.filter fun i => f i ∈ ({q} : Finset (Fin n)))
    (by omega) (by omega)
  have he : (n-1)^2 = 1 + (n-2)*n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, show 2 + m - 1 = m + 1 by omega]
    ring
  refine ⟨w ++ [f], ?_, ?_, q, ?_⟩
  · intro g hg'
    rcases List.mem_append.mp hg' with h | h
    · exact hw g h
    · simpa [List.mem_singleton.mp h] using hf
  · rw [List.length_append, List.length_singleton]
    omega
  · intro i
    rw [foldr_append]
    exact mem_singleton.mp (mem_filter.mp (hg i)).2

/-- The permutation matrix of a full cycle passes the spectral test:
its characteristic polynomial is `X^n - 1`. -/
theorem cycle_test {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) (hc : g.IsCycle)
    (hs : g.support = univ) :
    ∀ i < n, 0 < ∑ j ∈ range (n+1), if i < j then
      (Matrix.of fun a b => if g a = b then (1 : ℝ) else 0).charpoly.coeff j else 0 := by
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if g a = b then (1 : ℝ) else 0
    with hB
  have power_act (i : ℕ) (x : Fin n → ℝ) (q : Fin n) : ((B^i) *ᵥ x) q = x ((g^i) q) := by
    induction i generalizing q with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hB, letter_act, Function.comp_apply, ← hB, ih,
        pow_succ, Equiv.Perm.mul_apply]
  let q : Fin n := ⟨0,hn⟩
  have horder : orderOf g = n := by rw [hc.orderOf, hs, card_univ, Fintype.card_fin]
  have hfix (x : Fin n) : g x ≠ x := Equiv.Perm.mem_support.mp (by rw [hs]; exact mem_univ _)
  let p : Fin n → Fin n := fun i => (g^i.val) q
  have surj : Function.Surjective p := by
    intro x
    obtain ⟨j,hj⟩ := hc.exists_pow_eq (hfix q) (hfix x)
    have hl : j % orderOf g < n := by rw [horder]; exact Nat.mod_lt _ hn
    exact ⟨⟨j % orderOf g,hl⟩, (by simp [p, pow_mod_orderOf, hj])⟩
  have inj : Function.Injective p :=
    ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj,rfl⟩).1
  have zero (i : ℕ) (hi : 0 < i) (hi' : i < n) : B.charpoly.coeff i = 0 := by
    let x : Fin n → ℝ := fun r => if r = (g^i) q then 1 else 0
    have hh := char_at B x q
    rw [sum_range_succ, sum_eq_single_of_mem i (mem_range.mpr hi')] at hh
    · have hgi : q ≠ (g^i) q := by
        intro hgi
        have he : p ⟨0,hn⟩ = p ⟨i,hi'⟩ := by simpa [p] using hgi
        have h0 := congrArg Fin.val (inj he)
        exact hi.ne h0
      have hgn : g^n = 1 := by simpa [horder] using pow_orderOf_eq_one g
      simpa [power_act, hgn, x, hgi] using hh
    · intro j hj hne
      have hd : (g^j) q ≠ (g^i) q := fun hji =>
        hne (congrArg Fin.val (inj (show p ⟨j,mem_range.mp hj⟩ = p ⟨i,hi'⟩ from hji)))
      simp [power_act, x, hd]
  have top : B.charpoly.coeff n = 1 := by
    simpa using B.charpoly_monic.coeff_natDegree
  intro i hi
  rw [sum_range_succ, if_pos hi, top]
  have hu : ∑ j ∈ range n, (if i < j then B.charpoly.coeff j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    split
    · exact zero _ (by omega) (mem_range.mp hj)
    · rfl
  rw [hu]
  norm_num

/-- Dubuc's theorem for maps on `Fin n`: a synchronizing alphabet containing a full
cycle has a reset word of length at most `(n-1)^2`. -/
theorem circular_bound {n : ℕ} (hn : 2 ≤ n) (g : Equiv.Perm (Fin n)) (hc : g.IsCycle)
    (hs : g.support = univ) {L : Finset (Fin n → Fin n)} (hg : (g : Fin n → Fin n) ∈ L)
    (hr : ∃ w : List (Fin n → Fin n), (∀ k ∈ w, k ∈ L) ∧
      ∃ q, ∀ i, w.foldr (fun g k => k ∘ g) id i = q) :
    ∃ w : List (Fin n → Fin n), (∀ k ∈ w, k ∈ L) ∧ w.length ≤ (n-1)^2 ∧
      ∃ q, ∀ i, w.foldr (fun g k => k ∘ g) id i = q := by
  apply spectral_bound hn _ (cycle_test (by omega) g hc hs) _ hr
  · intro x f hx
    rw [letter_act]
    exact hx _ hg
  · intro y
    rw [letter_act]
    exact Equiv.sum_comp g y

/-- Dubuc's theorem for automata: a synchronizing DFA with a letter acting as one full
cycle on its `n ≥ 2` states has a reset word of length at most `(n-1)^2`. -/
theorem dfa_circular {α σ : Type} [Fintype σ] (M : DFA α σ) (hn : 2 ≤ Fintype.card σ)
    (hs : M.IsSynchronizing) (b : α)
    (hb : ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  set n := Fintype.card σ with hndef
  let e : σ ≃ Fin n := Fintype.equivFin σ
  let φ : α → Fin n → Fin n := fun a i => e (M.step (e.symm i) a)
  let L : Finset (Fin n → Fin n) := univ.filter fun f => ∃ a, φ a = f
  have track_map (w : List α) (i : Fin n) :
      (w.map φ).foldr (fun g k => k ∘ g) id i = e (M.evalFrom (e.symm i) w) := by
    induction w generalizing i with
    | nil => simp
    | cons a w ih =>
      rw [List.map_cons, List.foldr_cons, Function.comp_apply, ih]
      simp [φ, DFA.evalFrom_cons]
  have valid_map (w : List α) : ∀ f ∈ w.map φ, f ∈ L := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact mem_filter.mpr ⟨mem_univ _, a, rfl⟩
  have lift (u : List (Fin n → Fin n)) (hu : ∀ f ∈ u, f ∈ L) : ∃ w : List α, w.map φ = u := by
    induction u with
    | nil => exact ⟨[], rfl⟩
    | cons f u ih =>
      obtain ⟨a, ha⟩ := (mem_filter.mp (hu f List.mem_cons_self)).2
      obtain ⟨w, hw⟩ := ih fun k hk => hu k (List.mem_cons_of_mem f hk)
      exact ⟨a :: w, by rw [List.map_cons, ha, hw]⟩
  -- the cycle as a permutation of `Fin n`
  have hinj : Function.Injective (φ b) := by
    have hsurj : Function.Surjective (fun q => M.step q b) := by
      intro y
      obtain ⟨x⟩ : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨k, hk⟩ := hb (M.step x b) y
      refine ⟨(fun q => M.step q b)^[k] x, ?_⟩
      rw [← hk]
      exact (Function.iterate_succ_apply' (fun q => M.step q b) k x).symm.trans
        (Function.iterate_succ_apply (fun q => M.step q b) k x)
    have hbij : Function.Bijective (fun q => M.step q b) :=
      (Finite.injective_iff_surjective.mpr hsurj) |> fun h => ⟨h, hsurj⟩
    intro i j hij
    have : M.step (e.symm i) b = M.step (e.symm j) b := e.injective hij
    exact e.symm.injective (hbij.1 this)
  let g : Equiv.Perm (Fin n) := Equiv.ofBijective (φ b) (Finite.injective_iff_bijective.mp hinj)
  have hiter (k : ℕ) (i : Fin n) : (g^k) i = e ((fun q => M.step q b)^[k] (e.symm i)) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      simp [g, φ]
  have hreach (i j : Fin n) : ∃ k : ℕ, (g^k) i = j := by
    obtain ⟨k, hk⟩ := hb (e.symm i) (e.symm j)
    exact ⟨k, by rw [hiter, hk, Equiv.apply_symm_apply]⟩
  have hfix (i : Fin n) : g i ≠ i := by
    intro hgi
    have hpow (k : ℕ) : (g^k) i = i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hgi]
    have : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, hk⟩ := hreach i j
    exact hj (by rw [← hk, hpow])
  have hcyc : g.IsCycle := by
    have : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨i⟩ : Nonempty (Fin n) := inferInstance
    refine ⟨i, hfix i, fun j _ => ?_⟩
    obtain ⟨k, hk⟩ := hreach i j
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
  have hsupp : g.support = univ := by
    ext i
    simp [Equiv.Perm.mem_support, hfix i]
  have hgL : (g : Fin n → Fin n) ∈ L := mem_filter.mpr ⟨mem_univ _, b, rfl⟩
  have hr : ∃ w : List (Fin n → Fin n), (∀ k ∈ w, k ∈ L) ∧
      ∃ q, ∀ i, w.foldr (fun g k => k ∘ g) id i = q := by
    obtain ⟨w, p, hp⟩ := hs
    exact ⟨w.map φ, valid_map w, e p, fun i => by rw [track_map, hp]⟩
  obtain ⟨u, hu, hl, q, hq⟩ := circular_bound hn g hcyc hsupp hgL hr
  obtain ⟨w, rfl⟩ := lift u hu
  refine ⟨w, ⟨e.symm q, fun s => ?_⟩, by simpa using hl⟩
  have h := hq (e s)
  rw [track_map, Equiv.symm_apply_apply] at h
  rw [← h, Equiv.symm_apply_apply]

/-- Transitive permutation group, no circular letter. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    (¬ ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (∀ x y : σ, ∃ w : List α, (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧
      M.evalFrom x w = y) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- Intransitive permutation group, no circular letter. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    (¬ ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (¬ ∀ x y : σ, ∃ w : List α, (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧
      M.evalFrom x w = y) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 α σ _ M h7 hsync hsc hhard hno3 hbij hcert
  by_cases hcirc : ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y
  · obtain ⟨b, hb⟩ := hcirc
    exact dfa_circular M (by omega) hsync b hb
  · by_cases htr : ∀ x y : σ, ∃ w : List α,
        (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧ M.evalFrom x w = y
    · exact h1 M h7 hsync hsc hhard hno3 hbij hcert hcirc htr
    · exact h2 M h7 hsync hsc hhard hno3 hbij hcert hcirc htr

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H1_R1
