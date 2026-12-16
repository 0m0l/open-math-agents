import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2
-- Spectral criterion adapted from proofs/CernyConjecture.cerny_conjecture.R3.H2.R1.H2.lean (@RiverMint78)
-- Kari's theorem adapted from proofs/CernyConjecture.cerny_conjecture.R2.H1.lean (merged in #189071, @futurum-dev)

/-!
# Circular automata (Dubuc 1998) and Eulerian sub-alphabets (Kari 2003) in Černý `R1.H1.R1.H2.R1.H2.R1.H2`

Two classical special cases of the Černý conjecture are settled directly for this step.

* **Circular case.** Some letter acts on the states as one full cycle (Dubuc 1998). The
  spectral criterion from the merged height-form proof `CernyConjecture.cerny_conjecture.R3.H2.R1.H2`
  is transferred to automata. The cycle's permutation matrix has characteristic polynomial
  `X^n - 1`, whose quotient by `X - 1` has positive coefficients. Cayley–Hamilton then gives
  every proper nonempty set a strictly larger preimage under a word of length at most `n`.
* **Eulerian case.** A finite set `A` of letters synchronizes the automaton, and every state
  has exactly `|A|` incoming `A`-transitions (Kari 2003). The proof is Steinberg's averaging
  argument from the merged proof of `CernyConjecture.cerny_conjecture.R2.H1`. It is applied
  to the sub-automaton on `A`, whose reset words are reset words of the whole automaton.

Two hypotheses remain, both with neither a circular letter nor a synchronizing Eulerian
finite sub-alphabet:
* `H1`: some letter is bijective;
* `H2`: no letter is bijective.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

open Finset

theorem preimage_nil {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (S : Finset σ) :
    (Finset.univ.filter fun q => M.evalFrom q [] ∈ S) = S := by
  ext q
  rw [Finset.mem_filter]
  simp

theorem preimage_cons {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (S : Finset σ) (a : α) (w : List α) :
    (Finset.univ.filter fun q => M.evalFrom q (a :: w) ∈ S) =
      Finset.univ.filter fun q => M.step q a ∈ (Finset.univ.filter fun q => M.evalFrom q w ∈ S) := by
  ext q
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [DFA.evalFrom_cons]

theorem sum_preimage_step {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (T : Finset σ) :
    ∑ a : α, (Finset.univ.filter fun q : σ => M.step q a ∈ T).card =
      T.card * Fintype.card α := by
  classical
  have h1 : ∀ a : α, (Finset.univ.filter fun q : σ => M.step q a ∈ T).card =
      ∑ q : σ, ∑ p ∈ T, if M.step q a = p then (1 : ℕ) else 0 := by
    intro a
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : M.step q a ∈ T
    · simp [hq]
    · simp [hq]
  simp_rw [h1]
  calc
    ∑ a : α, ∑ q : σ, ∑ p ∈ T, (if M.step q a = p then 1 else 0)
      = ∑ a : α, ∑ p ∈ T, ∑ q : σ, (if M.step q a = p then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ p ∈ T, ∑ a : α, ∑ q : σ, (if M.step q a = p then 1 else 0) := Finset.sum_comm
    _ = ∑ p ∈ T, ∑ q : σ, ∑ a : α, (if M.step q a = p then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p ∈ T, (Finset.univ.filter fun t : σ × α => M.step t.1 t.2 = p).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ p ∈ T, Fintype.card α := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, heuler p]
    _ = T.card * Fintype.card α := by simp

theorem wordMap_one {α σ : Type} (M : DFA α σ) (w : List α) :
    (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)) (1 : σ → ℚ) = 1 := by
  ext q
  simp [LinearMap.funLeft_apply]

theorem wordMap_indVec {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (S : Finset σ) (w : List α) :
    (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)) (fun q => if q ∈ S then (1:ℚ) else 0) =
      fun q => if q ∈ (Finset.univ.filter fun q => M.evalFrom q w ∈ S) then (1:ℚ) else 0 := by
  ext q
  simp [LinearMap.funLeft_apply]

theorem exists_expanding_word {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (r : List α) (z : σ) (hreset : ∀ y : σ, M.evalFrom y r = z)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (_hα : 0 < Fintype.card α) (S : Finset σ) (hSpos : 0 < S.card)
    (hSlt : S.card < Fintype.card σ) :
    ∃ u : List α, u.length ≤ Fintype.card σ - 1 ∧ S.card < ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)).card := by
  classical
  let n := Fintype.card σ
  have hn2 : 2 ≤ n := by omega
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_contra hno
  push Not at hno
  have hconst : ∀ k ≤ n - 1, ∀ u : List α, u.length = k →
      ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)).card = S.card := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      rw [preimage_nil]
    | succ k ih =>
      intro u hu
      cases u with
      | nil => simp at hu
      | cons a v =>
        have hv : v.length = k := by simpa using hu
        have hveq : ((Finset.univ.filter fun q => M.evalFrom q v ∈ S)).card = S.card := ih (by omega) v hv
        have hsum : ∑ b : α, ((Finset.univ.filter fun q => M.evalFrom q (b :: v) ∈ S)).card = ∑ _b : α, S.card := by
          simp_rw [preimage_cons]
          rw [sum_preimage_step M heuler ((Finset.univ.filter fun q => M.evalFrom q v ∈ S)), hveq]
          simp [mul_comm]
        have hle : ∀ b : α, ((Finset.univ.filter fun q => M.evalFrom q (b :: v) ∈ S)).card ≤ S.card := fun b =>
          hno (b :: v) (by simp [hv]; omega)
        by_contra hne
        have hlt : ((Finset.univ.filter fun q => M.evalFrom q (a :: v) ∈ S)).card < S.card := lt_of_le_of_ne (hle a) hne
        have hsum_lt : ∑ b : α, ((Finset.univ.filter fun q => M.evalFrom q (b :: v) ∈ S)).card < ∑ _b : α, S.card :=
          Finset.sum_lt_sum (fun b _ => hle b) ⟨a, Finset.mem_univ a, hlt⟩
        exact absurd hsum hsum_lt.ne
  let vec (w : List α) : σ → ℚ :=
    (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q w ∈ S)) then (1:ℚ) else 0) - ((S.card : ℚ) / (n : ℚ)) • (1 : σ → ℚ)
  have hword_vec : ∀ w : List α, (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)) (vec []) = vec w := by
    intro w
    ext q
    simp [vec, LinearMap.funLeft_apply]
    exact if_congr Iff.rfl rfl rfl
  let sumL : (σ → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ q : σ, f q
      map_add' := fun f g => Finset.sum_add_distrib
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  let H : Submodule ℚ (σ → ℚ) := LinearMap.ker sumL
  have h1_not_H : (1 : σ → ℚ) ∉ H := by
    simp [H, sumL]
    omega
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop => h1_not_H (htop ▸ trivial)
  have hfin_V : Module.finrank ℚ (σ → ℚ) = n := by
    simp [n]
  have hfin_H : Module.finrank ℚ H ≤ n - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    rw [finrank_top, hfin_V] at hlt
    omega
  have hvec_mem_H : ∀ u : List α, u.length ≤ n - 1 → vec u ∈ H := by
    intro u hu
    have hcard : ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)).card = S.card := hconst u.length hu u rfl
    simp only [H, LinearMap.mem_ker, sumL, LinearMap.coe_mk, AddHom.coe_mk, vec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hind : ∑ q : σ, (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q u ∈ S)) then (1:ℚ) else 0) q = (S.card : ℚ) := by
      simp [hcard]
    rw [hind]
    field_simp [hn0]
    ring
  let W (k : ℕ) : Submodule ℚ (σ → ℚ) :=
    Submodule.span ℚ { v | ∃ u : List α, u.length ≤ k ∧ v = vec u }
  have hW_mono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono fun v ⟨u, hu, hv⟩ => ⟨u, by omega, hv⟩
  have hW_sub_H : W (n - 1) ≤ H := by
    refine Submodule.span_le.mpr fun v ⟨u, hu, hv⟩ => hv ▸ hvec_mem_H u hu
  have hvec0_ne : vec [] ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hSpos
    intro hzero
    have hval := congrFun hzero q₀
    simp only [vec, preimage_nil, Pi.sub_apply, hq₀, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Pi.zero_apply] at hval
    have : (S.card : ℚ) = (n : ℚ) := by
      field_simp [hn0] at hval
      linarith
    have : S.card = n := Nat.cast_injective this
    omega
  have hW0_pos : 1 ≤ Module.finrank ℚ (W 0) := by
    by_contra h0
    have hzero : Module.finrank ℚ (W 0) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hzero
    have : vec [] ∈ W 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
    rw [hzero, Submodule.mem_bot] at this
    exact hvec0_ne this
  have hstabilize : ∃ k < n - 1, W k = W (k + 1) := by
    by_contra hstrict
    push Not at hstrict
    have hgrow : ∀ k ≤ n - 1, k + 1 ≤ Module.finrank ℚ (W k) := by
      intro k hk
      induction k with
      | zero => simpa using hW0_pos
      | succ k ih =>
        have hlt : W k < W (k + 1) := lt_of_le_of_ne (hW_mono k) (hstrict k (by omega))
        have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
        have hprev := ih (by omega)
        omega
    have htop_dim := hgrow (n - 1) le_rfl
    have hle_H := Submodule.finrank_mono hW_sub_H
    omega
  obtain ⟨k, hk, hWk⟩ := hstabilize
  have hk_le : k ≤ n - 1 := by omega
  have hWk_sub_H : W k ≤ H := le_trans (by
    clear hWk hk
    induction k with
    | zero => exact fun _ hx => hW_sub_H (by
        have hle : W 0 ≤ W (n - 1) := Submodule.span_mono fun v ⟨u, hu, hv⟩ => ⟨u, by omega, hv⟩
        exact hle hx)
    | succ k _ => exact fun _ hx => hW_sub_H (by
        have hle : W (k + 1) ≤ W (n - 1) :=
          Submodule.span_mono fun v ⟨u, hu, hv⟩ => ⟨u, by omega, hv⟩
        exact hle hx)) le_rfl
  have hinv : ∀ a : α, ∀ v ∈ W k, (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) v ∈ W k := by
    intro a v hv
    refine Submodule.span_induction (p := fun x _ => (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) x ∈ W k) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u, hu, rfl⟩
      have hshift : (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) (vec u) = vec (a :: u) := by
        rw [← hword_vec u, ← hword_vec (a :: u)]
        rfl
      rw [hshift, hWk]
      exact Submodule.subset_span ⟨a :: u, by simp; omega, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact (W k).add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact (W k).smul_mem c hx
  have hall_in_Wk : ∀ w : List α, vec w ∈ W k := by
    intro w
    induction w with
    | nil => exact Submodule.subset_span ⟨[], Nat.zero_le k, rfl⟩
    | cons a w ih =>
      have hshift : (LinearMap.funLeft ℚ ℚ (fun q => M.step q a)) (vec w) = vec (a :: w) := by
        rw [← hword_vec w, ← hword_vec (a :: w)]
        rfl
      rw [← hshift]
      exact hinv a (vec w) ih
  have hr_in_H : vec r ∈ H := hWk_sub_H (hall_in_Wk r)
  have hpre_r : (Finset.univ.filter fun q => M.evalFrom q r ∈ S) = Finset.univ ∨ (Finset.univ.filter fun q => M.evalFrom q r ∈ S) = ∅ := by
    by_cases hz : z ∈ S
    · left
      ext q
      simp [hreset q, hz]
    · right
      ext q
      simp [hreset q, hz]
  simp only [H, LinearMap.mem_ker, sumL, LinearMap.coe_mk, AddHom.coe_mk, vec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr_in_H
  have hcard_n : (Fintype.card σ : ℚ) = (n : ℚ) := rfl
  rw [hcard_n] at hr_in_H
  rcases hpre_r with hr_univ | hr_empty
  · have hind : ∑ q : σ, (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q r ∈ S)) then (1:ℚ) else 0) q = (n : ℚ) := by
      simp [hr_univ, n]
    rw [hind] at hr_in_H
    have : (n : ℚ) = (S.card : ℚ) := by
      field_simp [hn0] at hr_in_H
      linarith
    have : n = S.card := Nat.cast_injective this
    omega
  · have hind : ∑ q : σ, (fun q => if q ∈ ((Finset.univ.filter fun q => M.evalFrom q r ∈ S)) then (1:ℚ) else 0) q = 0 := by
      simp [hr_empty]
    rw [hind] at hr_in_H
    have : (S.card : ℚ) = 0 := by
      field_simp [hn0] at hr_in_H
      linarith
    have : S.card = 0 := Nat.cast_injective this
    omega

theorem evalFrom_append' {α σ : Type} (M : DFA α σ) (q : σ) (v u : List α) :
    M.evalFrom q (v ++ u) = M.evalFrom (M.evalFrom q v) u := by
  simp [DFA.evalFrom]

theorem build_sync_word {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (r : List α) (z : σ) (hreset : ∀ y : σ, M.evalFrom y r = z)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (hα : 0 < Fintype.card α) :
    ∀ m : ℕ, ∀ S : Finset σ, Fintype.card σ - S.card = m → 0 < S.card →
      ∃ w : List α, w.length ≤ m * (Fintype.card σ - 1) ∧ ∀ q : σ, M.evalFrom q w ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hm hSpos
    by_cases hfull : S.card = Fintype.card σ
    · have huniv : S = Finset.univ := Finset.eq_univ_of_card S hfull
      refine ⟨[], by simp, fun q => ?_⟩
      simp [huniv]
    · have hSle : S.card ≤ Fintype.card σ := Finset.card_le_univ S
      have hSlt : S.card < Fintype.card σ := lt_of_le_of_ne hSle hfull
      obtain ⟨u, hu_len, hu_gt⟩ :=
        exists_expanding_word M r z hreset heuler hα S hSpos hSlt
      let S' := (Finset.univ.filter fun q => M.evalFrom q u ∈ S)
      have hu_gt' : S.card < S'.card := hu_gt
      have hS'le : S'.card ≤ Fintype.card σ := Finset.card_le_univ S'
      have hm' : Fintype.card σ - S'.card < m := by omega
      have hS'pos : 0 < S'.card := lt_trans hSpos hu_gt'
      obtain ⟨v, hv_len, hv_mem⟩ := ih (Fintype.card σ - S'.card) hm' S' rfl hS'pos
      refine ⟨v ++ u, ?_, fun q => ?_⟩
      · simp only [List.length_append]
        have hmul : (Fintype.card σ - S'.card + 1) * (Fintype.card σ - 1) ≤
            m * (Fintype.card σ - 1) := Nat.mul_le_mul_right _ (by omega)
        linarith [Nat.add_mul (Fintype.card σ - S'.card) 1 (Fintype.card σ - 1)]
      · rw [evalFrom_append']
        have hq := hv_mem q
        simp only [S', Finset.mem_filter] at hq
        exact hq.2

/-- Kari (2003): the Černý bound for Eulerian automata over a finite alphabet. -/
theorem kari {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ) (sync : M.IsSynchronizing)
    (heuler : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  obtain ⟨r, z, hreset⟩ := sync
  by_cases hn : Fintype.card σ ≤ 1
  · have hsub : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp hn
    refine ⟨[], ⟨z, fun x => ?_⟩, by simp⟩
    exact Subsingleton.elim (M.evalFrom x []) z
  · have hn2 : 2 ≤ Fintype.card σ := by omega
    have hα : 0 < Fintype.card α := by
      by_contra hα0
      have hα_zero : Fintype.card α = 0 := by omega
      have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp hα_zero
      have hr : r = [] := by
        cases r with
        | nil => rfl
        | cons a _ => exact False.elim (hemp.false a)
      have hsub : Subsingleton σ := ⟨fun x y => by
        have hx := hreset x
        have hy := hreset y
        rw [hr] at hx hy
        simp only [DFA.evalFrom_nil] at hx hy
        exact hx.trans hy.symm⟩
      have : Fintype.card σ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hw_len, hw_mem⟩ :=
      build_sync_word
        M r z hreset heuler hα (Fintype.card σ - 1) {z} (by simp) (by simp)
    refine ⟨w, ⟨z, fun q => ?_⟩, ?_⟩
    · simpa using hw_mem q
    · simpa [sq] using hw_len

/-- A finite Eulerian sub-alphabet that synchronizes the automaton gives Kari's bound. -/
theorem sub_eulerian {α σ : Type} [Fintype σ] (M : DFA α σ) (A : Finset α)
    (hsyncA : ∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w)
    (heuler : ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  let N : DFA A σ := ⟨fun q a => M.step q a.1, M.start, M.accept⟩
  have hev (u : List A) (q : σ) : N.evalFrom q u = M.evalFrom q (u.map Subtype.val) := by
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (M.step q a.1)
  have hN : N.IsSynchronizing := by
    obtain ⟨w, hw, p, hp⟩ := hsyncA
    refine ⟨w.pmap Subtype.mk hw, p, fun q => ?_⟩
    have hmap : (w.pmap Subtype.mk hw).map Subtype.val = w := by
      simp [List.map_pmap]
    rw [hev, hmap]
    exact hp q
  obtain ⟨u, ⟨p, hp⟩, hl⟩ := kari N hN (fun q => by rw [heuler q, Fintype.card_coe])
  refine ⟨u.map Subtype.val, ⟨p, fun q => by rw [← hev]; exact hp q⟩, by simpa using hl⟩

/-- No circular letter, no synchronizing Eulerian finite sub-alphabet, some bijective letter. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    13 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a : α, 7 ≤ (univ.image (fun q => M.step q a)).card) →
    (45 ≤ Fintype.card σ → ∀ a : α, 8 ≤ (univ.image (fun q => M.step q a)).card) →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (¬ ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∃ a : α, Function.Bijective (fun q => M.step q a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- No circular letter, no synchronizing Eulerian finite sub-alphabet, no bijective letter. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    13 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a : α, 7 ≤ (univ.image (fun q => M.step q a)).card) →
    (45 ≤ Fintype.card σ → ∀ a : α, 8 ≤ (univ.image (fun q => M.step q a)).card) →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (¬ ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 α σ i0 i1 M p0 p1 p2 p3 p4 p5 p6 p7 p8
  by_cases hcirc : ∃ b : α, ∀ x y : σ, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y
  · obtain ⟨b, hb⟩ := hcirc
    exact dfa_circular M (by omega) p1 b hb
  · by_cases he : ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
        ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card
    · obtain ⟨A, hA, heA⟩ := he
      exact sub_eulerian M A hA heA
    · by_cases hbij : ∃ a : α, Function.Bijective (fun q => M.step q a)
      · exact h1 M p0 p1 p2 p3 p4 p5 p6 p7 p8 hcirc he hbij
      · exact h2 M p0 p1 p2 p3 p4 p5 p6 p7 p8 hcirc he (fun a ha => hbij ⟨a, ha⟩)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
