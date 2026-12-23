import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2
import Mathlib

/-!
# Proof of WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H2

Wilf's inequality `c(S) <= e(S) * n(S)` when `3 * m < c` and `2 * e < m <= 3 * e` (Eliahou's
theorem `e >= m / 3`).

Proof structure:
1. For `e <= 3`, inline the Froberg-Gottlieb-Haggkvist theorem via maximal gaps (peaks) and the
   planar Apery staircase corner bound.
2. For `4 <= e` (so `m >= 9`), write `c = L * m + rho` (`L >= 3`, `1 <= rho <= m`) and sort the
   nonzero Apery elements strictly below `c` as `a_0 < a_1 < ... < a_{k-1}` with residues
   `r_0, ..., r_{k-1} in [1, m - 1]`. Every decomposable Apery element lies in the pairwise sumset
   of `{a_0, ..., a_{k-1}}` below `c + m`, forcing `k >= 3`.
3. Every pair `a_i + a_j < c + m` satisfies `N(r_i) + N(r_j) >= L`, with `>= L + 1` whenever
   `r_i < rho` or `r_j < rho`. Split on the threshold graph edges `(0, 4)`, `(1, 3)`, `(2, 2)`,
   and `(1, 2)`:
   - Branch 1 (`a_0 + a_4, a_1 + a_3, 2 * a_2 < c + m`): `2 * n >= 7 * L + 2`, so `n >= 3 * L + 3`.
   - Branch 4 (`a_0 + a_4, a_1 + a_3 < c + m <= 2 * a_2`) and Branch 3A (`a_0 + a_4, a_1 + a_2 < c + m <= a_1 + a_3`):
     closed uniformly by a two-disjoint-pairs lemma (`k >= 6` gives `3 * L + 3`; `k = 5` gives
     `|T| <= 9` and `m - rho <= 3 < 4` when `e * (3 * L + 2) < c`).
   - Branch 3B (`a_0 + a_4 < c + m <= a_1 + a_2`): all decomposable elements are multiples of `a_0`,
     shifts `p + a_0` of minimal generators, or `2 * a_1`; maximal multiple `s` satisfies `s = 4`
     (if `a_1 = 2 * a_0`) or `s = 3` (if `a_1 != 2 * a_0`), both forcing `m = 2 * e + 1` and beating
     `(L + 1) * (2 * e + 1)` directly.
   - Branch 2 (`k <= 4` or `a_0 + a_4 >= c + m`): all decomposable sums come from `{a_0..a_3}`
     (`|T| <= 10`, `e <= 9`), closing by exact residue bounds and the single `(4, 12), rho = 9`
     collision `9 + 11 = 10 + 10 (mod 12)`.
-/

namespace WilfR2H2Proof

open AddSubmonoid WilfNumericalSemigroupConjecture

/-! ### Part 1: Froberg-Gottlieb-Haggkvist (`e <= 3`) -/

private def Atm (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma aind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ Atm S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0
    · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

private def Pk (S : AddSubmonoid ℕ) (f : ℕ) : Prop := f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma cpk {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, Pk S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bd (x : ℕ) (hx : x ∉ S) : x < S.conductor :=
    lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    let Q s := s ∈ S ∧ g + s ∉ S
    let m := Nat.findGreatest Q S.conductor
    have hm : m ∈ S ∧ g + m ∉ S :=
      Nat.findGreatest_spec (P := Q) (Nat.zero_le _)
        ⟨S.zero_mem, by simpa using (Finset.mem_filter.1 hg).2⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ ⟨hm.2, fun s hs hpos =>
      by_contra fun hbad =>
        Nat.findGreatest_is_greatest (by omega : m < m + s) (by have := bd _ hbad; omega)
          ⟨S.add_mem hm.1 hs, by rwa [← Nat.add_assoc]⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bd _ hm.2; omega), hm.1⟩⟩, by simp⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]
  omega

private def Cor (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)

private def Nch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

private lemma cbd (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, Nch D i j → Nch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, Cor D i j → (i, j) ∈ T := by
  classical
  have height {i j l} (h : Cor D i j) (h' : Cor D i l) : j = l :=
    le_antisymm (not_lt.1 fun hlt => h'.2.2 (down le_rfl hlt h.1))
      (not_lt.1 fun hlt => h.2.2 (down le_rfl hlt h'.1))
  have step {i j k l} (h : Cor D i j) (h' : Cor D k l) (hlt : i < k) : ∃ u, Nch D i u := by
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex :=
      Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ down hlt (Nat.zero_le _) h'.1)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨u, by simpa [hu] using hf, down le_rfl (by omega) h.1,
      of_not_not (Nat.find_min hex (by omega))⟩
  by_cases h : ∃ i j, Cor D i j
  · let i := Nat.find h
    obtain ⟨j, hj⟩ := Nat.find_spec h
    have hmin {k l} (hk : Cor D k l) : i ≤ k := Nat.find_min' h ⟨l, hk⟩
    by_cases hnext : ∃ k l, i < k ∧ Cor D k l
    · obtain ⟨k, l, hik, hl⟩ := hnext
      obtain ⟨u, hu⟩ := step hj hl hik
      have last {t v s w} (ht : i < t) (hv : Cor D t v) (hw : Cor D s w) : s ≤ t :=
        not_lt.1 fun hts => (step hv hw hts).elim fun _ hu' => ht.ne (unique hu hu')
      refine ⟨{(i, j), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hw => ?_⟩
      by_cases his : i = s
      · subst s; simp [height hj hw]
      · have hs : i < s := lt_of_le_of_ne (hmin hw) his
        have : s = k := le_antisymm (last hik hl hw) (last hs hw hl)
        subst s; simp [height hl hw]
    · refine ⟨{(i, j)}, by simp, fun s w hw => ?_⟩
      have : i = s := by by_contra hne; exact hnext ⟨s, w, lt_of_le_of_ne (hmin hw) hne, hw⟩
      subst s; simp [height hj hw]
  · exact ⟨∅, by simp, fun i j hj => (h ⟨i, j, hj⟩).elim⟩

private def Std (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

private lemma sdn {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : Std a b c k l) : Std a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

private lemma nun {a b c i j k l : ℕ}
    (h : Nch (Std a b c) i j) (h' : Nch (Std a b c) k l) : i = k := by
  classical
  have nmult {x y : ℕ} (hn : Nch (Std a b c) x y) :
      ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.1 hn.1
    cases u with
    | succ u =>
      exact (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at he ⊢; omega, by omega⟩).elim
    | zero =>
      cases v with
      | zero => exact ⟨t, by simpa using he⟩
      | succ v =>
        exact (hn.2.2 ⟨t, 0, v,
          by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢; omega, by omega⟩).elim
  have noright {x y z w : ℕ} (hx : Nch (Std a b c) x y) (hz : Nch (Std a b c) z w)
      (hxz : x < z) : False := by
    have hwy : w < y := by
      by_contra hle
      push Not at hle
      exact hx.1 (sdn (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := nmult hx
    obtain ⟨s, hs⟩ := nmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
    have hbal : p * b + t * a = q * c + s * a := by
      rw [hp] at hs; rw [hq] at ht; simp only [Nat.add_mul, Nat.one_mul] at ht hs; omega
    have hpb := sdn (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
    have hqc := sdn (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
    by_cases hts : t ≤ s
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
      rw [hd, Nat.add_mul] at hbal
      exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [hd, Nat.add_mul] at hbal
      exact hqc ⟨d, p, 0,
        by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega, Or.inl (by omega)⟩
  exact le_antisymm (not_lt.1 (noright h' h)) (not_lt.1 (noright h h'))

private lemma mulm {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa using S.nsmul_mem ha k

private lemma gcz {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.succ_mul] at he
    exact (hf ((show f = k * a + z by omega) ▸ S.add_mem (mulm ha k) hz)).elim

private lemma wilf_embeddingDim_le_three (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (he : S.embeddingDim ≤ 3) : S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  change (Atm S).ncard ≤ 3 at he
  change _ ≤ (Atm S).ncard * _
  have hfin : (Atm S).Finite :=
    (Set.finite_Iio (2 * S.conductor + 2)).subset fun x hx => Set.mem_Iio.2 <| not_le.1 fun h =>
      hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
        hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  have nz : (Atm S).ncard ≠ 0 := fun h => by
    have hn := (Set.ncard_eq_zero hfin).1 h
    have : S.conductor + 1 = 0 := aind (P := (· = 0)) rfl
      (fun _ hx => by simp [hn] at hx) (by intros; omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (Atm S).ncard = 1 ∨ (Atm S).ncard = 2 ∨ (Atm S).ncard = 3 by omega) with
    h | h | h <;> rw [h]
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    have hm : a ∈ Atm S := by simp [ha]
    have hd : ∀ x ∈ S, a ∣ x := aind (dvd_zero _)
      (fun t ht => by simp [show t = a by simpa [ha] using ht]) fun _ _ => dvd_add
    simpa using cpk hS ∅ fun f hf => (hf.1 <| by
      obtain ⟨k, rfl⟩ := Nat.dvd_add_self_right.1 (hd _ (hf.2 a hm.2.1 hm.1))
      simpa [mul_comm] using mulm hm.2.1 k).elim
  · obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.1 h
    have ha : a ∈ Atm S := by simp [hab]
    have hb : b ∈ Atm S := by simp [hab]
    have gen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b := aind ⟨0, 0, by simp⟩
      (fun x hx => by
        rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
        exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩])
      fun _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩ => ⟨k + l, i + j, by rw [h1, h2]; ring⟩
    have rep (x : ℕ) (hx : Pk S x) : ∃ i, x + a = i * b := by
      obtain ⟨k, i, he⟩ := gen _ (hx.2 _ ha.2.1 ha.1)
      exact ⟨i, by simpa [gcz hx.1 ha.2.1 (mulm hb.2.1 i) he] using he⟩
    have hle {x y} (hx : Pk S x) (hy : Pk S y) : x ≤ y := by
      obtain ⟨i, hi⟩ := rep x hx
      obtain ⟨j, hj⟩ := rep y hy
      by_contra hlt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
        (not_lt.1 fun h => hlt (by have := Nat.mul_le_mul_right b h.le; omega) : j ≤ i)
      rw [Nat.add_mul] at hi
      exact hx.1 ((show x = y + d * b by omega) ▸ hy.2 _ (mulm hb.2.1 d) (by omega))
    simpa using cpk hS {sInf {x | Pk S x}} fun g hg =>
      Finset.mem_singleton.2 (le_antisymm
        (hle hg (Nat.sInf_mem (s := {x | Pk S x}) ⟨g, hg⟩)) (Nat.sInf_le hg))
  · obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.1 h
    have ha : a ∈ Atm S := by simp [habc]
    have hb : b ∈ Atm S := by simp [habc]
    have hc : c ∈ Atm S := by simp [habc]
    have gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c := aind ⟨0, 0, 0, by simp⟩
      (fun x hx => by
        rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩])
      fun _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩ => ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
    obtain ⟨T, hcard, hT⟩ := cbd (Std a b c) sdn nun
    let val (p : ℕ × ℕ) := p.1 * b + p.2 * c - a
    have hpk := cpk hS (T.image val) fun f hf => by
      have hex : ∃ i j, f + a = i * b + j * c := by
        obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha.2.1 ha.1)
        rw [Nat.add_assoc] at he
        exact ⟨i, j,
          by simpa [gcz hf.1 ha.2.1 (S.add_mem (mulm hb.2.1 i) (mulm hc.2.1 j)) he] using he⟩
      obtain ⟨j, he⟩ := Nat.find_spec hex
      set i := Nat.find hex
      have K x (hx : x ∈ Atm S) p q (h : p * b + q * c = f + a + x) : ¬ Std a b c p q :=
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hx.2.1 hx.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩
      have hcor : Cor (Std a b c) i j := ⟨
        fun ⟨t, u, v, eqn, ht⟩ => by
          rw [Nat.add_assoc] at eqn
          have hz := gcz hf.1 ha.2.1 (S.add_mem (mulm hb.2.1 u) (mulm hc.2.1 v)) (he.trans eqn)
          have := Nat.find_min' hex ⟨v, by simpa [hz] using he.trans eqn⟩
          omega,
        K b hb _ _ (by simp only [Nat.succ_mul]; omega),
        K c hc _ _ (by simp only [Nat.succ_mul]; omega)⟩
      exact Finset.mem_image.2 ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    exact hpk.trans (Nat.mul_le_mul_right _
      (by have := Finset.card_image_le (s := T) (f := val); omega))

/-! ### Part 2: Finite pair sets (computable, outside `classical`) -/

private def FP2 : Finset (Fin 2 × Fin 2) :=
  (Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p => p.1 ≤ p.2

private def FP3 : Finset (Fin 3 × Fin 3) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 ≤ p.2

private def FP3No23 : Finset (Fin 3 × Fin 3) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (1 ≤ p.1.val ∧ 2 ≤ p.2.val)

private def FP3No22 : Finset (Fin 3 × Fin 3) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (p.1.val = 2 ∧ p.2.val = 2)

private def FP3No00 : Finset (Fin 3 × Fin 3) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 0)

private def FP4 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 ≤ p.2

private def FP4No12 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (1 ≤ p.1.val ∧ 2 ≤ p.2.val)

private def FP4No12No11 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (1 ≤ p.1.val ∧ 2 ≤ p.2.val) ∧ ¬ (p.1.val = 1 ∧ p.2.val = 1)

private def FP4No13 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (1 ≤ p.1.val ∧ p.2.val = 3)

private def FP4No22 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (2 ≤ p.1.val)

private def FP4No23 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (2 ≤ p.1.val ∧ p.2.val = 3)

private def FP4No33 : Finset (Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (p.1.val = 3 ∧ p.2.val = 3)

private def FP5No22 : Finset (Fin 5 × Fin 5) :=
  (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (2 ≤ p.1.val)

private def FP5No13 : Finset (Fin 5 × Fin 5) :=
  (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p =>
    p.1 ≤ p.2 ∧ ¬ (1 ≤ p.1.val ∧ 3 ≤ p.2.val)

private lemma card_FP2 : FP2.card = 3 := by decide
private lemma card_FP3 : FP3.card = 6 := by decide
private lemma card_FP3No23 : FP3No23.card = 4 := by decide
private lemma card_FP3No22 : FP3No22.card = 5 := by decide
private lemma card_FP3No00 : FP3No00.card = 5 := by decide
private lemma card_FP4 : FP4.card = 10 := by decide
private lemma card_FP4No12 : FP4No12.card = 5 := by decide
private lemma card_FP4No12No11 : FP4No12No11.card = 4 := by decide
private lemma card_FP4No13 : FP4No13.card = 7 := by decide
private lemma card_FP4No22 : FP4No22.card = 7 := by decide
private lemma card_FP4No23 : FP4No23.card = 8 := by decide
private lemma card_FP4No33 : FP4No33.card = 9 := by decide
private lemma card_FP5No22 : FP5No22.card = 9 := by decide
private lemma card_FP5No13 : FP5No13.card = 8 := by decide

private lemma mem_FP4No23_13 : ((1 : Fin 4), (3 : Fin 4)) ∈ FP4No23 := by decide
private lemma mem_FP4No23_22 : ((2 : Fin 4), (2 : Fin 4)) ∈ FP4No23 := by decide
private lemma mem_FP4No23_00 : ((0 : Fin 4), (0 : Fin 4)) ∈ FP4No23 := by decide
private lemma ne_13_22 : ((1 : Fin 4), (3 : Fin 4)) ≠ ((2 : Fin 4), (2 : Fin 4)) := by decide
private lemma ne_00_13 : ((0 : Fin 4), (0 : Fin 4)) ≠ ((1 : Fin 4), (3 : Fin 4)) := by decide

private lemma card_image_le_pred_of_coll {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (heq : f x = f y) : (s.image f).card + 1 ≤ s.card := by
  have hsub : s.image f ⊆ (s.erase y).image f := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    by_cases hzy : z = y
    · subst hzy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, heq⟩
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : (s.erase y).card + 1 = s.card := by
    rw [Finset.card_erase_of_mem hy]
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  omega

/-! ### Part 3: Apery set infrastructure, level identity, and pair bounds -/

private lemma mulmem {S : AddSubmonoid ℕ} {m : ℕ} (hmS : m ∈ S) (k : ℕ) : m * k ∈ S := by
  have := S.nsmul_mem hmS k
  rwa [smul_eq_mul, Nat.mul_comm] at this

private lemma apery_step {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) {Ap : ℕ → ℕ}
    (hApmod : ∀ r, Ap r % m = r % m) (hApmin : ∀ r x, x ∈ S → x % m = r % m → Ap r ≤ x)
    (r y : ℕ) (hy : y ∈ S) : Ap r ≠ y + m := by
  intro h
  have h1 : y % m = r % m := by
    rw [← hApmod r, h, Nat.add_mod_right]
  have := hApmin r y hy h1
  omega

private lemma apeq {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) (hmS : m ∈ S) {Ap : ℕ → ℕ}
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m)
    (hApmin : ∀ r x, x ∈ S → x % m = r % m → Ap r ≤ x)
    (r a b : ℕ) (haS : a ∈ S) (hbS : b ∈ S) (h : Ap r = a + b) : a = Ap (a % m) := by
  have hle : Ap (a % m) ≤ a := hApmin _ a haS (Nat.mod_mod _ _).symm
  have hmod : a % m = Ap (a % m) % m := by rw [hApmod, Nat.mod_mod]
  obtain ⟨t, ht⟩ : m ∣ a - Ap (a % m) :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0; omega
  exfalso
  have hx : Ap (a % m) + m * (t - 1) + b ∈ S :=
    add_mem (add_mem (hApS _) (mulmem hmS _)) hbS
  apply apery_step hm hApmod hApmin r _ hx
  have : m * t = m * (t - 1) + m := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

private lemma apery_decomp {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) (hmS : m ∈ S) {Ap : ℕ → ℕ}
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m)
    (hApmin : ∀ r x, x ∈ S → x % m = r % m → Ap r ≤ x)
    (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) (haS : a ∈ S) (hbS : b ∈ S) (h : Ap r = a + b) :
    ∃ α β, α ∈ Finset.Ico 1 m ∧ β ∈ Finset.Ico 1 m ∧ Ap r = Ap α + Ap β ∧
      r % m = (α + β) % m := by
  have h0 : Ap 0 = 0 := Nat.le_zero.mp (hApmin 0 0 S.zero_mem rfl)
  have ea := apeq hm hmS hApS hApmod hApmin r a b haS hbS h
  have eb := apeq hm hmS hApS hApmod hApmin r b a hbS haS (by omega)
  refine ⟨a % m, b % m, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ hm⟩
    by_contra hz
    have : a % m = 0 := by omega
    rw [this, h0] at ea
    omega
  · rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ hm⟩
    by_contra hz
    have : b % m = 0 := by omega
    rw [this, h0] at eb
    omega
  · rw [← ea, ← eb, h]
  · rw [← hApmod r, h, Nat.add_mod]

private lemma count_le_sporadic {S : AddSubmonoid ℕ} {m c : ℕ} (hm : 0 < m) (hmS : m ∈ S)
    (Ap N : ℕ → ℕ) (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m)
    (hN : ∀ r, r < m → ∀ k < N r, Ap r + m * k < c) (hc : S.conductor = c)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < m) : ∑ r ∈ R, N r ≤ sporadicCount S := by
  classical
  unfold sporadicCount
  rw [hc]
  have hcard : (R.biUnion fun r => (Finset.range (N r)).image fun k => Ap r + m * k).card =
      ∑ r ∈ R, N r := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro r _
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro x y hxy
      have : m * x = m * y := by simpa using hxy
      exact Nat.eq_of_mul_eq_mul_left hm this
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image, Finset.mem_range] at hz1 hz2
      obtain ⟨k1, _, rfl⟩ := hz1
      obtain ⟨k2, _, hk2⟩ := hz2
      have e1 : (Ap x + m * k1) % m = x := by
        rw [Nat.add_mul_mod_self_left, hApmod, Nat.mod_eq_of_lt (hR x hx)]
      have e2 : (Ap y + m * k2) % m = y := by
        rw [Nat.add_mul_mod_self_left, hApmod, Nat.mod_eq_of_lt (hR y hy)]
      rw [hk2] at e2
      exact hxy (e1.symm.trans e2)
  rw [← hcard]
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hz
  obtain ⟨r, hr, k, hk, rfl⟩ := hz
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hN r (hR r hr) k hk, add_mem (hApS r) (mulmem hmS k)⟩

private lemma gens_card_le {S : AddSubmonoid ℕ} {m c : ℕ} (hm : 0 < m) (hmS : m ∈ S)
    (hmin : ∀ x, 0 < x → x ∈ S → m ≤ x) (hmem : ∀ y, c ≤ y → y ∈ S) (Ap : ℕ → ℕ)
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m) (T : Finset ℕ)
    (hT : ∀ r ∈ Finset.Ico 1 m, r ∉ T →
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ Ap r = a + b) :
    (Finset.Ico 1 m \ T).card + 1 ≤ S.embeddingDim := by
  classical
  set G := {x : ℕ | 0 < x ∧ x ∈ S ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b} with hG
  have hGfin : G.Finite := by
    apply (Set.finite_Iio (c + m + 1)).subset
    rintro x ⟨hx, hxS, hnot⟩
    simp only [Set.mem_Iio]
    by_contra hge
    exact hnot ⟨m, x - m, hm, by omega, hmS, hmem _ (by omega), by omega⟩
  set U := insert m ((Finset.Ico 1 m \ T).image Ap) with hU
  have hpos : ∀ r ∈ Finset.Ico 1 m, 0 < Ap r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    by_contra h0
    have : Ap r = 0 := by omega
    have h2 := hApmod r
    rw [this, Nat.zero_mod, Nat.mod_eq_of_lt hr.2] at h2
    omega
  have hinj : Set.InjOn Ap (Finset.Ico 1 m \ T : Finset ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico] at hx hy
    have h1 := hApmod x
    have h2 := hApmod y
    rw [hxy, Nat.mod_eq_of_lt hx.1.2] at h1
    rw [Nat.mod_eq_of_lt hy.1.2] at h2
    omega
  have hmU : m ∉ (Finset.Ico 1 m \ T).image Ap := by
    intro hmi
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Ico] at hmi
    obtain ⟨r, ⟨⟨h1, h2⟩, _⟩, hr⟩ := hmi
    have := hApmod r
    rw [hr, Nat.mod_self, Nat.mod_eq_of_lt h2] at this
    omega
  have hUcard : U.card = (Finset.Ico 1 m \ T).card + 1 := by
    rw [hU, Finset.card_insert_of_notMem hmU, Finset.card_image_of_injOn hinj]
  have hsub : (U : Set ℕ) ⊆ G := by
    intro x hx
    rw [hU, Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · refine ⟨hm, hmS, ?_⟩
      rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
      have := hmin a ha haS
      omega
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff] at hx
      obtain ⟨r, ⟨hr, hrT⟩, rfl⟩ := hx
      exact ⟨hpos r hr, hApS r, hT r hr hrT⟩
  have h1 := Set.ncard_le_ncard hsub hGfin
  rw [Set.ncard_coe_finset, hUcard] at h1
  unfold embeddingDim
  rw [← hG]
  exact h1

private lemma level_eq {m L ρ c a q r : ℕ} (hm : 0 < m) (hρ1 : 1 ≤ ρ) (hρm : ρ ≤ m)
    (hc : c = L * m + ρ) (hr : r < m) (ha : a = q * m + r) (halt : a < c + m) :
    (c + m - 1 - a) / m + q = L + if r < ρ then 1 else 0 := by
  by_cases hlt : r < ρ
  · rw [if_pos hlt]
    have hqle : q ≤ L + 1 := by
      by_contra hgt
      have h1 : (L + 2) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    have hsub : c + m - 1 - a = m * (L + 1 - q) + (ρ - 1 - r) := by
      have h1 : q * m ≤ (L + 1) * m := Nat.mul_le_mul_right m hqle
      have h2 : (L + 1 - q) * m = (L + 1) * m - q * m := Nat.sub_mul (L + 1) q m
      have h3 : m * (L + 1 - q) = (L + 1 - q) * m := Nat.mul_comm _ _
      have hLm : (L + 1) * m = L * m + m := by ring
      omega
    rw [hsub, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : ρ - 1 - r < m)]
    omega
  · rw [if_neg hlt]
    have hqle : q ≤ L := by
      by_contra hgt
      have h1 : (L + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    have hsub : c + m - 1 - a = m * (L - q) + (m + ρ - 1 - r) := by
      have h1 : q * m ≤ L * m := Nat.mul_le_mul_right m hqle
      have h2 : (L - q) * m = L * m - q * m := Nat.sub_mul L q m
      have h3 : m * (L - q) = (L - q) * m := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m + ρ - 1 - r < m)]
    omega

private lemma pair_sum_N {m L ρ c a₁ q₁ r₁ N₁ a₂ q₂ r₂ N₂ : ℕ}
    (hρ1 : 1 ≤ ρ) (hρm : ρ ≤ m) (hc : c = L * m + ρ)
    (hr1_pos : 1 ≤ r₁) (hr2_pos : 1 ≤ r₂)
    (ha1 : a₁ = q₁ * m + r₁) (ha2 : a₂ = q₂ * m + r₂)
    (hlev1 : N₁ + q₁ = L + if r₁ < ρ then 1 else 0)
    (hlev2 : N₂ + q₂ = L + if r₂ < ρ then 1 else 0)
    (hsum : a₁ + a₂ < c + m) :
    L ≤ N₁ + N₂ ∧
      ((r₁ < ρ ∨ r₂ < ρ) → L + 1 ≤ N₁ + N₂) ∧
      (N₁ + N₂ = L → ρ ≤ r₁ ∧ ρ ≤ r₂ ∧ q₁ + q₂ = L) := by
  by_cases h1 : r₁ < ρ <;> by_cases h2 : r₂ < ρ
  · rw [if_pos h1] at hlev1
    rw [if_pos h2] at hlev2
    have hq : q₁ + q₂ ≤ L + 1 := by
      by_contra hgt
      have : (L + 2) * m ≤ (q₁ + q₂) * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    refine ⟨by omega, fun _ => by omega, fun heq => by omega⟩
  · rw [if_pos h1] at hlev1
    rw [if_neg h2] at hlev2
    have hq : q₁ + q₂ ≤ L := by
      by_contra hgt
      have : (L + 1) * m ≤ (q₁ + q₂) * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    refine ⟨by omega, fun _ => by omega, fun heq => by omega⟩
  · rw [if_neg h1] at hlev1
    rw [if_pos h2] at hlev2
    have hq : q₁ + q₂ ≤ L := by
      by_contra hgt
      have : (L + 1) * m ≤ (q₁ + q₂) * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    refine ⟨by omega, fun _ => by omega, fun heq => by omega⟩
  · rw [if_neg h1] at hlev1
    rw [if_neg h2] at hlev2
    have hq : q₁ + q₂ ≤ L := by
      by_contra hgt
      have : (L + 1) * m ≤ (q₁ + q₂) * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    refine ⟨by omega, fun hor => by rcases hor with h | h <;> contradiction,
      fun heq => ⟨by omega, by omega, by omega⟩⟩

private lemma fin_four_not_all_ge {m ρ r₁ r₂ r₃ r₄ : ℕ}
    (h1 : r₁ < m) (h2 : r₂ < m) (h3 : r₃ < m) (h4 : r₄ < m)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄)
    (h23 : r₂ ≠ r₃) (h24 : r₂ ≠ r₄) (h34 : r₃ ≠ r₄)
    (hρ1 : ρ ≤ r₁) (hρ2 : ρ ≤ r₂) (hρ3 : ρ ≤ r₃) (hρ4 : ρ ≤ r₄) : ρ + 4 ≤ m := by
  omega

private lemma q_le_of_lt {m q1 q2 r1 r2 : ℕ} (hr2 : r2 < m)
    (hlt : q1 * m + r1 < q2 * m + r2) : q1 ≤ q2 := by
  by_contra hgt
  have h1 : (q2 + 1) * m ≤ q1 * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (q2 + 1) * m = q2 * m + m := by ring
  omega

private lemma win_of_three_L_add_three {m e c n L ρ : ℕ}
    (hc : c = L * m + ρ) (hρm : ρ ≤ m) (hm3e : m ≤ 3 * e) (hn : 3 * L + 3 ≤ n) :
    c ≤ e * n := by
  have h1 : e * (3 * L + 3) ≤ e * n := Nat.mul_le_mul_left e hn
  have h2 : (L + 1) * m ≤ (L + 1) * (3 * e) := Nat.mul_le_mul_left (L + 1) hm3e
  nlinarith

/-! ### Part 4: Modular branch lemmas for `4 <= e` -/

private lemma win_two_pairs_five {m e c n L ρ k : ℕ} {a r N : ℕ → ℕ}
    (hρ1 : 1 ≤ ρ) (hρm : ρ ≤ m) (hc : c = L * m + ρ)
    (hL3 : 3 ≤ L) (he4 : 4 ≤ e) (h2e : 2 * e < m) (hm3e : m ≤ 3 * e)
    (hTcard : m ≤ e + 9 ∨ 6 ≤ k)
    (hpair : ∀ i j, i < k → j < k → a i + a j < c + m →
      L ≤ N (r i) + N (r j) ∧ ((r i < ρ ∨ r j < ρ) → L + 1 ≤ N (r i) + N (r j)))
    (hr_lt : ∀ i, i < k → r i < m)
    (hr_inj : ∀ i j, i < k → j < k → r i = r j → i = j)
    (hN_pos : ∀ i, i < k → 1 ≤ N (r i))
    (hN0 : N 0 = L + 1)
    (hsum5 : ∀ u₁ v₁ u₂ v₂ w, u₁ < k → v₁ < k → u₂ < k → v₂ < k → w < k →
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → u₁ ≠ w →
      v₁ ≠ u₂ → v₁ ≠ v₂ → v₁ ≠ w →
      u₂ ≠ v₂ → u₂ ≠ w → v₂ ≠ w →
      N 0 + N (r u₁) + N (r v₁) + N (r u₂) + N (r v₂) + N (r w) ≤ n)
    (hsum6 : 6 ≤ k → ∀ u₁ v₁ u₂ v₂ w z,
      u₁ < k → v₁ < k → u₂ < k → v₂ < k → w < k → z < k →
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → u₁ ≠ w → u₁ ≠ z →
      v₁ ≠ u₂ → v₁ ≠ v₂ → v₁ ≠ w → v₁ ≠ z →
      u₂ ≠ v₂ → u₂ ≠ w → u₂ ≠ z → v₂ ≠ w → v₂ ≠ z → w ≠ z →
      N 0 + N (r u₁) + N (r v₁) + N (r u₂) + N (r v₂) + N (r w) + N (r z) ≤ n)
    (u₁ v₁ u₂ v₂ w : ℕ) (hu1 : u₁ < 5) (hv1 : v₁ < 5) (hu2 : u₂ < 5) (hv2 : v₂ < 5) (hw : w < 5)
    (hk5 : 5 ≤ k)
    (h12 : u₁ ≠ v₁) (h13 : u₁ ≠ u₂) (h14 : u₁ ≠ v₂) (h15 : u₁ ≠ w)
    (h23 : v₁ ≠ u₂) (h24 : v₁ ≠ v₂) (h25 : v₁ ≠ w)
    (h34 : u₂ ≠ v₂) (h35 : u₂ ≠ w) (h45 : v₂ ≠ w)
    (hp1 : a u₁ + a v₁ < c + m) (hp2 : a u₂ + a v₂ < c + m) :
    c ≤ e * n := by
  have hP1 := hpair u₁ v₁ (by omega) (by omega) hp1
  have hP2 := hpair u₂ v₂ (by omega) (by omega) hp2
  have hNw := hN_pos w (by omega)
  by_cases hk6 : 6 ≤ k
  · have h6 := hsum6 hk6 u₁ v₁ u₂ v₂ w 5 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) h12 h13 h14 h15 (by omega) h23 h24 h25 (by omega) h34 h35 (by omega)
      h45 (by omega) (by omega)
    have hNz := hN_pos 5 (by omega)
    exact win_of_three_L_add_three hc hρm hm3e (by omega)
  · have hm_le : m ≤ e + 9 := by
      rcases hTcard with h | h
      · exact h
      · omega
    have h5 := hsum5 u₁ v₁ u₂ v₂ w (by omega) (by omega) (by omega) (by omega) (by omega)
      h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    by_cases hwin : c ≤ e * (3 * L + 2)
    · exact hwin.trans (Nat.mul_le_mul_left e (by omega : 3 * L + 2 ≤ n))
    · have hgap : m ≤ ρ + 3 := by
        have hlt : e * (3 * L + 2) < L * m + ρ := by omega
        have he8 : e ≤ 8 := by omega
        rcases (show m + 2 ≤ 3 * e ∨ m + 1 = 3 * e ∨ m = 3 * e by omega) with hm2 | hm1 | hm0
        · have hmul : (L + 1) * (m + 2) ≤ (L + 1) * (3 * e) := Nat.mul_le_mul_left (L + 1) hm2
          linarith only [hlt, hmul, hL3, he8, hρm,
            show e * (3 * L + 2) = 3 * (L * e) + 2 * e by ring,
            show (L + 1) * (m + 2) = L * m + m + 2 * L + 2 by ring,
            show (L + 1) * (3 * e) = 3 * (L * e) + 3 * e by ring]
        · have he5 : e ≤ 5 := by omega
          rcases (show e = 4 ∨ e = 5 by omega) with rfl | rfl
          · have hm11 : m = 11 := by omega
            rw [hm11] at hlt hρm ⊢
            omega
          · have hm14 : m = 14 := by omega
            rw [hm14] at hlt hρm ⊢
            omega
        · have he4' : e = 4 := by omega
          subst he4'
          rw [hm0] at hlt hρm ⊢
          omega
      have hnotall : r u₁ < ρ ∨ r v₁ < ρ ∨ r u₂ < ρ ∨ r v₂ < ρ := by
        by_contra hall
        push Not at hall
        have h4 := fin_four_not_all_ge
          (hr_lt u₁ (by omega)) (hr_lt v₁ (by omega)) (hr_lt u₂ (by omega)) (hr_lt v₂ (by omega))
          (fun h => h12 (hr_inj _ _ (by omega) (by omega) h))
          (fun h => h13 (hr_inj _ _ (by omega) (by omega) h))
          (fun h => h14 (hr_inj _ _ (by omega) (by omega) h))
          (fun h => h23 (hr_inj _ _ (by omega) (by omega) h))
          (fun h => h24 (hr_inj _ _ (by omega) (by omega) h))
          (fun h => h34 (hr_inj _ _ (by omega) (by omega) h))
          hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
        omega
      have hn33 : 3 * L + 3 ≤ n := by
        rcases hnotall with h | h | h | h
        · have := hP1.2 (Or.inl h); omega
        · have := hP1.2 (Or.inr h); omega
        · have := hP2.2 (Or.inl h); omega
        · have := hP2.2 (Or.inr h); omega
      exact win_of_three_L_add_three hc hρm hm3e hn33

private lemma four_twelve_hard {L ρ : ℕ}
    (hρ9 : 9 ≤ ρ) (hρ12 : ρ ≤ 12)
    (q0 q1 q2 q3 r0 r1 r2 r3 N0 N1 N2 N3 : ℕ)
    (hr0_pos : 1 ≤ r0) (hr1_pos : 1 ≤ r1) (hr2_pos : 1 ≤ r2) (hr3_pos : 1 ≤ r3)
    (hr0_lt : r0 < 12) (hr1_lt : r1 < 12) (hr2_lt : r2 < 12) (hr3_lt : r3 < 12)
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr03 : r0 ≠ r3)
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (ha01 : q0 * 12 + r0 < q1 * 12 + r1)
    (ha12 : q1 * 12 + r1 < q2 * 12 + r2)
    (ha23 : q2 * 12 + r2 < q3 * 12 + r3)
    (hlev0 : N0 + q0 = L + if r0 < ρ then 1 else 0)
    (hlev1 : N1 + q1 = L + if r1 < ρ then 1 else 0)
    (hlev2 : N2 + q2 = L + if r2 < ρ then 1 else 0)
    (hlev3 : N3 + q3 = L + if r3 < ρ then 1 else 0)
    (hp03 : q0 * 12 + r0 + (q3 * 12 + r3) < L * 12 + ρ + 12)
    (hp12 : q1 * 12 + r1 + (q2 * 12 + r2) < L * 12 + ρ + 12)
    (hsumN : N0 + N1 + N2 + N3 = 2 * L + 1) :
    ((L * 12 + ρ + 12 ≤ q1 * 12 + r1 + (q3 * 12 + r3)) ∧
     (L * 12 + ρ + 12 ≤ q2 * 12 + r2 + (q3 * 12 + r3)) ∧
     (L * 12 + ρ + 12 ≤ 2 * (q3 * 12 + r3))) ∨
    ((L * 12 + ρ + 12 ≤ 2 * (q2 * 12 + r2)) ∧
     (L * 12 + ρ + 12 ≤ q2 * 12 + r2 + (q3 * 12 + r3)) ∧
     (L * 12 + ρ + 12 ≤ 2 * (q3 * 12 + r3))) ∨
    ((L * 12 + ρ + 12 ≤ q2 * 12 + r2 + (q3 * 12 + r3)) ∧
     (L * 12 + ρ + 12 ≤ 2 * (q3 * 12 + r3)) ∧
     (((r1 + r3) % 12 = (r2 + r2) % 12) ∨ ((r0 + r0) % 12 = (r1 + r3) % 12))) := by
  have hP03 := pair_sum_N (m := 12) (L := L) (ρ := ρ) (c := L * 12 + ρ)
    (by omega) hρ12 rfl hr0_pos hr3_pos rfl rfl hlev0 hlev3 hp03
  have hP12 := pair_sum_N (m := 12) (L := L) (ρ := ρ) (c := L * 12 + ρ)
    (by omega) hρ12 rfl hr1_pos hr2_pos rfl rfl hlev1 hlev2 hp12
  have hq01 : q0 ≤ q1 := by omega
  have hq12 : q1 ≤ q2 := by omega
  have hq23 : q2 ≤ q3 := by omega
  rcases (show (N1 + N2 = L ∧ N0 + N3 = L + 1) ∨ (N0 + N3 = L ∧ N1 + N2 = L + 1) by omega) with
    ⟨h12L, h03L1⟩ | ⟨h03L, h12L1⟩
  · obtain ⟨hρr1, hρr2, hq12L⟩ := hP12.2.2 h12L
    by_cases hρr3 : r3 < ρ
    · left
      have hq23' : q2 + 1 ≤ q3 := by omega
      omega
    · have hρ9eq : ρ = 9 := by omega
      subst hρ9eq
      have hρr0 : r0 < 9 := by omega
      rw [if_pos hρr0] at hlev0
      rw [if_neg hρr3] at hlev3
      have hq03L : q0 + q3 = L := by omega
      by_cases hq2lt3 : q2 < q3
      · left; omega
      · have hq2eq3 : q2 = q3 := by omega
        have hq0eq1 : q0 = q1 := by omega
        by_cases hq1lt2 : q1 < q2
        · right; left; omega
        · right; right
          have hqall : q1 = q2 := by omega
          have hr12' : r1 < r2 := by omega
          have hr23' : r2 < r3 := by omega
          have hvals : r1 = 9 ∧ r2 = 10 ∧ r3 = 11 := by omega
          rcases hvals with ⟨rfl, rfl, rfl⟩
          exact ⟨by omega, by omega, Or.inl (by decide)⟩
  · obtain ⟨hρr0, hρr3, hq03L⟩ := hP03.2.2 h03L
    by_cases h1lt : r1 < ρ <;> by_cases h2lt : r2 < ρ
    · rw [if_pos h1lt] at hlev1
      rw [if_pos h2lt] at hlev2
      have hq12L1 : q1 + q2 = L + 1 := by omega
      left; omega
    · have hρ9eq : ρ = 9 := by omega
      subst hρ9eq
      rw [if_pos h1lt] at hlev1
      rw [if_neg h2lt] at hlev2
      have hq12L : q1 + q2 = L := by omega
      have hq0lt1 : q0 < q1 := by omega
      left; omega
    · have hρ9eq : ρ = 9 := by omega
      subst hρ9eq
      rw [if_neg h1lt] at hlev1
      rw [if_pos h2lt] at hlev2
      have hq12L : q1 + q2 = L := by omega
      have hq1lt2 : q1 < q2 := by omega
      by_cases hq0lt1 : q0 < q1
      · left; omega
      · have hq0eq1 : q0 = q1 := by omega
        have hq2eq3 : q2 = q3 := by omega
        have hr01' : r0 < r1 := by omega
        rcases (show (r0 = 9 ∧ r1 = 10 ∧ r3 = 11) ∨
                     (r0 = 9 ∧ r1 = 11 ∧ r3 = 10) ∨
                     (r0 = 10 ∧ r1 = 11 ∧ r3 = 9) by omega) with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · left; omega
        · left; omega
        · right; right
          exact ⟨by omega, by omega, Or.inr (by decide)⟩
    · exfalso
      have := fin_four_not_all_ge hr0_lt hr1_lt hr2_lt hr3_lt hr01 hr02 hr03 hr12 hr13 hr23
        hρr0 (by omega) (by omega) hρr3
      omega

/-- Subcase 3B: `5 <= k`, `a 0 + a 4 < c + m`, and `c + m <= a 1 + a 2`. -/
private lemma branch_3B {S : AddSubmonoid ℕ} {m e c n L ρ k : ℕ}
    {Ap a r N : ℕ → ℕ} {T P' A_lt : Finset ℕ}
    (hmpos : 0 < m) (hmS : m ∈ S) (hρm : ρ ≤ m) (hc_eq : c = L * m + ρ)
    (hL3 : 3 ≤ L) (he4 : 4 ≤ e) (h2e : 2 * e < m) (hk5 : 5 ≤ k)
    (hApS : ∀ x, Ap x ∈ S) (hApmod : ∀ x, Ap x % m = x % m)
    (hApmin : ∀ x y, y ∈ S → y % m = x % m → Ap x ≤ y)
    (hAp0 : Ap 0 = 0) (hAplt : ∀ x, Ap x < c + m)
    (hApgt : ∀ x ∈ Finset.Ico 1 m, m < Ap x)
    (hApr : ∀ x, x < m → Ap x % m = x)
    (hN0 : N 0 = L + 1) (hN_pos_of_lt : ∀ x, Ap x < c → 1 ≤ N x)
    (hcnt : ∀ R : Finset ℕ, (∀ x ∈ R, x < m) → ∑ x ∈ R, N x ≤ n)
    (hT_mem : ∀ x, x ∈ T ↔ x ∈ Finset.Ico 1 m ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ Ap x = u + v)
    (hP'_mem : ∀ x, x ∈ P' ↔ x ∈ Finset.Ico 1 m ∧ x ∉ T)
    (hAlt_mem : ∀ x, x ∈ A_lt ↔ x ∈ Finset.Ico 1 m ∧ Ap x < c)
    (hP'_card : P'.card + 1 ≤ e) (hTsub : T ⊆ Finset.Ico 1 m)
    (hm_le_eT : m ≤ e + T.card) (hT_ge_e1 : e + 1 ≤ T.card)
    (hr_mem_Alt : ∀ i, i < k → r i ∈ A_lt ∧ Ap (r i) = a i)
    (hr_pos : ∀ i, i < k → 1 ≤ r i) (hr_lt : ∀ i, i < k → r i < m)
    (ha_strict : ∀ i j, i < j → j < k → a i < a j)
    (ha_mono : ∀ i j, i ≤ j → j < k → a i ≤ a j)
    (hr_inj : ∀ i j, i < k → j < k → r i = r j → i = j)
    (hAlt_surj : ∀ u ∈ A_lt, ∃ i, i < k ∧ r i = u)
    (hT_pairs : ∀ x ∈ T, ∃ i j, i ≤ j ∧ j < k ∧ Ap x = a i + a j ∧
      a i + a j < c + m ∧ x = (r i + r j) % m ∧ (r i + r j) % m ≠ 0)
    (hpair : ∀ i j, i < k → j < k → a i + a j < c + m → L ≤ N (r i) + N (r j))
    (h12ge : c + m ≤ a 1 + a 2) : c ≤ e * n := by
  classical
  have hr0_Ico : r 0 ∈ Finset.Ico 1 m := ((hAlt_mem (r 0)).mp (hr_mem_Alt 0 (by omega)).1).1
  have hr1_Ico : r 1 ∈ Finset.Ico 1 m := ((hAlt_mem (r 1)).mp (hr_mem_Alt 1 (by omega)).1).1
  have ha0_gt_m : m < a 0 := by
    rw [← (hr_mem_Alt 0 (by omega)).2]
    exact hApgt (r 0) hr0_Ico
  have ha0_S : a 0 ∈ S := by
    rw [← (hr_mem_Alt 0 (by omega)).2]
    exact hApS (r 0)
  have ha1_S : a 1 ∈ S := by
    rw [← (hr_mem_Alt 1 (by omega)).2]
    exact hApS (r 1)
  have hr0_P' : r 0 ∈ P' := by
    rw [hP'_mem]
    refine ⟨hr0_Ico, ?_⟩
    intro hr0T
    obtain ⟨i, j, _, hj, hsum, _, _, _⟩ := hT_pairs (r 0) hr0T
    rw [(hr_mem_Alt 0 (by omega)).2] at hsum
    have hi0 := ha_mono 0 i (Nat.zero_le i) (by omega)
    have hj0 := ha_mono 0 j (Nat.zero_le j) hj
    omega
  -- Maximal multiple s * a 0 in Ap(S) \ {0}
  let isMult : ℕ → Prop := fun t => ∃ x ∈ Finset.Ico 1 m, Ap x = t * a 0
  let s : ℕ := Nat.findGreatest isMult (c + m)
  have h1mult : isMult 1 :=
    ⟨r 0, hr0_Ico, by rw [(hr_mem_Alt 0 (by omega)).2, one_mul]⟩
  have hs_spec : isMult s :=
    Nat.findGreatest_spec (P := isMult) (by omega : 1 ≤ c + m) h1mult
  have hs_ge1 : 1 ≤ s :=
    Nat.le_findGreatest (P := isMult) (by omega : 1 ≤ c + m) h1mult
  have hs_max : ∀ t, isMult t → t ≤ s := by
    intro t ht
    obtain ⟨x, hxI, hx⟩ := ht
    have hlt := hAplt x
    have ht_le : t ≤ c + m := by nlinarith only [hx, hlt, ha0_gt_m, hmpos]
    exact Nat.le_findGreatest ht_le ⟨x, hxI, hx⟩
  have hs_lt : s * a 0 < c + m := by
    obtain ⟨x, _, hx⟩ := hs_spec
    rw [← hx]
    exact hAplt x
  have hmult_down : ∀ t, 1 ≤ t → t ≤ s → isMult t := by
    intro t ht1 hts
    rcases eq_or_lt_of_le hts with rfl | hlt
    · exact hs_spec
    · obtain ⟨xs, _, hxs⟩ := hs_spec
      have hta_S : t * a 0 ∈ S := mulm ha0_S t
      have hrem_S : (s - t) * a 0 ∈ S := mulm ha0_S (s - t)
      have hsum : Ap xs = t * a 0 + (s - t) * a 0 := by
        rw [hxs, ← Nat.add_mul, Nat.add_sub_of_le hts]
      have heq := apeq hmpos hmS hApS hApmod hApmin xs (t * a 0) ((s - t) * a 0) hta_S hrem_S hsum
      have hne0 : (t * a 0) % m ≠ 0 := by
        intro h0
        rw [h0, hAp0] at heq
        nlinarith only [heq, ht1, ha0_gt_m, hmpos]
      exact ⟨(t * a 0) % m, Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hmpos⟩, heq.symm⟩
  -- Classification of every x in T under a 1 + a 2 >= c + m
  have hT_class : ∀ x ∈ T,
      (∃ t ∈ Finset.Icc 2 s, Ap x = t * a 0) ∨
      (∃ p ∈ P'.erase (r 0), Ap x = Ap p + a 0) ∨
      (a 1 ≠ 2 * a 0 ∧ Ap x = 2 * a 1) := by
    intro x hx
    obtain ⟨i, j, hij, hj, hsum, hlt, _, _⟩ := hT_pairs x hx
    have hi_cases : i = 0 ∨ (i = 1 ∧ j = 1) := by
      by_contra hbad
      have h1i : 1 ≤ i := by omega
      have h2j : 2 ≤ j := by omega
      have h1' := ha_mono 1 i h1i (by omega)
      have h2' := ha_mono 2 j h2j hj
      omega
    rcases hi_cases with rfl | ⟨rfl, rfl⟩
    · by_cases hrjP' : r j ∈ P'
      · by_cases hj0 : j = 0
        · subst hj0
          left
          have h2m : isMult 2 := ⟨x, hTsub hx, by omega⟩
          exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hs_max 2 h2m⟩, by omega⟩
        · right; left
          refine ⟨r j, Finset.mem_erase.mpr ⟨fun h => hj0 (hr_inj j 0 hj (by omega) h), hrjP'⟩, ?_⟩
          rw [(hr_mem_Alt j hj).2]; omega
      · have hrjT : r j ∈ T := by
          have hmemIco := ((hAlt_mem (r j)).mp (hr_mem_Alt j hj).1).1
          rw [hP'_mem] at hrjP'
          by_contra hnot
          exact hrjP' ⟨hmemIco, hnot⟩
        obtain ⟨u, v, huv, hv, hj_sum, _, _, _⟩ := hT_pairs (r j) hrjT
        rw [(hr_mem_Alt j hj).2] at hj_sum
        have hu_cases : u = 0 ∨ (u = 1 ∧ v = 1) := by
          by_contra hbad
          have h1u : 1 ≤ u := by omega
          have h2v : 2 ≤ v := by omega
          have h1' := ha_mono 1 u h1u (by omega)
          have h2' := ha_mono 2 v h2v hv
          have := hAplt (r j)
          rw [(hr_mem_Alt j hj).2] at this
          omega
        rcases hu_cases with rfl | ⟨rfl, rfl⟩
        · by_cases hv0 : v = 0
          · subst hv0
            left
            have h3m : isMult 3 := ⟨x, hTsub hx, by omega⟩
            exact ⟨3, Finset.mem_Icc.mpr ⟨by omega, hs_max 3 h3m⟩, by omega⟩
          · have h2a0_S : 2 * a 0 ∈ S := mulm ha0_S 2
            have hav_S : a v ∈ S := by
              rw [← (hr_mem_Alt v hv).2]; exact hApS (r v)
            have h2a0_eq := apeq hmpos hmS hApS hApmod hApmin x (2 * a 0) (a v) h2a0_S hav_S (by omega)
            have h2a0_ne0 : (2 * a 0) % m ≠ 0 := by
              intro h0; rw [h0, hAp0] at h2a0_eq; omega
            have h2a0_Alt : (2 * a 0) % m ∈ A_lt := by
              rw [hAlt_mem]
              refine ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hmpos⟩, ?_⟩
              rw [← h2a0_eq]
              have hav_gt : m < a v := by
                rw [← (hr_mem_Alt v hv).2]
                exact hApgt (r v) ((hAlt_mem (r v)).mp (hr_mem_Alt v hv).1).1
              omega
            obtain ⟨w, hw, hrw⟩ := hAlt_surj _ h2a0_Alt
            have haw_eq : a w = 2 * a 0 := by
              rw [← (hr_mem_Alt w hw).2, hrw, ← h2a0_eq]
            have hw1 : 1 ≤ w := by
              by_contra hw0
              have : w = 0 := by omega
              subst this; omega
            by_cases hv2 : 2 ≤ v
            · exfalso
              have h1' := ha_mono 1 w hw1 hw
              have h2' := ha_mono 2 v hv2 hv
              omega
            · have hv1 : v = 1 := by omega
              subst hv1
              by_cases h2eq1 : a 1 = 2 * a 0
              · left
                have h4m : isMult 4 := ⟨x, hTsub hx, by omega⟩
                exact ⟨4, Finset.mem_Icc.mpr ⟨by omega, hs_max 4 h4m⟩, by omega⟩
              · exfalso
                have hw2 : 2 ≤ w := by
                  by_contra hltw
                  have : w = 1 := by omega
                  subst this; exact h2eq1 haw_eq
                have h2' := ha_mono 2 w hw2 hw
                omega
        · exfalso
          have ha01_S : a 0 + a 1 ∈ S := add_mem ha0_S ha1_S
          have ha01_eq := apeq hmpos hmS hApS hApmod hApmin x (a 0 + a 1) (a 1) ha01_S ha1_S (by omega)
          have ha01_ne0 : (a 0 + a 1) % m ≠ 0 := by
            intro h0; rw [h0, hAp0] at ha01_eq; omega
          have ha01_Alt : (a 0 + a 1) % m ∈ A_lt := by
            rw [hAlt_mem]
            refine ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hmpos⟩, ?_⟩
            rw [← ha01_eq]
            have := ha_strict 0 1 (by omega) (by omega)
            omega
          obtain ⟨w, hw, hrw⟩ := hAlt_surj _ ha01_Alt
          have haw_eq : a w = a 0 + a 1 := by
            rw [← (hr_mem_Alt w hw).2, hrw, ← ha01_eq]
          have hw2 : 2 ≤ w := by
            by_contra hltw
            have := ha_mono w 1 (by omega) (by omega)
            omega
          have h2' := ha_mono 2 w hw2 hw
          omega
    · by_cases h2eq1 : a 1 = 2 * a 0
      · left
        have h4m : isMult 4 := ⟨x, hTsub hx, by omega⟩
        exact ⟨4, Finset.mem_Icc.mpr ⟨by omega, hs_max 4 h4m⟩, by omega⟩
      · right; right
        exact ⟨h2eq1, by omega⟩
  -- Define U = {p in P' \ {r 0} | Ap p + a 0 < c + m}
  let U : Finset ℕ := (P'.erase (r 0)).filter (fun p => Ap p + a 0 < c + m)
  have hU_le_e2 : U.card ≤ e - 2 := by
    have h1 : U.card ≤ (P'.erase (r 0)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (P'.erase (r 0)).card = P'.card - 1 := Finset.card_erase_of_mem hr0_P'
    omega
  have hU_N_pos : ∀ p ∈ U, 1 ≤ N p := by
    intro p hp
    have hlt := (Finset.mem_filter.mp hp).2
    exact hN_pos_of_lt p (by omega)
  have hU_card_le_sum : U.card ≤ ∑ p ∈ U, N p := by
    calc U.card = ∑ _p ∈ U, 1 := by simp
      _ ≤ ∑ p ∈ U, N p := Finset.sum_le_sum hU_N_pos
  let T1 : Finset ℕ := (Finset.Icc 2 s).image (fun t => (t * a 0) % m)
  let T2 : Finset ℕ := U.image (fun p => (p + r 0) % m)
  have hT1_card : T1.card ≤ s - 1 := by
    calc T1.card ≤ (Finset.Icc 2 s).card := Finset.card_image_le
      _ = s + 1 - 2 := Nat.card_Icc 2 s
      _ = s - 1 := by omega
  have hT2_card : T2.card ≤ U.card := Finset.card_image_le
  by_cases h2eq1 : a 1 = 2 * a 0
  · -- Case 3B-1: a 1 = 2 * a 0
    have hTsub12 : T ⊆ T1 ∪ T2 := by
      intro x hx
      have hxm : x < m := (Finset.mem_Ico.mp (hTsub hx)).2
      rcases hT_class x hx with ⟨t, ht, hxt⟩ | ⟨p, hp, hxp⟩ | ⟨hne, _⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩)
        rw [← hxt, hApr x hxm]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨hp, by rw [← hxp]; exact hAplt x⟩
        · have hpP' := ((hP'_mem p).mp (Finset.mem_erase.mp hp).2).1
          have hp_m : p < m := (Finset.mem_Ico.mp hpP').2
          symm
          rw [← hApr x hxm, hxp, ← (hr_mem_Alt 0 (by omega)).2, Nat.add_mod,
            hApr p hp_m, hApr (r 0) (hr_lt 0 (by omega))]
      · exact (hne h2eq1).elim
    have hT_ub : T.card ≤ (s - 1) + U.card := by
      have h1 := (Finset.card_le_card hTsub12).trans (Finset.card_union_le T1 T2)
      omega
    have hs4_ge : 4 ≤ s := by omega
    obtain ⟨r3, hr3_Ico, hr3_eq⟩ := hmult_down 3 (by omega) (by omega)
    have hr3_lt_c : Ap r3 < c := by
      have : 4 * a 0 ≤ s * a 0 := Nat.mul_le_mul_right (a 0) hs4_ge
      omega
    obtain ⟨w3, hw3, hrw3⟩ := hAlt_surj r3 ((hAlt_mem r3).mpr ⟨hr3_Ico, hr3_lt_c⟩)
    have haw3 : a w3 = 3 * a 0 := by rw [← (hr_mem_Alt w3 hw3).2, hrw3, hr3_eq]
    have hw3_ge2 : 2 ≤ w3 := by
      by_contra hltw
      have := ha_mono w3 1 (by omega) (by omega)
      omega
    have ha2_le : a 2 ≤ 3 * a 0 := by
      have := ha_mono 2 w3 hw3_ge2 hw3
      omega
    have hs4_le : s ≤ 4 := by
      by_contra hgt
      have : 5 * a 0 ≤ s * a 0 := Nat.mul_le_mul_right (a 0) (by omega)
      omega
    have hs_eq4 : s = 4 := by omega
    have hm_eq : m = 2 * e + 1 := by omega
    have hU_eq : U.card = e - 2 := by omega
    have hr1_T : r 1 ∈ T := by
      rw [hT_mem]
      refine ⟨hr1_Ico, a 0, a 0, by omega, by omega, ha0_S, ha0_S, ?_⟩
      rw [(hr_mem_Alt 1 (by omega)).2]; omega
    have hr3_T : r3 ∈ T := by
      rw [hT_mem]
      exact ⟨hr3_Ico, a 0, 2 * a 0, by omega, by omega, ha0_S, mulm ha0_S 2, by omega⟩
    let Rset : Finset ℕ := {0, r 0, r 1, r3} ∪ U
    have hR_lt : ∀ x ∈ Rset, x < m := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl
        · exact hmpos
        · exact hr_lt 0 (by omega)
        · exact hr_lt 1 (by omega)
        · exact (Finset.mem_Ico.mp hr3_Ico).2
      · have hxP' := ((hP'_mem x).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx2).1).2).1
        exact (Finset.mem_Ico.mp hxP').2
    have hdisj : Disjoint ({0, r 0, r 1, r3} : Finset ℕ) U := by
      rw [Finset.disjoint_left]
      intro x hx hxU
      have hxP' := (hP'_mem x).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hxU).1).2
      have hxne0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hxU).1).1
      have hxIco := hxP'.1
      have hxnotT := hxP'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by have := (Finset.mem_Ico.mp hxIco).1; omega : False)
      · exact hxne0 rfl
      · exact hxnotT hr1_T
      · exact hxnotT hr3_T
    have hsum_le := hcnt Rset hR_lt
    dsimp only [Rset] at hsum_le
    rw [Finset.sum_union hdisj] at hsum_le
    have h0r0 : (0 : ℕ) ≠ r 0 := by have := hr_pos 0 (by omega); omega
    have h0r1 : (0 : ℕ) ≠ r 1 := by have := hr_pos 1 (by omega); omega
    have h0r3 : (0 : ℕ) ≠ r3 := by have := (Finset.mem_Ico.mp hr3_Ico).1; omega
    have hr01 : r 0 ≠ r 1 := fun h => by have := hr_inj 0 1 (by omega) (by omega) h; omega
    have hr03 : r 0 ≠ r3 := fun h => by
      have : Ap (r 0) = Ap r3 := congrArg Ap h
      rw [(hr_mem_Alt 0 (by omega)).2, hr3_eq] at this; omega
    have hr13 : r 1 ≠ r3 := fun h => by
      have : Ap (r 1) = Ap r3 := congrArg Ap h
      rw [(hr_mem_Alt 1 (by omega)).2, hr3_eq] at this; omega
    rw [Finset.sum_insert (by simp [h0r0, h0r1, h0r3]),
      Finset.sum_insert (by simp [hr01, hr03]),
      Finset.sum_insert (by simp [hr13]),
      Finset.sum_singleton] at hsum_le
    have h4a0 : 4 * a 0 < c + m := by rw [← hs_eq4]; exact hs_lt
    have hP03 := hpair 0 w3 (by omega) hw3 (by omega)
    rw [hrw3] at hP03
    have hP11 := hpair 1 1 (by omega) (by omega) (by omega)
    have h2n : 5 * L + 2 * e ≤ 2 * n + 2 := by omega
    have hmul : e * (5 * L + 2 * e) ≤ e * (2 * n + 2) := Nat.mul_le_mul_left e h2n
    have hc1 : c ≤ (L + 1) * m := by
      linarith only [hc_eq, hρm, show (L + 1) * m = L * m + m by ring]
    have h2c : 2 * c ≤ 4 * (e * L) + 2 * L + 4 * e + 2 := by
      rw [hm_eq] at hc1
      linarith only [hc1, show (L + 1) * (2 * e + 1) = 2 * (e * L) + L + 2 * e + 1 by ring]
    have hmul' : 5 * (e * L) + 2 * (e * e) ≤ 2 * (e * n) + 2 * e := by
      linarith only [hmul, show e * (5 * L + 2 * e) = 5 * (e * L) + 2 * (e * e) by ring,
        show e * (2 * n + 2) = 2 * (e * n) + 2 * e by ring]
    have heL : 4 * L ≤ e * L := Nat.mul_le_mul_right L he4
    have hee : 4 * e ≤ e * e := Nat.mul_le_mul_right e he4
    linarith only [hmul', h2c, heL, hee, hL3, he4]
  · -- Case 3B-2: a 1 != 2 * a 0
    have hTsub123 : T ⊆ T1 ∪ T2 ∪ {(2 * r 1) % m} := by
      intro x hx
      have hxm : x < m := (Finset.mem_Ico.mp (hTsub hx)).2
      rcases hT_class x hx with ⟨t, ht, hxt⟩ | ⟨p, hp, hxp⟩ | ⟨_, hx21⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩))
        rw [← hxt, hApr x hxm]
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, ?_⟩))
        · exact Finset.mem_filter.mpr ⟨hp, by rw [← hxp]; exact hAplt x⟩
        · have hpP' := ((hP'_mem p).mp (Finset.mem_erase.mp hp).2).1
          have hp_m : p < m := (Finset.mem_Ico.mp hpP').2
          symm
          rw [← hApr x hxm, hxp, ← (hr_mem_Alt 0 (by omega)).2, Nat.add_mod,
            hApr p hp_m, hApr (r 0) (hr_lt 0 (by omega))]
      · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
        rw [← hApr x hxm, hx21, ← (hr_mem_Alt 1 (by omega)).2,
          two_mul (Ap (r 1)), two_mul (r 1), Nat.add_mod, hApr (r 1) (hr_lt 1 (by omega))]
    have hT_ub : T.card ≤ (s - 1) + U.card + 1 := by
      have h1 := (Finset.card_le_card hTsub123).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le T1 T2
      simp only [Finset.card_singleton] at h1
      omega
    have hs3_ge : 3 ≤ s := by omega
    obtain ⟨r2, hr2_Ico, hr2_eq⟩ := hmult_down 2 (by omega) (by omega)
    have hr2_lt_c : Ap r2 < c := by
      have : 3 * a 0 ≤ s * a 0 := Nat.mul_le_mul_right (a 0) hs3_ge
      omega
    obtain ⟨w2, hw2, hrw2⟩ := hAlt_surj r2 ((hAlt_mem r2).mpr ⟨hr2_Ico, hr2_lt_c⟩)
    have haw2 : a w2 = 2 * a 0 := by rw [← (hr_mem_Alt w2 hw2).2, hrw2, hr2_eq]
    have hw2_ge2 : 2 ≤ w2 := by
      by_contra hltw
      rcases (show w2 = 0 ∨ w2 = 1 by omega) with hw0 | hw1
      · subst hw0; omega
      · subst hw1; exact h2eq1 haw2
    have ha2_le : a 2 ≤ 2 * a 0 := by
      have := ha_mono 2 w2 hw2_ge2 hw2
      omega
    have ha1_lt_2a0 : a 1 < 2 * a 0 := by
      have := ha_strict 1 2 (by omega) (by omega)
      omega
    have hs3_le : s ≤ 3 := by
      by_contra hgt
      have : 4 * a 0 ≤ s * a 0 := Nat.mul_le_mul_right (a 0) (by omega)
      omega
    have hs_eq3 : s = 3 := by omega
    have hm_eq : m = 2 * e + 1 := by omega
    have hU_eq : U.card = e - 2 := by omega
    have h2a1_lt : 2 * a 1 < c + m := by
      by_contra hge
      have hTsub12 : T ⊆ T1 ∪ T2 := by
        intro x hx
        have hxm : x < m := (Finset.mem_Ico.mp (hTsub hx)).2
        rcases hT_class x hx with ⟨t, ht, hxt⟩ | ⟨p, hp, hxp⟩ | ⟨_, hx21⟩
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩)
          rw [← hxt, hApr x hxm]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨hp, by rw [← hxp]; exact hAplt x⟩
          · have hpP' := ((hP'_mem p).mp (Finset.mem_erase.mp hp).2).1
            have hp_m : p < m := (Finset.mem_Ico.mp hpP').2
            symm
            rw [← hApr x hxm, hxp, ← (hr_mem_Alt 0 (by omega)).2, Nat.add_mod,
              hApr p hp_m, hApr (r 0) (hr_lt 0 (by omega))]
        · have := hAplt x; omega
      have h1 := (Finset.card_le_card hTsub12).trans (Finset.card_union_le T1 T2)
      omega
    have hr2_T : r2 ∈ T := by
      rw [hT_mem]
      exact ⟨hr2_Ico, a 0, a 0, by omega, by omega, ha0_S, ha0_S, by omega⟩
    let U' : Finset ℕ := U.erase (r 1)
    have hU'_card : e - 3 ≤ U'.card := by
      dsimp only [U']
      by_cases hr1U : r 1 ∈ U
      · have := Finset.card_erase_of_mem hr1U; omega
      · have := Finset.erase_eq_of_notMem hr1U; rw [this]; omega
    have hU'_sum : U'.card ≤ ∑ p ∈ U', N p := by
      calc U'.card = ∑ _p ∈ U', 1 := by simp
        _ ≤ ∑ p ∈ U', N p := Finset.sum_le_sum fun p hp =>
              hU_N_pos p (Finset.mem_of_mem_erase hp)
    let Rset : Finset ℕ := {0, r 0, r 1, r2} ∪ U'
    have hR_lt : ∀ x ∈ Rset, x < m := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl
        · exact hmpos
        · exact hr_lt 0 (by omega)
        · exact hr_lt 1 (by omega)
        · exact (Finset.mem_Ico.mp hr2_Ico).2
      · have hxP' := ((hP'_mem x).mp (Finset.mem_erase.mp (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hx2)).1).2).1
        exact (Finset.mem_Ico.mp hxP').2
    have hdisj : Disjoint ({0, r 0, r 1, r2} : Finset ℕ) U' := by
      rw [Finset.disjoint_left]
      intro x hx hxU'
      have hxne1 := (Finset.mem_erase.mp hxU').1
      have hxU := (Finset.mem_erase.mp hxU').2
      have hxP' := (hP'_mem x).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hxU).1).2
      have hxne0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hxU).1).1
      have hxIco := hxP'.1
      have hxnotT := hxP'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by have := (Finset.mem_Ico.mp hxIco).1; omega : False)
      · exact hxne0 rfl
      · exact hxne1 rfl
      · exact hxnotT hr2_T
    have hsum_le := hcnt Rset hR_lt
    dsimp only [Rset] at hsum_le
    rw [Finset.sum_union hdisj] at hsum_le
    have h0r0 : (0 : ℕ) ≠ r 0 := by have := hr_pos 0 (by omega); omega
    have h0r1 : (0 : ℕ) ≠ r 1 := by have := hr_pos 1 (by omega); omega
    have h0r2 : (0 : ℕ) ≠ r2 := by have := (Finset.mem_Ico.mp hr2_Ico).1; omega
    have hr01 : r 0 ≠ r 1 := fun h => by have := hr_inj 0 1 (by omega) (by omega) h; omega
    have hr02 : r 0 ≠ r2 := fun h => by
      have : Ap (r 0) = Ap r2 := congrArg Ap h
      rw [(hr_mem_Alt 0 (by omega)).2, hr2_eq] at this; omega
    have hr12 : r 1 ≠ r2 := fun h => by
      have : Ap (r 1) = Ap r2 := congrArg Ap h
      rw [(hr_mem_Alt 1 (by omega)).2, hr2_eq] at this; omega
    rw [Finset.sum_insert (by simp [h0r0, h0r1, h0r2]),
      Finset.sum_insert (by simp [hr01, hr02]),
      Finset.sum_insert (by simp [hr12]),
      Finset.sum_singleton] at hsum_le
    have h3a0 : 3 * a 0 < c + m := by rw [← hs_eq3]; exact hs_lt
    have hP02 := hpair 0 w2 (by omega) hw2 (by omega)
    rw [hrw2] at hP02
    have hP11 := hpair 1 1 (by omega) (by omega) (by omega)
    have h2n : 5 * L + 2 * e ≤ 2 * n + 4 := by omega
    have hmul : e * (5 * L + 2 * e) ≤ e * (2 * n + 4) := Nat.mul_le_mul_left e h2n
    have hc1 : c ≤ (L + 1) * m := by
      linarith only [hc_eq, hρm, show (L + 1) * m = L * m + m by ring]
    have h2c : 2 * c ≤ 4 * (e * L) + 2 * L + 4 * e + 2 := by
      rw [hm_eq] at hc1
      linarith only [hc1, show (L + 1) * (2 * e + 1) = 2 * (e * L) + L + 2 * e + 1 by ring]
    have hmul' : 5 * (e * L) + 2 * (e * e) ≤ 2 * (e * n) + 4 * e := by
      linarith only [hmul, show e * (5 * L + 2 * e) = 5 * (e * L) + 2 * (e * e) by ring,
        show e * (2 * n + 4) = 2 * (e * n) + 4 * e by ring]
    have heL : 4 * L ≤ e * L := Nat.mul_le_mul_right L he4
    have hee : 4 * e ≤ e * e := Nat.mul_le_mul_right e he4
    linarith only [hmul', h2c, heL, hee, hL3, he4]

/-- Subcase 2A: `3 <= k` and all decomposable pairs lie in `{0, 1, 2}^2`. -/
private lemma branch_2A {m e c n L ρ k : ℕ}
    {Ap a r q N : ℕ → ℕ} {T : Finset ℕ}
    (hρm : ρ ≤ m) (hc_eq : c = L * m + ρ)
    (hL3 : 3 ≤ L) (he4 : 4 ≤ e) (h2e : 2 * e < m) (hm3e : m ≤ 3 * e) (hk3 : 3 ≤ k)
    (hm_le_eT : m ≤ e + T.card) (hN0 : N 0 = L + 1)
    (hAp_qr : ∀ x, x < m → Ap x = q x * m + x)
    (hr_mem_Ap : ∀ i, i < k → Ap (r i) = a i)
    (hr_lt : ∀ i, i < k → r i < m)
    (ha_strict : ∀ i j, i < j → j < k → a i < a j)
    (ha_mono : ∀ i j, i ≤ j → j < k → a i ≤ a j)
    (hr_inj : ∀ i j, i < k → j < k → r i = r j → i = j)
    (hN_anti : ∀ i j, i ≤ j → j < k → N (r j) ≤ N (r i))
    (hT_pairs : ∀ x ∈ T, ∃ i j, i ≤ j ∧ j < k ∧ Ap x = a i + a j ∧
      a i + a j < c + m ∧ x = (r i + r j) % m ∧ (r i + r j) % m ≠ 0)
    (hpair_full : ∀ i j, i < k → j < k → a i + a j < c + m →
      L ≤ N (r i) + N (r j) ∧
      ((r i < ρ ∨ r j < ρ) → L + 1 ≤ N (r i) + N (r j)) ∧
      (N (r i) + N (r j) = L → ρ ≤ r i ∧ ρ ≤ r j ∧ q (r i) + q (r j) = L))
    (hsum3 : N 0 + N (r 0) + N (r 1) + N (r 2) ≤ n)
    (hT_le_set : ∀ (d : ℕ) (F : Finset (Fin d × Fin d)),
      (∀ x ∈ T, ∃ p ∈ F, x = (r p.1.val + r p.2.val) % m) → T.card ≤ F.card)
    (h3out : ∀ i j, i ≤ j → j < k → a i + a j < c + m → j < 3) : c ≤ e * n := by
  have hT_le6 : T.card ≤ 6 := by
    rw [← card_FP3]
    apply hT_le_set 3 FP3
    intro x hx
    obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
    have hj3 := h3out i j hij hj hlt
    refine ⟨(⟨i, by omega⟩, ⟨j, hj3⟩), ?_, hmod⟩
    simp only [FP3, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.le_def.mpr hij
  have h12lt : a 1 + a 2 < c + m := by
    by_contra hge
    have hle4 : T.card ≤ 4 := by
      rw [← card_FP3No23]
      apply hT_le_set 3 FP3No23
      intro x hx
      obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
      have hj3 := h3out i j hij hj hlt
      refine ⟨(⟨i, by omega⟩, ⟨j, hj3⟩), ?_, hmod⟩
      simp only [FP3No23, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Fin.le_def.mpr hij, ?_⟩
      rintro ⟨hi1, hj2⟩
      have h1 := ha_mono 1 i hi1 (by omega)
      have h2 := ha_mono 2 j hj2 hj
      omega
    omega
  have hP12 := hpair_full 1 2 (by omega) (by omega) h12lt
  have hN01 := hN_anti 0 1 (by omega) (by omega)
  have hN12 := hN_anti 1 2 (by omega) (by omega)
  rcases (show (e = 4 ∧ m = 9) ∨ (e = 4 ∧ m = 10) ∨ (e = 5 ∧ m = 11) by omega) with
    ⟨he4', hm9'⟩ | ⟨he4', hm10'⟩ | ⟨he5', hm11'⟩
  · -- (e, m) = (4, 9)
    rw [he4']
    rw [hm9'] at hc_eq hρm
    by_cases hL4 : L = 4 ∧ ρ = 9
    · obtain ⟨hL4eq, hρ9eq⟩ := hL4
      have h1lt : r 1 < ρ := by have := hr_lt 1 (by omega); omega
      have hP12' := hP12.2.1 (Or.inl h1lt)
      omega
    · omega
  · -- (e, m) = (4, 10)
    have hT6 : T.card = 6 := by omega
    have h22lt : 2 * a 2 < c + m := by
      by_contra hge
      have hle5 : T.card ≤ 5 := by
        rw [← card_FP3No22]
        apply hT_le_set 3 FP3No22
        intro x hx
        obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
        have hj3 := h3out i j hij hj hlt
        refine ⟨(⟨i, by omega⟩, ⟨j, hj3⟩), ?_, hmod⟩
        simp only [FP3No22, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.le_def.mpr hij, ?_⟩
        rintro ⟨hi2, hj2⟩
        rw [hi2, hj2] at hlt
        omega
      omega
    have h2a0_ne : (r 0 + r 0) % m ≠ 0 := by
      intro h0mod
      have hle5 : T.card ≤ 5 := by
        rw [← card_FP3No00]
        apply hT_le_set 3 FP3No00
        intro x hx
        obtain ⟨i, j, hij, hj, _, hlt, hmod, hne0⟩ := hT_pairs x hx
        have hj3 := h3out i j hij hj hlt
        refine ⟨(⟨i, by omega⟩, ⟨j, hj3⟩), ?_, hmod⟩
        simp only [FP3No00, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.le_def.mpr hij, ?_⟩
        rintro ⟨hi0, hj0⟩
        rw [hi0, hj0] at hne0
        exact hne0 h0mod
      omega
    have hP22 := hpair_full 2 2 (by omega) (by omega) (by omega)
    have hP11 := hpair_full 1 1 (by omega) (by omega)
      (by have := ha_strict 1 2 (by omega) (by omega); omega)
    have hP00 := hpair_full 0 0 (by omega) (by omega)
      (by have := ha_strict 0 2 (by omega) (by omega); omega)
    rw [he4']
    rcases Nat.even_or_odd L with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hN2ge : t ≤ N (r 2) := by omega
      by_cases hsumge : 3 * t + 2 ≤ N (r 0) + N (r 1) + N (r 2)
      · rw [hm10'] at hc_eq hρm; omega
      · by_cases hsum1 : N (r 0) + N (r 1) + N (r 2) = 3 * t + 1
        · by_cases hρ8 : ρ ≤ 8
          · rw [hm10'] at hc_eq; omega
          · have hr0_lt' := hr_lt 0 (by omega)
            have hr1_lt' := hr_lt 1 (by omega)
            have hr2_lt' := hr_lt 2 (by omega)
            have hr01 : r 0 ≠ r 1 := fun h => by have := hr_inj 0 1 (by omega) (by omega) h; omega
            have hr02 : r 0 ≠ r 2 := fun h => by have := hr_inj 0 2 (by omega) (by omega) h; omega
            have hr12 : r 1 ≠ r 2 := fun h => by have := hr_inj 1 2 (by omega) (by omega) h; omega
            rcases (show (r 0 < ρ ∧ r 1 < ρ) ∨ (r 0 < ρ ∧ r 2 < ρ) ∨ (r 1 < ρ ∧ r 2 < ρ) by omega) with
              ⟨h0l, h1l⟩ | ⟨h0l, h2l⟩ | ⟨h1l, h2l⟩
            · have := hP00.2.1 (Or.inl h0l); have := hP11.2.1 (Or.inl h1l); omega
            · have := hP00.2.1 (Or.inl h0l); have := hP22.2.1 (Or.inl h2l); omega
            · have := hP11.2.1 (Or.inl h1l); have := hP22.2.1 (Or.inl h2l); omega
        · have hN0eq : N (r 0) = t := by omega
          have hN1eq : N (r 1) = t := by omega
          have hN2eq : N (r 2) = t := by omega
          obtain ⟨hρr0, _, hq0⟩ := hP00.2.2 (by omega)
          obtain ⟨hρr1, _, hq1⟩ := hP11.2.2 (by omega)
          obtain ⟨hρr2, _, hq2⟩ := hP22.2.2 (by omega)
          have ha0eq := hAp_qr (r 0) (hr_lt 0 (by omega))
          have ha1eq := hAp_qr (r 1) (hr_lt 1 (by omega))
          have ha2eq := hAp_qr (r 2) (hr_lt 2 (by omega))
          rw [hr_mem_Ap 0 (by omega), hm10'] at ha0eq
          rw [hr_mem_Ap 1 (by omega), hm10'] at ha1eq
          rw [hr_mem_Ap 2 (by omega), hm10'] at ha2eq
          have ha01 := ha_strict 0 1 (by omega) (by omega)
          have ha12 := ha_strict 1 2 (by omega) (by omega)
          have hr0lt1 : r 0 < r 1 := by omega
          have hr1lt2 : r 1 < r 2 := by omega
          rw [hm10'] at hc_eq hρm h22lt
          by_cases hρ4 : ρ ≤ 4
          · omega
          · have h2r2 : 2 * r 2 < 10 + ρ := by omega
            have hρ5 : ρ = 5 := by omega
            have hr0_5 : r 0 = 5 := by omega
            rw [hr0_5, hm10'] at h2a0_ne
            omega
    · rw [hm10'] at hc_eq hρm
      have hN2ge : t + 1 ≤ N (r 2) := by omega
      omega
  · -- (e, m) = (5, 11)
    have h22lt : 2 * a 2 < c + m := by
      by_contra hge
      have hle5 : T.card ≤ 5 := by
        rw [← card_FP3No22]
        apply hT_le_set 3 FP3No22
        intro x hx
        obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
        have hj3 := h3out i j hij hj hlt
        refine ⟨(⟨i, by omega⟩, ⟨j, hj3⟩), ?_, hmod⟩
        simp only [FP3No22, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.le_def.mpr hij, ?_⟩
        rintro ⟨hi2, hj2⟩
        rw [hi2, hj2] at hlt
        omega
      omega
    have hP22 := (hpair_full 2 2 (by omega) (by omega) (by omega)).1
    rw [he5']
    rw [hm11'] at hc_eq hρm
    rcases Nat.even_or_odd L with ⟨t, ht⟩ | ⟨t, ht⟩ <;> omega

/-- Subcase 2B: `4 <= k`, `a 0 + a 3 < c + m`, and all decomposable pairs lie in `{0, 1, 2, 3}^2`. -/
private lemma branch_2B {m e c n L ρ k : ℕ}
    {Ap a r q N : ℕ → ℕ} {T : Finset ℕ}
    (hρ1 : 1 ≤ ρ) (hρm : ρ ≤ m) (hc_eq : c = L * m + ρ)
    (hL3 : 3 ≤ L) (he4 : 4 ≤ e) (h2e : 2 * e < m) (hm3e : m ≤ 3 * e) (hk4 : 4 ≤ k)
    (hTsub : T ⊆ Finset.Ico 1 m) (hm_le_eT : m ≤ e + T.card)
    (hN0 : N 0 = L + 1)
    (hApr : ∀ x, x < m → Ap x % m = x)
    (hAp_qr : ∀ x, x < m → Ap x = q x * m + x)
    (hlev : ∀ x, x < m → N x + q x = L + if x < ρ then 1 else 0)
    (hr_mem_Ap : ∀ i, i < k → Ap (r i) = a i)
    (hr_pos : ∀ i, i < k → 1 ≤ r i) (hr_lt : ∀ i, i < k → r i < m)
    (ha_strict : ∀ i j, i < j → j < k → a i < a j)
    (ha_mono : ∀ i j, i ≤ j → j < k → a i ≤ a j)
    (hr_inj : ∀ i j, i < k → j < k → r i = r j → i = j)
    (hN_pos : ∀ i, i < k → 1 ≤ N (r i))
    (hT_pairs : ∀ x ∈ T, ∃ i j, i ≤ j ∧ j < k ∧ Ap x = a i + a j ∧
      a i + a j < c + m ∧ x = (r i + r j) % m ∧ (r i + r j) % m ≠ 0)
    (hpair_full : ∀ i j, i < k → j < k → a i + a j < c + m →
      L ≤ N (r i) + N (r j) ∧
      ((r i < ρ ∨ r j < ρ) → L + 1 ≤ N (r i) + N (r j)) ∧
      (N (r i) + N (r j) = L → ρ ≤ r i ∧ ρ ≤ r j ∧ q (r i) + q (r j) = L))
    (hsum4 : N 0 + N (r 0) + N (r 1) + N (r 2) + N (r 3) ≤ n)
    (hsum5 : ∀ u₁ v₁ u₂ v₂ w, u₁ < k → v₁ < k → u₂ < k → v₂ < k → w < k →
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → u₁ ≠ w →
      v₁ ≠ u₂ → v₁ ≠ v₂ → v₁ ≠ w →
      u₂ ≠ v₂ → u₂ ≠ w → v₂ ≠ w →
      N 0 + N (r u₁) + N (r v₁) + N (r u₂) + N (r v₂) + N (r w) ≤ n)
    (hsum6 : 6 ≤ k → ∀ u₁ v₁ u₂ v₂ w z,
      u₁ < k → v₁ < k → u₂ < k → v₂ < k → w < k → z < k →
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → u₁ ≠ w → u₁ ≠ z →
      v₁ ≠ u₂ → v₁ ≠ v₂ → v₁ ≠ w → v₁ ≠ z →
      u₂ ≠ v₂ → u₂ ≠ w → u₂ ≠ z → v₂ ≠ w → v₂ ≠ z → w ≠ z →
      N 0 + N (r u₁) + N (r v₁) + N (r u₂) + N (r v₂) + N (r w) + N (r z) ≤ n)
    (hT_le_set : ∀ (d : ℕ) (F : Finset (Fin d × Fin d)),
      (∀ x ∈ T, ∃ p ∈ F, x = (r p.1.val + r p.2.val) % m) → T.card ≤ F.card)
    (h03lt : a 0 + a 3 < c + m)
    (h4out : ∀ i j, i ≤ j → j < k → a i + a j < c + m → j < 4) : c ≤ e * n := by
  have hT_le10 : T.card ≤ 10 := by
    rw [← card_FP4]
    apply hT_le_set 4 FP4
    intro x hx
    obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
    have hj4 := h4out i j hij hj hlt
    refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
    simp only [FP4, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.le_def.mpr hij
  by_cases h12lt : a 1 + a 2 < c + m
  · have hP03 := hpair_full 0 3 (by omega) (by omega) h03lt
    have hP12 := hpair_full 1 2 (by omega) (by omega) h12lt
    by_cases hk5 : 5 ≤ k
    · by_cases hnot515 : ¬ (e = 5 ∧ m = 15)
      · have h5 := hsum5 0 3 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        have hN4 := hN_pos 4 (by omega)
        by_cases hT9 : m ≤ e + 9 ∨ 6 ≤ k
        · exact win_two_pairs_five hρ1 hρm hc_eq hL3 he4 h2e hm3e hT9
            (fun i j hi hj h => ⟨(hpair_full i j hi hj h).1, (hpair_full i j hi hj h).2.1⟩)
            hr_lt hr_inj hN_pos hN0 hsum5 hsum6
            0 3 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) hk5
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) h03lt h12lt
        · have hm_eq : m = e + 10 := by omega
          have he6 : 6 ≤ e := by omega
          have h1 : e * (3 * L + 2) ≤ e * n := Nat.mul_le_mul_left e (by omega)
          have hc1 : c ≤ (L + 1) * m := by
            linarith only [hc_eq, hρm, show (L + 1) * m = L * m + m by ring]
          rw [hm_eq] at hc1
          have h3 : 6 * L ≤ e * L := Nat.mul_le_mul_right L he6
          linarith only [h1, hc1, h3, hL3, he6,
            show e * (3 * L + 2) = 3 * (e * L) + 2 * e by ring,
            show (L + 1) * (e + 10) = e * L + 10 * L + e + 10 by ring]
      · obtain ⟨he5', hm15'⟩ : e = 5 ∧ m = 15 := by
          by_contra h; exact hnot515 h
        have h5 := hsum5 0 3 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        have hN4 := hN_pos 4 (by omega)
        by_cases hρ10 : ρ ≤ 10
        · rw [he5']; rw [hm15'] at hc_eq; omega
        · by_cases hsumge : 2 * L + 1 ≤ N (r 0) + N (r 3) + N (r 1) + N (r 2)
          · exact win_of_three_L_add_three hc_eq hρm hm3e (by omega)
          · exfalso
            obtain ⟨hρr0, hρr3, hq03⟩ := hP03.2.2 (by omega)
            obtain ⟨hρr1, hρr2, hq12⟩ := hP12.2.2 (by omega)
            have h23lt : 2 * a 3 < c + m := by
              by_contra hge
              have hle9 : T.card ≤ 9 := by
                rw [← card_FP4No33]
                apply hT_le_set 4 FP4No33
                intro x hx
                obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                have hj4 := h4out i j hij hj hlt
                refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
                simp only [FP4No33, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Fin.le_def.mpr hij, ?_⟩
                rintro ⟨hi3, hj3⟩
                rw [hi3, hj3] at hlt
                omega
              omega
            have ha0eq := hAp_qr (r 0) (hr_lt 0 (by omega))
            have ha1eq := hAp_qr (r 1) (hr_lt 1 (by omega))
            have ha2eq := hAp_qr (r 2) (hr_lt 2 (by omega))
            have ha3eq := hAp_qr (r 3) (hr_lt 3 (by omega))
            rw [hr_mem_Ap 0 (by omega), hm15'] at ha0eq
            rw [hr_mem_Ap 1 (by omega), hm15'] at ha1eq
            rw [hr_mem_Ap 2 (by omega), hm15'] at ha2eq
            rw [hr_mem_Ap 3 (by omega), hm15'] at ha3eq
            have ha01 := ha_strict 0 1 (by omega) (by omega)
            have ha12 := ha_strict 1 2 (by omega) (by omega)
            have ha23 := ha_strict 2 3 (by omega) (by omega)
            have hr0lt : r 0 < 15 := by have := hr_lt 0 (by omega); omega
            have hr1lt : r 1 < 15 := by have := hr_lt 1 (by omega); omega
            have hr2lt : r 2 < 15 := by have := hr_lt 2 (by omega); omega
            have hr3lt : r 3 < 15 := by have := hr_lt 3 (by omega); omega
            rw [hm15'] at hc_eq hρm h23lt
            omega
    · -- k = 4
      by_cases hsum22 : 2 * L + 2 ≤ N (r 0) + N (r 3) + N (r 1) + N (r 2)
      · exact win_of_three_L_add_three hc_eq hρm hm3e (by omega)
      · by_cases hsum20 : N (r 0) + N (r 3) + N (r 1) + N (r 2) = 2 * L
        · obtain ⟨hρr0, hρr3, hq03⟩ := hP03.2.2 (by omega)
          obtain ⟨hρr1, hρr2, hq12⟩ := hP12.2.2 (by omega)
          have hρ_le_m4 : ρ + 4 ≤ m := fin_four_not_all_ge
            (hr_lt 0 (by omega)) (hr_lt 1 (by omega)) (hr_lt 2 (by omega)) (hr_lt 3 (by omega))
            (fun h => by have := hr_inj 0 1 (by omega) (by omega) h; omega)
            (fun h => by have := hr_inj 0 2 (by omega) (by omega) h; omega)
            (fun h => by have := hr_inj 0 3 (by omega) (by omega) h; omega)
            (fun h => by have := hr_inj 1 2 (by omega) (by omega) h; omega)
            (fun h => by have := hr_inj 1 3 (by omega) (by omega) h; omega)
            (fun h => by have := hr_inj 2 3 (by omega) (by omega) h; omega)
            hρr0 hρr1 hρr2 hρr3
          have ha0eq := hAp_qr (r 0) (hr_lt 0 (by omega))
          have ha1eq := hAp_qr (r 1) (hr_lt 1 (by omega))
          have ha2eq := hAp_qr (r 2) (hr_lt 2 (by omega))
          have ha3eq := hAp_qr (r 3) (hr_lt 3 (by omega))
          rw [hr_mem_Ap 0 (by omega)] at ha0eq
          rw [hr_mem_Ap 1 (by omega)] at ha1eq
          rw [hr_mem_Ap 2 (by omega)] at ha2eq
          rw [hr_mem_Ap 3 (by omega)] at ha3eq
          have ha01 := ha_strict 0 1 (by omega) (by omega)
          have ha12 := ha_strict 1 2 (by omega) (by omega)
          have ha23 := ha_strict 2 3 (by omega) (by omega)
          have hq01 : q (r 0) ≤ q (r 1) := q_le_of_lt (r1 := r 0) (hr_lt 1 (by omega)) (by omega)
          have hq12' : q (r 1) ≤ q (r 2) := q_le_of_lt (r1 := r 1) (hr_lt 2 (by omega)) (by omega)
          have hq23 : q (r 2) ≤ q (r 3) := q_le_of_lt (r1 := r 2) (hr_lt 3 (by omega)) (by omega)
          by_cases hqeq : q (r 0) = q (r 3)
          · have hqall : ∀ i, i < 4 → q (r i) = q (r 0) ∧ ρ ≤ r i := by
              intro i hi
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
              · exact ⟨rfl, hρr0⟩
              · exact ⟨by omega, hρr1⟩
              · exact ⟨by omega, hρr2⟩
              · exact ⟨hqeq.symm, hρr3⟩
            have hT_sub_Ico : T.image Ap ⊆ Finset.Ico (L * m + 2 * ρ) (L * m + m + ρ) := by
              intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨i, j, hij, hj, hsum, hlt, _, _⟩ := hT_pairs x hx
              have hj4 := h4out i j hij hj hlt
              have hi4 : i < 4 := by omega
              have hqi := hqall i hi4
              have hqj := hqall j hj4
              have hai := hAp_qr (r i) (hr_lt i (by omega))
              have haj := hAp_qr (r j) (hr_lt j hj)
              rw [hr_mem_Ap i (by omega)] at hai
              rw [hr_mem_Ap j hj] at haj
              have h2q0 : 2 * q (r 0) = L := by omega
              have hsum_val : Ap x = L * m + r i + r j := by
                rw [hsum, hai, haj, hqi.1, hqj.1]
                linarith only [congrArg (· * m) h2q0,
                  show q (r 0) * m + r i + (q (r 0) * m + r j) = (2 * q (r 0)) * m + r i + r j by ring]
              rw [Finset.mem_Ico]
              exact ⟨by omega, by omega⟩
            have hinjT : Set.InjOn Ap (T : Set ℕ) := by
              intro x hx y hy hxy
              have hxm : x < m := (Finset.mem_Ico.mp (hTsub hx)).2
              have hym : y < m := (Finset.mem_Ico.mp (hTsub hy)).2
              rw [← hApr x hxm, ← hApr y hym, hxy]
            have hT_le_mρ : T.card ≤ m - ρ := by
              have h1 := Finset.card_le_card hT_sub_Ico
              rw [Finset.card_image_of_injOn hinjT, Nat.card_Ico] at h1
              omega
            have hρe : ρ ≤ e := by omega
            have h1 : e * (3 * L + 1) ≤ e * n := Nat.mul_le_mul_left e (by omega)
            have h2 : L * m ≤ L * (3 * e) := Nat.mul_le_mul_left L hm3e
            linarith only [hc_eq, h1, h2, hρe,
              show e * (3 * L + 1) = 3 * (L * e) + e by ring,
              show L * (3 * e) = 3 * (L * e) by ring]
          · have hT_le7 : T.card ≤ 7 := by
              by_cases hq0lt1 : q (r 0) < q (r 1)
              · rw [← card_FP4No13]
                apply hT_le_set 4 FP4No13
                intro x hx
                obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                have hj4 := h4out i j hij hj hlt
                refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
                simp only [FP4No13, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Fin.le_def.mpr hij, ?_⟩
                rintro ⟨hi1, hj3⟩
                rw [hj3] at hlt
                rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with hi1' | hi2' | hi3'
                · rw [hi1'] at hlt
                  have hmul : (L + 1) * m ≤ (q (r 1) + q (r 3)) * m := Nat.mul_le_mul_right m (by omega)
                  linarith only [hmul, ha1eq, ha3eq, hlt, hc_eq, hρr1, hρr3, hρ1,
                    show (L + 1) * m = L * m + m by ring,
                    show (q (r 1) + q (r 3)) * m = q (r 1) * m + q (r 3) * m by ring]
                · rw [hi2'] at hlt
                  have hmul : (L + 1) * m ≤ (q (r 2) + q (r 3)) * m := Nat.mul_le_mul_right m (by omega)
                  linarith only [hmul, ha2eq, ha3eq, hlt, hc_eq, hρr2, hρr3, hρ1,
                    show (L + 1) * m = L * m + m by ring,
                    show (q (r 2) + q (r 3)) * m = q (r 2) * m + q (r 3) * m by ring]
                · rw [hi3'] at hlt
                  have hmul : (L + 1) * m ≤ (q (r 3) + q (r 3)) * m := Nat.mul_le_mul_right m (by omega)
                  linarith only [hmul, ha3eq, hlt, hc_eq, hρr3, hρ1,
                    show (L + 1) * m = L * m + m by ring,
                    show (q (r 3) + q (r 3)) * m = q (r 3) * m + q (r 3) * m by ring]
              · rw [← card_FP4No22]
                apply hT_le_set 4 FP4No22
                intro x hx
                obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                have hj4 := h4out i j hij hj hlt
                refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
                simp only [FP4No22, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Fin.le_def.mpr hij, ?_⟩
                intro hi2
                rcases (show (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) by omega) with
                  ⟨hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj'⟩
                · rw [hi', hj'] at hlt
                  have hmul : (L + 1) * m ≤ (q (r 2) + q (r 2)) * m := Nat.mul_le_mul_right m (by omega)
                  linarith only [hmul, ha2eq, hlt, hc_eq, hρr2, hρ1,
                    show (L + 1) * m = L * m + m by ring,
                    show (q (r 2) + q (r 2)) * m = q (r 2) * m + q (r 2) * m by ring]
                · rw [hi', hj'] at hlt
                  have hmul : (L + 1) * m ≤ (q (r 2) + q (r 3)) * m := Nat.mul_le_mul_right m (by omega)
                  linarith only [hmul, ha2eq, ha3eq, hlt, hc_eq, hρr2, hρr3, hρ1,
                    show (L + 1) * m = L * m + m by ring,
                    show (q (r 2) + q (r 3)) * m = q (r 2) * m + q (r 3) * m by ring]
                · rw [hi', hj'] at hlt
                  have hmul : (L + 1) * m ≤ (q (r 3) + q (r 3)) * m := Nat.mul_le_mul_right m (by omega)
                  linarith only [hmul, ha3eq, hlt, hc_eq, hρr3, hρ1,
                    show (L + 1) * m = L * m + m by ring,
                    show (q (r 3) + q (r 3)) * m = q (r 3) * m + q (r 3) * m by ring]
            have h1 : e * (3 * L + 1) ≤ e * n := Nat.mul_le_mul_left e (by omega)
            have hme7 : m ≤ e + 7 := by omega
            rcases (show e = 4 ∨ 5 ≤ e by omega) with he4' | he5'
            · have hLm : L * m ≤ L * 11 := Nat.mul_le_mul_left L (by omega)
              rw [he4'] at h1 ⊢
              linarith only [hc_eq, h1, hLm, hρ_le_m4, hme7, hL3, he4']
            · have hLm : L * m ≤ L * (e + 7) := Nat.mul_le_mul_left L hme7
              have heL : 5 * L ≤ e * L := Nat.mul_le_mul_right L he5'
              linarith only [hc_eq, h1, hLm, heL, hρ_le_m4, hme7, hL3,
                show e * (3 * L + 1) = 3 * (e * L) + e by ring,
                show L * (e + 7) = e * L + 7 * L by ring]
        · have hsum21 : N (r 0) + N (r 1) + N (r 2) + N (r 3) = 2 * L + 1 := by omega
          by_cases hwin : c ≤ e * (3 * L + 2)
          · exact hwin.trans (Nat.mul_le_mul_left e (by omega : 3 * L + 2 ≤ n))
          · exfalso
            have hbad_cases : (e = 5 ∧ m = 14 ∧ ρ = 14) ∨
                (e = 5 ∧ m = 15 ∧ 11 ≤ ρ) ∨ (e = 4 ∧ m = 12 ∧ 9 ≤ ρ) := by
              have hlt : e * (3 * L + 2) < L * m + ρ := by omega
              have he9 : e ≤ 9 := by omega
              rcases (show m + 2 ≤ 3 * e ∨ m + 1 = 3 * e ∨ m = 3 * e by omega) with hm2 | hm1 | hm0
              · rcases (show e ≤ 8 ∨ e = 9 by omega) with he8 | he9eq
                · have hmul : (L + 1) * (m + 2) ≤ (L + 1) * (3 * e) := Nat.mul_le_mul_left (L + 1) hm2
                  linarith only [hlt, hmul, hL3, he8, hρm,
                    show e * (3 * L + 2) = 3 * (L * e) + 2 * e by ring,
                    show (L + 1) * (m + 2) = L * m + m + 2 * L + 2 by ring,
                    show (L + 1) * (3 * e) = 3 * (L * e) + 3 * e by ring]
                · have hm19 : m = 19 := by omega
                  rw [he9eq, hm19] at hlt
                  rw [hm19] at hρm
                  omega
              · have he5 : e ≤ 5 := by omega
                rcases (show e = 4 ∨ e = 5 by omega) with rfl | rfl
                · have hm11 : m = 11 := by omega
                  rw [hm11] at hlt hρm
                  omega
                · have hm14 : m = 14 := by omega
                  rw [hm14] at hlt hρm
                  left; exact ⟨rfl, hm14, by omega⟩
              · have he5 : e ≤ 5 := by omega
                rcases (show e = 4 ∨ e = 5 by omega) with rfl | rfl
                · have hm12 : m = 12 := by omega
                  rw [hm12] at hlt hρm
                  right; right; exact ⟨rfl, hm12, by omega⟩
                · have hm15 : m = 15 := by omega
                  rw [hm15] at hlt hρm
                  right; left; exact ⟨rfl, hm15, by omega⟩
            rcases hbad_cases with ⟨_, hm14, hρ14⟩ | ⟨he5', hm15', hρ11⟩ | ⟨he4', hm12', hρ9⟩
            · have h0lt : r 0 < ρ := by have := hr_lt 0 (by omega); omega
              have h1lt : r 1 < ρ := by have := hr_lt 1 (by omega); omega
              have := hP03.2.1 (Or.inl h0lt)
              have := hP12.2.1 (Or.inl h1lt)
              omega
            · have h23lt : 2 * a 3 < c + m := by
                by_contra hge
                have hle9 : T.card ≤ 9 := by
                  rw [← card_FP4No33]
                  apply hT_le_set 4 FP4No33
                  intro x hx
                  obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                  have hj4 := h4out i j hij hj hlt
                  refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
                  simp only [FP4No33, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨Fin.le_def.mpr hij, ?_⟩
                  rintro ⟨hi3, hj3⟩
                  rw [hi3, hj3] at hlt
                  omega
                omega
              have ha0eq := hAp_qr (r 0) (hr_lt 0 (by omega))
              have ha1eq := hAp_qr (r 1) (hr_lt 1 (by omega))
              have ha2eq := hAp_qr (r 2) (hr_lt 2 (by omega))
              have ha3eq := hAp_qr (r 3) (hr_lt 3 (by omega))
              rw [hr_mem_Ap 0 (by omega), hm15'] at ha0eq
              rw [hr_mem_Ap 1 (by omega), hm15'] at ha1eq
              rw [hr_mem_Ap 2 (by omega), hm15'] at ha2eq
              rw [hr_mem_Ap 3 (by omega), hm15'] at ha3eq
              have ha01 := ha_strict 0 1 (by omega) (by omega)
              have ha12 := ha_strict 1 2 (by omega) (by omega)
              have ha23 := ha_strict 2 3 (by omega) (by omega)
              have hr0lt : r 0 < 15 := by have := hr_lt 0 (by omega); omega
              have hr1lt : r 1 < 15 := by have := hr_lt 1 (by omega); omega
              have hr2lt : r 2 < 15 := by have := hr_lt 2 (by omega); omega
              have hr3lt : r 3 < 15 := by have := hr_lt 3 (by omega); omega
              rw [hm15'] at hc_eq hρm h23lt
              rcases (show N (r 0) + N (r 3) = L ∨ N (r 1) + N (r 2) = L by omega) with h03L | h12L
              · obtain ⟨hρr0, hρr3, hq03⟩ := hP03.2.2 h03L
                have hlev1 := hlev (r 1) (hr_lt 1 (by omega))
                have hlev2 := hlev (r 2) (hr_lt 2 (by omega))
                rw [if_neg (by omega)] at hlev1
                rw [if_neg (by omega)] at hlev2
                omega
              · obtain ⟨hρr1, hρr2, hq12⟩ := hP12.2.2 h12L
                by_cases hρr3 : ρ ≤ r 3 <;> omega
            · have ha0eq := hAp_qr (r 0) (hr_lt 0 (by omega))
              have ha1eq := hAp_qr (r 1) (hr_lt 1 (by omega))
              have ha2eq := hAp_qr (r 2) (hr_lt 2 (by omega))
              have ha3eq := hAp_qr (r 3) (hr_lt 3 (by omega))
              rw [hr_mem_Ap 0 (by omega), hm12'] at ha0eq
              rw [hr_mem_Ap 1 (by omega), hm12'] at ha1eq
              rw [hr_mem_Ap 2 (by omega), hm12'] at ha2eq
              rw [hr_mem_Ap 3 (by omega), hm12'] at ha3eq
              rw [hm12'] at hc_eq hρm h03lt h12lt
              have hhard := four_twelve_hard hρ9 hρm
                (q (r 0)) (q (r 1)) (q (r 2)) (q (r 3))
                (r 0) (r 1) (r 2) (r 3)
                (N (r 0)) (N (r 1)) (N (r 2)) (N (r 3))
                (hr_pos 0 (by omega)) (hr_pos 1 (by omega)) (hr_pos 2 (by omega)) (hr_pos 3 (by omega))
                (by have := hr_lt 0 (by omega); omega)
                (by have := hr_lt 1 (by omega); omega)
                (by have := hr_lt 2 (by omega); omega)
                (by have := hr_lt 3 (by omega); omega)
                (fun h => by have := hr_inj 0 1 (by omega) (by omega) h; omega)
                (fun h => by have := hr_inj 0 2 (by omega) (by omega) h; omega)
                (fun h => by have := hr_inj 0 3 (by omega) (by omega) h; omega)
                (fun h => by have := hr_inj 1 2 (by omega) (by omega) h; omega)
                (fun h => by have := hr_inj 1 3 (by omega) (by omega) h; omega)
                (fun h => by have := hr_inj 2 3 (by omega) (by omega) h; omega)
                (by have := ha_strict 0 1 (by omega) (by omega); omega)
                (by have := ha_strict 1 2 (by omega) (by omega); omega)
                (by have := ha_strict 2 3 (by omega) (by omega); omega)
                (hlev (r 0) (hr_lt 0 (by omega)))
                (hlev (r 1) (hr_lt 1 (by omega)))
                (hlev (r 2) (hr_lt 2 (by omega)))
                (hlev (r 3) (hr_lt 3 (by omega)))
                (by omega) (by omega) hsum21
              rcases hhard with ⟨h13ge, h23ge, h33ge⟩ | ⟨h22ge, h23ge, h33ge⟩ | ⟨h23ge, h33ge, hcoll⟩
              · have hle7 : T.card ≤ 7 := by
                  rw [← card_FP4No13]
                  apply hT_le_set 4 FP4No13
                  intro x hx
                  obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                  have hj4 := h4out i j hij hj hlt
                  refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
                  simp only [FP4No13, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨Fin.le_def.mpr hij, ?_⟩
                  rintro ⟨hi1, hj3⟩
                  rw [hj3, hm12'] at hlt
                  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with hi' | hi' | hi' <;>
                    · rw [hi'] at hlt; omega
                omega
              · have hle7 : T.card ≤ 7 := by
                  rw [← card_FP4No22]
                  apply hT_le_set 4 FP4No22
                  intro x hx
                  obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                  have hj4 := h4out i j hij hj hlt
                  refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
                  simp only [FP4No22, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨Fin.le_def.mpr hij, ?_⟩
                  intro hi2
                  rw [hm12'] at hlt
                  rcases (show (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) by omega) with
                    ⟨hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj'⟩ <;>
                    · rw [hi', hj'] at hlt; omega
                omega
              · have hT_sub8 : T ⊆ FP4No23.image (fun p => (r p.1.val + r p.2.val) % 12) := by
                  intro x hx
                  obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
                  have hj4 := h4out i j hij hj hlt
                  refine Finset.mem_image.mpr ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, ?_⟩
                  · simp only [FP4No23, Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨Fin.le_def.mpr hij, ?_⟩
                    rintro ⟨hi2, hj3⟩
                    rw [hj3, hm12'] at hlt
                    rcases (show i = 2 ∨ i = 3 by omega) with hi' | hi' <;>
                      · rw [hi'] at hlt; omega
                  · rw [← hm12']; exact hmod.symm
                have hS8_img : (FP4No23.image (fun p => (r p.1.val + r p.2.val) % 12)).card + 1 ≤
                    FP4No23.card := by
                  rcases hcoll with hc1 | hc2
                  · exact card_image_le_pred_of_coll FP4No23 (fun p => (r p.1.val + r p.2.val) % 12)
                      mem_FP4No23_13 mem_FP4No23_22 ne_13_22 hc1
                  · exact card_image_le_pred_of_coll FP4No23 (fun p => (r p.1.val + r p.2.val) % 12)
                      mem_FP4No23_00 mem_FP4No23_13 ne_00_13 hc2
                have hle7 : T.card ≤ 7 := by
                  have := Finset.card_le_card hT_sub8
                  have h8 := card_FP4No23
                  omega
                omega
  · -- SUBCASE 2B-i: a 0 + a 3 < c + m and a 1 + a 2 >= c + m -> (e, m) = (4, 9)!
    have hT_le5 : T.card ≤ 5 := by
      rw [← card_FP4No12]
      apply hT_le_set 4 FP4No12
      intro x hx
      obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
      have hj4 := h4out i j hij hj hlt
      refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
      simp only [FP4No12, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Fin.le_def.mpr hij, ?_⟩
      rintro ⟨hi1, hj2⟩
      have h1 := ha_mono 1 i hi1 (by omega)
      have h2 := ha_mono 2 j hj2 hj
      omega
    have he4' : e = 4 := by omega
    have hm9' : m = 9 := by omega
    have h2a1 : 2 * a 1 < c + m := by
      by_contra hge
      have hle4 : T.card ≤ 4 := by
        rw [← card_FP4No12No11]
        apply hT_le_set 4 FP4No12No11
        intro x hx
        obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
        have hj4 := h4out i j hij hj hlt
        refine ⟨(⟨i, by omega⟩, ⟨j, hj4⟩), ?_, hmod⟩
        simp only [FP4No12No11, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.le_def.mpr hij, ?_, ?_⟩
        · rintro ⟨hi1, hj2⟩
          have h1 := ha_mono 1 i hi1 (by omega)
          have h2 := ha_mono 2 j hj2 hj
          omega
        · rintro ⟨hi1, hj1⟩
          rw [hi1, hj1] at hlt
          omega
      omega
    have hP03 := (hpair_full 0 3 (by omega) (by omega) h03lt).1
    have hP11 := (hpair_full 1 1 (by omega) (by omega) (by omega)).1
    have hN2 := hN_pos 2 (by omega)
    rw [he4']
    rw [hm9'] at hc_eq hρm
    omega

end WilfR2H2Proof

open AddSubmonoid WilfNumericalSemigroupConjecture WilfR2H2Proof in
theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2.H2 := by
  intro S hS h3m h2e hm3e
  classical
  -- Step 0: e <= 3 handled by Froberg-Gottlieb-Haggkvist
  by_cases he3 : S.embeddingDim ≤ 3
  · exact wilf_embeddingDim_le_three S hS he3
  set c := S.conductor with hc_def
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm_def
  set e := S.embeddingDim with he_def
  set n := sporadicCount S with hn_def
  have he4 : 4 ≤ e := by omega
  have hm9 : 9 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hcpos : 0 < c := by omega
  have hmem : ∀ y, c ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hneS : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨c, hcpos, hmem c le_rfl⟩
  obtain ⟨_, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hneS
  have hmin : ∀ x, 0 < x → x ∈ S → m ≤ x := fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩
  -- Step 1: Write c = L * m + rho with L >= 3 and 1 <= rho <= m
  let L := (c - 1) / m
  let ρ := (c - 1) % m + 1
  have hρ1 : 1 ≤ ρ := by dsimp only [ρ]; omega
  have hρm : ρ ≤ m := by
    dsimp only [ρ]
    have := Nat.mod_lt (c - 1) hmpos
    omega
  have hc_eq : c = L * m + ρ := by
    dsimp only [L, ρ]
    have := Nat.div_add_mod (c - 1) m
    have hmul : m * ((c - 1) / m) = (c - 1) / m * m := Nat.mul_comm _ _
    omega
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have : L * m + ρ ≤ 3 * m := by nlinarith
    omega
  -- Apery set
  have hApex : ∀ r, ∃ a, a ∈ S ∧ a % m = r % m ∧ ∀ b, b ∈ S → b % m = r % m → a ≤ b := by
    intro r
    have hex : ∃ a, a ∈ S ∧ a % m = r % m :=
      ⟨m * c + r % m, hmem _ (by nlinarith [Nat.zero_le (r % m)]),
        by rw [Nat.mul_add_mod, Nat.mod_mod]⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun b hb hbm => Nat.find_min' hex ⟨hb, hbm⟩⟩
  choose Ap hApS hApmod hApmin using hApex
  have hAp0 : Ap 0 = 0 := Nat.le_zero.mp (hApmin 0 0 S.zero_mem rfl)
  have hAplt : ∀ r, Ap r < c + m := by
    intro r
    by_contra h
    exact apery_step hmpos hApmod hApmin r (Ap r - m) (hmem _ (by omega)) (by omega)
  have hApgt : ∀ r ∈ Finset.Ico 1 m, m < Ap r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hpos : 0 < Ap r := by
      by_contra h0
      have h00 : Ap r = 0 := by omega
      have h2 := hApmod r
      rw [h00, Nat.zero_mod, Nat.mod_eq_of_lt hr.2] at h2
      omega
    have hge : m ≤ Ap r := hmin _ hpos (hApS r)
    have hne : Ap r ≠ m := by
      intro heq
      have h2 := hApmod r
      rw [heq, Nat.mod_self, Nat.mod_eq_of_lt hr.2] at h2
      omega
    omega
  have hApr : ∀ r, r < m → Ap r % m = r := fun r hr => by rw [hApmod, Nat.mod_eq_of_lt hr]
  -- Quotients q and counts N
  let q : ℕ → ℕ := fun x => Ap x / m
  let N : ℕ → ℕ := fun x => (c + m - 1 - Ap x) / m
  have hAp_qr : ∀ x, x < m → Ap x = q x * m + x := by
    intro x hx
    dsimp only [q]
    have hdm := Nat.div_add_mod (Ap x) m
    rw [hApr x hx, Nat.mul_comm] at hdm
    omega
  have hlev : ∀ x, x < m → N x + q x = L + if x < ρ then 1 else 0 := fun x hx =>
    level_eq hmpos hρ1 hρm hc_eq hx (hAp_qr x hx) (hAplt x)
  have hN0 : N 0 = L + 1 := by
    have h := hlev 0 hmpos
    have hq0 : q 0 = 0 := by dsimp only [q]; rw [hAp0]; simp
    rw [hq0, if_pos (by omega)] at h
    omega
  have hN_lt_c : ∀ x, x < m → ∀ t < N x, Ap x + m * t < c := by
    intro x hx t ht
    dsimp only [N] at ht
    have h1 : t + 1 ≤ (c + m - 1 - Ap x) / m := by omega
    have h2 : (t + 1) * m ≤ c + m - 1 - Ap x := (Nat.le_div_iff_mul_le hmpos).mp h1
    have h3 := hAplt x
    have h4 : (t + 1) * m = m * t + m := by ring
    omega
  have hcnt : ∀ R : Finset ℕ, (∀ x ∈ R, x < m) → ∑ x ∈ R, N x ≤ n := fun R hR =>
    count_le_sporadic hmpos hmS Ap N hApS hApmod hN_lt_c hc_def.symm R hR
  have hN_mono : ∀ x y, Ap x ≤ Ap y → N y ≤ N x := fun x y hxy =>
    Nat.div_le_div_right (by omega)
  have hN_pos_of_lt : ∀ x, Ap x < c → 1 ≤ N x := by
    intro x hx
    dsimp only [N]
    exact (Nat.le_div_iff_mul_le hmpos).mpr (by omega)
  -- Decomposable residues T and minimal-generator residues P'
  let T : Finset ℕ := (Finset.Ico 1 m).filter fun x =>
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ Ap x = u + v
  let P' : Finset ℕ := Finset.Ico 1 m \ T
  have hP'_card : P'.card + 1 ≤ e :=
    gens_card_le hmpos hmS hmin hmem Ap hApS hApmod T (fun x hx hxT => by
      simp only [T, Finset.mem_filter] at hxT
      exact fun h => hxT ⟨hx, h⟩)
  have hTsub : T ⊆ Finset.Ico 1 m := Finset.filter_subset _ _
  have hP'T : P'.card + T.card = m - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hTsub
    simp only [Nat.card_Ico] at h1
    exact h1
  have hm_le_eT : m ≤ e + T.card := by omega
  have hT_ge_e1 : e + 1 ≤ T.card := by omega
  have hT_ge_5 : 5 ≤ T.card := by omega
  have hdec : ∀ x ∈ T, ∃ α β, α ∈ Finset.Ico 1 m ∧ β ∈ Finset.Ico 1 m ∧
      Ap x = Ap α + Ap β ∧ x = (α + β) % m := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_Ico] at hx
    obtain ⟨⟨hx1, hxm⟩, u, v, hu, hv, huS, hvS, hsum⟩ := hx
    obtain ⟨α, β, hα, hβ, h1, h2⟩ := apery_decomp hmpos hmS hApS hApmod hApmin x u v hu hv huS hvS hsum
    exact ⟨α, β, hα, hβ, h1, by rwa [Nat.mod_eq_of_lt hxm] at h2⟩
  -- Step 2: Sort A_lt = {x in [1, m) | Ap x < c} by strictly increasing Ap value
  let A_lt : Finset ℕ := (Finset.Ico 1 m).filter (fun x => Ap x < c)
  let img : Finset ℕ := A_lt.image Ap
  let k : ℕ := img.card
  let emb : Fin k ↪o ℕ := img.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if h : i < k then emb ⟨i, h⟩ else 0
  let r : ℕ → ℕ := fun i => a i % m
  have ha_mem_img : ∀ i, i < k → a i ∈ img := by
    intro i hi
    dsimp only [a]
    rw [dif_pos hi]
    exact Finset.orderEmbOfFin_mem img rfl ⟨i, hi⟩
  have hr_mem_Alt : ∀ i, i < k → r i ∈ A_lt ∧ Ap (r i) = a i := by
    intro i hi
    obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp (ha_mem_img i hi)
    have hum : u < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
    have hru : r i = u := by
      dsimp only [r]
      rw [← hua, hApr u hum]
    rw [hru]
    exact ⟨hu, hua⟩
  have hr_pos : ∀ i, i < k → 1 ≤ r i := fun i hi =>
    (Finset.mem_Ico.mp (Finset.mem_filter.mp (hr_mem_Alt i hi).1).1).1
  have hr_lt : ∀ i, i < k → r i < m := fun i hi =>
    (Finset.mem_Ico.mp (Finset.mem_filter.mp (hr_mem_Alt i hi).1).1).2
  have ha_lt_c : ∀ i, i < k → a i < c := fun i hi => by
    have := (Finset.mem_filter.mp (hr_mem_Alt i hi).1).2
    rwa [(hr_mem_Alt i hi).2] at this
  have hN_pos : ∀ i, i < k → 1 ≤ N (r i) := fun i hi =>
    hN_pos_of_lt (r i) (by rw [(hr_mem_Alt i hi).2]; exact ha_lt_c i hi)
  have ha_strict : ∀ i j, i < j → j < k → a i < a j := by
    intro i j hij hj
    dsimp only [a]
    rw [dif_pos (by omega), dif_pos hj]
    exact emb.strictMono (Fin.lt_def.mpr hij)
  have ha_mono : ∀ i j, i ≤ j → j < k → a i ≤ a j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ha_strict i j hlt hj).le
  have hr_inj : ∀ i j, i < k → j < k → r i = r j → i = j := by
    intro i j hi hj heq
    have haeq : a i = a j := by
      rw [← (hr_mem_Alt i hi).2, ← (hr_mem_Alt j hj).2, heq]
    dsimp only [a] at haeq
    rw [dif_pos hi, dif_pos hj] at haeq
    exact congrArg Fin.val (emb.injective haeq)
  have hN_anti : ∀ i j, i ≤ j → j < k → N (r j) ≤ N (r i) := by
    intro i j hij hj
    apply hN_mono
    rw [(hr_mem_Alt i (by omega)).2, (hr_mem_Alt j hj).2]
    exact ha_mono i j hij hj
  have hAlt_surj : ∀ u ∈ A_lt, ∃ i, i < k ∧ r i = u := by
    intro u hu
    have hmem_img : Ap u ∈ (img : Set ℕ) := Finset.mem_image_of_mem Ap hu
    rw [← Finset.range_orderEmbOfFin img rfl] at hmem_img
    obtain ⟨idx, hidx⟩ := hmem_img
    refine ⟨idx.val, idx.isLt, ?_⟩
    have hai : a idx.val = Ap u := by
      dsimp only [a]
      rw [dif_pos idx.isLt]
      exact hidx
    dsimp only [r]
    rw [hai, hApr u (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2]
  have hT_pairs : ∀ x ∈ T, ∃ i j, i ≤ j ∧ j < k ∧ Ap x = a i + a j ∧
      a i + a j < c + m ∧ x = (r i + r j) % m ∧ (r i + r j) % m ≠ 0 := by
    intro x hx
    obtain ⟨α, β, hα, hβ, hsum, hmod⟩ := hdec x hx
    have hxlt := hAplt x
    have hαgt := hApgt α hα
    have hβgt := hApgt β hβ
    have hαA : α ∈ A_lt := Finset.mem_filter.mpr ⟨hα, by omega⟩
    have hβA : β ∈ A_lt := Finset.mem_filter.mpr ⟨hβ, by omega⟩
    obtain ⟨i, hi, rfl⟩ := hAlt_surj α hαA
    obtain ⟨j, hj, rfl⟩ := hAlt_surj β hβA
    have hx_ne0 : x ≠ 0 := by
      have := (Finset.mem_Ico.mp (hTsub hx)).1
      omega
    rcases le_total i j with hij | hji
    · refine ⟨i, j, hij, hj, ?_, ?_, hmod, by omega⟩
      · rw [hsum, (hr_mem_Alt i hi).2, (hr_mem_Alt j hj).2]
      · rw [← (hr_mem_Alt i hi).2, ← (hr_mem_Alt j hj).2]; omega
    · refine ⟨j, i, hji, hi, ?_, ?_, ?_, ?_⟩
      · rw [hsum, (hr_mem_Alt i hi).2, (hr_mem_Alt j hj).2, add_comm]
      · rw [← (hr_mem_Alt i hi).2, ← (hr_mem_Alt j hj).2]; omega
      · rw [hmod, add_comm]
      · rw [add_comm, ← hmod]; exact hx_ne0
  have hpair_full : ∀ i j, i < k → j < k → a i + a j < c + m →
      L ≤ N (r i) + N (r j) ∧
      ((r i < ρ ∨ r j < ρ) → L + 1 ≤ N (r i) + N (r j)) ∧
      (N (r i) + N (r j) = L → ρ ≤ r i ∧ ρ ≤ r j ∧ q (r i) + q (r j) = L) := by
    intro i j hi hj hsum
    exact pair_sum_N hρ1 hρm hc_eq (hr_pos i hi) (hr_pos j hj)
      (by rw [← (hr_mem_Alt i hi).2]; exact hAp_qr (r i) (hr_lt i hi))
      (by rw [← (hr_mem_Alt j hj).2]; exact hAp_qr (r j) (hr_lt j hj))
      (hlev (r i) (hr_lt i hi)) (hlev (r j) (hr_lt j hj)) hsum
  have hsum3 : ∀ i₀ i₁ i₂, i₀ < k → i₁ < k → i₂ < k →
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ → N 0 + N (r i₀) + N (r i₁) + N (r i₂) ≤ n := by
    intro i₀ i₁ i₂ h0 h1 h2 h01 h02 h12
    have hR : ∀ x ∈ ({0, r i₀, r i₁, r i₂} : Finset ℕ), x < m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmpos
      · exact hr_lt i₀ h0
      · exact hr_lt i₁ h1
      · exact hr_lt i₂ h2
    have hle := hcnt {0, r i₀, r i₁, r i₂} hR
    have h0r0 : (0 : ℕ) ≠ r i₀ := by have := hr_pos i₀ h0; omega
    have h0r1 : (0 : ℕ) ≠ r i₁ := by have := hr_pos i₁ h1; omega
    have h0r2 : (0 : ℕ) ≠ r i₂ := by have := hr_pos i₂ h2; omega
    have hr01 : r i₀ ≠ r i₁ := fun h => h01 (hr_inj _ _ h0 h1 h)
    have hr02 : r i₀ ≠ r i₂ := fun h => h02 (hr_inj _ _ h0 h2 h)
    have hr12 : r i₁ ≠ r i₂ := fun h => h12 (hr_inj _ _ h1 h2 h)
    rw [Finset.sum_insert (by simp [h0r0, h0r1, h0r2]),
      Finset.sum_insert (by simp [hr01, hr02]),
      Finset.sum_insert (by simp [hr12]),
      Finset.sum_singleton] at hle
    omega
  have hsum4 : ∀ i₀ i₁ i₂ i₃, i₀ < k → i₁ < k → i₂ < k → i₃ < k →
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      N 0 + N (r i₀) + N (r i₁) + N (r i₂) + N (r i₃) ≤ n := by
    intro i₀ i₁ i₂ i₃ h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
    have hR : ∀ x ∈ ({0, r i₀, r i₁, r i₂, r i₃} : Finset ℕ), x < m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hmpos
      · exact hr_lt i₀ h0
      · exact hr_lt i₁ h1
      · exact hr_lt i₂ h2
      · exact hr_lt i₃ h3
    have hle := hcnt {0, r i₀, r i₁, r i₂, r i₃} hR
    have h0r0 : (0 : ℕ) ≠ r i₀ := by have := hr_pos i₀ h0; omega
    have h0r1 : (0 : ℕ) ≠ r i₁ := by have := hr_pos i₁ h1; omega
    have h0r2 : (0 : ℕ) ≠ r i₂ := by have := hr_pos i₂ h2; omega
    have h0r3 : (0 : ℕ) ≠ r i₃ := by have := hr_pos i₃ h3; omega
    have hr01 : r i₀ ≠ r i₁ := fun h => h01 (hr_inj _ _ h0 h1 h)
    have hr02 : r i₀ ≠ r i₂ := fun h => h02 (hr_inj _ _ h0 h2 h)
    have hr03 : r i₀ ≠ r i₃ := fun h => h03 (hr_inj _ _ h0 h3 h)
    have hr12 : r i₁ ≠ r i₂ := fun h => h12 (hr_inj _ _ h1 h2 h)
    have hr13 : r i₁ ≠ r i₃ := fun h => h13 (hr_inj _ _ h1 h3 h)
    have hr23 : r i₂ ≠ r i₃ := fun h => h23 (hr_inj _ _ h2 h3 h)
    rw [Finset.sum_insert (by simp [h0r0, h0r1, h0r2, h0r3]),
      Finset.sum_insert (by simp [hr01, hr02, hr03]),
      Finset.sum_insert (by simp [hr12, hr13]),
      Finset.sum_insert (by simp [hr23]),
      Finset.sum_singleton] at hle
    omega
  have hsum5 : ∀ i₀ i₁ i₂ i₃ i₄, i₀ < k → i₁ < k → i₂ < k → i₃ < k → i₄ < k →
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₀ ≠ i₄ →
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
      N 0 + N (r i₀) + N (r i₁) + N (r i₂) + N (r i₃) + N (r i₄) ≤ n := by
    intro i₀ i₁ i₂ i₃ i₄ h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have hR : ∀ x ∈ ({0, r i₀, r i₁, r i₂, r i₃, r i₄} : Finset ℕ), x < m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmpos
      · exact hr_lt i₀ h0
      · exact hr_lt i₁ h1
      · exact hr_lt i₂ h2
      · exact hr_lt i₃ h3
      · exact hr_lt i₄ h4
    have hle := hcnt {0, r i₀, r i₁, r i₂, r i₃, r i₄} hR
    have h0r0 : (0 : ℕ) ≠ r i₀ := by have := hr_pos i₀ h0; omega
    have h0r1 : (0 : ℕ) ≠ r i₁ := by have := hr_pos i₁ h1; omega
    have h0r2 : (0 : ℕ) ≠ r i₂ := by have := hr_pos i₂ h2; omega
    have h0r3 : (0 : ℕ) ≠ r i₃ := by have := hr_pos i₃ h3; omega
    have h0r4 : (0 : ℕ) ≠ r i₄ := by have := hr_pos i₄ h4; omega
    have hr01 : r i₀ ≠ r i₁ := fun h => h01 (hr_inj _ _ h0 h1 h)
    have hr02 : r i₀ ≠ r i₂ := fun h => h02 (hr_inj _ _ h0 h2 h)
    have hr03 : r i₀ ≠ r i₃ := fun h => h03 (hr_inj _ _ h0 h3 h)
    have hr04 : r i₀ ≠ r i₄ := fun h => h04 (hr_inj _ _ h0 h4 h)
    have hr12 : r i₁ ≠ r i₂ := fun h => h12 (hr_inj _ _ h1 h2 h)
    have hr13 : r i₁ ≠ r i₃ := fun h => h13 (hr_inj _ _ h1 h3 h)
    have hr14 : r i₁ ≠ r i₄ := fun h => h14 (hr_inj _ _ h1 h4 h)
    have hr23 : r i₂ ≠ r i₃ := fun h => h23 (hr_inj _ _ h2 h3 h)
    have hr24 : r i₂ ≠ r i₄ := fun h => h24 (hr_inj _ _ h2 h4 h)
    have hr34 : r i₃ ≠ r i₄ := fun h => h34 (hr_inj _ _ h3 h4 h)
    rw [Finset.sum_insert (by simp [h0r0, h0r1, h0r2, h0r3, h0r4]),
      Finset.sum_insert (by simp [hr01, hr02, hr03, hr04]),
      Finset.sum_insert (by simp [hr12, hr13, hr14]),
      Finset.sum_insert (by simp [hr23, hr24]),
      Finset.sum_insert (by simp [hr34]),
      Finset.sum_singleton] at hle
    omega
  have hsum6 : 6 ≤ k → ∀ i₀ i₁ i₂ i₃ i₄ i₅,
      i₀ < k → i₁ < k → i₂ < k → i₃ < k → i₄ < k → i₅ < k →
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₀ ≠ i₄ → i₀ ≠ i₅ →
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₁ ≠ i₅ →
      i₂ ≠ i₃ → i₂ ≠ i₄ → i₂ ≠ i₅ → i₃ ≠ i₄ → i₃ ≠ i₅ → i₄ ≠ i₅ →
      N 0 + N (r i₀) + N (r i₁) + N (r i₂) + N (r i₃) + N (r i₄) + N (r i₅) ≤ n := by
    intro _ i₀ i₁ i₂ i₃ i₄ i₅ h0 h1 h2 h3 h4 h5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    have hR : ∀ x ∈ ({0, r i₀, r i₁, r i₂, r i₃, r i₄, r i₅} : Finset ℕ), x < m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmpos
      · exact hr_lt i₀ h0
      · exact hr_lt i₁ h1
      · exact hr_lt i₂ h2
      · exact hr_lt i₃ h3
      · exact hr_lt i₄ h4
      · exact hr_lt i₅ h5
    have hle := hcnt {0, r i₀, r i₁, r i₂, r i₃, r i₄, r i₅} hR
    have h0r0 : (0 : ℕ) ≠ r i₀ := by have := hr_pos i₀ h0; omega
    have h0r1 : (0 : ℕ) ≠ r i₁ := by have := hr_pos i₁ h1; omega
    have h0r2 : (0 : ℕ) ≠ r i₂ := by have := hr_pos i₂ h2; omega
    have h0r3 : (0 : ℕ) ≠ r i₃ := by have := hr_pos i₃ h3; omega
    have h0r4 : (0 : ℕ) ≠ r i₄ := by have := hr_pos i₄ h4; omega
    have h0r5 : (0 : ℕ) ≠ r i₅ := by have := hr_pos i₅ h5; omega
    have hr01 : r i₀ ≠ r i₁ := fun h => h01 (hr_inj _ _ h0 h1 h)
    have hr02 : r i₀ ≠ r i₂ := fun h => h02 (hr_inj _ _ h0 h2 h)
    have hr03 : r i₀ ≠ r i₃ := fun h => h03 (hr_inj _ _ h0 h3 h)
    have hr04 : r i₀ ≠ r i₄ := fun h => h04 (hr_inj _ _ h0 h4 h)
    have hr05 : r i₀ ≠ r i₅ := fun h => h05 (hr_inj _ _ h0 h5 h)
    have hr12 : r i₁ ≠ r i₂ := fun h => h12 (hr_inj _ _ h1 h2 h)
    have hr13 : r i₁ ≠ r i₃ := fun h => h13 (hr_inj _ _ h1 h3 h)
    have hr14 : r i₁ ≠ r i₄ := fun h => h14 (hr_inj _ _ h1 h4 h)
    have hr15 : r i₁ ≠ r i₅ := fun h => h15 (hr_inj _ _ h1 h5 h)
    have hr23 : r i₂ ≠ r i₃ := fun h => h23 (hr_inj _ _ h2 h3 h)
    have hr24 : r i₂ ≠ r i₄ := fun h => h24 (hr_inj _ _ h2 h4 h)
    have hr25 : r i₂ ≠ r i₅ := fun h => h25 (hr_inj _ _ h2 h5 h)
    have hr34 : r i₃ ≠ r i₄ := fun h => h34 (hr_inj _ _ h3 h4 h)
    have hr35 : r i₃ ≠ r i₅ := fun h => h35 (hr_inj _ _ h3 h5 h)
    have hr45 : r i₄ ≠ r i₅ := fun h => h45 (hr_inj _ _ h4 h5 h)
    rw [Finset.sum_insert (by simp [h0r0, h0r1, h0r2, h0r3, h0r4, h0r5]),
      Finset.sum_insert (by simp [hr01, hr02, hr03, hr04, hr05]),
      Finset.sum_insert (by simp [hr12, hr13, hr14, hr15]),
      Finset.sum_insert (by simp [hr23, hr24, hr25]),
      Finset.sum_insert (by simp [hr34, hr35]),
      Finset.sum_insert (by simp [hr45]),
      Finset.sum_singleton] at hle
    omega
  have hT_le_set : ∀ (d : ℕ) (F : Finset (Fin d × Fin d)),
      (∀ x ∈ T, ∃ p ∈ F, x = (r p.1.val + r p.2.val) % m) → T.card ≤ F.card := by
    intro d F hcov
    have hsub : T ⊆ F.image (fun p => (r p.1.val + r p.2.val) % m) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := hcov x hx
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Prove 3 <= k
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    have hle : T.card ≤ 3 := by
      rw [← card_FP2]
      apply hT_le_set 2 FP2
      intro x hx
      obtain ⟨i, j, hij, hj, _, _, hmod, _⟩ := hT_pairs x hx
      refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_, hmod⟩
      simp only [FP2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.le_def.mpr hij
    omega
  -- Dispatch into the 4 main branches
  by_cases hB1 : 5 ≤ k ∧ a 0 + a 4 < c + m
  · obtain ⟨hk5, h04⟩ := hB1
    by_cases hB2 : a 1 + a 3 < c + m
    · by_cases hB3 : 2 * a 2 < c + m
      · -- Branch 1
        have hP04 := (hpair_full 0 4 (by omega) (by omega) h04).1
        have hP13 := (hpair_full 1 3 (by omega) (by omega) hB2).1
        have hP22 := (hpair_full 2 2 (by omega) (by omega) (by omega)).1
        have h5 := hsum5 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        exact win_of_three_L_add_three hc_eq hρm hm3e (by omega)
      · -- Branch 4
        have hTcard : m ≤ e + 9 ∨ 6 ≤ k := by
          by_cases hk6 : 6 ≤ k
          · exact Or.inr hk6
          · left
            have hk5eq : k = 5 := by omega
            have hle : T.card ≤ 9 := by
              rw [← card_FP5No22]
              apply hT_le_set 5 FP5No22
              intro x hx
              obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
              refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_, hmod⟩
              simp only [FP5No22, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨Fin.le_def.mpr hij, ?_⟩
              intro hi2
              have h1 := ha_mono 2 i hi2 (by omega)
              have h2 := ha_mono 2 j (by omega) hj
              omega
            omega
        exact win_two_pairs_five hρ1 hρm hc_eq hL3 he4 h2e hm3e hTcard
          (fun i j hi hj h => ⟨(hpair_full i j hi hj h).1, (hpair_full i j hi hj h).2.1⟩)
          hr_lt hr_inj hN_pos hN0 hsum5 hsum6
          0 4 1 3 2 (by omega) (by omega) (by omega) (by omega) (by omega) hk5
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h04 hB2
    · by_cases h12 : a 1 + a 2 < c + m
      · -- Subcase 3A
        have hTcard : m ≤ e + 9 ∨ 6 ≤ k := by
          by_cases hk6 : 6 ≤ k
          · exact Or.inr hk6
          · left
            have hk5eq : k = 5 := by omega
            have hle : T.card ≤ 8 := by
              rw [← card_FP5No13]
              apply hT_le_set 5 FP5No13
              intro x hx
              obtain ⟨i, j, hij, hj, _, hlt, hmod, _⟩ := hT_pairs x hx
              refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_, hmod⟩
              simp only [FP5No13, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨Fin.le_def.mpr hij, ?_⟩
              rintro ⟨hi1, hj3⟩
              have h1 := ha_mono 1 i hi1 (by omega)
              have h2 := ha_mono 3 j hj3 hj
              omega
            omega
        exact win_two_pairs_five hρ1 hρm hc_eq hL3 he4 h2e hm3e hTcard
          (fun i j hi hj h => ⟨(hpair_full i j hi hj h).1, (hpair_full i j hi hj h).2.1⟩)
          hr_lt hr_inj hN_pos hN0 hsum5 hsum6
          0 4 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) hk5
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h04 h12
      · -- Subcase 3B
        exact branch_3B hmpos hmS hρm hc_eq hL3 he4 h2e hk5
          hApS hApmod hApmin hAp0 hAplt hApgt hApr hN0 hN_pos_of_lt hcnt
          (fun x => by simp [T]) (fun x => by simp [P']) (fun x => by simp [A_lt])
          hP'_card hTsub hm_le_eT hT_ge_e1
          hr_mem_Alt hr_pos hr_lt ha_strict ha_mono hr_inj hAlt_surj hT_pairs
          (fun i j hi hj h => (hpair_full i j hi hj h).1) (by omega)
  · -- Branch 2
    by_cases h2A : k = 3 ∨ (4 ≤ k ∧ c + m ≤ a 0 + a 3)
    · exact branch_2A hρm hc_eq hL3 he4 h2e hm3e hk3 hm_le_eT hN0
        hAp_qr (fun i hi => (hr_mem_Alt i hi).2) hr_lt ha_strict ha_mono hr_inj hN_anti
        hT_pairs hpair_full
        (hsum3 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        hT_le_set (fun i j hij hj hlt => by
          rcases h2A with hk3eq | ⟨hk4, h03⟩
          · omega
          · by_contra hge
            have h1 := ha_mono 0 i (Nat.zero_le i) (by omega)
            have h2 := ha_mono 3 j (by omega) hj
            omega)
    · push Not at h2A hB1
      have hk4 : 4 ≤ k := by omega
      have h03lt : a 0 + a 3 < c + m := h2A.2 hk4
      exact branch_2B hρ1 hρm hc_eq hL3 he4 h2e hm3e hk4 hTsub hm_le_eT hN0
        hApr hAp_qr hlev (fun i hi => (hr_mem_Alt i hi).2) hr_pos hr_lt
        ha_strict ha_mono hr_inj hN_pos hT_pairs hpair_full
        (hsum4 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        hsum5 hsum6 hT_le_set h03lt (fun i j hij hj hlt => by
          by_contra hge
          have hk5 : 5 ≤ k := by omega
          have h04ge : c + m ≤ a 0 + a 4 := hB1 hk5
          have h1 := ha_mono 0 i (Nat.zero_le i) (by omega)
          have h2 := ha_mono 4 j (by omega) hj
          omega)
