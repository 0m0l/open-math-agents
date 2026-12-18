import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

/-!
Fröberg–Gottlieb–Häggkvist Theorem (1987, Theorem 20): Wilf's inequality `c(S) ≤ e(S) * n(S)`
for numerical semigroups of embedding dimension at most 3, via maximal gaps (peaks) and outer/inner
corners of the planar Apéry diagram.

Reused from the incumbent proof: the atom set and atom induction, the peak count
`c ≤ (#peaks + 1) * n` (gap g = peak - s), the corner/notch staircase bound (at most two corners,
notches unique), the `standard` exponent predicate and its downward closure and notch uniqueness,
the coefficient-zero lemma, the finiteness/nonemptiness of atoms, and the whole e = 3 case.
New here: the maximal shift in the peak count is taken with `Nat.findGreatest`; e = 1 is done by
showing there are no peaks (all elements are multiples of the atom); e = 2 shows any two peaks
satisfy x ≤ y and uses the single peak `sInf` (no case split on peak existence); the two
non-corner checks of e = 3 share one helper; minor term-mode tightening.
-/

open AddSubmonoid WilfNumericalSemigroupConjecture

def Atm (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

lemma aind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ Atm S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0; · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

def Pk (S : AddSubmonoid ℕ) (f : ℕ) : Prop := f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

lemma cpk {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, Pk S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bd (x : ℕ) (hx : x ∉ S) : x < S.conductor := lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    let Q s := s ∈ S ∧ g + s ∉ S
    let m := Nat.findGreatest Q S.conductor
    have hm : m ∈ S ∧ g + m ∉ S := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) ⟨S.zero_mem, by simpa using (Finset.mem_filter.1 hg).2⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ ⟨hm.2, fun s hs hpos => by_contra fun hbad =>
      Nat.findGreatest_is_greatest (by omega : m < m + s) (by have := bd _ hbad; omega)
        ⟨S.add_mem hm.1 hs, by rwa [← Nat.add_assoc]⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bd _ hm.2; omega), hm.1⟩⟩, by simp⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

def Cor (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)
def Nch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

lemma cbd (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, Nch D i j → Nch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, Cor D i j → (i, j) ∈ T := by
  classical
  have height {i j l} (h : Cor D i j) (h' : Cor D i l) : j = l :=
    le_antisymm (not_lt.1 fun hlt => h'.2.2 (down le_rfl hlt h.1)) (not_lt.1 fun hlt => h.2.2 (down le_rfl hlt h'.1))
  have step {i j k l} (h : Cor D i j) (h' : Cor D k l) (hlt : i < k) : ∃ u, Nch D i u := by
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ down hlt (Nat.zero_le _) h'.1)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨u, by simpa [hu] using hf, down le_rfl (by omega) h.1, of_not_not (Nat.find_min hex (by omega))⟩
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

def Std (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

lemma sdn {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : Std a b c k l) : Std a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

lemma nun {a b c i j k l : ℕ}
    (h : Nch (Std a b c) i j) (h' : Nch (Std a b c) k l) : i = k := by
  classical
  have nmult {x y : ℕ} (hn : Nch (Std a b c) x y) : ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.1 hn.1
    cases u with
    | succ u => exact (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at he ⊢; omega, by omega⟩).elim
    | zero => cases v with
      | zero => exact ⟨t, by simpa using he⟩
      | succ v => exact (hn.2.2 ⟨t, 0, v, by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢; omega, by omega⟩).elim
  have noright {x y z w : ℕ} (hx : Nch (Std a b c) x y) (hz : Nch (Std a b c) z w)
      (hxz : x < z) : False := by
    have hwy : w < y := by
      by_contra! hle; exact hx.1 (sdn (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := nmult hx; obtain ⟨s, hs⟩ := nmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le; obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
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
      exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega, Or.inl (by omega)⟩
  exact le_antisymm (not_lt.1 (noright h' h)) (not_lt.1 (noright h h'))

lemma mulm {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa using S.nsmul_mem ha k

lemma gcz {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [Nat.succ_mul] at he; exact (hf ((show f = k * a + z by omega) ▸ S.add_mem (mulm ha k) hz)).elim

theorem OMA.solution : type_of% @WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three := by
  classical
  intro S hS he
  change (Atm S).ncard ≤ 3 at he
  change _ ≤ (Atm S).ncard * _
  have hfin : (Atm S).Finite := (Set.finite_Iio (2 * S.conductor + 2)).subset fun x hx => Set.mem_Iio.2 <| not_le.1 fun h =>
    hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  have nz : (Atm S).ncard ≠ 0 := fun h => by
    have hn := (Set.ncard_eq_zero hfin).1 h
    have : S.conductor + 1 = 0 := aind (P := (· = 0)) rfl (fun _ hx => by simp [hn] at hx) (by intros; omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (Atm S).ncard = 1 ∨ (Atm S).ncard = 2 ∨ (Atm S).ncard = 3 by omega) with h | h | h <;> rw [h]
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
      obtain ⟨i, hi⟩ := rep x hx; obtain ⟨j, hj⟩ := rep y hy
      by_contra hlt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
        (not_lt.1 fun h => hlt (by have := Nat.mul_le_mul_right b h.le; omega) : j ≤ i)
      rw [Nat.add_mul] at hi
      exact hx.1 ((show x = y + d * b by omega) ▸ hy.2 _ (mulm hb.2.1 d) (by omega))
    simpa using cpk hS {sInf {x | Pk S x}} fun g hg =>
      Finset.mem_singleton.2 (le_antisymm (hle hg (Nat.sInf_mem (s := {x | Pk S x}) ⟨g, hg⟩)) (Nat.sInf_le hg))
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
        obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha.2.1 ha.1); rw [Nat.add_assoc] at he
        exact ⟨i, j, by simpa [gcz hf.1 ha.2.1 (S.add_mem (mulm hb.2.1 i) (mulm hc.2.1 j)) he] using he⟩
      obtain ⟨j, he⟩ := Nat.find_spec hex
      set i := Nat.find hex
      have K x (hx : x ∈ Atm S) p q (h : p * b + q * c = f + a + x) : ¬ Std a b c p q := fun h1 => by
        obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hx.2.1 hx.1)
        exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩
      have hcor : Cor (Std a b c) i j := ⟨
        fun ⟨t, u, v, eqn, ht⟩ => by
          rw [Nat.add_assoc] at eqn
          have hz := gcz hf.1 ha.2.1 (S.add_mem (mulm hb.2.1 u) (mulm hc.2.1 v)) (he.trans eqn)
          have := Nat.find_min' hex ⟨v, by simpa [hz] using he.trans eqn⟩; omega,
        K b hb _ _ (by simp only [Nat.succ_mul]; omega), K c hc _ _ (by simp only [Nat.succ_mul]; omega)⟩
      exact Finset.mem_image.2 ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    exact hpk.trans (Nat.mul_le_mul_right _ (by have := Finset.card_image_le (s := T) (f := val); omega))
