import OMAReductions.R_Erdos402_erdos_402_R3_H2_R1
import Mathlib

-- Step Erdos402.erdos_402.R3.H2.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R3.H2.R1
-- Credit: @zepedroc

/-!
# The large-prime theorem in scale-invariant form

Let `n = |A| ≤ 2 * p` and suppose that no pair satisfies `n * gcd(a, b) ≤ a`, while the
valuation at `p` is not constant on `A`.

1. If `v_p(w) < v_p(u)` then `p * gcd(u, w)` divides `u`, and `u < n * gcd(u, w) ≤ 2 * p * gcd(u, w)`
   leaves only `u = p * gcd(u, w)`. Hence valuations differ by at most one: `A` splits into a
   low layer `Lo` and a high layer `Hi`, both nonempty, and `p < n`.
2. For `u ∈ Hi` and `w ∈ Lo`: `u / p = gcd(u, w)` divides `w`, and `w < n * (u / p)`.
3. Let `L` be the lcm of the numbers `u / p`. The numbers `w / L` are `|Lo|` distinct positive
   integers and the numbers `L / (u / p)` are `|Hi|` distinct positive integers, so some pair has
   `w ≥ |Lo| * |Hi| * (u / p)`. Therefore `|Lo| * |Hi| < |Lo| + |Hi|`: one layer is a singleton.
4. If `Hi = {x}`, the `n - 1` numbers `w / (x / p)` are distinct in `[1, n - 1]`, so one of them
   is `p`, that is `w = x`: impossible, the layers are disjoint. The case `Lo = {y}` is the same
   with the numbers `y / (u / p)`.

The argument is written for this file; the statement is the classical large-prime step that
the reductions Erdos402.erdos_402.R1 and Erdos402.erdos_402.R2 attribute to Boyle (1978).
-/

namespace OMA.E402LargePrime

/-- If `v_q(b) + k ≤ v_q(a)` then `q ^ k * gcd(a, b)` divides `a`. -/
theorem pow_mul_gcd_dvd {q a b k : ℕ} (hq : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.factorization q + k ≤ a.factorization q) : q ^ k * a.gcd b ∣ a := by
  have hg : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hq0 : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hq0 hg) ha]
  intro r
  rw [Nat.factorization_mul hq0 hg, Nat.factorization_gcd ha hb, hq.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply, Finsupp.single_apply]
  by_cases hr : q = r
  · subst hr
    rw [if_pos rfl]
    have := inf_le_right (a := a.factorization q) (b := b.factorization q)
    omega
  · rw [if_neg hr, zero_add]
    exact inf_le_left

/-- A nonempty finite set of positive integers has an element at least its cardinality. -/
theorem exists_card_le {S : Finset ℕ} (h0 : 0 ∉ S) (hS : S.Nonempty) : ∃ s ∈ S, S.card ≤ s := by
  by_contra hno
  have hsub : S ⊆ Finset.Ico 1 S.card := by
    intro s hs
    refine Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h => h0 (h ▸ hs)), ?_⟩
    by_contra hge
    exact hno ⟨s, hs, not_lt.mp hge⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hle
  have hpos := Finset.card_pos.mpr hS
  omega

/-- An injective map from `n - 1` points into `[1, n - 1]` takes every value. -/
theorem exists_preimage {S : Finset ℕ} {f : ℕ → ℕ} {n : ℕ} (hinj : Set.InjOn f ↑S)
    (hmaps : ∀ s ∈ S, 1 ≤ f s ∧ f s < n) (hcard : n ≤ S.card + 1) {p : ℕ} (hp1 : 1 ≤ p)
    (hpn : p < n) : ∃ s ∈ S, f s = p := by
  have hsub : S.image f ⊆ Finset.Ico 1 n := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_Ico.mpr (hmaps s hs)
  have hc : (Finset.Ico 1 n).card ≤ (S.image f).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  have hmem : p ∈ S.image f := by
    rw [heq]
    exact Finset.mem_Ico.mpr ⟨hp1, hpn⟩
  obtain ⟨s, hs, hsp⟩ := Finset.mem_image.mp hmem
  exact ⟨s, hs, hsp⟩

/-- Two divisors of `L` with the same cofactor are equal. -/
theorem eq_of_div_eq {L a b : ℕ} (hL : 0 < L) (ha : a ∣ L) (hb : b ∣ L) (h : L / a = L / b) :
    a = b := by
  have h1 := Nat.mul_div_cancel' ha
  have h2 := Nat.mul_div_cancel' hb
  rw [← h] at h2
  have ht : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL ha) (Nat.pos_of_dvd_of_pos ha hL)
  exact Nat.eq_of_mul_eq_mul_right ht (h1.trans h2.symm)

/-- Two multiples of `d` with the same quotient are equal. -/
theorem eq_of_div_eq' {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) (h : a / d = b / d) : a = b := by
  have h1 := Nat.mul_div_cancel' ha
  have h2 := Nat.mul_div_cancel' hb
  rw [← h] at h2
  exact h1.symm.trans h2

/-- The contradiction: no set without Graham's bound has a non-constant valuation at a prime
`p` with `|A| ≤ 2 * p`. -/
theorem no_counterexample (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime)
    (hn : A.card ≤ 2 * p) (hno : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : y.factorization p < x.factorization p) :
    False := by
  have hne : ∀ a ∈ A, a ≠ 0 := fun a ha h => h0 (h ▸ ha)
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_ne_zero (hne a ha)
  -- Step 1: a pair with different valuations has `u = p * gcd(u, w)`.
  have key : ∀ u ∈ A, ∀ w ∈ A, w.factorization p < u.factorization p →
      u = p * u.gcd w := by
    intro u hu w hw hlt
    have hd : p ^ 1 * u.gcd w ∣ u := pow_mul_gcd_dvd hp (hne u hu) (hne w hw) (by omega)
    rw [pow_one] at hd
    obtain ⟨m, hm⟩ := hd
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hne u hu (by rw [hm, mul_zero])
    have hm1 : m = 1 := by
      by_contra hne1
      have hm2 : 2 ≤ m := by omega
      have hbig : A.card * u.gcd w ≤ u :=
        calc A.card * u.gcd w ≤ 2 * p * u.gcd w := Nat.mul_le_mul_right _ hn
          _ = p * u.gcd w * 2 := by ring
          _ ≤ p * u.gcd w * m := Nat.mul_le_mul_left _ hm2
          _ = u := hm.symm
      exact absurd hbig (not_le.mpr (hno u hu w hw))
    rw [hm1, mul_one] at hm
    exact hm
  have keyv : ∀ u ∈ A, ∀ w ∈ A, w.factorization p < u.factorization p →
      u.factorization p = w.factorization p + 1 := by
    intro u hu w hw hlt
    have hk := key u hu w hw hlt
    have hg0 : u.gcd w ≠ 0 := Nat.gcd_ne_zero_left (hne u hu)
    have h1 := congrArg (fun t : ℕ => t.factorization p) hk
    simp only [Nat.factorization_mul hp.ne_zero hg0, Nat.factorization_gcd (hne u hu) (hne w hw),
      Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply, hp.factorization_self] at h1
    have hmin : u.factorization p ⊓ w.factorization p = w.factorization p :=
      inf_eq_right.mpr hlt.le
    omega
  -- `p < n`.
  have hpn : p < A.card := by
    have hk := key x hx y hy hxy
    by_contra hge
    have hle := Nat.mul_le_mul_right (x.gcd y) (not_lt.mp hge)
    exact lt_irrefl x (calc x < A.card * x.gcd y := hno x hx y hy
      _ ≤ p * x.gcd y := hle
      _ = x := hk.symm)
  -- The two layers.
  have hvx : x.factorization p = y.factorization p + 1 := keyv x hx y hy hxy
  have hdich : ∀ z ∈ A, z.factorization p = y.factorization p ∨
      z.factorization p = y.factorization p + 1 := by
    intro z hz
    rcases lt_trichotomy (z.factorization p) (y.factorization p) with h | h | h
    · have h1 := keyv y hy z hz h
      have h2 := keyv x hx z hz (by omega)
      omega
    · exact Or.inl h
    · exact Or.inr (keyv z hz y hy h)
  obtain ⟨Lo, hLo⟩ : ∃ Lo : Finset ℕ,
      Lo = A.filter (fun z => z.factorization p = y.factorization p) := ⟨_, rfl⟩
  obtain ⟨Hi, hHi⟩ : ∃ Hi : Finset ℕ,
      Hi = A.filter (fun z => z.factorization p = y.factorization p + 1) := ⟨_, rfl⟩
  have memLo : ∀ z, z ∈ Lo ↔ z ∈ A ∧ z.factorization p = y.factorization p := by
    intro z
    rw [hLo, Finset.mem_filter]
  have memHi : ∀ z, z ∈ Hi ↔ z ∈ A ∧ z.factorization p = y.factorization p + 1 := by
    intro z
    rw [hHi, Finset.mem_filter]
  have hyLo : y ∈ Lo := (memLo y).mpr ⟨hy, rfl⟩
  have hxHi : x ∈ Hi := (memHi x).mpr ⟨hx, hvx⟩
  have hcardA : A.card = Lo.card + Hi.card := by
    have hdisj : Disjoint Lo Hi := by
      rw [Finset.disjoint_left]
      intro z hzl hzh
      have h1 := ((memLo z).mp hzl).2
      have h2 := ((memHi z).mp hzh).2
      omega
    have hunion : A = Lo ∪ Hi := by
      ext z
      rw [Finset.mem_union, memLo, memHi]
      constructor
      · intro hz
        rcases hdich z hz with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Step 2: divisibility between the layers.
  have hud : ∀ u ∈ Hi, ∀ w ∈ Lo, u = p * (u / p) ∧ u / p ∣ w ∧ w < A.card * (u / p) := by
    intro u hu w hw
    obtain ⟨huA, huv⟩ := (memHi u).mp hu
    obtain ⟨hwA, hwv⟩ := (memLo w).mp hw
    have hk := key u huA w hwA (by omega)
    have hup : u / p = u.gcd w := Nat.div_eq_of_eq_mul_right hp.pos hk
    refine ⟨?_, ?_, ?_⟩
    · rw [hup]
      exact hk
    · rw [hup]
      exact Nat.gcd_dvd_right u w
    · have hlt := hno w hwA u huA
      rw [Nat.gcd_comm, ← hup] at hlt
      exact hlt
  have hHimul : ∀ u ∈ Hi, u = p * (u / p) := fun u hu => (hud u hu y hyLo).1
  have hHipos : ∀ u ∈ Hi, 0 < u / p := by
    intro u hu
    have hu0 := hpos u ((memHi u).mp hu).1
    have hmul := hHimul u hu
    by_contra hz
    have hz0 : u / p = 0 := Nat.eq_zero_of_not_pos hz
    rw [hz0, mul_zero] at hmul
    omega
  -- Step 3: one of the layers is a singleton.
  have hsingle : Lo.card = 1 ∨ Hi.card = 1 := by
    obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = Hi.lcm (fun u => u / p) := ⟨_, rfl⟩
    have hLdvd : ∀ w ∈ Lo, L ∣ w := by
      intro w hw
      rw [hLdef]
      exact Finset.lcm_dvd (fun u hu => (hud u hu w hw).2.1)
    have hdvdL : ∀ u ∈ Hi, u / p ∣ L := by
      intro u hu
      rw [hLdef]
      exact Finset.dvd_lcm (f := fun u => u / p) hu
    have hLpos : 0 < L := Nat.pos_of_dvd_of_pos (hLdvd y hyLo) (hpos y hy)
    -- the multiples
    have h0S : 0 ∉ Lo.image (fun w => w / L) := by
      intro hz
      obtain ⟨w, hw, hw0⟩ := Finset.mem_image.mp hz
      have hwpos := hpos w ((memLo w).mp hw).1
      have := Nat.div_pos (Nat.le_of_dvd hwpos (hLdvd w hw)) hLpos
      omega
    have hcS : (Lo.image (fun w => w / L)).card = Lo.card := by
      apply Finset.card_image_of_injOn
      intro w1 hw1 w2 hw2 h
      exact eq_of_div_eq' (hLdvd w1 hw1) (hLdvd w2 hw2) h
    obtain ⟨c, hc, hcle⟩ := exists_card_le h0S (Finset.Nonempty.image ⟨y, hyLo⟩ _)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    rw [hcS] at hcle
    have hw1 : Lo.card * L ≤ w := (Nat.le_div_iff_mul_le hLpos).mp hcle
    -- the divisors
    have h0T : 0 ∉ Hi.image (fun u => L / (u / p)) := by
      intro hz
      obtain ⟨u, hu, hu0⟩ := Finset.mem_image.mp hz
      have := Nat.div_pos (Nat.le_of_dvd hLpos (hdvdL u hu)) (hHipos u hu)
      omega
    have hcT : (Hi.image (fun u => L / (u / p))).card = Hi.card := by
      apply Finset.card_image_of_injOn
      intro u1 hu1 u2 hu2 h
      have hq := eq_of_div_eq hLpos (hdvdL u1 hu1) (hdvdL u2 hu2) h
      rw [hHimul u1 hu1, hHimul u2 hu2, hq]
    obtain ⟨t, ht, htle⟩ := exists_card_le h0T (Finset.Nonempty.image ⟨x, hxHi⟩ _)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [hcT] at htle
    have hu1 : Hi.card * (u / p) ≤ L := (Nat.le_div_iff_mul_le (hHipos u hu)).mp htle
    -- comparison
    have hlt := (hud u hu w hw).2.2
    have hprod : Lo.card * Hi.card < Lo.card + Hi.card := by
      by_contra hge
      have hge' : A.card ≤ Lo.card * Hi.card := by
        rw [hcardA]
        exact not_lt.mp hge
      have hchain : A.card * (u / p) ≤ w :=
        calc A.card * (u / p) ≤ Lo.card * Hi.card * (u / p) := Nat.mul_le_mul_right _ hge'
          _ = Lo.card * (Hi.card * (u / p)) := by ring
          _ ≤ Lo.card * L := Nat.mul_le_mul_left _ hu1
          _ ≤ w := hw1
      omega
    have hLo1 : 1 ≤ Lo.card := Finset.card_pos.mpr ⟨y, hyLo⟩
    have hHi1 : 1 ≤ Hi.card := Finset.card_pos.mpr ⟨x, hxHi⟩
    by_contra hboth
    have hLo2 : 2 ≤ Lo.card := by omega
    have hHi2 : 2 ≤ Hi.card := by omega
    have e1 := Nat.mul_le_mul_left Lo.card hHi2
    have e2 := Nat.mul_le_mul_right Hi.card hLo2
    omega
  -- Step 4: a singleton layer is impossible.
  rcases hsingle with hLo1 | hHi1
  · -- `Lo = {y}`: the numbers `y / (u / p)` fill `[1, n - 1]`.
    have hLoy : ∀ w ∈ Lo, w = y := by
      intro w hw
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hLo1
      rw [hc, Finset.mem_singleton] at hw hyLo
      rw [hw, hyLo]
    have hinj : Set.InjOn (fun u => y / (u / p)) ↑Hi := by
      intro u1 hu1 u2 hu2 h
      have hq := eq_of_div_eq (hpos y hy) (hud u1 hu1 y hyLo).2.1 (hud u2 hu2 y hyLo).2.1 h
      rw [hHimul u1 hu1, hHimul u2 hu2, hq]
    have hmaps : ∀ u ∈ Hi, 1 ≤ y / (u / p) ∧ y / (u / p) < A.card := by
      intro u hu
      obtain ⟨-, hdv, hlt⟩ := hud u hu y hyLo
      exact ⟨Nat.div_pos (Nat.le_of_dvd (hpos y hy) hdv) (hHipos u hu),
        (Nat.div_lt_iff_lt_mul (hHipos u hu)).mpr hlt⟩
    obtain ⟨u, hu, hup⟩ := exists_preimage hinj hmaps (by omega) hp.one_lt.le hpn
    have hdv := (hud u hu y hyLo).2.1
    have hyu : y = u := by
      have h1 := Nat.div_mul_cancel hdv
      rw [hup] at h1
      rw [hHimul u hu]
      exact h1.symm
    have h1 := ((memHi u).mp hu).2
    rw [← hyu] at h1
    omega
  · -- `Hi = {x}`: the numbers `w / (x / p)` fill `[1, n - 1]`.
    have hinj : Set.InjOn (fun w => w / (x / p)) ↑Lo := by
      intro w1 hw1 w2 hw2 h
      exact eq_of_div_eq' (hud x hxHi w1 hw1).2.1 (hud x hxHi w2 hw2).2.1 h
    have hmaps : ∀ w ∈ Lo, 1 ≤ w / (x / p) ∧ w / (x / p) < A.card := by
      intro w hw
      obtain ⟨-, hdv, hlt⟩ := hud x hxHi w hw
      exact ⟨Nat.div_pos (Nat.le_of_dvd (hpos w ((memLo w).mp hw).1) hdv) (hHipos x hxHi),
        (Nat.div_lt_iff_lt_mul (hHipos x hxHi)).mpr hlt⟩
    obtain ⟨w, hw, hwp⟩ := exists_preimage hinj hmaps (by omega) hp.one_lt.le hpn
    have hdv := (hud x hxHi w hw).2.1
    have hwx : w = x := by
      have h1 := Nat.div_mul_cancel hdv
      rw [hwp] at h1
      rw [hHimul x hxHi]
      exact h1.symm
    have h1 := ((memLo w).mp hw).2
    rw [hwx] at h1
    omega

end OMA.E402LargePrime

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3_H2_R1.H1 := by
  intro A p h0 hp hn hex
  by_contra hno'
  have hno : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b := by
    intro a ha b hb
    by_contra h
    exact hno' ⟨a, ha, b, hb, not_lt.mp h⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · exact OMA.E402LargePrime.no_counterexample A p h0 hp hn hno hy hx hlt
  · exact OMA.E402LargePrime.no_counterexample A p h0 hp hn hno hx hy hlt
