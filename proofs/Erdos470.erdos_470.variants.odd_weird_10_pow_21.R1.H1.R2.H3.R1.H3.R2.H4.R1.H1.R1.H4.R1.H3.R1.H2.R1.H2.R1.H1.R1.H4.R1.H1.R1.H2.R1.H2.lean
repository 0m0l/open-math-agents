import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

-- Credit: @Pampasgras

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.
Analytic proof with no witness tables via divisor-sum abundance bounds and dense proper-divisor subset-sum coverage.
-/

namespace Erdos470H2Analytic

open Finset

private def β (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private lemma α5 {n : ℕ} (hn : 0 < n) :
    β n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [β, ← Nat.insert_self_properDivisors hn.ne',
    Finset.sum_insert (by simp [Nat.mem_properDivisors]), add_comm]

private lemma Φ {a b : ℕ} (h : a.Coprime b) :
    β (a * b) = β a * β b := by
  have h1 : ∀ m, β m = ArithmeticFunction.sigma 1 m := fun m => by
    simp [β, ArithmeticFunction.sigma_apply]
  rw [h1, h1, h1]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma Θ {p e : ℕ} (hp : p.Prime) :
    β (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  simp [β, Nat.divisors_prime_pow hp]

private lemma θ {p e : ℕ} (hp : p.Prime) :
    (p - 1) * β (p ^ e) < p * p ^ e := by
  rw [Θ hp]
  have hp2 := hp.two_le
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hpow : p ^ (e + 1) = p * p ^ e := by ring
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p * p ^ (e + 1) := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega

private lemma ψ {p : ℕ} (hp : p.Prime) : β p = p + 1 := by
  simpa [pow_one, Finset.sum_range_succ, add_comm] using Θ (e := 1) hp

private lemma α7 {p : ℕ} (hp : p.Prime) : β (p ^ 2) = 1 + p * (p + 1) := by
  rw [Θ hp]
  simp [Finset.sum_range_succ]
  ring

private lemma α9 : β 315 = 624 := by decide

private lemma γ {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    (315 : ℕ).Coprime p := by
  have h3 : (3 : ℕ).Coprime p := (Nat.coprime_primes (by norm_num) hp).2 (by omega)
  have h5 : (5 : ℕ).Coprime p := (Nat.coprime_primes (by norm_num) hp).2 (by omega)
  have h7 : (7 : ℕ).Coprime p := (Nat.coprime_primes (by norm_num) hp).2 (by omega)
  have h315 : (3 ^ 2 * 5 * 7 : ℕ).Coprime p := ((h3.pow_left 2).mul_left h5).mul_left h7
  simpa using h315

private lemma α {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    p.Coprime q := (Nat.coprime_primes hp hq).2 (ne_of_lt h)

private lemma Γ {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1) * b ≤ a * (b - 1) := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b => simp; nlinarith

private lemma Δ {a b : ℕ} (hab : a ≤ b) :
    a * (b + 1) ≤ (a + 1) * b := by nlinarith

private lemma ο {a1 a2 a3 a4 p1 p2 p3 p4 : ℕ}
    (hAb : 24255 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 24076 * p1 * p2 * p3 * p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3) (h4 : a4 ≤ p4)
    (hnum : 24076 * (a1 * a2 * a3 * a4) ≤ 24255 * ((a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1))) :
    False := by
  have r1 := Γ ha1 h1
  have r2 := Γ ha2 h2
  have r3 := Γ ha3 h3
  have r4 := Γ ha4 h4
  have r1234 := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
  have hmul1 := Nat.mul_le_mul_left 24255 r1234
  have hmul2 : (a1 * a2 * a3 * a4) * (24255 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      (a1 * a2 * a3 * a4) * (24076 * p1 * p2 * p3 * p4) :=
    Nat.mul_lt_mul_of_pos_left hAb (by positivity)
  have hmul3 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4) hnum
  have e1 : 24255 * (((a1 - 1) * p1) * ((a2 - 1) * p2) * (((a3 - 1) * p3) * ((a4 - 1) * p4))) =
      (24255 * ((a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1))) * (p1 * p2 * p3 * p4) := by ring
  have e2 : 24255 * ((a1 * (p1 - 1)) * (a2 * (p2 - 1)) * ((a3 * (p3 - 1)) * (a4 * (p4 - 1)))) =
      (a1 * a2 * a3 * a4) * (24255 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
  have e3 : (a1 * a2 * a3 * a4) * (24076 * p1 * p2 * p3 * p4) =
      (24076 * (a1 * a2 * a3 * a4)) * (p1 * p2 * p3 * p4) := by ring
  omega

private lemma α4 {q m : ℕ} (hq : q.Prime) (hqlo : 463 ≤ q) (hcop : m.Coprime q)
    (hdef : (m * q).Deficient) (hpos : 0 < m * q) :
    232 * (β (m * q ^ 2) - 2 * (m * q ^ 2)) < m * q := by
  have hsmq : β (m * q) = β m * (q + 1) := by
    rw [Φ hcop, ψ hq]
  have hlt : β (m * q) < 2 * (m * q) := by
    rw [α5 hpos]
    have hd : ∑ d ∈ (m * q).properDivisors, d < m * q := hdef
    omega
  have hsmq2 : β (m * q ^ 2) = β m + q * β (m * q) := by
    rw [Φ (hcop.pow_right 2), α7 hq, hsmq]
    ring
  have hE : β (m * q ^ 2) - 2 * (m * q ^ 2) ≤ β m := by
    have : q * β (m * q) ≤ 2 * (m * q ^ 2) := by nlinarith
    omega
  have h464 : 464 * β m ≤ β (m * q) := by
    rw [hsmq]
    nlinarith
  omega

private def ε (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = x

private def υ (S : Finset ℕ) (L : ℕ) : Prop :=
  ∀ x, L ≤ x → x + L ≤ ∑ d ∈ S, d → ε S x

private lemma β0 {S : Finset ℕ} {x : ℕ} (hx : x ≤ ∑ d ∈ S, d)
    (h : ε S ((∑ d ∈ S, d) - x)) : ε S x := by
  rcases h with ⟨T, hT, hsum⟩
  refine ⟨S \ T, Finset.sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff hT (f := id)
  simp only [id] at hsd
  omega

private lemma α8 {S : Finset ℕ} {L : ℕ}
    (h : ∀ x, L ≤ x → 2 * x ≤ (∑ d ∈ S, d) + 1 → ε S x) : υ S L := by
  intro x hx1 hx2
  by_cases hh : 2 * x ≤ (∑ d ∈ S, d) + 1
  · exact h x hx1 hh
  · exact β0 (by omega) (h ((∑ d ∈ S, d) - x) (by omega) (by omega))

private lemma β5 (S : Finset ℕ) : ε S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma β6 (S : Finset ℕ) : ε S (∑ d ∈ S, d) :=
  ⟨S, Finset.Subset.rfl, rfl⟩

private lemma ξ {A B : Finset ℕ} (hd : Disjoint A B) {a b : ℕ}
    (ha : ε A a) (hb : ε B b) : ε (A ∪ B) (a + b) := by
  rcases ha with ⟨TA, hTA, rfl⟩
  rcases hb with ⟨TB, hTB, rfl⟩
  refine ⟨TA ∪ TB, Finset.union_subset_union hTA hTB, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hTA hTB hd)]

private lemma ρ {S : Finset ℕ} {k a : ℕ} (hk : 0 < k) (h : ε S a) :
    ε (S.image (k * ·)) (k * a) := by
  rcases h with ⟨T, hT, rfl⟩
  refine ⟨T.image (k * ·), Finset.image_subset_image hT, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ hxy => Nat.eq_of_mul_eq_mul_left hk hxy), ← Finset.mul_sum]

private lemma β1 {S : Finset ℕ} {L d : ℕ} (hS : υ S L) (hd : d ∉ S)
    (hbound : d + 2 * L ≤ (∑ i ∈ S, i) + 1) : υ (insert d S) L := by
  intro x hx1 hx2
  rw [Finset.sum_insert hd] at hx2
  by_cases h1 : x + L ≤ ∑ i ∈ S, i
  · rcases hS x hx1 h1 with ⟨T, hT, rfl⟩
    exact ⟨T, hT.trans (Finset.subset_insert d S), rfl⟩
  · rcases hS (x - d) (by omega) (by omega) with ⟨T, hT, hTsum⟩
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert (fun h => hd (hT h)), hTsum]
    omega

private lemma Ω :
    ∀ (cs : List ℕ) (S : Finset ℕ) (M : ℕ),
      υ S 318 → 0 < M → cs.Pairwise (· < ·) →
      (∀ c ∈ cs, c * M ∉ S) →
      (∀ i, (hi : i < cs.length) →
        cs[i] * M + 636 ≤ (∑ x ∈ S, x) + (cs.take i).sum * M + 1) →
      ∃ S' : Finset ℕ, υ S' 318 ∧
        (∑ x ∈ S', x) = (∑ x ∈ S, x) + cs.sum * M ∧
        (∀ x ∈ S', x ∈ S ∨ ∃ c ∈ cs, x = c * M)
  | [], S, _, hS, _, _, _, _ => ⟨S, hS, by simp, fun _ hx => Or.inl hx⟩
  | c :: cs, S, M, hS, hM, hpw, hdisj, hstep => by
    have hcnot : c * M ∉ S := hdisj c (by simp)
    have hcbound : c * M + 636 ≤ (∑ x ∈ S, x) + 1 := by
      have h0 := hstep 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, List.sum_nil, zero_mul, add_zero] at h0
      exact h0
    have hS1 : υ (insert (c * M) S) 318 := β1 hS hcnot hcbound
    have hsum1 : ∑ x ∈ insert (c * M) S, x = c * M + ∑ x ∈ S, x := Finset.sum_insert hcnot
    rcases List.pairwise_cons.1 hpw with ⟨hlt, hpw'⟩
    have hdisj' : ∀ c' ∈ cs, c' * M ∉ insert (c * M) S := by
      intro c' hc' hmem
      rcases Finset.mem_insert.1 hmem with heq | hmemS
      · have hcc' : c < c' := hlt c' hc'
        have : c' = c := Nat.eq_of_mul_eq_mul_right hM heq
        omega
      · exact hdisj c' (by simp [hc']) hmemS
    have hstep' : ∀ i, (hi : i < cs.length) →
        cs[i] * M + 636 ≤ (∑ x ∈ insert (c * M) S, x) + (cs.take i).sum * M + 1 := by
      intro i hi
      have hsi := hstep (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at hsi
      rw [hsum1]
      nlinarith
    rcases Ω cs (insert (c * M) S) M hS1 hM hpw' hdisj' hstep' with
      ⟨S', hS', hsum', hmem'⟩
    refine ⟨S', hS', ?_, ?_⟩
    · rw [hsum', hsum1, List.sum_cons]; ring
    · intro x hx
      rcases hmem' x hx with hx1 | ⟨c', hc', rfl⟩
      · rcases Finset.mem_insert.1 hx1 with rfl | hxS
        · exact Or.inr ⟨c, by simp, rfl⟩
        · exact Or.inl hxS
      · exact Or.inr ⟨c', by simp [hc'], rfl⟩

private def δ : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private lemma β7 : δ.Pairwise (· < ·) := by decide

private lemma β2 : δ.sum = 309 := by decide

private lemma β3 :
    ∀ i : Fin δ.length, δ[i.1] ≤ (δ.take i.1).sum + 2 := by decide

private lemma η :
    ∀ c ∈ δ, c ∣ 315 ∧ c < 315 := by decide

private lemma Ξ {S : Finset ℕ} {M : ℕ} (hS : υ S 318) (hM : 0 < M)
    (hdisj : ∀ c ∈ δ, c * M ∉ S)
    (hbound : 2 * M + 636 ≤ (∑ x ∈ S, x) + 1) :
    ∃ S' : Finset ℕ, υ S' 318 ∧
      (∑ x ∈ S', x) = (∑ x ∈ S, x) + 309 * M ∧
      (∀ x ∈ S', x ∈ S ∨ ∃ c ∈ δ, x = c * M) := by
  have hstep : ∀ i, (hi : i < δ.length) →
      δ[i] * M + 636 ≤ (∑ x ∈ S, x) + (δ.take i).sum * M + 1 := by
    intro i hi
    have hg := β3 ⟨i, hi⟩
    nlinarith
  rcases Ω δ S M hS hM β7 hdisj hstep with ⟨S', h1, h2, h3⟩
  rw [β2] at h2
  exact ⟨S', h1, h2, h3⟩

private lemma α6 {S : Finset ℕ} {L q : ℕ} (hS : υ S L) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (hdisj : Disjoint S (S.image (q * ·)))
    (hgap : (q + 2) * L ≤ (∑ d ∈ S, d) + 1) :
    υ (S ∪ S.image (q * ·)) L := by
  set tot := ∑ d ∈ S, d
  have hqpos : 0 < q := by omega
  have hsum_img : ∑ d ∈ S.image (q * ·), d = q * tot := by
    rw [Finset.sum_image (fun _ _ _ _ hxy => Nat.eq_of_mul_eq_mul_left hqpos hxy), ← Finset.mul_sum]
  have hsum_tot : ∑ d ∈ S ∪ S.image (q * ·), d = (q + 1) * tot := by
    rw [Finset.sum_union hdisj, hsum_img]; ring
  have hqt : (q + 1) * tot = q * tot + tot := by ring
  have hq2L : (q + 2) * L = q * L + 2 * L := by ring
  have hq1L : (q + 1) * L = q * L + L := by ring
  have hq_le_qL : q ≤ q * L := Nat.le_mul_of_pos_right q hL
  have hL_le_qL : L ≤ q * L := Nat.le_mul_of_pos_left L hq
  intro x hx1 hx2
  rw [hsum_tot] at hx2
  by_cases h1 : x + L ≤ tot
  · simpa using ξ hdisj (hS x hx1 h1) (β5 _)
  · by_cases h2 : q * tot + L ≤ x
    · have ha : ε S (x - q * tot) := hS (x - q * tot) (by omega) (by omega)
      have hb : ε (S.image (q * ·)) (q * tot) := by
        simpa [hsum_img] using β6 (S.image (q * ·))
      have htot := ξ hdisj ha hb
      rwa [Nat.sub_add_cancel (by omega)] at htot
    · set b := min ((x - L) / q) (tot - L)
      have h2L : 2 * L ≤ tot := by omega
      have hqL : q * L + L ≤ x := by omega
      have hdivL : L ≤ (x - L) / q := by
        rw [Nat.le_div_iff_mul_le hqpos, mul_comm]; omega
      have hb1 : L ≤ b := le_min hdivL (by omega)
      have hb2 : b + L ≤ tot := by
        have := min_le_right ((x - L) / q) (tot - L)
        omega
      have hqb_le : q * b ≤ x - L := by
        calc q * b ≤ q * ((x - L) / q) := Nat.mul_le_mul_left q (min_le_left _ _)
          _ ≤ x - L := Nat.mul_div_le (x - L) q
      have ha1 : L ≤ x - q * b := by omega
      have ha2 : (x - q * b) + L ≤ tot := by
        by_cases hm : (x - L) / q ≤ tot - L
        · have hb_eq : b = (x - L) / q := min_eq_left hm
          have hrem : (x - L) < q * ((x - L) / q) + q := by
            have := Nat.div_add_mod (x - L) q
            have := Nat.mod_lt (x - L) hqpos
            omega
          have hqb_ge : x - L < q * b + q := by rw [hb_eq]; exact hrem
          omega
        · have hb_eq : b = tot - L := min_eq_right (by omega)
          have htotL : L ≤ tot := by omega
          have hqb_eq : q * b + q * L = q * tot := by
            rw [hb_eq, ← Nat.mul_add, Nat.sub_add_cancel htotL]
          omega
      have htot := ξ hdisj (hS (x - q * b) ha1 ha2) (ρ hqpos (hS b hb1 hb2))
      rwa [Nat.sub_add_cancel (by omega)] at htot

private def Ψ : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, r => if d ≤ r ∧ r - d ≠ 2 then d :: Ψ ds (r - d) else Ψ ds r

private def α2 (x : ℕ) : List ℕ :=
  Ψ [315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] x

private lemma α1 (l : List ℕ) (r : ℕ) : (Ψ l r).Sublist l := by
  induction l generalizing r with
  | nil => exact .slnil
  | cons d ds ih =>
    unfold Ψ
    split_ifs
    · exact .cons_cons d (ih _)
    · exact .cons d (ih _)

private lemma α0 {x : ℕ} (h : (α2 x).sum = x) :
    ε (315 : ℕ).divisors x := by
  have hsub := α1 [315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] x
  have hnd : (α2 x).Nodup :=
    (by decide : ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] : List ℕ).Nodup).sublist hsub
  refine ⟨(α2 x).toFinset, ?_, ?_⟩
  · intro d hd
    have hmem := hsub.subset (List.mem_toFinset.1 hd)
    exact (by decide : ∀ d ∈ ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] : List ℕ),
      d ∈ (315 : ℕ).divisors) d hmem
  · simpa [List.sum_toFinset _ hnd] using h

private lemma β4 :
    ∀ a : Fin 25, ∀ b : Fin 25,
      let k := 25 * a.1 + b.1
      ((3 ≤ k ∧ k ≤ 306) ∨ (318 ≤ k ∧ k ≤ 621) ∨ k % 12 = 6 ∨ k = 0 ∨ k = 1) →
      (α2 k).sum = k := by decide

private lemma τ {x : ℕ}
    (hx : (3 ≤ x ∧ x ≤ 306) ∨ (318 ≤ x ∧ x ≤ 621) ∨ (x < 625 ∧ x % 12 = 6) ∨ x = 0 ∨ x = 1) :
    ε (315 : ℕ).divisors x := by
  have hlt : x < 625 := by omega
  have hEq : 25 * (x / 25) + x % 25 = x := by omega
  have hpick := β4 ⟨x / 25, by omega⟩ ⟨x % 25, by omega⟩
  dsimp only at hpick
  rw [hEq] at hpick
  exact α0 (hpick (by omega))

private lemma κ {p d : ℕ} (hp : 316 ≤ p) (hd : d ∈ (315 : ℕ).divisors) :
    ¬ p ∣ d := by
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdle : d ≤ 315 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hd)
  intro hdvd
  have := Nat.le_of_dvd hdpos hdvd
  omega

private lemma ν {p q x : ℕ} (hp : p.Prime) (hplo : 316 ≤ p)
    (hq : q.Prime) (hne : q ≠ p) (hx : x ∈ (315 : ℕ).divisors.image (q * ·)) :
    ¬ p ∣ x := by
  rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
  intro hdvd
  rcases hp.dvd_mul.1 hdvd with h1 | h2
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h1).symm
  · exact κ hplo hd h2

private lemma β9 {p1 p2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1lo : 479 ≤ p1) (hp1hi : p1 ≤ 540)
    (hp2lo : 487 ≤ p2) (hp2hi : p2 ≤ 564) (h12lt : p1 < p2) :
    let D := (315 : ℕ).divisors
    let S0 := D ∪ D.image (463 * ·) ∪ D.image (p1 * ·) ∪ D.image (p2 * ·)
    υ S0 318 ∧ ∑ d ∈ S0, d = 624 * (1 + 463 + p1 + p2) := by
  intro D S0
  have h463p : Nat.Prime 463 := by norm_num
  have hdisj1 : Disjoint D (D.image (463 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨d, _, rfl⟩
    exact κ (p := 463) (by omega) hx1 ⟨d, rfl⟩
  have hdisj2 : Disjoint (D ∪ D.image (463 * ·)) (D.image (p1 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨d, _, rfl⟩
    rcases Finset.mem_union.1 hx1 with hD | h463
    · exact κ (p := p1) (by omega) hD ⟨d, rfl⟩
    · exact ν hp1 (by omega) h463p (by omega) h463 ⟨d, rfl⟩
  have hdisj3 : Disjoint (D ∪ D.image (463 * ·) ∪ D.image (p1 * ·)) (D.image (p2 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨d, _, rfl⟩
    rcases Finset.mem_union.1 hx1 with hx12 | hp1m
    · rcases Finset.mem_union.1 hx12 with hD | h463
      · exact κ (p := p2) (by omega) hD ⟨d, rfl⟩
      · exact ν hp2 (by omega) h463p (by omega) h463 ⟨d, rfl⟩
    · exact ν hp2 (by omega) hp1 (by omega) hp1m ⟨d, rfl⟩
  have hsumD : ∑ d ∈ D, d = 624 := α9
  have hsumImg : ∀ k : ℕ, 0 < k → ∑ d ∈ D.image (k * ·), d = k * 624 := fun k hk => by
    rw [Finset.sum_image (fun _ _ _ _ hxy => Nat.eq_of_mul_eq_mul_left hk hxy),
      ← Finset.mul_sum, hsumD]
  have hsumS0 : ∑ d ∈ S0, d = 624 * (1 + 463 + p1 + p2) := by
    simp only [S0]
    rw [Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      hsumD, hsumImg 463 (by decide), hsumImg p1 (by omega), hsumImg p2 (by omega)]
    ring
  have mk : ∀ a b c d x : ℕ,
      a + 463 * b + p1 * c + p2 * d = x →
      ((3 ≤ a ∧ a ≤ 306) ∨ (318 ≤ a ∧ a ≤ 621) ∨ a = 0 ∨ a = 1) →
      ((3 ≤ b ∧ b ≤ 306) ∨ (318 ≤ b ∧ b ≤ 621) ∨ b = 0 ∨ b = 1) →
      ((3 ≤ c ∧ c ≤ 306) ∨ (318 ≤ c ∧ c ≤ 621) ∨ c = 0 ∨ c = 1) →
      ((3 ≤ d ∧ d ≤ 306) ∨ (318 ≤ d ∧ d ≤ 621) ∨ d = 0 ∨ d = 1) →
      ε S0 x := by
    intro a b c d x hxeq ha hb hc hd
    rw [← hxeq]
    exact ξ hdisj3
      (ξ hdisj2
        (ξ hdisj1 (τ (by omega))
          (ρ (by decide) (τ (by omega))))
        (ρ (by omega) (τ (by omega))))
      (ρ (by omega) (τ (by omega)))
  have mid : ∀ z : ℕ, 1707 ≤ z → z ≤ 280000 → (z ≤ 139999 ∨ 152001 ≤ z) →
      ∃ a b c : ℕ, a + 463 * b + p1 * c = z ∧
        ((3 ≤ a ∧ a ≤ 306) ∨ (318 ≤ a ∧ a ≤ 621)) ∧
        ((3 ≤ b ∧ b ≤ 306) ∨ (318 ≤ b ∧ b ≤ 621)) ∧
        (c = 0 ∨ c = 1) := by
    intro z hz1 hz2 hgap
    set k := (z - 3) / 463
    set r := z - 463 * k
    have hdiv : 463 * k ≤ z - 3 ∧ z - 3 < 463 * k + 463 := by
      have := Nat.div_add_mod (z - 3) 463
      have := Nat.mod_lt (z - 3) (by decide : 0 < 463)
      omega
    by_cases hr : r ≤ 306 ∨ 318 ≤ r
    · exact ⟨r, k, 0, by omega, by omega, by omega, Or.inl rfl⟩
    · exact ⟨r + 463 - p1, k - 1, 1, by omega, by omega, by omega, Or.inr rfl⟩
  have big : ∀ y d : ℕ, 1707 ≤ y → y ≤ 280000 → (d = 0 ∨ d = 300 ∨ d = 600) →
      ε S0 (y + p2 * d) := by
    intro y d hy1 hy2 hd
    by_cases hg : y ≤ 139999 ∨ 152001 ≤ y
    · rcases mid y hy1 hy2 hg with ⟨a, b, c, hEq, ha, hb, hc⟩
      exact mk a b c d (y + p2 * d) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases mid (y - 35 * p1) (by omega) (by omega) (Or.inl (by omega)) with
        ⟨a, b, c, hEq, ha, hb, hc⟩
      have hdist : p1 * (c + 35) = p1 * c + 35 * p1 := by ring
      exact mk a b (c + 35) d (y + p2 * d) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨α8 ?_, hsumS0⟩
  intro x hx1 hx2
  rw [hsumS0] at hx2
  by_cases c1 : x ≤ 621
  · exact mk x 0 0 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c2 : x ≤ 769
  · exact mk (x - 463) 1 0 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c3 : x ≤ 780
  · exact mk (x - p1) 0 1 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c4 : x ≤ 1084
  · exact mk (x - 463) 1 0 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c5 : x ≤ 463 + p1 + 306
  · exact mk (x - 463 - p1) 1 1 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c6 : x ≤ 463 + p1 + 317
  · exact mk (x - p1 - p2) 0 1 1 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c7 : x ≤ 463 + p1 + 621
  · exact mk (x - 463 - p1) 1 1 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c8 : x ≤ 3 * 463 + 306
  · exact mk (x - 3 * 463) 3 0 0 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c9 : x ≤ 3 * 463 + 317
  · exact mk (x - 463 - p1 - p2) 1 1 1 x (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases c10 : x ≤ 280000
  · simpa using big x 0 (by omega) c10 (Or.inl rfl)
  by_cases c11 : x ≤ 425000
  · have h := big (x - p2 * 300) 300 (by omega) (by omega) (Or.inr (Or.inl rfl))
    rwa [Nat.sub_add_cancel (by omega)] at h
  · have h := big (x - p2 * 600) 600 (by omega) (by omega) (Or.inr (Or.inr rfl))
    rwa [Nat.sub_add_cancel (by omega)] at h

private lemma α3 {p1 p2 p3 p4 : ℕ}
    (hp1_prime : p1.Prime) (hp2_prime : p2.Prime) (hp3_prime : p3.Prime) (hp4_prime : p4.Prime)
    (hp1_lo : 479 ≤ p1) (hp1_hi : p1 ≤ 540)
    (hp2_lo : 487 ≤ p2) (hp2_hi : p2 ≤ 564) (h12 : p1 < p2)
    (hp3_lo : 491 ≤ p3) (hp3_hi : p3 ≤ 613) (h23 : p2 < p3)
    (hp4_lo : 493 ≤ p4) (hp4_hi : p4 ≤ 818) (h34 : p3 < p4) :
    let m0 := 315 * 463 * p1 * p2
    let nsqf := m0 * p3 * p4
    ∃ S5 : Finset ℕ, υ S5 318 ∧
      nsqf < 180 * ∑ x ∈ S5, x ∧
      (∀ x ∈ S5, x ∣ nsqf ∧ x < nsqf) := by
  intro m0 nsqf
  have h463p : Nat.Prime 463 := by norm_num
  have c315_463 : (315 : ℕ).Coprime 463 := γ h463p (by omega)
  have c315_1 : (315 : ℕ).Coprime p1 := γ hp1_prime (by omega)
  have c315_2 : (315 : ℕ).Coprime p2 := γ hp2_prime (by omega)
  have c315_3 : (315 : ℕ).Coprime p3 := γ hp3_prime (by omega)
  have c315_4 : (315 : ℕ).Coprime p4 := γ hp4_prime (by omega)
  have c463_1 : (463 : ℕ).Coprime p1 := α h463p hp1_prime (by omega)
  have c463_2 : (463 : ℕ).Coprime p2 := α h463p hp2_prime (by omega)
  have c463_3 : (463 : ℕ).Coprime p3 := α h463p hp3_prime (by omega)
  have c463_4 : (463 : ℕ).Coprime p4 := α h463p hp4_prime (by omega)
  have c1_2 : p1.Coprime p2 := α hp1_prime hp2_prime (by omega)
  have c1_3 : p1.Coprime p3 := α hp1_prime hp3_prime (by omega)
  have c1_4 : p1.Coprime p4 := α hp1_prime hp4_prime (by omega)
  have c2_3 : p2.Coprime p3 := α hp2_prime hp3_prime (by omega)
  have c2_4 : p2.Coprime p4 := α hp2_prime hp4_prime (by omega)
  have c3_4 : p3.Coprime p4 := α hp3_prime hp4_prime (by omega)
  set D := (315 : ℕ).divisors
  set S0 := D ∪ D.image (463 * ·) ∪ D.image (p1 * ·) ∪ D.image (p2 * ·)
  rcases β9 hp1_prime hp2_prime hp1_lo hp1_hi hp2_lo hp2_hi h12 with ⟨hS0_d, hS0_sum⟩
  have hS0_mem : ∀ x ∈ S0, (x ∣ 315 ∨ x ∣ 315 * 463 ∨ x ∣ 315 * p1 ∨ x ∣ 315 * p2) ∧
      (x ∣ m0 ∧ x < m0) := by
    intro x hx
    have hlt_factor : ∀ a b : ℕ, a ≤ 315 → 1 < b → a < 315 * b := fun a b ha hb =>
      lt_of_le_of_lt ha (lt_mul_of_one_lt_right (by decide) hb)
    have hp1p2_gt1 : 1 < p1 * p2 := lt_of_lt_of_le (by decide) (Nat.mul_le_mul hp1_lo hp2_lo)
    have h463p1_gt1 : 1 < 463 * p1 := by omega
    have h463p2_gt1 : 1 < 463 * p2 := by omega
    have h463p1p2_gt1 : 1 < 463 * p1 * p2 := by
      have : 463 * 1 ≤ 463 * (p1 * p2) := Nat.mul_le_mul_left 463 (by omega)
      rw [mul_assoc]; omega
    rcases Finset.mem_union.1 hx with hx123 | hxp2
    · rcases Finset.mem_union.1 hx123 with hx12 | hxp1
      · rcases Finset.mem_union.1 hx12 with hxD | hx463
        · have hd := Nat.dvd_of_mem_divisors hxD
          have hle := Nat.le_of_dvd (by decide) hd
          have hm0_eq : m0 = 315 * (463 * p1 * p2) := by simp only [m0]; ring
          refine ⟨Or.inl hd, dvd_trans hd ⟨463 * p1 * p2, hm0_eq⟩, ?_⟩
          rw [hm0_eq]; exact hlt_factor x _ hle h463p1p2_gt1
        · rcases Finset.mem_image.1 hx463 with ⟨d, hd, rfl⟩
          have hd' := Nat.dvd_of_mem_divisors hd
          have hle := Nat.le_of_dvd (by decide) hd'
          have hm0_eq : m0 = 463 * (315 * (p1 * p2)) := by simp only [m0]; ring
          refine ⟨Or.inr (Or.inl (by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd' 463)),
            dvd_trans (Nat.mul_dvd_mul_left 463 hd') ⟨p1 * p2, by simp only [m0]; ring⟩, ?_⟩
          rw [hm0_eq]; exact Nat.mul_lt_mul_of_pos_left (hlt_factor d _ hle hp1p2_gt1) (by decide)
      · rcases Finset.mem_image.1 hxp1 with ⟨d, hd, rfl⟩
        have hd' := Nat.dvd_of_mem_divisors hd
        have hle := Nat.le_of_dvd (by decide) hd'
        have hm0_eq : m0 = p1 * (315 * (463 * p2)) := by simp only [m0]; ring
        refine ⟨Or.inr (Or.inr (Or.inl (by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd' p1))),
          dvd_trans (Nat.mul_dvd_mul_left p1 hd') ⟨463 * p2, by simp only [m0]; ring⟩, ?_⟩
        rw [hm0_eq]; exact Nat.mul_lt_mul_of_pos_left (hlt_factor d _ hle h463p2_gt1) (by omega)
    · rcases Finset.mem_image.1 hxp2 with ⟨d, hd, rfl⟩
      have hd' := Nat.dvd_of_mem_divisors hd
      have hle := Nat.le_of_dvd (by decide) hd'
      have hm0_eq : m0 = p2 * (315 * (463 * p1)) := by simp only [m0]; ring
      refine ⟨Or.inr (Or.inr (Or.inr (by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd' p2))),
        dvd_trans (Nat.mul_dvd_mul_left p2 hd') ⟨463 * p1, by simp only [m0]; ring⟩, ?_⟩
      rw [hm0_eq]; exact Nat.mul_lt_mul_of_pos_left (hlt_factor d _ hle h463p1_gt1) (by omega)
  have not_dvd_315_mul : ∀ {p q : ℕ}, p.Prime → (315 : ℕ).Coprime p → q.Coprime p → ¬ p ∣ 315 * q :=
    fun {p _} hp hc1 hc2 hdvd => by
      rcases hp.dvd_mul.1 hdvd with h1 | h2
      · exact hp.not_dvd_one (Nat.dvd_gcd h1 (dvd_refl p) |> fun h => by rwa [hc1.gcd_eq_one] at h)
      · exact hp.not_dvd_one (Nat.dvd_gcd h2 (dvd_refl p) |> fun h => by rwa [hc2.gcd_eq_one] at h)
  -- Block 1: M1 = 463 * p1
  have hdisj_b1 : ∀ c ∈ δ, c * (463 * p1) ∉ S0 := by
    intro c _ hmem
    have h463d : 463 ∣ c * (463 * p1) := ⟨c * p1, by ring⟩
    have hp1d : p1 ∣ c * (463 * p1) := ⟨c * 463, by ring⟩
    rcases (hS0_mem _ hmem).1 with h1 | h2 | h3 | h4
    · exact not_dvd_315_mul hp1_prime c315_1 (Nat.coprime_one_left p1) (by simpa using dvd_trans hp1d h1)
    · exact not_dvd_315_mul hp1_prime c315_1 c463_1 (dvd_trans hp1d h2)
    · exact not_dvd_315_mul h463p c315_463 c463_1.symm (dvd_trans h463d h3)
    · exact not_dvd_315_mul hp1_prime c315_1 c1_2.symm (dvd_trans hp1d h4)
  rcases Ξ hS0_d (by positivity) hdisj_b1 (by rw [hS0_sum]; omega) with
    ⟨S1, hS1_d, hS1_sum, hS1_mem⟩
  -- Block 2: M2 = 463 * p2
  have hdisj_b2 : ∀ c ∈ δ, c * (463 * p2) ∉ S1 := by
    intro c _ hmem
    have h463d : 463 ∣ c * (463 * p2) := ⟨c * p2, by ring⟩
    have hp2d : p2 ∣ c * (463 * p2) := ⟨c * 463, by ring⟩
    rcases hS1_mem _ hmem with h0 | ⟨c', hc', heq⟩
    · rcases (hS0_mem _ h0).1 with h1 | h2 | h3 | h4
      · exact not_dvd_315_mul hp2_prime c315_2 (Nat.coprime_one_left p2) (by simpa using dvd_trans hp2d h1)
      · exact not_dvd_315_mul hp2_prime c315_2 c463_2 (dvd_trans hp2d h2)
      · exact not_dvd_315_mul hp2_prime c315_2 c1_2 (dvd_trans hp2d h3)
      · exact not_dvd_315_mul h463p c315_463 c463_2.symm (dvd_trans h463d h4)
    · have hc'd : c' ∣ 315 := (η c' hc').1
      have hdiv : c * (463 * p2) ∣ 315 * (463 * p1) := by
        rw [heq]; exact Nat.mul_dvd_mul_right hc'd (463 * p1)
      exact not_dvd_315_mul hp2_prime c315_2 (c463_2.mul_left c1_2) (dvd_trans hp2d hdiv)
  rcases Ξ hS1_d (by positivity) hdisj_b2 (by rw [hS1_sum, hS0_sum]; omega) with
    ⟨S2, hS2_d, hS2_sum, hS2_mem⟩
  -- Block 3: M3 = p1 * p2
  have hdisj_b3 : ∀ c ∈ δ, c * (p1 * p2) ∉ S2 := by
    intro c _ hmem
    have hp1d : p1 ∣ c * (p1 * p2) := ⟨c * p2, by ring⟩
    have hp2d : p2 ∣ c * (p1 * p2) := ⟨c * p1, by ring⟩
    rcases hS2_mem _ hmem with h1 | ⟨c', hc', heq⟩
    · rcases hS1_mem _ h1 with h0 | ⟨c', hc', heq⟩
      · rcases (hS0_mem _ h0).1 with ha | hb | hc | hd
        · exact not_dvd_315_mul hp2_prime c315_2 (Nat.coprime_one_left p2) (by simpa using dvd_trans hp2d ha)
        · exact not_dvd_315_mul hp2_prime c315_2 c463_2 (dvd_trans hp2d hb)
        · exact not_dvd_315_mul hp2_prime c315_2 c1_2 (dvd_trans hp2d hc)
        · exact not_dvd_315_mul hp1_prime c315_1 c1_2.symm (dvd_trans hp1d hd)
      · have hc'd : c' ∣ 315 := (η c' hc').1
        have hdiv : c * (p1 * p2) ∣ 315 * (463 * p1) := by
          rw [heq]; exact Nat.mul_dvd_mul_right hc'd (463 * p1)
        exact not_dvd_315_mul hp2_prime c315_2 (c463_2.mul_left c1_2) (dvd_trans hp2d hdiv)
    · have hc'd : c' ∣ 315 := (η c' hc').1
      have hdiv : c * (p1 * p2) ∣ 315 * (463 * p2) := by
        rw [heq]; exact Nat.mul_dvd_mul_right hc'd (463 * p2)
      exact not_dvd_315_mul hp1_prime c315_1 (c463_1.mul_left c1_2.symm) (dvd_trans hp1d hdiv)
  have hp1p2_le1 : p1 * p2 ≤ 564 * p1 := by rw [mul_comm 564]; exact Nat.mul_le_mul_left p1 hp2_hi
  have hp1p2_le2 : p1 * p2 ≤ 540 * p2 := Nat.mul_le_mul_right p2 hp1_hi
  rcases Ξ hS2_d (by positivity) hdisj_b3
      (by rw [hS2_sum, hS1_sum, hS0_sum]; omega) with
    ⟨S3, hS3_d, hS3_sum, hS3_mem⟩
  have hS3_sum_eq : ∑ x ∈ S3, x =
      624 * (1 + 463 + p1 + p2) + 309 * (463 * p1) + 309 * (463 * p2) + 309 * (p1 * p2) := by
    rw [hS3_sum, hS2_sum, hS1_sum, hS0_sum]
  have hS3_prop : ∀ x ∈ S3, x ∣ m0 ∧ x < m0 := by
    intro x hx
    rcases hS3_mem x hx with h2 | ⟨c, hc, rfl⟩
    · rcases hS2_mem x h2 with h1 | ⟨c, hc, rfl⟩
      · rcases hS1_mem x h1 with h0 | ⟨c, hc, rfl⟩
        · exact (hS0_mem x h0).2
        · have ⟨hcd, hclt⟩ := η c hc
          have hm0_eq : m0 = (315 * (463 * p1)) * p2 := by simp only [m0]; ring
          refine ⟨dvd_trans (Nat.mul_dvd_mul_right hcd (463 * p1)) ⟨p2, hm0_eq⟩, ?_⟩
          have hlt1 : c * (463 * p1) < 315 * (463 * p1) := Nat.mul_lt_mul_of_pos_right hclt (by positivity)
          have hlt2 : 315 * (463 * p1) ≤ m0 := by rw [hm0_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
          omega
      · have ⟨hcd, hclt⟩ := η c hc
        have hm0_eq : m0 = (315 * (463 * p2)) * p1 := by simp only [m0]; ring
        refine ⟨dvd_trans (Nat.mul_dvd_mul_right hcd (463 * p2)) ⟨p1, hm0_eq⟩, ?_⟩
        have hlt1 : c * (463 * p2) < 315 * (463 * p2) := Nat.mul_lt_mul_of_pos_right hclt (by positivity)
        have hlt2 : 315 * (463 * p2) ≤ m0 := by rw [hm0_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
    · have ⟨hcd, hclt⟩ := η c hc
      have hm0_eq : m0 = (315 * (p1 * p2)) * 463 := by simp only [m0]; ring
      refine ⟨dvd_trans (Nat.mul_dvd_mul_right hcd (p1 * p2)) ⟨463, hm0_eq⟩, ?_⟩
      have hlt1 : c * (p1 * p2) < 315 * (p1 * p2) := Nat.mul_lt_mul_of_pos_right hclt (by positivity)
      have hlt2 : 315 * (p1 * p2) ≤ m0 := by rw [hm0_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
      omega
  -- Multiply by {1, p3} and {1, p4}
  have hm0_cop3 : m0.Coprime p3 := ((c315_3.mul_left c463_3).mul_left c1_3).mul_left c2_3
  have hdisj_p3 : Disjoint S3 (S3.image (p3 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨y, _, rfl⟩
    have hdv : p3 ∣ m0 := dvd_trans ⟨y, rfl⟩ (hS3_prop _ hx1).1
    exact hp3_prime.not_dvd_one
      (Nat.dvd_gcd hdv (dvd_refl p3) |> fun h => by rwa [hm0_cop3.gcd_eq_one] at h)
  set S4 := S3 ∪ S3.image (p3 * ·)
  have hS4_d : υ S4 318 :=
    α6 hS3_d (by decide) (by omega) hdisj_p3 (by rw [hS3_sum_eq]; omega)
  have hS4_sum : ∑ x ∈ S4, x = (p3 + 1) * ∑ x ∈ S3, x := by
    rw [Finset.sum_union hdisj_p3,
      Finset.sum_image (fun _ _ _ _ hxy => Nat.eq_of_mul_eq_mul_left (by omega) hxy),
      ← Finset.mul_sum]
    ring
  have hS4_prop : ∀ x ∈ S4, x ∣ m0 * p3 ∧ x < m0 * p3 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h3 | h3p
    · rcases hS3_prop x h3 with ⟨hd, hlt⟩
      exact ⟨dvd_mul_of_dvd_left hd p3, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right m0 (by omega))⟩
    · rcases Finset.mem_image.1 h3p with ⟨y, hy, rfl⟩
      rcases hS3_prop y hy with ⟨hd, hlt⟩
      refine ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd p3, ?_⟩
      rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hm03_cop4 : (m0 * p3).Coprime p4 :=
    ((((c315_4.mul_left c463_4).mul_left c1_4).mul_left c2_4).mul_left c3_4)
  have hdisj_p4 : Disjoint S4 (S4.image (p4 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨y, _, rfl⟩
    have hdv : p4 ∣ m0 * p3 := dvd_trans ⟨y, rfl⟩ (hS4_prop _ hx1).1
    exact hp4_prime.not_dvd_one
      (Nat.dvd_gcd hdv (dvd_refl p4) |> fun h => by rwa [hm03_cop4.gcd_eq_one] at h)
  set S5 := S4 ∪ S4.image (p4 * ·)
  have hS4_ge : ∑ x ∈ S3, x ≤ ∑ x ∈ S4, x := by
    rw [hS4_sum]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS5_d : υ S5 318 :=
    α6 hS4_d (by decide) (by omega) hdisj_p4 (by
      have h : (p4 + 2) * 318 ≤ ∑ x ∈ S3, x + 1 := by rw [hS3_sum_eq]; omega
      omega)
  have hS5_sum : ∑ x ∈ S5, x = (p4 + 1) * (p3 + 1) * ∑ x ∈ S3, x := by
    rw [Finset.sum_union hdisj_p4,
      Finset.sum_image (fun _ _ _ _ hxy => Nat.eq_of_mul_eq_mul_left (by omega) hxy),
      ← Finset.mul_sum, hS4_sum]
    ring
  have hS5_prop : ∀ x ∈ S5, x ∣ nsqf ∧ x < nsqf := by
    intro x hx
    rcases Finset.mem_union.1 hx with h4 | h4p
    · rcases hS4_prop x h4 with ⟨hd, hlt⟩
      exact ⟨dvd_mul_of_dvd_left hd p4, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ (by omega))⟩
    · rcases Finset.mem_image.1 h4p with ⟨y, hy, rfl⟩
      rcases hS4_prop y hy with ⟨hd, hlt⟩
      refine ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd p4, ?_⟩
      simp only [nsqf]; rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hS3_vs_m0 : m0 < 180 * ∑ x ∈ S3, x := by
    have hm0_eq : m0 = 145845 * (p1 * p2) := by simp only [m0]; ring
    rw [hm0_eq, hS3_sum_eq]
    omega
  have hS5_gt : nsqf < 180 * ∑ x ∈ S5, x := by
    rw [hS5_sum]
    have hmul1 : m0 * (p3 * p4) < (180 * ∑ x ∈ S3, x) * (p3 * p4) :=
      Nat.mul_lt_mul_of_pos_right hS3_vs_m0 (by positivity)
    have hmul2 : (180 * ∑ x ∈ S3, x) * (p3 * p4) ≤
        (180 * ∑ x ∈ S3, x) * ((p4 + 1) * (p3 + 1)) :=
      Nat.mul_le_mul_left _ (by rw [mul_comm (p4 + 1)]; exact Nat.mul_le_mul (Nat.le_succ p3) (Nat.le_succ p4))
    have hnsqf_eq : nsqf = m0 * (p3 * p4) := by simp only [nsqf]; ring
    have hrhs_eq : 180 * ((p4 + 1) * (p3 + 1) * ∑ x ∈ S3, x) =
        (180 * ∑ x ∈ S3, x) * ((p4 + 1) * (p3 + 1)) := by ring
    omega
  exact ⟨S5, hS5_d, hS5_gt, hS5_prop⟩

private lemma β8 {e0 e1 e2 e3 e4 p1 p2 p3 p4 n : ℕ}
    (he0 : 1 ≤ e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (hp1_469 : 469 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp1_prime : p1.Prime) (hp2_prime : p2.Prime) (hp3_prime : p3.Prime) (hp4_prime : p4.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (hp4_odd : Odd p4)
    (hn_eq : n = 315 * 463 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (hbound : n < 10 ^ 21) (hweird : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 479 ≤ p1 := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hp1_odd
    have hcases : p1 = 469 ∨ p1 = 471 ∨ p1 = 473 ∨ p1 = 475 ∨ p1 = 477 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp1_prime
  have hp2_lo : 487 ≤ p2 := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hp2_odd
    have hcases : p2 = 481 ∨ p2 = 483 ∨ p2 = 485 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hp2_prime
  have hp3_lo : 491 ≤ p3 := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hp3_odd
    have hcases : p3 = 489 := by omega
    subst hcases; norm_num at hp3_prime
  have hp4_lo : 493 ≤ p4 := by omega
  have h463p : Nat.Prime 463 := by norm_num
  have hnpos : 0 < n := by rw [hn_eq]; positivity
  -- Pairwise coprimality and multiplicative divisor sum
  have c315_463 : (315 : ℕ).Coprime 463 := γ h463p (by omega)
  have c315_1 : (315 : ℕ).Coprime p1 := γ hp1_prime (by omega)
  have c315_2 : (315 : ℕ).Coprime p2 := γ hp2_prime (by omega)
  have c315_3 : (315 : ℕ).Coprime p3 := γ hp3_prime (by omega)
  have c315_4 : (315 : ℕ).Coprime p4 := γ hp4_prime (by omega)
  have c463_1 : (463 : ℕ).Coprime p1 := α h463p hp1_prime (by omega)
  have c463_2 : (463 : ℕ).Coprime p2 := α h463p hp2_prime (by omega)
  have c463_3 : (463 : ℕ).Coprime p3 := α h463p hp3_prime (by omega)
  have c463_4 : (463 : ℕ).Coprime p4 := α h463p hp4_prime (by omega)
  have c1_2 : p1.Coprime p2 := α hp1_prime hp2_prime (by omega)
  have c1_3 : p1.Coprime p3 := α hp1_prime hp3_prime (by omega)
  have c1_4 : p1.Coprime p4 := α hp1_prime hp4_prime (by omega)
  have c2_3 : p2.Coprime p3 := α hp2_prime hp3_prime (by omega)
  have c2_4 : p2.Coprime p4 := α hp2_prime hp4_prime (by omega)
  have c3_4 : p3.Coprime p4 := α hp3_prime hp4_prime (by omega)
  have hsdiv_n : β n =
      624 * β (463 ^ e0) * β (p1 ^ e1) * β (p2 ^ e2) * β (p3 ^ e3) * β (p4 ^ e4) := by
    rw [hn_eq]
    rw [Φ (((((c315_4.mul_left (c463_4.pow_left e0)).mul_left (c1_4.pow_left e1)).mul_left
      (c2_4.pow_left e2)).mul_left (c3_4.pow_left e3)).pow_right e4)]
    rw [Φ ((((c315_3.mul_left (c463_3.pow_left e0)).mul_left (c1_3.pow_left e1)).mul_left
      (c2_3.pow_left e2)).pow_right e3)]
    rw [Φ (((c315_2.mul_left (c463_2.pow_left e0)).mul_left (c1_2.pow_left e1)).pow_right e2)]
    rw [Φ ((c315_1.mul_left (c463_1.pow_left e0)).pow_right e1)]
    rw [Φ (c315_463.pow_right e0), α9]
  -- Abundance inequality and upper bounds on p1..p4
  have hab : 2 * n < β n := by
    rw [α5 hnpos]
    have h1 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb : 24255 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 24076 * p1 * p2 * p3 * p4 := by
    set P := 463 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
    have hPpos : 0 < P := by positivity
    have h0 := θ (e := e0) h463p
    have h1 := θ (e := e1) hp1_prime
    have h2 := θ (e := e2) hp2_prime
    have h3 := θ (e := e3) hp3_prime
    have h4 := θ (e := e4) hp4_prime
    have hprod_lt :
        (462 * β (463 ^ e0)) * ((p1 - 1) * β (p1 ^ e1)) * ((p2 - 1) * β (p2 ^ e2)) *
          ((p3 - 1) * β (p3 ^ e3)) * ((p4 - 1) * β (p4 ^ e4)) <
        (463 * 463 ^ e0) * (p1 * p1 ^ e1) * (p2 * p2 ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      have hm1 := Nat.mul_lt_mul_of_lt_of_lt h0 h1
      have hm2 := Nat.mul_lt_mul_of_lt_of_lt hm1 h2
      have hm3 := Nat.mul_lt_mul_of_lt_of_lt hm2 h3
      exact Nat.mul_lt_mul_of_lt_of_lt hm3 h4
    have hsubpos : 0 < 462 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
      have hp1s : 0 < p1 - 1 := by omega
      have hp2s : 0 < p2 - 1 := by omega
      have hp3s : 0 < p3 - 1 := by omega
      have hp4s : 0 < p4 - 1 := by omega
      positivity
    have hmul_ab := Nat.mul_lt_mul_of_pos_right hab hsubpos
    have hlhs : 2 * n * (462 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) =
        12 * (24255 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * P := by
      rw [hn_eq]; ring
    have hrhs_eq : β n * (462 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) =
        624 * ((462 * β (463 ^ e0)) * ((p1 - 1) * β (p1 ^ e1)) * ((p2 - 1) * β (p2 ^ e2)) *
          ((p3 - 1) * β (p3 ^ e3)) * ((p4 - 1) * β (p4 ^ e4))) := by
      rw [hsdiv_n]; ring
    have hrhs_lt : β n * (462 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
        12 * (24076 * p1 * p2 * p3 * p4) * P := by
      rw [hrhs_eq]
      calc 624 * ((462 * β (463 ^ e0)) * ((p1 - 1) * β (p1 ^ e1)) * ((p2 - 1) * β (p2 ^ e2)) *
            ((p3 - 1) * β (p3 ^ e3)) * ((p4 - 1) * β (p4 ^ e4)))
          < 624 * ((463 * 463 ^ e0) * (p1 * p1 ^ e1) * (p2 * p2 ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) :=
            Nat.mul_lt_mul_of_pos_left hprod_lt (by decide)
        _ = 12 * (24076 * p1 * p2 * p3 * p4) * P := by ring
    have hcomb : 12 * (24255 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * P <
        12 * (24076 * p1 * p2 * p3 * p4) * P := by omega
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hcomb)
  have hp1_hi : p1 ≤ 540 := by
    by_contra hgt
    exact ο (a1 := 541) (a2 := 541) (a3 := 541) (a4 := 541) hAb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
  have hp2_hi : p2 ≤ 564 := by
    by_contra hgt
    exact ο (a1 := 479) (a2 := 565) (a3 := 565) (a4 := 565) hAb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
  have hp3_hi : p3 ≤ 613 := by
    by_contra hgt
    exact ο (a1 := 479) (a2 := 487) (a3 := 614) (a4 := 614) hAb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
  have hp4_hi : p4 ≤ 818 := by
    by_contra hgt
    exact ο (a1 := 479) (a2 := 487) (a3 := 491) (a4 := 819) hAb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
  -- Exponent restriction from n < 10^21
  obtain ⟨d0, rfl⟩ := Nat.exists_eq_add_of_le' he0
  obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e1 by omega)
  obtain ⟨d2, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e2 by omega)
  obtain ⟨d3, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e3 by omega)
  obtain ⟨d4, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ e4 by omega)
  set m0 := 315 * 463 * p1 * p2
  set nsqf := m0 * p3 * p4
  set k := 463 ^ d0 * p1 ^ d1 * p2 ^ d2 * p3 ^ d3 * p4 ^ d4
  have hn_nsqf : n = nsqf * k := by
    rw [hn_eq]; simp only [nsqf, m0, k, pow_succ]; ring
  have hnsqf_lo : 315 * 463 * 479 * 487 * 491 * 493 ≤ nsqf := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left (315 * 463) hp1_lo) hp2_lo
    have h2 := Nat.mul_le_mul h1 hp3_lo
    exact Nat.mul_le_mul h2 hp4_lo
  have hnsqf_pos : 0 < nsqf := by positivity
  have hd_sum : d0 + d1 + d2 + d3 + d4 ≤ 1 := by
    by_contra hgt
    have hk_ge : 463 ^ 2 ≤ k := by
      calc 463 ^ 2 ≤ 463 ^ (d0 + d1 + d2 + d3 + d4) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 463 ^ d0 * 463 ^ d1 * 463 ^ d2 * 463 ^ d3 * 463 ^ d4 := by simp [pow_add, mul_assoc]
        _ ≤ 463 ^ d0 * p1 ^ d1 * p2 ^ d2 * p3 ^ d3 * p4 ^ d4 := by
          gcongr <;> omega
    have hbig : 10 ^ 21 ≤ n := by
      rw [hn_nsqf]
      have hnum : 10 ^ 21 ≤ (315 * 463 * 479 * 487 * 491 * 493) * 463 ^ 2 := by norm_num
      exact hnum.trans (Nat.mul_le_mul hnsqf_lo hk_ge)
    omega
  -- Excess E = sdiv n - 2 * n bounds
  set E := β n - 2 * n
  have hE_mod : E % 12 = 6 := by
    have h12_sdiv : 12 ∣ β n := by
      rw [hsdiv_n]
      exact ⟨52 * β (463 ^ (d0 + 1)) * β (p1 ^ (d1 + 1)) * β (p2 ^ (d2 + 1)) *
        β (p3 ^ (d3 + 1)) * β (p4 ^ (d4 + 1)), by ring⟩
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact ⟨105 * 463 ^ (d0 + 1) * p1 ^ (d1 + 1) * p2 ^ (d2 + 1) * p3 ^ (d3 + 1) * p4 ^ (d4 + 1),
        by ring⟩
    have hodd_n : Odd n := by
      rw [hn_eq]
      refine (((((by decide : Odd 315).mul ((by decide : Odd 463).pow)).mul
        hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
    obtain ⟨u, hu⟩ := h12_sdiv
    obtain ⟨v, hv⟩ := h3_n
    obtain ⟨w, hw⟩ := hodd_n
    omega
  have hE_lt : 232 * E < nsqf := by
    have hsq : ∀ {q m : ℕ}, q.Prime → 463 ≤ q → m.Coprime q → nsqf = m * q → n = m * q ^ 2 →
        232 * E < nsqf := fun {q m} hq hqlo hcop hmq hmq2 => by
      have hprop : nsqf ∈ n.properDivisors := Nat.mem_properDivisors.2
        ⟨⟨q, by rw [hmq2, hmq]; ring⟩,
          by rw [hmq2, hmq, sq, ← mul_assoc]; exact lt_mul_of_one_lt_right (by omega) (by omega)⟩
      have hb := α4 hq hqlo hcop (by rw [← hmq]; exact hdef nsqf hprop) (by omega)
      simpa only [E, ← hmq2, ← hmq] using hb
    have hd_cases :
        (d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0) ∨
        (d0 = 1 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0) ∨
        (d0 = 0 ∧ d1 = 1 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0) ∨
        (d0 = 0 ∧ d1 = 0 ∧ d2 = 1 ∧ d3 = 0 ∧ d4 = 0) ∨
        (d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 1 ∧ d4 = 0) ∨
        (d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 1) := by omega
    rcases hd_cases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · -- Case A: squarefree exponents
      have hn_eq0 : n = nsqf := by rw [hn_nsqf]; simp [k]
      have hs0 : β n = 624 * 464 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        rw [hsdiv_n]
        simp only [zero_add, pow_one, ψ h463p, ψ hp1_prime,
          ψ hp2_prime, ψ hp3_prime, ψ hp4_prime]
      have r1 := Δ hp1_lo
      have r2 := Δ hp2_lo
      have r3 := Δ hp3_lo
      have r4 := Δ hp4_lo
      have r1234 := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
      have hnum : 232 * (624 * 464 * 480 * 488 * 492 * 494) <
          465 * (315 * 463 * 479 * 487 * 491 * 493) := by norm_num
      have hprod : 232 * β n < 465 * nsqf := by
        rw [hs0]
        have hstep1 : 232 * (624 * 464 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
            (479 * 487 * 491 * 493) ≤
            232 * (624 * 464 * 480 * 488 * 492 * 494) * (p1 * p2 * p3 * p4) := by
          have hmul := Nat.mul_le_mul_left (232 * 624 * 464) r1234
          have e1 : 232 * (624 * 464 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
              (479 * 487 * 491 * 493) =
              232 * 624 * 464 * (((479 * (p1 + 1)) * (487 * (p2 + 1))) *
                ((491 * (p3 + 1)) * (493 * (p4 + 1)))) := by ring
          have e2 : 232 * (624 * 464 * 480 * 488 * 492 * 494) * (p1 * p2 * p3 * p4) =
              232 * 624 * 464 * (((480 * p1) * (488 * p2)) * ((492 * p3) * (494 * p4))) := by ring
          rw [e1, e2]; exact hmul
        have hstep2 : 232 * (624 * 464 * 480 * 488 * 492 * 494) * (p1 * p2 * p3 * p4) <
            465 * nsqf * (479 * 487 * 491 * 493) := by
          have : 465 * nsqf * (479 * 487 * 491 * 493) =
              465 * (315 * 463 * 479 * 487 * 491 * 493) * (p1 * p2 * p3 * p4) := by
            simp only [nsqf, m0]; ring
          rw [this]
          exact Nat.mul_lt_mul_of_pos_right hnum (by positivity)
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hstep1 hstep2)
      omega
    · exact hsq h463p (by omega)
        ((((c315_463.mul_left c463_1.symm).mul_left c463_2.symm).mul_left c463_3.symm).mul_left c463_4.symm)
        (by simp only [nsqf, m0]; ring) (by rw [hn_eq]; ring)
    · exact hsq hp1_prime (by omega)
        ((((c315_1.mul_left c463_1).mul_left c1_2.symm).mul_left c1_3.symm).mul_left c1_4.symm)
        (by simp only [nsqf, m0]; ring) (by rw [hn_eq]; ring)
    · exact hsq hp2_prime (by omega)
        ((((c315_2.mul_left c463_2).mul_left c1_2).mul_left c2_3.symm).mul_left c2_4.symm)
        (by simp only [nsqf, m0]; ring) (by rw [hn_eq]; ring)
    · exact hsq hp3_prime (by omega)
        ((((c315_3.mul_left c463_3).mul_left c1_3).mul_left c2_3).mul_left c3_4.symm)
        (by simp only [nsqf, m0]; ring) (by rw [hn_eq]; ring)
    · exact hsq hp4_prime (by omega)
        ((((c315_4.mul_left c463_4).mul_left c1_4).mul_left c2_4).mul_left c3_4)
        (by simp only [nsqf, m0]) (by rw [hn_eq]; ring)
  -- Dense subset S5 ⊆ n.properDivisors
  rcases α3 hp1_prime hp2_prime hp3_prime hp4_prime
      hp1_lo hp1_hi hp2_lo hp2_hi (by omega) hp3_lo hp3_hi (by omega)
      hp4_lo hp4_hi (by omega) with ⟨S5, hS5_d, hS5_gt, hS5_prop⟩
  have hnsqf_dvd_n : nsqf ∣ n := ⟨k, hn_nsqf⟩
  have hnsqf_le_n : nsqf ≤ n := Nat.le_of_dvd hnpos hnsqf_dvd_n
  have hS5_sub : S5 ⊆ n.properDivisors := fun x hx =>
    let ⟨hd, hlt⟩ := hS5_prop x hx
    Nat.mem_properDivisors.2 ⟨dvd_trans hd hnsqf_dvd_n, lt_of_lt_of_le hlt hnsqf_le_n⟩
  have hS5_ge : E + 318 ≤ ∑ x ∈ S5, x := by
    have hgt : nsqf < 180 * ∑ x ∈ S5, x := hS5_gt
    omega
  -- Realize E as a subset sum of n.properDivisors
  have hHasE : ε n.properDivisors E := by
    by_cases hElo : E < 318
    · rcases τ (Or.inr (Or.inr (Or.inl ⟨by omega, hE_mod⟩))) with ⟨T, hT, hTsum⟩
      refine ⟨T, fun d hd => ?_, hTsum⟩
      have hd315 := Nat.dvd_of_mem_divisors (hT hd)
      have hdle := Nat.le_of_dvd (by decide) hd315
      have h315_dvd_n : 315 ∣ n := ⟨463 ^ (d0 + 1) * p1 ^ (d1 + 1) * p2 ^ (d2 + 1) *
        p3 ^ (d3 + 1) * p4 ^ (d4 + 1), by rw [hn_eq]; ring⟩
      exact Nat.mem_properDivisors.2 ⟨dvd_trans hd315 h315_dvd_n, by omega⟩
    · rcases hS5_d E (by omega) hS5_ge with ⟨T, hT, hTsum⟩
      exact ⟨T, hT.trans hS5_sub, hTsum⟩
  -- Complement T in n.properDivisors to prove n.Pseudoperfect
  rcases hHasE with ⟨T, hT, hTsum⟩
  apply hweird.2
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff hT (f := id)
  simp only [id] at hsd
  have hseq := α5 hnpos
  omega

end Erdos470H2Analytic

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2]
  intro xs ys ⟨hslots, hys, hlen⟩ _ hbound hweird hdef
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, e0⟩, _ | _⟩⟩⟩⟩
  · cases hslots
  · cases hslots with | cons _ h => cases h
  · cases hslots with | cons _ h => cases h with | cons _ h => cases h
  · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  swap
  · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases hslots with _ | ⟨⟨_, ha0, _, hb0⟩, h1⟩
  rcases h1 with _ | ⟨⟨_, ha1, _, hb1⟩, h2⟩
  rcases h2 with _ | ⟨⟨_, ha2, _, hb2⟩, h3⟩
  rcases h3 with _ | ⟨⟨_, ha3, he0, _⟩, _⟩
  have ha0' : a0 = 3 := ha0.symm
  have hb0' : b0 = 2 := (hb0 rfl).symm
  have ha1' : a1 = 5 := ha1.symm
  have hb1' : b1 = 1 := (hb1 rfl).symm
  have ha2' : a2 = 7 := ha2.symm
  have hb2' : b2 = 1 := (hb2 rfl).symm
  have ha3' : a3 = 463 := ha3.symm
  subst ha0'; subst hb0'; subst ha1'; subst hb1'; subst ha2'; subst hb2'; subst ha3'
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen
  any_goals omega
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hp1_469, _, hp1_prime, hp1_odd, he1,
    hp2_ge, _, hp2_prime, hp2_odd, he2,
    hp3_ge, _, hp3_prime, hp3_odd, he3,
    hp4_ge, _, hp4_prime, hp4_odd, he4, _⟩
  have hn_eq :
      ((([(3, 2), (5, 1), (7, 1), (463, e0)] ++ [(p1, e1), (p2, e2), (p3, e3), (p4, e4)]).map
        fun x : ℕ × ℕ => x.1 ^ x.2).prod) =
      315 * 463 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470H2Analytic.β8 he0 he1 he2 he3 he4
    hp1_469 hp2_ge hp3_ge hp4_ge hp1_prime hp2_prime hp3_prime hp4_prime
    hp1_odd hp2_odd hp3_odd hp4_odd hn_eq hbound hweird hdef
