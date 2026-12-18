import FormalConjectures.ErdosProblems.«535»
import Mathlib

/-!
# Erdős 535: separating the squarefree semiprimes

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos535_erdos_535_variants_first_open_case_R3

open Filter Real

/-- Squarefree semiprimes, regarded as edges between two distinct primes.
Three edges through a vertex or three disjoint edges would give a forbidden
triple. The endpoints of a maximal matching thus cover all edges using at
most four vertices of degree at most two. -/
def H1 : Prop :=
  ∀ A : Finset ℕ,
    (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p * q) →
    (∀ S ⊆ A, S.card = 3 →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) →
    A.card ≤ 8

/-- The complementary asymptotic problem, with squarefree semiprimes excluded. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p * q)) →
      (∀ S ⊆ A, S.card = 3 →
        ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) →
      (A.card : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ)))

/-- Once `log x > 1`, increasing the constant by `log 9` multiplies the
bound by at least nine, enough to absorb the eight extra elements. -/
lemma absorb_eight {x c : ℝ} (hx : 0 < x) (hlx : 1 < log x) (hc : 0 < c) :
    8 + x ^ (c / log (log x)) ≤ x ^ ((c + log 9) / log (log x)) := by
  have hd : 0 < log (log x) := log_pos hlx
  have hd' : log (log x) ≤ log x := by
    have h := log_le_sub_one_of_pos (show 0 < log x by linarith)
    linarith
  have h9 : 0 ≤ log (9 : ℝ) := log_nonneg (by norm_num)
  have hmul : log 9 * log (log x) ≤ log 9 * log x :=
    mul_le_mul_of_nonneg_left hd' h9
  have hexp : log 9 ≤ log x * (log 9 / log (log x)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm (log x) (log 9)]
    exact hmul
  have hfactor : (9 : ℝ) ≤ x ^ (log 9 / log (log x)) := by
    calc
      (9 : ℝ) = exp (log 9) := (exp_log (by norm_num)).symm
      _ ≤ x ^ (log 9 / log (log x)) := by
        rw [rpow_def_of_pos hx]
        exact exp_le_exp.mpr hexp
  have hx1 : 1 ≤ x := by
    by_contra! h
    have hn := (log_nonpos_iff hx.le).2 h.le
    linarith
  have hpow : 1 ≤ x ^ (c / log (log x)) :=
    one_le_rpow hx1 (div_nonneg hc.le hd.le)
  rw [add_div, rpow_add hx]
  calc
    8 + x ^ (c / log (log x)) ≤ x ^ (c / log (log x)) * 9 := by linarith
    _ ≤ x ^ (c / log (log x)) * x ^ (log 9 / log (log x)) :=
      mul_le_mul_of_nonneg_left hfactor (by linarith)

theorem main : H1 → H2 → type_of% @Erdos535.erdos_535.variants.first_open_case := by
  classical
  intro h1 h2
  obtain ⟨c, hc, hbound⟩ := h2
  refine ⟨c + log 9, add_pos_of_pos_of_nonneg hc (log_nonneg (by norm_num)), ?_⟩
  have hlarge : ∀ᶠ N : ℕ in atTop, max 1 (exp 1) < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hbound, hlarge] with N hN hbig
  have hx : 0 < (N : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hbig)
  have hlx : 1 < log (N : ℝ) := (lt_log_iff_exp_lt hx).2
    (lt_of_le_of_lt (le_max_right _ _) hbig)
  suffices hs : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ S ⊆ A, S.card = 3 →
        ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) →
      (A.card : ℝ) ≤ 8 + (N : ℝ) ^ (c / log (log (N : ℝ))) by
    refine le_trans ?_ (absorb_eight hx hlx hc)
    have hb : 0 ≤ 8 + (N : ℝ) ^ (c / log (log (N : ℝ))) := by positivity
    rw [← Nat.le_floor_iff hb]
    unfold Erdos535.f
    apply csSup_le
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      intro S hS hs3
      have hzero := Finset.card_le_card hS
      rw [hs3, Finset.card_empty] at hzero
      omega
    · rintro k ⟨A, hsub, hgcd, rfl⟩
      exact (Nat.le_floor_iff hb).2 (hs A hsub hgcd)
  intro A hsub hgcd
  let P (a : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p * q
  let B := A.filter P
  let C := A.filter fun a => ¬ P a
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hB : B.card ≤ 8 := h1 B (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun S hS => hgcd S (hS.trans hBA))
  have hC : (C.card : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) :=
    hN C (hCA.trans hsub) (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun S hS => hgcd S (hS.trans hCA))
  have hcard : B.card + C.card = A.card := Finset.card_filter_add_card_filter_not (s := A) P
  rw [← hcard, Nat.cast_add]
  exact add_le_add (by exact_mod_cast hB) hC

private lemma triple_pairwise_gcd {a b c d : ℕ}
    (hab : Nat.gcd a b = d) (hac : Nat.gcd a c = d) (hbc : Nat.gcd b c = d) :
    (({a, b, c} : Finset ℕ) : Set ℕ).Pairwise (fun x y => Nat.gcd x y = d) := by
  have hba : Nat.gcd b a = d := (Nat.gcd_comm b a).trans hab
  have hca : Nat.gcd c a = d := (Nat.gcd_comm c a).trans hac
  have hcb : Nat.gcd c b = d := (Nat.gcd_comm c b).trans hbc
  intro x hx y hy hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | assumption

private lemma semiprime_eq_mul_of_dvd {a p : ℕ} (hp : p.Prime) (hd : p ∣ a)
    (ha : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ a = q * r) :
    ∃ q : ℕ, q.Prime ∧ a = p * q := by
  obtain ⟨q, r, hq, hr, _, rfl⟩ := ha
  rcases hp.dvd_mul.mp hd with hdq | hdr
  · have eq := (Nat.prime_dvd_prime_iff_eq hp hq).1 hdq
    subst q
    exact ⟨r, hr, rfl⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp hr).1 hdr
    subst r
    exact ⟨q, hq, Nat.mul_comm _ _⟩

/-- The semiprime case is unconditional: greedily choosing edges outside the
prime neighborhoods of the earlier choices would produce a matching of size
three if there were more than eight edges. -/
theorem squarefree_semiprime_case : H1 := by
  classical
  intro A hsemi hadm
  have hforbid {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (gab : Nat.gcd a b = d) (gac : Nat.gcd a c = d) (gbc : Nat.gcd b c = d) : False := by
    have hsub : ({a, b, c} : Finset ℕ) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      rw [Finset.mem_singleton] at hx
      exact hx.symm ▸ hc
    exact hadm _ hsub (Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩)
      ⟨d, triple_pairwise_gcd gab gac gbc⟩
  let D (p : ℕ) := A.filter (p ∣ ·)
  have hD {p : ℕ} (hp : p.Prime) : (D p).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    obtain ⟨haA, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hpb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcA, hpc⟩ := Finset.mem_filter.mp hc
    have hg {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hpx : p ∣ x) (hpy : p ∣ y)
        (hxy : x ≠ y) : Nat.gcd x y = p := by
      obtain ⟨q, hq, rfl⟩ := semiprime_eq_mul_of_dvd hp hpx (hsemi x hx)
      obtain ⟨r, hr, rfl⟩ := semiprime_eq_mul_of_dvd hp hpy (hsemi y hy)
      have hqr : q ≠ r := fun h => hxy (congrArg (p * ·) h)
      rw [Nat.gcd_mul_left, ((Nat.coprime_primes hq hr).2 hqr).gcd_eq_one, mul_one]
    exact hforbid haA hbA hcA hab hac hbc
      (hg haA hbA hpa hpb hab) (hg haA hcA hpa hpc hac) (hg hbA hcA hpb hpc hbc)
  let B (a : ℕ) := A.filter fun x => Nat.gcd a x ≠ 1
  have hB {a : ℕ} (ha : a ∈ A) : (B a).card ≤ 4 := by
    obtain ⟨p, q, hp, hq, _, rfl⟩ := hsemi a ha
    have hsub : B (p * q) ⊆ D p ∪ D q := by
      intro x hx
      obtain ⟨hxA, hg⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union]
      by_contra! h
      have hn (r : ℕ) (hr : x ∉ D r) : ¬ r ∣ x :=
        fun hd => hr (Finset.mem_filter.mpr ⟨hxA, hd⟩)
      have hcop : Nat.Coprime (p * q) x := Nat.coprime_mul_iff_left.mpr
        ⟨hp.coprime_iff_not_dvd.mpr (hn p h.1), hq.coprime_iff_not_dvd.mpr (hn q h.2)⟩
      exact hg hcop.gcd_eq_one
    calc
      (B (p * q)).card ≤ (D p ∪ D q).card := Finset.card_le_card hsub
      _ ≤ (D p).card + (D q).card := Finset.card_union_le _ _
      _ ≤ 4 := by have := hD hp; have := hD hq; omega
  have hself {a : ℕ} (ha : a ∈ A) : a ∈ B a := by
    obtain ⟨p, q, hp, _, _, h⟩ := hsemi a ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    rw [Nat.gcd_self]
    exact Nat.ne_one_iff_exists_prime_dvd.mpr ⟨p, hp, h ▸ dvd_mul_right p q⟩
  by_contra! hA
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (B a).card < A.card by have := hB ha; omega)
  have hcard : (B a ∪ B b).card ≤ 8 :=
    (Finset.card_union_le _ _).trans (by have := hB ha; have := hB hb; omega)
  obtain ⟨c, hc, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt hA)
  have hca : c ∉ B a := fun h => hcn (Finset.mem_union.mpr (Or.inl h))
  have hcb : c ∉ B b := fun h => hcn (Finset.mem_union.mpr (Or.inr h))
  have hg {x y : ℕ} (hy : y ∈ A) (hn : y ∉ B x) : Nat.gcd x y = 1 := by
    by_contra hg
    exact hn (Finset.mem_filter.mpr ⟨hy, hg⟩)
  have hne {x y : ℕ} (hx : x ∈ A) (hn : y ∉ B x) : x ≠ y := by
    rintro rfl
    exact hn (hself hx)
  exact hforbid ha hb hc (hne ha hba) (hne ha hca) (hne hb hcb)
    (hg hb hba) (hg hc hca) (hg hc hcb)

end OMA.R_Erdos535_erdos_535_variants_first_open_case_R3
