import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @NathanNT

-- Ruzsa modeling lemma and dependencies by @Sebastian-J-U.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L52-L270 (via LTS Wiki)
namespace RuzsaModelSJU
open scoped Pointwise Finset

lemma msum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G)
    (T : Multiset G) (hT : ∀ x ∈ T, x ∈ A) : T.sum ∈ Multiset.card T • A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.card_cons, succ_nsmul, Multiset.sum_cons, add_comm a]
    exact Finset.add_mem_add (ih fun x hx => hT x (Multiset.mem_cons_of_mem hx))
      (hT a (by simp))

lemma card_bad_le {q : ℕ} [Fact q.Prime] [NeZero q] (M : ℕ) (d : ZMod q) (hd : d ≠ 0) :
    #(Finset.univ.filter fun l : ZMod q => M ∣ (l * d).val) ≤ q / M + 1 := by
  calc #(Finset.univ.filter fun l : ZMod q => M ∣ (l * d).val)
      ≤ #(Finset.range (q / M + 1)) := by
        apply Finset.card_le_card_of_injOn (fun l : ZMod q => (l * d).val / M)
        · intro l _
          simp only [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt (l * d)).le)
        · intro l hl m hm hlm
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hl hm
          have h1 : (l * d).val = (m * d).val := by
            rw [← Nat.mul_div_cancel' hl, ← Nat.mul_div_cancel' hm]
            simp only at hlm
            rw [hlm]
          exact mul_right_cancel₀ hd (ZMod.val_injective q h1)
    _ = q / M + 1 := Finset.card_range _

lemma exists_good {q M : ℕ} [Fact q.Prime] [NeZero q] (S : Finset ℤ)
    (hS : ∀ d ∈ S, (d : ZMod q) ≠ 0) (hcount : #S * (q / M + 1) < q) :
    ∃ l : ZMod q, ∀ d ∈ S, ¬ M ∣ (l * (d : ZMod q)).val := by
  classical
  let Bad := S.biUnion fun d => Finset.univ.filter fun l : ZMod q => M ∣ (l * (d : ZMod q)).val
  have hBad : #Bad < #(Finset.univ : Finset (ZMod q)) := by
    rw [Finset.card_univ, ZMod.card]
    calc #Bad ≤ ∑ d ∈ S, #(Finset.univ.filter fun l : ZMod q => M ∣ (l * (d : ZMod q)).val) :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ S, (q / M + 1) := Finset.sum_le_sum fun d hd => card_bad_le M _ (hS d hd)
      _ = #S * (q / M + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ < q := hcount
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad
  refine ⟨l, fun d hd hdvd => hl ?_⟩
  exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩

lemma sum_bounds {α : Type*} (g : α → ℕ) (lo hi : ℕ) (T : Multiset α)
    (h : ∀ a ∈ T, lo ≤ g a ∧ g a < hi) :
    Multiset.card T * lo ≤ (T.map g).sum ∧
      (T.map g).sum + Multiset.card T ≤ Multiset.card T * hi := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha := h a (by simp)
    have ih2 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha2 : g a + 1 ≤ hi := ha.2
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    constructor <;> nlinarith [ha.1, ha2, ih2.1, ih2.2]

lemma exists_big_fiber {α : Type*} [DecidableEq α] (A : Finset α) (hA : A.Nonempty)
    (k : ℕ) (hk : 0 < k) (g : α → ℕ) (hg : ∀ a ∈ A, g a < k) :
    ∃ c, #A ≤ k * #(A.filter fun a => g a = c) := by
  have hpos := hA.card_pos
  have h0 : k * ((#A - 1) / k) ≤ #A - 1 := Nat.mul_div_le (#A - 1) k
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := A) (t := Finset.range k) (f := g) (n := (#A - 1) / k)
    (fun a ha => Finset.mem_range.mpr (hg a ha)) (by rw [Finset.card_range]; omega)
  refine ⟨c, ?_⟩
  have h1 : #A - 1 < k * ((#A - 1) / k + 1) := Nat.lt_mul_div_succ (#A - 1) hk
  have h2 : k * ((#A - 1) / k + 1) ≤ k * #(A.filter fun a => g a = c) :=
    Nat.mul_le_mul_left k hc
  omega

lemma map_cast_sum {α R : Type*} [AddCommMonoidWithOne R] (g : α → ℕ) (T : Multiset α) :
    (T.map fun a => ((g a : ℕ) : R)).sum = (((T.map g).sum : ℕ) : R) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

lemma core_le {G : Type*} [AddCommGroup G] [DecidableEq G] {A J : Finset G} {s q n L c : ℕ}
    [NeZero q] (e : G →+ ℤ) (lam : ZMod q) (rep : G → ℕ)
    (hrep : ∀ a, ((rep a : ℕ) : ZMod q) = lam * ((e a : ℤ) : ZMod q))
    (hJA : J ⊆ A) (hJ : ∀ a ∈ J, c * L ≤ rep a ∧ rep a < (c + 1) * L)
    (hsL : s * L < q)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 → ¬ n ∣ (lam * ((e x : ℤ) : ZMod q)).val)
    {T U : Multiset G} (hT : ∀ x ∈ T, x ∈ J) (hU : ∀ x ∈ U, x ∈ J)
    (hTc : Multiset.card T = s) (hUc : Multiset.card U = s)
    (hle : (U.map rep).sum ≤ (T.map rep).sum) :
    (((T.map rep).sum : ℕ) : ZMod n) = (((U.map rep).sum : ℕ) : ZMod n) ↔ T.sum = U.sum := by
  have bT := sum_bounds rep (c * L) ((c + 1) * L) T (fun a ha => hJ a (hT a ha))
  have bU := sum_bounds rep (c * L) ((c + 1) * L) U (fun a ha => hJ a (hU a ha))
  rw [hTc] at bT
  rw [hUc] at bU
  have e1 : s * ((c + 1) * L) = s * (c * L) + s * L := by ring
  have hδ : (T.map rep).sum - (U.map rep).sum < q := by omega
  have hcastq : ∀ V : Multiset G,
      (((V.map rep).sum : ℕ) : ZMod q) = lam * ((e V.sum : ℤ) : ZMod q) := by
    intro V
    induction V using Multiset.induction_on with
    | empty => simp
    | cons a V ih => simp [ih, hrep, mul_add]
  have hTs : T.sum ∈ s • A := by
    have := msum_mem_nsmul A T (fun x hx => hJA (hT x hx))
    rwa [hTc] at this
  have hUs : U.sum ∈ s • A := by
    have := msum_mem_nsmul A U (fun x hx => hJA (hU x hx))
    rwa [hUc] at this
  constructor
  · intro hmod
    by_contra hne
    have hx : T.sum - U.sum ∈ s • A - s • A := Finset.sub_mem_sub hTs hUs
    have hx0 : T.sum - U.sum ≠ 0 := sub_ne_zero.mpr hne
    apply hgood _ hx hx0
    have hcast : ((((T.map rep).sum - (U.map rep).sum : ℕ) : ℕ) : ZMod q) =
        lam * ((e (T.sum - U.sum) : ℤ) : ZMod q) := by
      rw [Nat.cast_sub hle, hcastq, hcastq, map_sub, Int.cast_sub, mul_sub]
    have hval : (lam * ((e (T.sum - U.sum) : ℤ) : ZMod q)).val =
        (T.map rep).sum - (U.map rep).sum := by
      rw [← hcast, ZMod.val_natCast_of_lt hδ]
    rw [hval]
    exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod.symm)
  · intro hsum
    have h1 : (((T.map rep).sum : ℕ) : ZMod q) = (((U.map rep).sum : ℕ) : ZMod q) := by
      rw [hcastq, hcastq, hsum]
    have h2 : q ∣ (T.map rep).sum - (U.map rep).sum :=
      (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1.symm)
    have h3 : (T.map rep).sum - (U.map rep).sum = 0 := Nat.eq_zero_of_dvd_of_lt h2 hδ
    have h4 : (T.map rep).sum = (U.map rep).sum := by omega
    rw [h4]

lemma core {G : Type*} [AddCommGroup G] [DecidableEq G] {A J : Finset G} {s q n L c : ℕ}
    [NeZero q] (e : G →+ ℤ) (lam : ZMod q) (rep : G → ℕ)
    (hrep : ∀ a, ((rep a : ℕ) : ZMod q) = lam * ((e a : ℤ) : ZMod q))
    (hJA : J ⊆ A) (hJ : ∀ a ∈ J, c * L ≤ rep a ∧ rep a < (c + 1) * L)
    (hsL : s * L < q)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 → ¬ n ∣ (lam * ((e x : ℤ) : ZMod q)).val)
    (T U : Multiset G) (hT : ∀ x ∈ T, x ∈ J) (hU : ∀ x ∈ U, x ∈ J)
    (hTc : Multiset.card T = s) (hUc : Multiset.card U = s) :
    (T.map fun a => ((rep a : ℕ) : ZMod n)).sum = (U.map fun a => ((rep a : ℕ) : ZMod n)).sum ↔
      T.sum = U.sum := by
  rw [map_cast_sum, map_cast_sum]
  rcases le_total (U.map rep).sum (T.map rep).sum with h | h
  · exact core_le e lam rep hrep hJA hJ hsL hgood hT hU hTc hUc h
  · rw [eq_comm, eq_comm (a := T.sum)]
    exact core_le e lam rep hrep hJA hJ hsL hgood hU hT hUc hTc h

lemma model_exists {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (hA : A.Nonempty) (s : ℕ) (hs : 0 < s) (e : G →+ ℤ)
    (he : ∀ x ∈ s • A - s • A, x ≠ 0 → e x ≠ 0)
    (htf : ∀ a b : G, s • a = s • b → a = b) :
    ∃ (J : Finset G) (f : G → ZMod (2 * #(s • A - s • A))), J ⊆ A ∧ #A ≤ 2 * s * #J ∧
      IsAddFreimanIso s (J : Set G) ((J.image f : Finset _) : Set (ZMod (2 * #(s • A - s • A)))) f := by
  have hDne : (s • A - s • A).Nonempty := (hA.nsmul).sub (hA.nsmul)
  have hN : 0 < #(s • A - s • A) := hDne.card_pos
  obtain ⟨q, hq1, hqp⟩ := Nat.exists_infinite_primes
    (2 * #(s • A - s • A) + 2 * s + (s • A - s • A).sup (fun x => (e x).natAbs) + 1)
  have _ : Fact q.Prime := ⟨hqp⟩
  have _ : NeZero q := ⟨hqp.ne_zero⟩
  let S : Finset ℤ := ((s • A - s • A).filter fun x => e x ≠ 0).image e
  have hS : ∀ d ∈ S, (d : ZMod q) ≠ 0 := by
    intro d hd h0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter] at hx
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (e x) q).mp h0
    have hle : (e x).natAbs ≤ (s • A - s • A).sup (fun x => (e x).natAbs) :=
      Finset.le_sup (f := fun x => (e x).natAbs) hx.1
    have hlt : (e x).natAbs < (q : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      omega
    exact hx.2 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
  have hSN : #S ≤ #(s • A - s • A) := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hcount : #S * (q / (2 * #(s • A - s • A)) + 1) < q := by
    have h1 : 2 * #(s • A - s • A) * (q / (2 * #(s • A - s • A))) ≤ q :=
      Nat.mul_div_le q (2 * #(s • A - s • A))
    have h2 : #S * (q / (2 * #(s • A - s • A)) + 1) ≤
        #(s • A - s • A) * (q / (2 * #(s • A - s • A)) + 1) := Nat.mul_le_mul_right _ hSN
    nlinarith
  obtain ⟨lam, hlam⟩ := exists_good (M := 2 * #(s • A - s • A)) S hS hcount
  have hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (2 * #(s • A - s • A)) ∣ (lam * ((e x : ℤ) : ZMod q)).val := fun x hx hx0 =>
    hlam (e x) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, he x hx hx0⟩))
  have hq2s : q < 2 * s * (q / (2 * s) + 1) := Nat.lt_mul_div_succ q (by omega)
  have hsL : s * (q / (2 * s) + 1) < q := by
    have h1 : 2 * s * (q / (2 * s)) ≤ q := Nat.mul_div_le q (2 * s)
    nlinarith
  obtain ⟨c, hc⟩ := exists_big_fiber A hA (2 * s) (by omega)
    (fun a => (lam * ((e a : ℤ) : ZMod q)).val / (q / (2 * s) + 1)) (by
      intro a _
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
      exact (ZMod.val_lt _).trans hq2s)
  let J := A.filter fun a => (lam * ((e a : ℤ) : ZMod q)).val / (q / (2 * s) + 1) = c
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJ : ∀ a ∈ J, c * (q / (2 * s) + 1) ≤ (lam * ((e a : ℤ) : ZMod q)).val ∧
      (lam * ((e a : ℤ) : ZMod q)).val < (c + 1) * (q / (2 * s) + 1) := by
    intro a ha
    have hac := (Finset.mem_filter.mp ha).2
    constructor
    · rw [← hac]
      exact Nat.div_mul_le_self _ _
    · rw [← hac]
      have := Nat.lt_mul_div_succ ((lam * ((e a : ℤ) : ZMod q)).val)
        (show 0 < q / (2 * s) + 1 from Nat.succ_pos _)
      exact lt_of_lt_of_eq this (Nat.mul_comm _ _)
  have key := core (n := 2 * #(s • A - s • A)) e lam (fun a => (lam * ((e a : ℤ) : ZMod q)).val)
    (fun a => ZMod.natCast_zmod_val _) hJA hJ hsL hgood
  refine ⟨J, fun a => (((lam * ((e a : ℤ) : ZMod q)).val : ℕ) : ZMod (2 * #(s • A - s • A))),
    hJA, hc, ?_⟩
  refine ⟨⟨fun a ha => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha)),
    ?_, fun b hb => ?_⟩, ?_⟩
  · intro a ha b hb hab
    have h := (key (Multiset.replicate s a) (Multiset.replicate s b)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact ha)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hb)
      (Multiset.card_replicate _ _) (Multiset.card_replicate _ _)).mp (by
        simp only [Multiset.map_replicate, Multiset.sum_replicate]
        exact congrArg (fun z => s • z) hab)
    simp only [Multiset.sum_replicate] at h
    exact htf a b h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro T U hT hU hTc hUc
    exact key T U (fun x hx => hT hx) (fun x hx => hU hx) hTc hUc
end RuzsaModelSJU

open Finset
open scoped Pointwise

-- Adapt the orientation argument of LTS Wiki declaration 2292285 to return a positive step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R60.H3.R1.H1.R2.H1.R1.H2.lean#L6-L113 (via LTS Wiki)
private lemma positiveAP {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ) (s : ℕ → ℕ)
    (hs : ∀ i, i < k → s i ∈ S) (he0 : (s 1 : ℤ) - s 0 ≠ 0)
    (hrec : ∀ i, i + 2 < k → (s (i+2) : ℤ) + s i = 2 * s (i+1)) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i*e ∈ S := by
  have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
    have : ∀ i, i + 1 < k → ((s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) ∧
        (s (i+1) : ℤ) = s 0 + (i+1:ℕ) * ((s 1 : ℤ) - s 0)) := by
      intro i
      induction i with
      | zero => intro _; constructor <;> push_cast <;> ring
      | succ n ih =>
        intro hn
        obtain ⟨a, b⟩ := ih (by omega)
        refine ⟨b, ?_⟩
        have := hrec n (by omega)
        push_cast at *
        nlinarith
    intro i hi
    by_cases h : i + 1 < k
    · exact (this i h).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      have := (this j (by omega)).2
      exact_mod_cast this
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · refine ⟨s (k-1), (-((s 1 : ℤ) - s 0)).toNat, by omega, fun n hn => ?_⟩
    have h1 := hlin (k-1) (by omega)
    have h2 := hlin (k-1-n) (by omega)
    have h3 : ((k-1-n:ℕ):ℤ) = (k:ℤ)-1-n := by omega
    have h4 : (((k-1:ℕ)):ℤ) = (k:ℤ)-1 := by omega
    have h5 : (((-((s 1 : ℤ) - s 0)).toNat : ℕ) : ℤ) = -((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s (k-1-n) = s (k-1) + n * (-((s 1 : ℤ) - s 0)).toNat := by
      zify
      rw [h2, h1, h5, h3, h4]; ring
    rw [← this]
    exact hs _ (by omega)
  · refine ⟨s 0, ((s 1 : ℤ) - s 0).toNat, by omega, fun n hn => ?_⟩
    have h2 := hlin n hn
    have h5 : ((((s 1 : ℤ) - s 0).toNat : ℕ) : ℤ) = ((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s n = s 0 + n * ((s 1 : ℤ) - s 0).toNat := by
      zify
      rw [h2, h5]
    rw [← this]
    exact hs _ hn

-- Directly controlling the two-fold difference set gives exponent four.
open scoped NNRat in
private lemma modulus_bound {T : Finset ℤ} (hne : T.Nonempty)
    {D : ℝ} (hdbl : ((T + T).card : ℝ) ≤ D * T.card) :
    (((2 : ℕ) • T - (2 : ℕ) • T).card : ℝ) ≤ D^4 * T.card := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hne T 2 2
  have raise {x y : ℚ≥0} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
  have hc : (((2 : ℕ) • T - (2 : ℕ) • T).card : ℝ) ≤
      (((T + T).card : ℝ) / T.card)^4 * T.card := by
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using raise h
  have hr := (div_le_iff₀ (by exact_mod_cast hne.card_pos : (0 : ℝ) < T.card)).mpr hdbl
  exact hc.trans (by gcongr)

-- Two consecutive periods of representatives keep at least half the input.
-- A progression meeting three or more positions has step strictly below m.
private lemma liftPeriodic {A : Finset ℕ} {m : ℕ} [NeZero m]
    (ha : 2 ≤ A.card) (J : Finset ℤ) (f : ℤ → ZMod m)
    (hj : J ⊆ A.image (Nat.cast : ℕ → ℤ))
    (hf : IsAddFreimanIso 2 (J : Set ℤ) (J.image f : Set (ZMod m)) f)
    (S : Finset ℕ) (hS : S ⊆ range (2*m))
    (hper : ∀ x ∈ S, (x : ZMod m) ∈ J.image f)
    (k a d : ℕ) (hd : 0 < d) (hap : ∀ i < k, a + i*d ∈ S) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i*e ∈ A := by
  by_cases hk : k < 3
  · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp ha
    have pair (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
        ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i*e ∈ A := by
      refine ⟨x,y-x,by omega,?_⟩
      intro i hi
      obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
      · simpa using hx
      · simpa [Nat.add_sub_of_le hxy.le] using hy
    rcases lt_or_gt_of_ne hxy with h|h
    · exact pair _ _ hx hy h
    · exact pair _ _ hy hx h
  have hdlt : d < m := by
    have := mem_range.mp (hS (hap 2 (by omega)))
    omega
  have pick (i : ℕ) : ∃ x : ℕ, i < k →
      x ∈ A ∧ (x : ℤ) ∈ J ∧ f (x : ℤ) = ((a + i*d : ℕ) : ZMod m) := by
    by_cases hi : i < k
    · obtain ⟨z,hz,hz'⟩ := mem_image.mp (hper _ (hap i hi))
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj hz)
      exact ⟨x, fun _ => ⟨hx,hz,hz'⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose s hs using pick
  have he : (s 1 : ℤ) - s 0 ≠ 0 := by
    intro hab
    have hab' : s 1 = s 0 := by omega
    have h := (hs 1 (by omega)).2.2
    rw [hab', (hs 0 (by omega)).2.2] at h
    have hz : (d : ZMod m) = 0 := by simpa using h.symm
    exact hdlt.not_ge (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d m).mp hz))
  apply positiveAP (by omega : 3 ≤ k) A s (fun i hi => (hs i hi).1) he
  intro i hi
  obtain ⟨_,h0,e0⟩ := hs i (by omega)
  obtain ⟨_,h1,e1⟩ := hs (i+1) (by omega)
  obtain ⟨_,h2,e2⟩ := hs (i+2) hi
  rw [two_mul]
  apply ((isAddFreimanIso_two.mp hf).2 _ h2 _ h0 _ h1 _ h1).mp
  rw [e2, e0, e1]
  push_cast
  ring

open Real

private lemma logCost (b s : ℝ) (hb : 2 ≤ b) (hbs : b ≤ 2*s)
    (hs : 131072 ≤ log s) : 4 * (log b ^ 40) ^ 4 * b ≤ s * log s ^ 170 := by
  have hs0 : 1 ≤ s := by linarith
  have hc : log b ≤ 2 * log s := by
    have hu := Real.log_le_log (by linarith : 0 < b) hbs
    rw [Real.log_mul (by norm_num) (by linarith)] at hu
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : 8 * (2 : ℝ)^160 ≤ log s ^ 10 := by
    exact le_trans (show 8 * (2 : ℝ)^160 ≤ (131072 : ℝ)^10 by norm_num)
      (pow_le_pow_left₀ (by norm_num) hs _)
  have hl := Real.log_nonneg (by linarith : 1 ≤ b)
  have hu := Real.log_nonneg hs0
  calc
    _ ≤ 4 * ((2 * log s) ^ 40) ^ 4 * (2*s) := by gcongr
    _ = s * log s ^ 160 * (8 * 2 ^ 160) := by ring
    _ ≤ s * log s ^ 160 * log s ^ 10 := by gcongr
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H2_R1.H1 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp 131072)
  refine ⟨2 * (L+1), ?_⟩
  intro B hB hdbl
  have ha : 2 ≤ B.card := by omega
  have h : B.Nonempty := card_pos.mp (by omega)
  let e := Nat.castAddMonoidHom ℤ
  let T := B.image e
  have hn : T.Nonempty := h.image e
  have hinj : Function.Injective e := by
    intro x y he
    change (x : ℤ) = y at he
    exact_mod_cast he
  have hc : T.card = B.card := card_image_of_injective B hinj
  have hT : ((T + T).card : ℝ) ≤ log B.card ^ 40 * T.card := by
    rw [hc, show T + T = (B + B).image e by rw [Finset.image_add], card_image_of_injective _ hinj]
    rwa [mul_comm]
  let m := 2 * ((2 : ℕ) • T - (2 : ℕ) • T).card
  have hm : 0 < m := Nat.mul_pos (by decide) ((hn.nsmul).sub (hn.nsmul)).card_pos
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨J,f,hj,hsize,hf⟩ := RuzsaModelSJU.model_exists T hn 2 (by decide)
    (AddMonoidHom.id ℤ) (fun _ _ h => h) (by intro a b he; rw [two_nsmul,two_nsmul] at he; omega)
  let U := J.image (fun z => (f z).val)
  let V := U.image (fun x => x + m)
  let S := U ∪ V
  have small : ∀ x ∈ U, x < m := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ZMod.val_lt _
  have sub : S ⊆ range (2*m) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hu|hv
    · have := small x hu
      omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      have := small y hy
      omega
  have hz : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have := small _ hx
    omega
  have hcard : S.card = 2 * J.card := by
    have hg : Set.InjOn (fun z => (f z).val) J := by
      intro x hx y hy he
      exact hf.bijOn.injOn hx hy (ZMod.val_injective m he)
    have hu : U.card = J.card := card_image_of_injOn hg
    have hv : V.card = U.card := card_image_of_injective U (fun _ _ he => Nat.add_right_cancel he)
    rw [card_union_of_disjoint hz, hv, hu, two_mul]
  have hbs : B.card ≤ 2*S.card := by omega
  have per : ∀ x ∈ S, (x : ZMod m) ∈ J.image f := by
    have castU : ∀ x ∈ U, (x : ZMod m) ∈ J.image f := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rw [ZMod.natCast_zmod_val]
      exact mem_image_of_mem _ hz
    intro x hx
    rcases mem_union.mp hx with hu|hv
    · exact castU x hu
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      simpa using castU y hy
  refine ⟨2*m, S, sub, hbs, ?_, liftPeriodic ha J f hj hf S sub per⟩
  have hlog : 131072 ≤ Real.log S.card := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < S.card by omega))]
    exact hL.le.trans (by exact_mod_cast (show L ≤ S.card by omega))
  have cost := logCost B.card S.card (by exact_mod_cast ha) (by exact_mod_cast hbs) hlog
  apply le_trans _ cost
  dsimp [m]
  push_cast
  have hmod := modulus_bound hn hT
  rw [hc] at hmod
  linarith only [hmod]
