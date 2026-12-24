import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1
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

-- Constant successive differences in the integers allow either orientation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R60.H3.R1.H1.R2.H1.R1.H2.lean#L6-L113 (via LTS Wiki)
private lemma linearFree {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (s : ℕ → ℕ)
    (hs : ∀ i, i < k → s i ∈ S) (he0 : (s 1 : ℤ) - s 0 ≠ 0)
    (hrec : ∀ i, i + 2 < k → (s (i+2) : ℤ) + s i = 2 * s (i+1)) : False := by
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
  have hAP : ∀ a d : ℕ, 0 < d → (∀ n, n < k → a + n * d ∈ S) → False := by
    intro a d hd h
    have hset : {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} =
        (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, smul_eq_mul]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hsub : {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} ⊆ (S : Set ℕ) := by
      rintro _ ⟨n, hn, rfl⟩
      simpa using h n (by exact_mod_cast hn)
    have hcard : ENat.card {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} = (k : ℕ∞) := by
      rw [hset]
      show Set.encard _ = _
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective, Finset.card_range]
      intro m n hmn
      simp only at hmn
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have := hfree _ hsub ⟨a, d, hcard, rfl⟩
    have h3 : (3 : ℕ∞) ≤ k := by exact_mod_cast hk
    have h4 : (k : ℕ∞) ≤ 1 := this
    have : (3 : ℕ∞) ≤ 1 := h3.trans h4
    exact absurd this (by decide)
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · refine hAP (s (k-1)) (-((s 1 : ℤ) - s 0)).toNat (by omega) (fun n hn => ?_)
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
  · refine hAP (s 0) ((s 1 : ℤ) - s 0).toNat (by omega) (fun n hn => ?_)
    have h2 := hlin n hn
    have h5 : ((((s 1 : ℤ) - s 0).toNat : ℕ) : ℤ) = ((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s n = s 0 + n * ((s 1 : ℤ) - s 0).toNat := by
      zify
      rw [h2, h5]
    rw [← this]
    exact hs _ hn

-- Progression transfer shared with the proof of the separate fourfold sumset bound.
-- A progression among canonical representatives gives adjacent midpoint
-- equations in the cyclic group. The isomorphism reflects each such equation.
private lemma liftFree {A : Finset ℕ} {m : ℕ} [NeZero m]
    (J : Finset ℤ) (f : ℤ → ZMod m)
    (hj : J ⊆ A.image (Nat.cast : ℕ → ℤ))
    (hf : IsAddFreimanIso 2 (J : Set ℤ) (J.image f : Set (ZMod m)) f)
    (k : ℕ) (hk : 4 ≤ k) (hfree : (A : Set ℕ).IsAPOfLengthFree k) :
    ((J.image fun z => (f z).val + 1 : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro U hu hU
  obtain ⟨a,d,cardU,eq⟩ := hU
  by_cases hd : d = 0
  · have hs : U ⊆ {a} := by
      rw [eq]
      rintro _ ⟨n,_,rfl⟩
      simp [hd]
    rw [← cardU, ENat.card_coe_set_eq]
    exact (Set.encard_mono hs).trans_eq (Set.encard_singleton a)
  have pick (i : ℕ) : ∃ x : ℕ, i < k →
      x ∈ A ∧ (x : ℤ) ∈ J ∧ (f (x : ℤ)).val + 1 = a + i*d := by
    by_cases hi : i < k
    · have h : a + i*d ∈ U := by
        rw [eq]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      obtain ⟨z,hz,hz'⟩ := mem_image.mp (hu h)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj hz)
      exact ⟨x, fun _ => ⟨hx,hz,hz'⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose s hs using pick
  have he : (s 1 : ℤ) - s 0 ≠ 0 := by
    intro hab
    have hab' : s 1 = s 0 := by omega
    have h := (hs 1 (by omega)).2.2
    rw [hab', (hs 0 (by omega)).2.2] at h
    simp at h
    exact hd h
  exfalso
  apply linearFree (by omega : 3 ≤ k) A hfree s (fun i hi => (hs i hi).1) he
  intro i hi
  obtain ⟨_,h0,e0⟩ := hs i (by omega)
  obtain ⟨_,h1,e1⟩ := hs (i+1) (by omega)
  obtain ⟨_,h2,e2⟩ := hs (i+2) hi
  have hv : (f (s (i+2))).val + (f (s i)).val = (f (s (i+1))).val + (f (s (i+1))).val := by
    nlinarith
  rw [two_mul]
  apply ((isAddFreimanIso_two.mp hf).2 _ h2 _ h0 _ h1 _ h1).mp
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod m) hv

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1.H2 := by
  refine ⟨4, ?_⟩
  intro N D S hD _ hden hdbl
  have hp : 0 < D := by linarith
  have hN := (div_le_iff₀ hp).mp hden
  by_cases h : S.Nonempty
  · let e := Nat.castAddMonoidHom ℤ
    let T := S.image e
    have hn : T.Nonempty := h.image e
    have hinj : Function.Injective e := by
      intro x y he
      change (x : ℤ) = y at he
      exact_mod_cast he
    have hc : T.card = S.card := card_image_of_injective S hinj
    have hT : ((T + T).card : ℝ) ≤ D * T.card := by
      rw [hc, show T + T = (S + S).image e by rw [Finset.image_add], card_image_of_injective _ hinj]
      exact hdbl
    let m := 2 * ((2 : ℕ) • T - (2 : ℕ) • T).card
    have hm : 0 < m := Nat.mul_pos (by decide) ((hn.nsmul).sub (hn.nsmul)).card_pos
    let _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨J,f,hj,hsize,hf⟩ := RuzsaModelSJU.model_exists T hn 2 (by decide)
      (AddMonoidHom.id ℤ) (fun _ _ h => h) (by intro a b he; rw [two_nsmul,two_nsmul] at he; omega)
    let g : ℤ → ℕ := fun z => (f z).val + 1
    have hg : Set.InjOn g J := by
      intro x hx y hy he
      apply hf.bijOn.injOn hx hy
      exact ZMod.val_injective m (Nat.add_right_cancel he)
    refine ⟨max N m, J.image g, le_max_left _ _, ?_, ?_, liftFree J f hj hf⟩
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      have := ZMod.val_lt (f z)
      apply mem_Icc.mpr
      change 1 ≤ (f z).val + 1 ∧ (f z).val + 1 ≤ max N m
      omega
    · rw [card_image_of_injOn hg, div_le_iff₀ (by positivity : 0 < (2*D)^4)]
      have hscale : ((max N m : ℕ) : ℝ) ≤ 2 * (D^4 * T.card) := by
        rw [Nat.cast_max]
        apply max_le
        · rw [hc]
          have hpow : D ≤ D^4 := by simpa using pow_le_pow_right₀ hD (show 1 ≤ 4 by decide)
          exact hN.trans (by nlinarith [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α := ℝ) S.card), mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) S.card)])
        · dsimp [m]
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (modulus_bound hn hT) (by norm_num)
      have hs : (T.card : ℝ) ≤ 4 * J.card := by norm_num at hsize; exact_mod_cast hsize
      exact hscale.trans (by nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ D^4), mul_nonneg (by positivity : 0 ≤ D^4) (Nat.cast_nonneg (α := ℝ) J.card)])
  · have hs := not_nonempty_iff_eq_empty.mp h
    rw [hs] at hN ⊢
    have h0 : N = 0 := by simpa using hN
    exact ⟨0, ∅, h0.le, empty_subset _, by simp, fun _ _ hf => hf⟩
