import OMAReductions.R_arxiv_2606_30287_R2_H2_R1

/-!
Balanced subsets for the near-endpoint Bernoulli bound.
The weighted chain argument is due to Yuanhongde Wang,
Open Math & TCS Problems, DOI 10.5281/zenodo.24922207,
bernoulli-2606.30287/report.md, licensed CC BY 4.0.
Here the Ahlswede-Zhang identity implements the chain count.
-/

namespace BernoulliBalanced

open Finset

private lemma choose_mono_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_two_le {n r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ n - 2) :
    n.choose 2 ≤ n.choose r := by
  by_cases h : r ≤ n / 2
  · exact choose_mono_half hr h
  · rw [← Nat.choose_symm (show r ≤ n by omega)]
    exact choose_mono_half (by omega) (by omega)

private lemma two_le_card_of_sum {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, w i < 1 / 3) {S : Finset (Fin m)}
    (hS : 1 / 3 ≤ ∑ i ∈ S, w i) : 2 ≤ S.card := by
  by_contra h
  have hcard : S.card = 0 ∨ S.card = 1 := by omega
  rcases hcard with hcard | hcard
  · rw [card_eq_zero.mp hcard] at hS
    norm_num at hS
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
    simp only [sum_singleton] at hS
    exact (hw i).not_ge hS

theorem balanced_count {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsmall : ∀ i, w i < 1 / 3)
    (ht : ∑ i, w i = 1) :
    m.choose 2 ≤ (univ.filter fun S : Finset (Fin m) =>
      (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i ∧ (∑ i ∈ S, w i) ≤ 2 / 3).card := by
  classical
  have hm0 : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst m
    simp at ht
  let : NeZero m := ⟨hm0.ne'⟩
  have hm : 4 ≤ m := by
    have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin m)))
      univ_nonempty (fun i _ => hsmall i)
    simp only [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have : (3 : ℝ) < m := by linarith
    exact_mod_cast this
  let A : Finset (Finset (Fin m)) := univ.filter fun S => (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i
  let G : Finset (Finset (Fin m)) := univ.filter fun S =>
    (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i ∧ (∑ i ∈ S, w i) ≤ 2 / 3
  have hA : A.Nonempty := ⟨univ, by norm_num [A, ht]⟩
  have hA0 : ∅ ∉ A := by simp [A]
  have hAZ := AhlswedeZhang.infSum_eq_one hA hA0
  have hcard (S : Finset (Fin m)) (hS : S ∈ G) : 2 ≤ S.card ∧ S.card ≤ m - 2 := by
    have hs := (mem_filter.mp hS).2
    have hc : (1 / 3 : ℝ) ≤ ∑ i ∈ Sᶜ, w i := by
      have h := sum_add_sum_compl S w
      rw [ht] at h
      linarith [hs.2]
    have h1 := two_le_card_of_sum w hsmall hs.1
    have h2 := two_le_card_of_sum w hsmall hc
    simpa only [card_compl, Fintype.card_fin] using
      (show 2 ≤ S.card ∧ S.card ≤ m - 2 from ⟨h1, by
        rw [card_compl, Fintype.card_fin] at h2
        omega⟩)
  have hout (S : Finset (Fin m)) (hS : S ∉ G) : A.truncatedInf S = ∅ := by
    by_cases hwin : (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i
    · have hbig : (2 / 3 : ℝ) < ∑ i ∈ S, w i := by
        by_contra! h
        exact hS (mem_filter.mpr ⟨mem_univ _, hwin, h⟩)
      have hSA : S ∈ A := mem_filter.mpr ⟨mem_univ _, hwin⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hiS : i ∈ S := (show A.truncatedInf S ⊆ S from truncatedInf_le) hi
      have herase : S.erase i ∈ A := by
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have hsum := add_sum_erase S w hiS
        linarith [hsmall i]
      have hsub : A.truncatedInf S ⊆ S.erase i := by
        rw [truncatedInf_of_mem (subset_upperClosure hSA)]
        exact inf'_le id (mem_filter.mpr ⟨herase, erase_subset i S⟩)
      exact (notMem_erase i S) (hsub hi)
    · apply truncatedInf_of_notMem
      rintro ⟨T, hT, hTS⟩
      apply hwin
      exact (mem_filter.mp hT).2.trans
        (sum_le_sum_of_subset_of_nonneg hTS (fun i _ _ => hw i))
  have hC : (0 : ℚ) < m.choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ m by omega)
  have hterm (S : Finset (Fin m)) :
      (A.truncatedInf S).card / ((S.card : ℚ) * m.choose S.card) ≤
        if S ∈ G then 1 / (m.choose 2 : ℚ) else 0 := by
    by_cases hS : S ∈ G
    · rw [if_pos hS]
      obtain ⟨hlo, hhi⟩ := hcard S hS
      have hs : (0 : ℚ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
      have hc : (m.choose 2 : ℚ) ≤ m.choose S.card := by
        exact_mod_cast choose_two_le hlo hhi
      have hn : ((A.truncatedInf S).card : ℚ) ≤ S.card := by
        exact_mod_cast card_le_card (truncatedInf_le : A.truncatedInf S ⊆ S)
      apply (div_le_div_iff₀ (mul_pos hs (hC.trans_le hc)) hC).mpr
      calc
        ((A.truncatedInf S).card : ℚ) * m.choose 2 ≤ S.card * m.choose 2 :=
          mul_le_mul_of_nonneg_right hn hC.le
        _ ≤ S.card * m.choose S.card := mul_le_mul_of_nonneg_left hc hs.le
        _ = 1 * (S.card * m.choose S.card) := by ring
    · rw [if_neg hS, hout S hS]
      simp
  have hsum : (1 : ℚ) ≤ G.card / (m.choose 2 : ℚ) := by
    calc
      1 = ∑ S : Finset (Fin m), (A.truncatedInf S).card /
          ((S.card : ℚ) * m.choose S.card) := by
        simpa [AhlswedeZhang.infSum] using hAZ.symm
      _ ≤ ∑ S : Finset (Fin m), if S ∈ G then 1 / (m.choose 2 : ℚ) else 0 :=
        sum_le_sum (fun S _ => hterm S)
      _ = G.card / (m.choose 2 : ℚ) := by simp [div_eq_mul_inv]
  have hh := (le_div_iff₀ hC).mp hsum
  norm_num only [one_mul] at hh
  exact_mod_cast hh

end BernoulliBalanced

namespace BernoulliBias

noncomputable def expect (m : ℕ) (f : (Fin m → Bool) → ℝ) (p : ℝ) : ℝ :=
  ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) * f x

lemma expect_split {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) (p : ℝ) :
    expect (m + 1) f p =
      (1-p) * expect m (fun x => f (Fin.cons false x)) p +
      p * expect m (fun x => f (Fin.cons true x)) p := by
  classical
  unfold expect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

lemma expect_const (m : ℕ) (p c : ℝ) : expect m (fun _ => c) p = c := by
  induction m with
  | zero => simp [expect, Finset.univ_unique]
  | succ m ih => rw [expect_split, ih]; ring

lemma expect_bounds {m : ℕ} (f : (Fin m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ expect m f p ∧ expect m f p ≤ 1 := by
  classical
  have mass (x : Fin m → Bool) : 0 ≤ ∏ i, if x i then p else 1-p := by
    apply Finset.prod_nonneg
    intro i _
    split <;> linarith
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (mass x) (hf x).1
  · calc
      expect m f p ≤ expect m (fun _ => 1) p := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hf x).2 (mass x)
      _ = 1 := expect_const m p 1

lemma expect_lipschitz (m : ℕ) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∑ x : Fin m → Bool, (∏ i, if x i then q else 1-q) * f x) ≤
      (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * f x) +
        (m : ℝ) * (q-p) := by
  change expect m f q ≤ expect m f p + (m : ℝ) * (q-p)
  induction m with
  | zero => simp [expect, Finset.univ_unique]
  | succ m ih =>
    let f0 : (Fin m → Bool) → ℝ := fun x => f (Fin.cons false x)
    let f1 : (Fin m → Bool) → ℝ := fun x => f (Fin.cons true x)
    have h0 := ih f0 (fun x => hf _) 
    have h1 := ih f1 (fun x => hf _)
    have b0 := expect_bounds f0 (fun x => hf _) hp (hpq.trans hq)
    have b1 := expect_bounds f1 (fun x => hf _) hp (hpq.trans hq)
    have h0' := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hq)
    have h1' := mul_le_mul_of_nonneg_left h1 (hp.trans hpq)
    have gap : (q-p) * (expect m f1 p - expect m f0 p) ≤ q-p := by
      have bd : expect m f1 p - expect m f0 p ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr hpq)]
    rw [expect_split, expect_split]
    change (1-q) * expect m f0 q + q * expect m f1 q ≤
      (1-p) * expect m f0 p + p * expect m f1 p + (↑(m+1) : ℝ) * (q-p)
    push_cast
    nlinarith

end BernoulliBias

/-!
The ternary coloring surplus from Yuanhongde Wang,
Open Math & TCS Problems, DOI 10.5281/zenodo.24922207,
bernoulli-2606.30287/report.md, licensed CC BY 4.0.
The marginal-color identity is reused from the canonical reduction by Ico-NLE.
-/

namespace BernoulliColoring

open Finset OMA.S_arxiv_2606_30287 OMA.R_arxiv_2606_30287_R2

private def leftLabel : Fin 3 → Fin 3 := ![0, 0, 1]
private def rightLabel : Fin 3 → Fin 3 := ![1, 2, 2]

private lemma labels_ne (c : Fin 3) : leftLabel c ≠ rightLabel c := by
  fin_cases c <;> decide

private def twoColor {m : ℕ} (c : Fin 3) (S : Finset (Fin m)) (i : Fin m) : Fin 3 :=
  if i ∈ S then leftLabel c else rightLabel c

private lemma twoColor_injective {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : ∀ S ∈ G, S.Nonempty ∧ Sᶜ.Nonempty) :
    Function.Injective (fun z : Fin 3 × G => twoColor z.1 z.2.val) := by
  rintro ⟨c, S⟩ ⟨d, T⟩ h
  obtain ⟨a, ha⟩ := (hG S.val S.property).1
  obtain ⟨b, hb⟩ := (hG S.val S.property).2
  have hb' : b ∉ S.val := mem_compl.mp hb
  have hc : c = d := by
    have h1 := congrFun h a
    have h2 := congrFun h b
    change twoColor c S.val a = twoColor d T.val a at h1
    change twoColor c S.val b = twoColor d T.val b at h2
    fin_cases c <;> fin_cases d <;> first
    | rfl
    | (simp only [twoColor, ha, hb', if_true, if_false, leftLabel, rightLabel] at h1 h2
       split_ifs at h1 h2 <;> norm_num [Fin.ext_iff] at *)
  subst d
  apply congrArg (fun U : G => (c, U))
  apply Subtype.ext
  ext i
  have hi := congrFun h i
  change twoColor c S.val i = twoColor c T.val i at hi
  have hn := labels_ne c
  by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;>
    simp_all [twoColor]

theorem third_surplus {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsmall : ∀ i, w i < 1 / 3)
    (ht : ∑ i, w i = 1) :
    (1 / 3 : ℝ) + (m.choose 2 : ℝ) / (3 : ℝ)^m ≤ probAboveMean m w (1 / 3) := by
  classical
  let G : Finset (Finset (Fin m)) := univ.filter fun S =>
    (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i ∧ (∑ i ∈ S, w i) ≤ 2 / 3
  have hG (S : Finset (Fin m)) (hS : S ∈ G) : S.Nonempty ∧ Sᶜ.Nonempty := by
    have hs := (mem_filter.mp hS).2
    have hc : (1 / 3 : ℝ) ≤ ∑ i ∈ Sᶜ, w i := by
      have h := sum_add_sum_compl S w
      rw [ht] at h
      linarith [hs.2]
    constructor
    · by_contra! h
      simp [h] at hs
      norm_num at hs
    · by_contra! h
      simp [h] at hc
      norm_num at hc
  let bucket (x : Fin m → Fin 3) (c : Fin 3) : ℝ := ∑ i, if x i = c then w i else 0
  let W (x : Fin m → Fin 3) (c : Fin 3) : ℝ := if (1 / 3 : ℝ) ≤ bucket x c then 1 else 0
  have hW (x : Fin m → Fin 3) (c : Fin 3) : 0 ≤ W x c := by
    dsimp [W]
    split <;> norm_num
  have cover (x : Fin m → Fin 3) : 1 ≤ ∑ c, W x c := by
    have hsum : ∑ c, bucket x c = 1 := by
      dsimp [bucket]
      rw [sum_comm]
      simpa using ht
    obtain ⟨c, hc⟩ : ∃ c, (1 / 3 : ℝ) ≤ bucket x c := by
      by_contra! h
      have hh := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 3))) univ_nonempty
        (fun c _ => h c)
      norm_num [hsum] at hh
    have hh := single_le_sum (f := W x) (fun c _ => hW x c) (mem_univ c)
    simpa only [W, if_pos hc] using hh
  have star (c : Fin 3) (S : Finset (Fin m)) (hS : S ∈ G) :
      2 ≤ ∑ d, W (twoColor c S) d := by
    have hs := (mem_filter.mp hS).2
    have hc : (1 / 3 : ℝ) ≤ ∑ i ∈ Sᶜ, w i := by
      have h := sum_add_sum_compl S w
      rw [ht] at h
      linarith [hs.2]
    have hn := labels_ne c
    have hleft : bucket (twoColor c S) (leftLabel c) = ∑ i ∈ S, w i := by
      dsimp [bucket]
      rw [← sum_filter]
      congr 1
      ext i
      by_cases hi : i ∈ S <;> simp [twoColor, hi, Ne.symm hn]
    have hright : bucket (twoColor c S) (rightLabel c) = ∑ i ∈ Sᶜ, w i := by
      dsimp [bucket]
      rw [← sum_filter]
      congr 1
      ext i
      by_cases hi : i ∈ S <;> simp [twoColor, hi, hn]
    have h1 : W (twoColor c S) (leftLabel c) = 1 := by
      apply if_pos
      rw [hleft]
      exact hs.1
    have h2 : W (twoColor c S) (rightLabel c) = 1 := by
      apply if_pos
      rw [hright]
      exact hc
    calc
      2 = ∑ d ∈ {leftLabel c, rightLabel c}, W (twoColor c S) d := by norm_num [hn, h1, h2]
      _ ≤ ∑ d, W (twoColor c S) d :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => hW _ d)
  let extra : Finset (Fin m → Fin 3) := univ.image fun z : Fin 3 × G => twoColor z.1 z.2.val
  have hextra : extra.card = 3 * G.card := by
    rw [show extra.card = (univ : Finset (Fin 3 × G)).card from
      card_image_of_injective _ (twoColor_injective G hG)]
    simp
  have all : (3 : ℝ)^m + 3 * (G.card : ℝ) ≤ ∑ x, ∑ c, W x c := by
    have hh := sum_le_sum (s := (univ : Finset (Fin m → Fin 3)))
      (f := fun x => (1 : ℝ) + if x ∈ extra then 1 else 0) (g := fun x => ∑ c, W x c)
      (fun x _ => by
        by_cases hx : x ∈ extra
        · obtain ⟨z, _, rfl⟩ := mem_image.mp hx
          simpa only [if_pos hx, one_add_one_eq_two] using star z.1 z.2.val z.2.property
        · simpa [hx] using cover x)
    simpa [sum_add_distrib, hextra] using hh
  have per (c : Fin 3) : (1 / 3 : ℝ)^m * (∑ x, W x c) = probAboveMean m w (1 / 3) := by
    let f (a : Fin 3) := decide (a = c)
    have hd : (∑ _ : Fin 3, (1 / 3 : ℝ)) = 1 := by norm_num
    have hb := balanced_of_true (fun _ : Fin 3 => (1 / 3 : ℝ)) f (1 / 3) hd
      (by simp [f])
    have hl := colouring_law f (fun _ : Fin 3 => (1 / 3 : ℝ)) (1 / 3) hb m w
    rw [hl, mul_sum]
    apply sum_congr rfl
    intro x _
    simp [W, bucket, f, mul_ite]
  have htotal : (1 / 3 : ℝ)^m * (∑ x, ∑ c, W x c) = 3 * probAboveMean m w (1 / 3) := by
    rw [sum_comm, mul_sum]
    simp_rw [per]
    simp
  have hmul := mul_le_mul_of_nonneg_left all (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) m)
  rw [htotal, mul_add] at hmul
  have hcanc : (1 / 3 : ℝ)^m * (3 : ℝ)^m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hcanc] at hmul
  have hcard : (m.choose 2 : ℝ) ≤ G.card := by
    exact_mod_cast BernoulliBalanced.balanced_count w hw hsmall ht
  calc
    (1 / 3 : ℝ) + (m.choose 2 : ℝ) / (3 : ℝ)^m ≤ 1 / 3 + G.card / (3 : ℝ)^m :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hcard (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m))
    _ = 1 / 3 + (1 / 3 : ℝ)^m * G.card := by rw [one_div_pow]; ring
    _ ≤ probAboveMean m w (1 / 3) := by nlinarith [hmul]

end BernoulliColoring

namespace BernoulliBand

open Finset OMA.S_arxiv_2606_30287

theorem near_endpoint {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {p : ℝ} (hp : 0 ≤ p) (hp3 : p < 1 / 3)
    (hsmall : ∀ i, w i < p)
    (hgap : 1 / 3 - p ≤ (m : ℝ) / (2 * (3 : ℝ)^m)) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
      (if p < ∑ i, w i * (if x i then 1 else 0) then 1 else 0) := by
  classical
  let f (x : Fin m → Bool) : ℝ :=
    if (1 / 3 : ℝ) ≤ ∑ i, w i * (if x i then 1 else 0) then 1 else 0
  have hf (x : Fin m → Bool) : 0 ≤ f x ∧ f x ≤ 1 := by
    dsimp [f]
    split <;> norm_num
  have hs := BernoulliColoring.third_surplus w hw (fun i => (hsmall i).trans hp3) ht
  have hl := BernoulliBias.expect_lipschitz m f hf hp hp3.le (by norm_num : (1 / 3 : ℝ) ≤ 1)
  change probAboveMean m w (1 / 3) ≤
    (∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) * f x) +
      (m : ℝ) * (1 / 3 - p) at hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hm')
  have hchoose : (m.choose 2 : ℝ) / (3 : ℝ)^m =
      ((m : ℝ) - 1) * ((m : ℝ) / (2 * (3 : ℝ)^m)) := by
    rw [Nat.cast_choose_two]
    ring
  rw [← hchoose] at hg
  have hfixed : p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) * f x := by
    nlinarith [hs, hl, hg]
  refine hfixed.trans (sum_le_sum fun x _ => ?_)
  apply mul_le_mul_of_nonneg_left
  · dsimp [f]
    split_ifs with h h'
    · exact le_rfl
    · exact False.elim (h' (hp3.trans_le h))
    · norm_num
    · exact le_rfl
  · apply prod_nonneg
    intro i _
    split <;> linarith

end BernoulliBand

namespace OMA.P_arxiv_2606_30287_R2_H2_R1_H1

theorem main : OMA.R_arxiv_2606_30287_R2_H2_R1.H1 := by
  intro m w hm hw ht p hp hp3 hsmall hgap
  exact BernoulliBand.near_endpoint hm w hw ht hp hp3 hsmall hgap

end OMA.P_arxiv_2606_30287_R2_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R1.H1 :=
  OMA.P_arxiv_2606_30287_R2_H2_R1_H1.main
