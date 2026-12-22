import FormalConjectures.ErdosProblems.«535»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OMA.E535U
open Finset Filter
open scoped Classical

def Sunless (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ D ⊆ F, D.card = r → ¬ ∃ s : Finset ℕ, (D : Set (Finset ℕ)).Pairwise fun U V => U ∩ V = s

def GcdFree (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r → ¬ ∃ d : ℕ, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d

def elem (P : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ U ∈ P.powersetCard k, ∏ p ∈ U, w p

lemma sunflower_card {r : ℕ} (hr : 2 ≤ r) (k : ℕ) (F : Finset (Finset ℕ))
    (hs : ∀ U ∈ F, U.card = k) (hf : Sunless r F) : F.card ≤ k.factorial * (r - 1) ^ k := by
  induction k generalizing F with
  | zero => simpa using card_le_card (show F ⊆ {∅} from fun U hU => by simpa using card_eq_zero.1 (hs U hU))
  | succ k ih =>
    let G : Finset (Finset (Finset ℕ)) := F.powerset.filter fun D => (D : Set (Finset ℕ)).Pairwise Disjoint
    obtain ⟨D, hD, hmax⟩ := exists_max_image G (fun D : Finset (Finset ℕ) => D.card) ⟨∅, by simp [G]⟩
    obtain ⟨hDF, hdisj⟩ := mem_filter.1 hD; have hDF := mem_powerset.1 hDF
    have hDc : D.card ≤ r - 1 := by
      by_contra! h; obtain ⟨L, hLD, hL⟩ := exists_subset_card_eq (s := D) (n := r) (by omega)
      exact hf L (hLD.trans hDF) hL ⟨∅, fun _ hU _ hV hUV => disjoint_iff_inter_eq_empty.1 (hdisj (hLD hU) (hLD hV) hUV)⟩
    let B := D.biUnion id
    have hBc : B.card ≤ (r - 1) * (k + 1) := card_biUnion_le.trans <|
      (by rw [sum_congr rfl fun U hU => hs U (hDF hU)]; simp : ∑ U ∈ D, U.card = D.card * (k + 1)).trans_le (Nat.mul_le_mul_right _ hDc)
    have hcov : F ⊆ B.biUnion fun p => F.filter (p ∈ ·) := fun U hU => by
      have hm : ∃ p ∈ U, p ∈ B := by
        by_cases hUD : U ∈ D
        · obtain ⟨p, hp⟩ := card_pos.1 (by rw [hs U hU]; omega : 0 < U.card); exact ⟨p, hp, mem_biUnion.2 ⟨U, hUD, hp⟩⟩
        · by_contra! hn
          have hins : insert U D ∈ G := mem_filter.2 ⟨mem_powerset.2 (insert_subset_iff.2 ⟨hU, hDF⟩), fun V hV W hW hVW => by
            simp only [coe_insert, Set.mem_insert_iff] at hV hW
            have hd (Z : Finset ℕ) (hZ : Z ∈ D) : Disjoint U Z := disjoint_left.2 fun p hp hpZ => hn p hp (mem_biUnion.2 ⟨Z, hZ, hpZ⟩)
            rcases hV with rfl | hVD <;> rcases hW with rfl | hWD
            · exact (hVW rfl).elim
            · exact hd W hWD
            · exact (hd V hVD).symm
            · exact hdisj hVD hWD hVW⟩
          have hh := hmax (insert U D) hins; rw [card_insert_of_notMem hUD] at hh; omega
      obtain ⟨p, hpU, hpB⟩ := hm; exact mem_biUnion.2 ⟨p, hpB, mem_filter.2 ⟨hU, hpU⟩⟩
    have hfib (p : ℕ) : (F.filter (p ∈ ·)).card ≤ k.factorial * (r - 1) ^ k := by
      let H := (F.filter (p ∈ ·)).image (·.erase p)
      have hmap : (↑(F.filter (p ∈ ·)) : Set (Finset ℕ)).InjOn (·.erase p) := fun U hU V hV h => by
        dsimp only at h; rw [← insert_erase (mem_filter.1 hU).2, ← insert_erase (mem_filter.1 hV).2, h]
      rw [← card_image_of_injOn hmap]
      refine ih H (fun U hU => by obtain ⟨V, hV, rfl⟩ := mem_image.1 hU; obtain ⟨hVF, hpV⟩ := mem_filter.1 hV; rw [card_erase_of_mem hpV, hs V hVF]; omega) ?_
      intro D' hD' hd; rintro ⟨s, hs'⟩
      have hnot (U : Finset ℕ) (hU : U ∈ D') : p ∉ U := by obtain ⟨V, _, rfl⟩ := mem_image.1 (hD' hU); exact notMem_erase _ _
      have hinj : (D' : Set (Finset ℕ)).InjOn (insert p) := fun U hU V hV h => by
        simpa only [erase_insert (hnot U hU), erase_insert (hnot V hV)] using congrArg (·.erase p) h
      refine hf (D'.image (insert p)) (fun U hU => by
        obtain ⟨V, hV, rfl⟩ := mem_image.1 hU; obtain ⟨W, hW, rfl⟩ := mem_image.1 (hD' hV)
        obtain ⟨hWF, hpW⟩ := mem_filter.1 hW; rwa [insert_erase hpW]) ((card_image_of_injOn hinj).trans hd) ⟨insert p s, fun U hU V hV huv => by
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hU; obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hV
        rw [← hs' hW hZ (ne_of_apply_ne _ huv)]; ext q; simp only [mem_inter, mem_insert]; tauto⟩
    calc F.card ≤ ∑ p ∈ B, (F.filter (p ∈ ·)).card := (card_le_card hcov).trans card_biUnion_le
      _ ≤ B.card * (k.factorial * (r - 1) ^ k) := (sum_le_sum fun p _ => hfib p).trans_eq (by simp)
      _ ≤ (r - 1) * (k + 1) * (k.factorial * (r - 1) ^ k) := Nat.mul_le_mul_right _ hBc
      _ = (k + 1).factorial * (r - 1) ^ (k + 1) := by rw [Nat.factorial_succ, pow_succ]; ring

lemma elem_le (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * elem P w k ≤ (∑ p ∈ P, w p) ^ k := by
  induction k with
  | zero => simp [elem]
  | succ k ih =>
    have hstep : (k + 1 : ℝ) * elem P w (k + 1) = ∑ p ∈ P, w p * elem (P.erase p) w k := by
      unfold elem; rw [mul_sum]
      calc _ = ∑ U ∈ P.powersetCard (k + 1), ∑ _p ∈ U, ∏ q ∈ U, w q := sum_congr rfl fun U hU => by simp [(mem_powersetCard.1 hU).2]
        _ = ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun U => U), ∏ q ∈ x.1, w q := by rw [sum_sigma]
        _ = ∑ x ∈ P.sigma fun p => (P.erase p).powersetCard k, w x.1 * ∏ q ∈ x.2, w q := by
          refine sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩)
            (fun x hx => by
              obtain ⟨h1, h2⟩ := mem_sigma.1 hx; obtain ⟨hP, hk⟩ := mem_powersetCard.1 h1
              exact mem_sigma.2 ⟨hP h2, mem_powersetCard.2 ⟨erase_subset_erase _ hP, by rw [card_erase_of_mem h2, hk]; omega⟩⟩)
            (fun x hx y hy hxy => by
              have h2 : x.2 = y.2 := congrArg Sigma.fst hxy; have h1 : x.1.erase x.2 = y.1.erase y.2 := congrArg Sigma.snd hxy
              exact Sigma.ext (by rw [← insert_erase (mem_sigma.1 hx).2, ← insert_erase (mem_sigma.1 hy).2, h1, h2]) (heq_of_eq h2))
            (fun x hx => by
              obtain ⟨hp, h2⟩ := mem_sigma.1 hx; obtain ⟨hP, hk⟩ := mem_powersetCard.1 h2
              have hnp : x.1 ∉ x.2 := notMem_mono hP (notMem_erase _ _)
              exact ⟨⟨insert x.1 x.2, x.1⟩, mem_sigma.2 ⟨mem_powersetCard.2 ⟨insert_subset_iff.2 ⟨hp, hP.trans (erase_subset _ _)⟩, by rw [card_insert_of_notMem hnp, hk]⟩, mem_insert_self _ _⟩, by simp [erase_insert hnp]⟩)
            (fun x hx => by rw [← prod_insert (notMem_erase x.2 x.1), insert_erase (mem_sigma.1 hx).2])
        _ = _ := by rw [sum_sigma]; simp_rw [mul_sum]
    calc ((k + 1).factorial : ℝ) * elem P w (k + 1) = (k.factorial : ℝ) * ((k + 1 : ℝ) * elem P w (k + 1)) := by rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * ∑ p ∈ P, w p * elem P w k := by
        rw [hstep]; refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset ..)) fun _ _ _ => prod_nonneg fun _ _ => hw _) (hw p)) (by positivity)
      _ = ((k.factorial : ℝ) * elem P w k) * ∑ p ∈ P, w p := by rw [← sum_mul]; ring
      _ ≤ (∑ p ∈ P, w p) ^ (k + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => hw _)

lemma supp_wt {n : ℕ} (hn : Squarefree n) (t : ℝ) : (∏ p ∈ n.primeFactors, (p : ℝ) ^ t) = (n : ℝ) ^ t := by
  rw [Real.finsetProd_rpow _ (fun p : ℕ => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) t, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

lemma supp_range {n X : ℕ} (h : n ≤ X) : n.primeFactors ⊆ Icc 1 X := fun p hp => by
  obtain ⟨hpr, hd, hn⟩ := Nat.mem_primeFactors.1 hp; exact mem_Icc.2 ⟨hpr.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans h⟩

lemma sqf_bound {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ X > 0, ∀ A ⊆ Icc 1 X, (∀ n ∈ A, Squarefree n) → GcdFree r A →
      (A.card : ℝ) ≤ C₀ * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  let H := ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)); let J : ℝ := max 1 (H * ((r - 1 : ℕ) : ℝ)); let Q := 4 * J
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [le_max_left 1 (H * ((r - 1 : ℕ) : ℝ))]
  obtain ⟨B, hB⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Q)
  let K := Q ^ B; have hK : 1 ≤ K := one_le_pow₀ hQ
  refine ⟨2 * K, by linarith, fun X hX A hAX hA hf => ?_⟩
  let t : ℝ := 1 / 2 + δ; let L (k : ℕ) := A.filter (·.primeFactors.card = k); have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hlayer (k : ℕ) : ((L k).card : ℝ) ≤ K * (X : ℝ) ^ t * (1 / 2 : ℝ) ^ k := by
    by_cases he : (L k).Nonempty
    · obtain ⟨n, hn⟩ := he; obtain ⟨hnA, hnk⟩ := mem_filter.1 hn
      have hpow : Q ^ k ≤ K * (X : ℝ) ^ δ := by
        let U := n.primeFactors
        have hL : (U.filter (· < B)).card ≤ B := (card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2).trans_eq (card_range B)
        calc Q ^ k = ∏ _p ∈ U, Q := by simp [U, hnk]
          _ = (∏ _p ∈ U.filter (· < B), Q) * ∏ _p ∈ U.filter (¬ · < B), Q := (prod_filter_mul_prod_filter_not U (· < B) _).symm
          _ ≤ Q ^ B * ∏ p ∈ U.filter (¬ · < B), (p : ℝ) ^ δ := mul_le_mul (by simpa only [prod_const] using pow_le_pow_right₀ hQ hL)
              (prod_le_prod (fun _ _ => by linarith) fun p hp => hB p (by have := (mem_filter.1 hp).2; omega)) (by positivity) (by positivity)
          _ ≤ Q ^ B * ∏ p ∈ U, (p : ℝ) ^ δ := mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_one_le (filter_subset ..)
              (fun _ _ => by positivity) fun p hp _ => Real.one_le_rpow (by exact_mod_cast (Nat.mem_primeFactors.1 hp).1.pos) hδ.le) (by positivity)
          _ = K * (n : ℝ) ^ δ := by rw [supp_wt (hA n hnA) δ]
          _ ≤ K * (X : ℝ) ^ δ := by have := (mem_Icc.1 (hAX hnA)).2; gcongr
      have hsub : L k ⊆ A := filter_subset ..; let C := L k; let w (m : ℕ) : ℝ := (m : ℝ) ^ (-(1 + δ))
      have hw (m : ℕ) : 0 ≤ w m := by positivity
      have hsum : Summable w := Real.summable_nat_rpow.2 (by linarith)
      have hC (m : ℕ) (hm : m ∈ C) : Squarefree m := hA m (hsub hm)
      have hi : (C : Set ℕ).InjOn Nat.primeFactors := fun a ha b hb hab => by
        rw [← Nat.prod_primeFactors_of_squarefree (hC a ha), hab, Nat.prod_primeFactors_of_squarefree (hC b hb)]
      have hm1 : (C.card : ℝ) ≤ (X : ℝ) ^ (1 + δ) * ∑ m ∈ C, ∏ p ∈ m.primeFactors, w p := by
        rw [mul_sum]; calc (C.card : ℝ) = ∑ _m ∈ C, (1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum fun m hm => by
            have hpos : 0 < (m : ℝ) := by exact_mod_cast (hC m hm).ne_zero.bot_lt
            rw [supp_wt (hC m hm), Real.rpow_neg hpos.le, ← div_eq_mul_inv]
            exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).2 (by simpa only [one_mul] using Real.rpow_le_rpow hpos.le (by exact_mod_cast (mem_Icc.1 (hAX (hsub hm))).2) (by linarith))
      have hsumle : (∑ m ∈ C, ∏ p ∈ m.primeFactors, w p) ≤ elem (Icc 1 X) w k := by
        rw [← sum_image (f := fun U : Finset ℕ => ∏ p ∈ U, w p) hi]
        exact sum_le_sum_of_subset_of_nonneg (fun U hU => by obtain ⟨m, hm, rfl⟩ := mem_image.1 hU; exact mem_powersetCard.2 ⟨supp_range (mem_Icc.1 (hAX (hsub hm))).2, (mem_filter.1 hm).2⟩)
          fun _ _ _ => prod_nonneg fun _ _ => hw _
      have hm2 : (C.card : ℝ) * (k.factorial : ℝ) ≤ (X : ℝ) ^ (1 + δ) * H ^ k := calc
        _ ≤ (X : ℝ) ^ (1 + δ) * ((k.factorial : ℝ) * elem (Icc 1 X) w k) := by
          have := mul_le_mul_of_nonneg_right (hm1.trans (mul_le_mul_of_nonneg_left hsumle (by positivity))) (Nat.cast_nonneg k.factorial); linarith
        _ ≤ (X : ℝ) ^ (1 + δ) * H ^ k := mul_le_mul_of_nonneg_left ((elem_le (Icc 1 X) w hw k).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => hw _) (hsum.sum_le_tsum _ fun _ _ => hw _) k)) (by positivity)
      have hsun : Sunless r (C.image Nat.primeFactors) := fun D hD hDr ⟨s, hs⟩ => by
        let S := C.filter (·.primeFactors ∈ D); have hSC : S ⊆ C := filter_subset ..
        have him : S.image Nat.primeFactors = D := by
          ext U; exact ⟨fun hU => by obtain ⟨m, hm, rfl⟩ := mem_image.1 hU; exact (mem_filter.1 hm).2,
            fun hU => by obtain ⟨m, hm, rfl⟩ := mem_image.1 (hD hU); exact mem_image.2 ⟨m, mem_filter.2 ⟨hm, hU⟩, rfl⟩⟩
        have hi' := hi.mono (show (S : Set ℕ) ⊆ C from hSC)
        refine hf S (hSC.trans hsub) ((card_image_of_injOn hi').symm.trans ((congrArg card him).trans hDr)) ⟨∏ p ∈ s, p, fun a ha b hb hab => ?_⟩
        dsimp only; rw [← Nat.prod_primeFactors_of_squarefree ((hC a (hSC ha)).squarefree_of_dvd (Nat.gcd_dvd_left a b))]
        congr 1; rw [Nat.primeFactors_gcd (hC a (hSC ha)).ne_zero (hC b (hSC hb)).ne_zero, hs (mem_filter.1 ha).2 (mem_filter.1 hb).2 (fun e => hab (hi' ha hb e))]
      have her := sunflower_card hr k (C.image Nat.primeFactors) (fun U hU => by obtain ⟨m, hm, rfl⟩ := mem_image.1 hU; exact (mem_filter.1 hm).2) hsun
      rw [card_image_of_injOn hi] at her
      have her' : (C.card : ℝ) ≤ (k.factorial : ℝ) * ((r - 1 : ℕ) : ℝ) ^ k := by exact_mod_cast her
      have hmom : (C.card : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 + δ) * J ^ k := by
        have h1 : (C.card : ℝ) ^ 2 * (k.factorial : ℝ) ≤ ((X : ℝ) ^ (1 + δ) * (H * ((r - 1 : ℕ) : ℝ)) ^ k) * (k.factorial : ℝ) := by
          have := mul_le_mul hm2 her' (Nat.cast_nonneg _) (by positivity); rw [mul_pow]; linarith
        exact ((mul_le_mul_iff_of_pos_right (by exact_mod_cast Nat.factorial_pos k)).1 h1).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (tsum_nonneg hw) (Nat.cast_nonneg _)) (le_max_right ..) k) (by positivity))
      have hsq : ((C.card : ℝ) * 2 ^ k) ^ 2 ≤ (K * (X : ℝ) ^ t) ^ 2 := calc
        _ = (C.card : ℝ) ^ 2 * 4 ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        _ ≤ (X : ℝ) ^ (1 + δ) * Q ^ k := by have := mul_le_mul_of_nonneg_right hmom (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k); dsimp [Q]; rw [mul_pow]; linarith
        _ ≤ (X : ℝ) ^ (1 + δ) * (K * (X : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K * ((X : ℝ) ^ t) ^ 2 := by
          rw [← Real.rpow_mul_natCast hX'.le t 2, show (X : ℝ) ^ (1 + δ) * (K * (X : ℝ) ^ δ) = K * ((X : ℝ) ^ (1 + δ) * (X : ℝ) ^ δ) by ring,
            ← Real.rpow_add hX', show 1 + δ + δ = t * (2 : ℕ) by dsimp [t]; ring]
        _ ≤ (K * (X : ℝ) ^ t) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have hle := le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
      rw [div_pow, one_pow, one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hle
    · rw [not_nonempty_iff_eq_empty.1 he]; simp; positivity
  have hsub : A ⊆ (range (X + 1)).biUnion L := fun n hn => by
    have hc := card_le_card (supp_range (mem_Icc.1 (hAX hn)).2); simp at hc
    exact mem_biUnion.2 ⟨n.primeFactors.card, mem_range.2 (by omega), mem_filter.2 ⟨hn, rfl⟩⟩
  have hser : ∑ k ∈ range (X + 1), (1 / 2 : ℝ) ^ k ≤ 2 :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum _ fun _ _ => by positivity).trans_eq
      (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  calc (A.card : ℝ) ≤ ∑ k ∈ range (X + 1), ((L k).card : ℝ) := by exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ k ∈ range (X + 1), K * (X : ℝ) ^ t * (1 / 2 : ℝ) ^ k := sum_le_sum fun k _ => hlayer k
    _ ≤ (2 * K) * (X : ℝ) ^ t := by rw [← mul_sum]; nlinarith [mul_le_mul_of_nonneg_left hser (show 0 ≤ K * (X : ℝ) ^ t by positivity)]

lemma gcd_free_bound {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ N > 0, ∀ A ⊆ Icc 1 N, GcdFree r A → (A.card : ℝ) ≤ K * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  obtain ⟨C₀, hC₀, hsq⟩ := sqf_bound hr hδ
  let t : ℝ := 1 / 2 + δ; let H : ℝ := (∑' a : ℕ, (a : ℝ) ^ (-(2 * t))) * (∑' b : ℕ, (b : ℝ) ^ (-(3 * t)))
  refine ⟨C₀ * H, fun N hN A hAX hf => ?_⟩
  let Q := (Icc 1 N).filter (Nat.Full 2); let B (q : ℕ) := (Icc 1 (N / q)).filter fun b => Squarefree b ∧ q * b ∈ A
  have hcov : A ⊆ Q.biUnion fun q => (B q).image (q * ·) := fun n hn => by
    obtain ⟨hnpos, hnN⟩ := mem_Icc.1 (hAX hn)
    let FH := n.factorization.filter fun p => 2 ≤ n.factorization p
    let FL := n.factorization.filter fun p => ¬ 2 ≤ n.factorization p
    let q := FH.prod fun p e => p ^ e; let b := FL.prod fun p e => p ^ e
    have hqb : q * b = n := by
      change FH.prod _ * FL.prod _ = n
      rw [← Finsupp.prod_add_index' (fun p : ℕ => pow_zero p) (fun p a b => pow_add p a b), Finsupp.filter_add_filter_not, Nat.prod_factorization_pow_eq_self (by omega)]
    have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hqb; omega
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hqb; omega
    have hqf : q.factorization = FH := Nat.factorization_prod_pow_eq_self_of_le_factorization (n := n) fun p => by dsimp [FH]; rw [Finsupp.filter_apply]; split <;> omega
    have hbf : b.factorization = FL := Nat.factorization_prod_pow_eq_self_of_le_factorization (n := n) fun p => by dsimp [FL]; rw [Finsupp.filter_apply]; split <;> omega
    have hfull : (2 : ℕ).Full q := fun p hp => ((Nat.mem_primeFactors.1 hp).1.pow_dvd_iff_le_factorization hq.ne').2 <| by
      have hnz : q.factorization p ≠ 0 := Finsupp.mem_support_iff.1 (by simpa only [Nat.support_factorization] using hp)
      rw [hqf] at hnz ⊢; dsimp [FH] at hnz ⊢; rw [Finsupp.filter_apply] at hnz ⊢; split at hnz <;> simp_all
    have hsb : Squarefree b := Nat.squarefree_of_factorization_le_one hb.ne' fun p => by rw [hbf]; dsimp [FL]; rw [Finsupp.filter_apply]; split <;> omega
    exact mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_Icc.2 ⟨hq, (Nat.le_of_dvd hnpos ⟨b, hqb.symm⟩).trans hnN⟩, hfull⟩,
      mem_image.2 ⟨b, mem_filter.2 ⟨mem_Icc.2 ⟨hb, (Nat.le_div_iff_mul_le hq).2 (by rw [mul_comm, hqb]; exact hnN)⟩, hsb, hqb ▸ hn⟩, hqb⟩⟩
  have hfib (q : ℕ) (hq : q ∈ Q) : ((B q).card : ℝ) ≤ C₀ * (N : ℝ) ^ t * (q : ℝ) ^ (-t) := by
    obtain ⟨hq0, hqN⟩ := mem_Icc.1 (mem_filter.1 hq).1
    have hgf : GcdFree r (B q) := fun S hS hSr ⟨d, hd⟩ => by
      have hi : Function.Injective (q * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hq0 he
      refine hf (S.image (q * ·)) (fun a ha => by obtain ⟨b, hb, rfl⟩ := mem_image.1 ha; exact (mem_filter.1 (hS hb)).2.2) ((card_image_of_injOn hi.injOn).trans hSr)
        ⟨q * d, fun a ha b hb hab => by obtain ⟨x, hx, rfl⟩ := mem_image.1 ha; obtain ⟨y, hy, rfl⟩ := mem_image.1 hb; rw [Nat.gcd_mul_left, hd hx hy (ne_of_apply_ne _ hab)]⟩
    have hBq := hsq (N / q) (Nat.div_pos hqN hq0) (B q) (filter_subset ..) (fun b hb => (mem_filter.1 hb).2.1) hgf
    have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ (by exact_mod_cast hq0)).2 (by exact_mod_cast Nat.div_mul_le_self N q)
    exact hBq.trans <| (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv (by positivity)) (by linarith)).trans_eq
      (by rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]; ring)
  have hwt : (∑ q ∈ Q, (q : ℝ) ^ (-t)) ≤ H := by
    let P := Icc 1 N; let T := P ×ˢ P; let f (x : ℕ × ℕ) := x.1 ^ 2 * x.2 ^ 3
    have hex (q : ℕ) (hq : q ∈ Q) : ∃ x ∈ T, f x = q := by
      obtain ⟨hqI, hfull⟩ := mem_filter.1 hq; obtain ⟨hq1, hqN⟩ := mem_Icc.1 hqI
      obtain ⟨b, c, hb, hc, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos hq1
      have hbcd : b ∣ c := (Nat.factorization_le_iff_dvd hb.ne' hc.ne').1 fun p => by
        by_cases hp : p.Prime
        · by_cases hd : p ∣ b
          · have hp2 := (hp.pow_dvd_iff_le_factorization (by omega : q ≠ 0)).1 (hfull p (Nat.mem_primeFactors.2 ⟨hp, heq ▸ dvd_mul_of_dvd_right hd _, by omega⟩))
            rw [← heq, Nat.factorization_mul (pow_ne_zero _ hc.ne') hb.ne', Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_one_of_squarefree hsf hp hd] at hp2
            have : b.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hsf hp hd; omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
      obtain ⟨a, ha⟩ := hbcd; have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at ha; omega
      have hab : a ^ 2 * b ^ 3 = q := by rw [← heq, ha]; ring
      exact ⟨(a, b), mem_product.2 ⟨mem_Icc.2 ⟨ha0, (Nat.le_of_dvd hq1 (hab ▸ dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) _)).trans hqN⟩,
        mem_Icc.2 ⟨hb, (Nat.le_of_dvd hq1 (hab ▸ dvd_mul_of_dvd_right (dvd_pow_self b (by decide)) _)).trans hqN⟩⟩, hab⟩
    let g (q : ℕ) := if h : q ∈ Q then (hex q h).choose else (0, 0)
    have hg (q : ℕ) (hq : q ∈ Q) : g q ∈ T ∧ f (g q) = q := by simpa only [g, dif_pos hq] using (hex q hq).choose_spec
    have hi : (Q : Set ℕ).InjOn g := fun q hq q' hq' h => by rw [← (hg q hq).2, ← (hg q' hq').2, h]
    let w (x : ℕ × ℕ) : ℝ := (f x : ℝ) ^ (-t)
    have hw (x : ℕ × ℕ) : w x = (x.1 : ℝ) ^ (-(2 * t)) * (x.2 : ℝ) ^ (-(3 * t)) := by
      dsimp [w, f]; push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity)]; push_cast; rw [mul_neg, mul_neg]
    calc _ = ∑ q ∈ Q, w (g q) := sum_congr rfl fun q hq => by dsimp [w]; rw [(hg q hq).2]
      _ = ∑ x ∈ Q.image g, w x := (sum_image hi).symm
      _ ≤ ∑ x ∈ T, w x := sum_le_sum_of_subset_of_nonneg (fun x hx => by obtain ⟨q, hq, rfl⟩ := mem_image.1 hx; exact (hg q hq).1) fun _ _ _ => by positivity
      _ = (∑ a ∈ P, (a : ℝ) ^ (-(2 * t))) * (∑ b ∈ P, (b : ℝ) ^ (-(3 * t))) := by simp_rw [hw]; rw [sum_product, sum_mul]; simp_rw [mul_sum]
      _ ≤ H := mul_le_mul ((Real.summable_nat_rpow.2 (by dsimp [t]; linarith)).sum_le_tsum _ fun _ _ => by positivity)
          ((Real.summable_nat_rpow.2 (by dsimp [t]; linarith)).sum_le_tsum _ fun _ _ => by positivity) (by positivity) (by positivity)
  have hAc : (A.card : ℝ) ≤ ∑ q ∈ Q, ((B q).card : ℝ) := by exact_mod_cast ((card_le_card hcov).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)
  calc (A.card : ℝ) ≤ ∑ q ∈ Q, C₀ * (N : ℝ) ^ t * (q : ℝ) ^ (-t) := hAc.trans (sum_le_sum hfib)
    _ ≤ C₀ * (N : ℝ) ^ t * H := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = _ := by ring

end OMA.E535U

open OMA.E535U Finset Filter

theorem OMA.solution : type_of% @Erdos535.erdos_535.variants.erdos_upper_bound := by
  intro r hr ε hε
  obtain ⟨K, hK⟩ := gcd_free_bound (show 2 ≤ r by omega) (show 0 < ε / 2 by linarith)
  filter_upwards [((tendsto_rpow_atTop (show 0 < ε / 2 by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K, eventually_ge_atTop 1] with N hKN hN
  change K ≤ (N : ℝ) ^ (ε / 2) at hKN
  let C := {k : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ GcdFree r A ∧ A.card = k}
  have hC1 : C.Nonempty := ⟨0, ∅, empty_subset _, fun S hS hSr => by simp [subset_empty.1 hS] at hSr; omega, card_empty⟩
  have hC2 : BddAbove C := ⟨N, fun k ⟨A, hA, _, h⟩ => h ▸ by simpa using card_le_card hA⟩
  obtain ⟨A, hA, hf, he⟩ := Nat.sSup_mem hC1 hC2
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  change ((sSup C : ℕ) : ℝ) ≤ _; rw [← he]
  exact ((hK N hN A hA hf).trans (mul_le_mul_of_nonneg_right hKN (by positivity))).trans <|
    (by rw [← Real.rpow_add hpos]; congr 1; ring : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) = (N : ℝ) ^ ((1 : ℝ) / 2 + ε)).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith))
