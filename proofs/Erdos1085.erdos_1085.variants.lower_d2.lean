import FormalConjectures.ErdosProblems.«1085»
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Choose.Factorization

namespace OMA.E1085
open Finset Real Filter
open scoped EuclideanGeometry Classical Topology

abbrev arg (X i : ℕ) := 2 * (X + i)
abbrev qnorm (X i : ℕ) := (arg X i) ^ 2 + 1

lemma root_mod {X i p e : ℕ} (he : 0 < e) (h : p ^ e ∣ qnorm X i) : (arg X i : ZMod p) ^ 2 = -1 := by
  simpa only [qnorm, Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg] using
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p he.ne').trans h)

lemma prime_supply (k : ℕ) (hk : 8 ≤ k) : ∃ S : Finset ℕ, S.card = k ∧
    ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ p ≤ k ^ 10 := by
  let X := k ^ 4; let L := 8 * k; let M := k ^ 10; let W := ∏ i ∈ range L, qnorm X i
  have hkpos : 0 < k := by omega
  have hW : W ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have hLk : L ≤ k ^ 2 := (Nat.mul_le_mul_right k hk).trans_eq (by ring)
  have hLX : L ≤ X := hLk.trans (Nat.pow_le_pow_right hkpos (by decide : 2 ≤ 4))
  have hLM : L ≤ M := hLk.trans (Nat.pow_le_pow_right hkpos (by decide : 2 ≤ 10))
  have hu (i : ℕ) (hi : i ∈ range L) : arg X i < k ^ 5 := by
    have := mem_range.mp hi
    calc arg X i < 4 * X := by dsimp [arg]; omega
      _ ≤ k * X := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp [X]; ring
  have hbounds (i : ℕ) (hi : i ∈ range L) : qnorm X i ≤ M :=
    (Nat.pow_lt_pow_left (hu i hi) (by decide : 2 ≠ 0)).trans_eq (by ring)
  have hcount : k ≤ W.primeFactors.card := by
    by_contra! h
    have hlow : k ^ (8 * L) ≤ W := calc
      k ^ (8 * L) = ∏ _i ∈ range L, k ^ 8 := by simp [pow_mul]
      _ ≤ W := prod_le_prod' fun i _ => by change k ^ 8 ≤ (2 * (k ^ 4 + i)) ^ 2 + 1; nlinarith [Nat.zero_le (k ^ 4 * i), Nat.zero_le (i ^ 2)]
    have hLpow : L.factorial ≤ k ^ (2 * L) :=
      (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hLk _).trans_eq (pow_mul _ _ _).symm)
    have hWbound : W ≤ L.factorial ^ 2 * M ^ (2 * W.primeFactors.card) := by
      have wp (p : ℕ) (hpp : p ∈ W.primeFactors) : p ^ W.factorization p ≤ (p ^ L.factorial.factorization p) ^ 2 * M ^ 2 := by
        have hp := Nat.prime_of_mem_primeFactors hpp
        let _ : Fact p.Prime := ⟨hp⟩
        have hn : p ≠ 2 := by
          rintro rfl
          obtain ⟨i, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hpp)
          have : qnorm X i % 2 = 1 := by simp [qnorm, arg, Nat.add_mod, Nat.pow_mod]
          have := Nat.mod_eq_zero_of_dvd hd; omega
        let E := Ico 1 (Nat.log p M + 1)
        have hval : W.factorization p ≤ 2 * L.factorial.factorization p + 2 * Nat.log p M := by
          have hsum : (∑ i ∈ range L, (qnorm X i).factorization p) = ∑ e ∈ E, ((range L).filter fun i => p ^ e ∣ qnorm X i).card := calc
            _ = ∑ i ∈ range L, (E.filter fun e => p ^ e ∣ qnorm X i).card := sum_congr rfl fun i hi =>
                Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.zero_lt_succ _) ((hbounds _ hi).trans_lt (Nat.lt_pow_succ_log_self hp.one_lt _))
            _ = _ := by simp only [card_filter]; rw [sum_comm]
          rw [Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply, hsum]
          have hfac : L.factorial.factorization p = ∑ e ∈ E, L / p ^ e :=
            Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right hLM) (Nat.lt_succ_self _))
          have hrc : ∀ e ∈ E, ((range L).filter fun i => p ^ e ∣ qnorm X i).card ≤ 2 * (L / p ^ e + 1) := fun e heE => by
            have he : 0 < e := (mem_Ico.mp heE).1
            let A := (range L).filter fun i => p ^ e ∣ qnorm X i
            change A.card ≤ _
            by_cases hempty : A.Nonempty
            · obtain ⟨j, hj⟩ := hempty
              let S : Finset (ZMod p) := {(arg X j : ZMod p), -(arg X j : ZMod p)}
              let f (i : ℕ) := (i / p ^ e, (arg X i : ZMod p))
              have hmem (i : ℕ) (hi : i ∈ A) : f i ∈ range (L / p ^ e + 1) ×ˢ S := by
                obtain h1 | h1 := sq_eq_sq_iff_eq_or_eq_neg.mp ((root_mod he (mem_filter.mp hi).2).trans (root_mod he (mem_filter.mp hj).2).symm) <;>
                  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le)),
                    by simpa [f, S] using (show (arg X i : ZMod p) = arg X j ∨ (arg X i : ZMod p) = -(arg X j : ZMod p) by tauto)⟩
              have hc := card_le_card_of_injOn f hmem fun i hi i' hi' eq => by
                have hs : (arg X i : ZMod p) = arg X i' := congrArg Prod.snd eq
                have hp2 : (2 : ZMod p) ≠ 0 := by
                  change ((2 : ℕ) : ZMod p) ≠ 0; rw [ne_eq, ZMod.natCast_eq_zero_iff]
                  exact fun h => hn ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
                have hnr : (arg X i : ZMod p) ≠ 0 := fun h => by have hr := root_mod he (mem_filter.mp hi).2; simp [h] at hr
                have hc2 : ¬ (p : ℤ) ∣ 2 * ((arg X i : ℤ) + (arg X i' : ℤ)) := fun h => by
                  have eq' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
                  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast] at eq'
                  rw [← hs, ← two_mul] at eq'; exact mul_ne_zero hp2 (mul_ne_zero hp2 hnr) eq'
                have hd : (p : ℤ) ^ e ∣ ((i' : ℤ) - i) * (2 * ((arg X i : ℤ) + (arg X i' : ℤ))) := by
                  rw [show ((i' : ℤ) - i) * (2 * ((arg X i : ℤ) + (arg X i' : ℤ))) = (qnorm X i' : ℤ) - (qnorm X i : ℤ) by simp only [qnorm, arg]; push_cast; ring]
                  exact dvd_sub (by exact_mod_cast (mem_filter.mp hi').2) (by exact_mod_cast (mem_filter.mp hi).2)
                have diff := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right e hc2 hd
                have hcong : i % p ^ e = i' % p ^ e := (ZMod.natCast_eq_natCast_iff' i i' (p ^ e)).mp
                  (by simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (i : ℤ) (i' : ℤ) (p ^ e)).mpr (by exact_mod_cast diff))
                have h1 := Nat.mod_add_div i (p ^ e); have h2 := Nat.mod_add_div i' (p ^ e)
                have heq : i / p ^ e = i' / p ^ e := congrArg Prod.fst eq
                rw [hcong, heq] at h1; omega
              have hc' : A.card ≤ (L / p ^ e + 1) * S.card := by simpa [card_product, card_range] using hc
              simpa [mul_comm] using hc'.trans (Nat.mul_le_mul_left _ card_le_two)
            · simp [not_nonempty_iff_eq_empty.mp hempty]
          calc _ ≤ ∑ e ∈ E, 2 * (L / p ^ e + 1) := sum_le_sum hrc
            _ = _ := by simp [mul_add, sum_add_distrib, ← mul_sum, ← hfac, E, Nat.card_Ico, mul_comm (Nat.log p M) 2]
        calc _ ≤ p ^ (2 * L.factorial.factorization p + 2 * Nat.log p M) := Nat.pow_le_pow_right hp.pos hval
          _ = (p ^ L.factorial.factorization p) ^ 2 * (p ^ Nat.log p M) ^ 2 := by
              rw [pow_add, ← pow_mul, ← pow_mul, mul_comm 2 (L.factorial.factorization p), mul_comm 2 (Nat.log p M)]
          _ ≤ _ := by gcongr; exact Nat.pow_log_le_self _ (pow_ne_zero _ hkpos.ne')
      have hpart : ∏ p ∈ W.primeFactors, p ^ L.factorial.factorization p ≤ L.factorial := by
        have h1 : ∏ p ∈ W.primeFactors ∩ L.factorial.primeFactors, p ^ L.factorial.factorization p =
            ∏ p ∈ W.primeFactors, p ^ L.factorial.factorization p := prod_subset inter_subset_left fun p hp hpt => by
          have : L.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using fun h => hpt (mem_inter.mpr ⟨hp, h⟩))
          simp [this]
        rw [← h1]
        exact (prod_le_prod_of_subset_of_one_le' inter_subset_right fun p hp _ =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos).trans_eq (Nat.prod_primeFactors_pow_factorization L.factorial_ne_zero).symm
      calc W = ∏ p ∈ W.primeFactors, p ^ W.factorization p := Nat.prod_primeFactors_pow_factorization hW
        _ ≤ ∏ p ∈ W.primeFactors, ((p ^ L.factorial.factorization p) ^ 2 * M ^ 2) := prod_le_prod' wp
        _ = (∏ p ∈ W.primeFactors, p ^ L.factorial.factorization p) ^ 2 * M ^ (2 * W.primeFactors.card) := by rw [prod_mul_distrib, prod_pow, prod_const, pow_mul]
        _ ≤ _ := by gcongr
    have high : W ≤ k ^ (4 * L + 20 * k) := calc
      W ≤ L.factorial ^ 2 * M ^ (2 * W.primeFactors.card) := hWbound
      _ ≤ (k ^ (2 * L)) ^ 2 * (k ^ 10) ^ (2 * k) := Nat.mul_le_mul (Nat.pow_le_pow_left hLpow 2) (Nat.pow_le_pow_right (pow_pos hkpos _) (by omega))
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    exact (Nat.pow_lt_pow_right (show 1 < k by omega) (show 4 * L + 20 * k < 8 * L by dsimp [L]; omega)).not_ge (hlow.trans high)
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hcount
  refine ⟨S, hcard, fun p hp => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors (hS hp)
  obtain ⟨i, hi, hdiv⟩ := (hpp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors (hS hp))
  have hn : p ≠ 2 := by rintro rfl; have h := Nat.mod_eq_zero_of_dvd hdiv; simp [qnorm, arg, Nat.add_mod, Nat.pow_mod] at h
  have h4 : p % 4 = 1 := by
    let _ : Fact p.Prime := ⟨hpp⟩
    have := @ZMod.mod_four_ne_three_of_sq_eq_neg_one p _ _ (root_mod (e := 1) (by decide) (by simpa using hdiv))
    have := hpp.mod_two_eq_one_iff_ne_two.mpr hn; omega
  exact ⟨hpp, h4, (Nat.le_of_dvd (Nat.zero_lt_succ _) hdiv).trans (hbounds i hi)⟩

def gm (a b : ℤ) (u : ℤ × ℤ) : ℤ × ℤ := (a * u.1 - b * u.2, b * u.1 + a * u.2)

lemma many_vectors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) :
    ∃ D : Finset (ℤ × ℤ), 2 ^ S.card ≤ D.card ∧ ∀ x ∈ D, x.1 ^ 2 + x.2 ^ 2 = ((∏ p ∈ S, p : ℕ) : ℤ) := by
  induction S using Finset.induction with
  | empty => exact ⟨{(1, 0)}, by simp, by simp⟩
  | @insert p S hpS ih =>
    obtain ⟨hp, hm⟩ := hS p (mem_insert_self ..)
    have hS' : ∀ q ∈ S, q.Prime ∧ q % 4 = 1 := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨D, hcard, hnorm⟩ := ih hS'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have ha : a ≠ 0 := by rintro rfl; exact hp.prime.not_isSquare ⟨b, by simpa [pow_two] using hab.symm⟩
    have hb : b ≠ 0 := by rintro rfl; exact hp.prime.not_isSquare ⟨a, by simpa [pow_two] using hab.symm⟩
    have ha' : a < p := by nlinarith [Nat.one_le_iff_ne_zero.mpr hb, Nat.le_self_pow (by decide : 2 ≠ 0) a]
    have hb' : b < p := by nlinarith [Nat.one_le_iff_ne_zero.mpr ha, Nat.le_self_pow (by decide : 2 ≠ 0) b]
    have hN : ¬ p ∣ ∏ q ∈ S, q := fun hd =>
      let ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
      hpS ((Nat.prime_dvd_prime_iff_eq hp (hS' q hq).1).mp hpq ▸ hq)
    have hnodiv : ¬ p ∣ 2 * a * b * (∏ q ∈ S, q) := by
      simp only [Nat.Prime.dvd_mul hp, not_or]
      exact ⟨⟨⟨fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega,
        fun h => (Nat.not_le.mpr ha') (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h)⟩,
        fun h => (Nat.not_le.mpr hb') (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h)⟩, hN⟩
    have hnormab : (a : ℤ) ^ 2 + b ^ 2 = p := by exact_mod_cast hab
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have gm_inj : ∀ c d : ℤ, c ^ 2 + d ^ 2 ≠ 0 → Function.Injective (gm c d) := fun c d h ⟨x, y⟩ ⟨u, v⟩ he => by
      have h₀ : c * x - d * y = c * u - d * v := congrArg Prod.fst he
      have h₁ : d * x + c * y = d * u + c * v := congrArg Prod.snd he
      have hx : (c ^ 2 + d ^ 2) * (x - u) = 0 := by linear_combination c * h₀ + d * h₁
      have hy : (c ^ 2 + d ^ 2) * (y - v) = 0 := by linear_combination -d * h₀ + c * h₁
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h)) (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h))
    have hd : Disjoint (D.image (gm a b)) (D.image (gm a (-b))) := disjoint_left.mpr fun z hz hz' => by
      obtain ⟨⟨x, y⟩, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨⟨u, v⟩, _, hy⟩ := mem_image.mp hz'
      have h₀ : (a : ℤ) * x - b * y = a * u - (-b) * v := congrArg Prod.fst hy.symm
      have h₁ : (b : ℤ) * x + a * y = (-b) * u + a * v := congrArg Prod.snd hy.symm
      have hu : ((a : ℤ) ^ 2 + b ^ 2) * u = (a ^ 2 - b ^ 2) * x - 2 * a * b * y := by linear_combination -(a : ℤ) * h₀ + (b : ℤ) * h₁
      have hv : ((a : ℤ) ^ 2 + b ^ 2) * v = 2 * a * b * x + (a ^ 2 - b ^ 2) * y := by linear_combination -(b : ℤ) * h₀ - (a : ℤ) * h₁
      have hh : 2 * (a : ℤ) * b * (x ^ 2 + y ^ 2) = ((a : ℤ) ^ 2 + b ^ 2) * (v * x - u * y) := by linear_combination y * hu - x * hv
      have hxn := hnorm (x, y) hx; dsimp at hxn; rw [hxn, hnormab] at hh
      have hd' : (p : ℤ) ∣ 2 * (a : ℤ) * b * (∏ q ∈ S, q : ℕ) := ⟨_, hh⟩
      exact hnodiv (by exact_mod_cast hd')
    refine ⟨D.image (gm a b) ∪ D.image (gm a (-b)), ?_, fun x hx => ?_⟩
    · rw [card_union_of_disjoint hd, card_image_of_injective _ (gm_inj a b (hnormab ▸ hp0)),
        card_image_of_injective _ (gm_inj a (-b) (by simpa [hnormab] using hp0)), card_insert_of_notMem hpS, pow_succ]; omega
    · rw [prod_insert hpS, Nat.cast_mul]
      rcases mem_union.mp hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := mem_image.mp hx <;>
        · have hyn := hnorm y hy; dsimp [gm]; linear_combination (y.1 ^ 2 + y.2 ^ 2) * hnormab + (p : ℤ) * hyn

lemma grid (D : Finset (ℤ × ℤ)) (M m n : ℕ) (hM : 0 < M) (hm : M ≤ m ^ 2)
    (space : 9 * m ^ 2 ≤ n) (norm : ∀ d ∈ D, d.1 ^ 2 + d.2 ^ 2 = (M : ℤ)) :
    m ^ 2 * D.card ≤ 2 * Erdos1085.f 2 n := by
  let t : ℝ := Real.sqrt M
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hM)).ne'
  let pt (z : ℤ × ℤ) : ℝ² := !₂[(z.1 : ℝ) / t, (z.2 : ℝ) / t]
  have pt_inj : Function.Injective pt := fun a b he => Prod.ext
    (by have : (a.1 : ℝ) / t = (b.1 : ℝ) / t := by simpa [pt] using congrArg (fun z : ℝ² => z 0) he
        exact_mod_cast (div_left_inj' ht).mp this)
    (by have : (a.2 : ℝ) / t = (b.2 : ℝ) / t := by simpa [pt] using congrArg (fun z : ℝ² => z 1) he
        exact_mod_cast (div_left_inj' ht).mp this)
  let B : Finset ℤ := Ico 0 (m : ℤ)
  let K : Finset ℤ := Ico (-(m : ℤ)) (2 * m)
  let Q₀ := (K ×ˢ K).image pt
  have kc : K.card = 3 * m := by simp [K, Int.card_Ico]; omega
  have bc : B.card = m := by simp [B, Int.card_Ico]
  obtain ⟨Q, sub, hQ⟩ := Infinite.exists_superset_card_eq Q₀ n (by
    have h : Q₀.card ≤ K.card * K.card := card_image_le.trans_eq (card_product K K)
    rw [kc] at h; nlinarith)
  let U := Q.sym2.filter fun e => dist e.out.1 e.out.2 = 1
  let ordered (e : Sym2 ℝ²) : Finset (ℝ² × ℝ²) := {e.out, e.out.swap}
  let enc (pd : (ℤ × ℤ) × (ℤ × ℤ)) := (pt pd.1, pt (pd.1 + pd.2))
  have enc_inj : Function.Injective enc := fun ⟨p, d⟩ ⟨q, e⟩ he => by
    have h₁ : p = q := pt_inj (congrArg Prod.fst he)
    have h₂ : p + d = q + e := pt_inj (congrArg Prod.snd he)
    subst q; exact Prod.ext rfl (add_left_cancel h₂)
  have send : ∀ pd ∈ (B ×ˢ B) ×ˢ D, enc pd ∈ U.biUnion ordered := fun ⟨p, d⟩ hpd => by
    obtain ⟨hp, hd⟩ := mem_product.mp hpd
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have hx' : 0 ≤ p.1 ∧ p.1 < (m : ℤ) := mem_Ico.mp hx
    have hy' : 0 ≤ p.2 ∧ p.2 < (m : ℤ) := mem_Ico.mp hy
    have hn := norm d hd
    have mm : (M : ℤ) ≤ (m : ℤ) ^ 2 := by exact_mod_cast hm
    have ext (x y : ℤ) (hs : x ^ 2 + y ^ 2 = M) : -(m : ℤ) ≤ x ∧ x ≤ m :=
      ⟨by_contra fun bad => by push Not at bad; nlinarith [sq_nonneg y, mul_pos (by omega : 0 < -(m : ℤ) - x) (by omega : 0 < (m : ℤ) - x)],
       by_contra fun bad => by push Not at bad; nlinarith [sq_nonneg y, mul_pos (by omega : 0 < x - (m : ℤ)) (by omega : 0 < x + (m : ℤ))]⟩
    have dx := ext d.1 d.2 hn; have dy := ext d.2 d.1 (by rwa [add_comm])
    have ha : pt p ∈ Q := sub (mem_image.mpr ⟨p, mem_product.mpr ⟨mem_Ico.mpr (by omega), mem_Ico.mpr (by omega)⟩, rfl⟩)
    have hb : pt (p + d) ∈ Q := sub (mem_image.mpr ⟨p + d, mem_product.mpr ⟨mem_Ico.mpr (by change -(m : ℤ) ≤ p.1 + d.1 ∧ p.1 + d.1 < 2 * m; omega), mem_Ico.mpr (by change -(m : ℤ) ≤ p.2 + d.2 ∧ p.2 + d.2 < 2 * m; omega)⟩, rfl⟩)
    have hdist : dist (pt p) (pt (p + d)) = 1 := by
      have hsum : (d.1 : ℝ) ^ 2 + (d.2 : ℝ) ^ 2 = M := by exact_mod_cast hn
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine (Real.sqrt_eq_iff_eq_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)).mpr ?_
      simp [pt, add_div]; field_simp [ht]
      simpa [sq_abs, t, Real.sq_sqrt (show (0 : ℝ) ≤ M by positivity)] using hsum
    let e := Sym2.mk (pt p) (pt (p + d))
    have he : Sym2.mk e.out.1 e.out.2 = Sym2.mk (pt p) (pt (p + d)) := e.out_eq
    have cases := Sym2.eq_iff.mp he
    refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha, hb⟩, ?_⟩, ?_⟩
    · rcases cases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all [dist_comm]
    · rcases cases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mem_insert.mpr (Or.inl (Prod.ext h₁ h₂).symm)
      · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext h₂.symm h₁.symm))
  have lower := card_le_card_of_injOn enc send enc_inj.injOn
  simp only [card_product, bc] at lower
  have upper : (U.biUnion ordered).card ≤ (unitDistNum Q) * 2 :=
    card_biUnion_le.trans ((sum_le_sum fun _ _ => card_le_two).trans_eq (by simp [U, unitDistNum]))
  have hle : unitDistNum Q ≤ Erdos1085.f 2 n := by
    unfold Erdos1085.f
    refine le_ciSup₂ (f := fun (T : Finset ℝ²) (_ : T.card = n) => unitDistNum T) ⟨n.choose 2, fun k hk => ?_⟩ Q hQ
    rcases Set.mem_iUnion.mp hk with ⟨T, h⟩
    obtain ⟨hc, rfl⟩ := Set.mem_range.mp h
    simpa only [hc] using unitDistNum_le_choose_two T
  nlinarith only [lower, upper, hle]

theorem main : type_of% @Erdos1085.erdos_1085.variants.lower_d2 := by
  refine ⟨log 2 / 160, by positivity, ?_⟩
  have htop : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 256, (tendsto_log_atTop.comp htop).eventually_ge_atTop 1,
    htop.eventually_ge_atTop 1, htop.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 1000))] with n hn hLL hL hsmall
  let L := log (n : ℝ); let H := log L
  change 1 ≤ H at hLL; change 1 ≤ L at hL; change ‖H‖ ≤ (1 / 1000 : ℝ) * ‖L‖ at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ H), abs_of_nonneg (by linarith : 0 ≤ L)] at hsmall
  have hH : 0 < H := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let k : ℕ := ⌊L / (40 * H)⌋₊
  have hden : 0 < 40 * H := by positivity
  have hk : 16 ≤ k := Nat.le_floor ((le_div_iff₀ hden).mpr (by norm_num; linarith))
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hku : (k : ℝ) * (40 * H) ≤ L := (le_div_iff₀ hden).mp (Nat.floor_le (div_nonneg (by linarith) hden.le))
  have hkl : L < ((k : ℝ) + 1) * (40 * H) := (div_lt_iff₀ hden).mp (Nat.lt_floor_add_one _)
  have hlog : log (k : ℝ) ≤ H := log_le_log hkpos (by nlinarith)
  have hp : (k ^ (10 * k)) ^ 2 ≤ n := by
    have h' : ((k : ℝ) ^ (10 * k)) ^ 2 ≤ n := (log_le_log_iff (by positivity) hnpos).mp <| by
      rw [log_pow, log_pow]; change (2 : ℝ) * ((↑(10 * k) : ℝ) * log (k : ℝ)) ≤ L
      push_cast; nlinarith [mul_le_mul_of_nonneg_left hlog hkpos.le]
    exact_mod_cast h'
  let m := n.sqrt / 3
  have hroot : 16 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  have hspace : 9 * m ^ 2 ≤ n := ((by ring : 9 * m ^ 2 = (3 * m) ^ 2).trans_le (Nat.pow_le_pow_left (by dsimp [m]; omega) 2)).trans (Nat.sqrt_le' _)
  have hnside : n ≤ 36 * m ^ 2 := (Nat.lt_succ_sqrt' _).le.trans ((Nat.pow_le_pow_left (by dsimp [m]; omega : n.sqrt + 1 ≤ 3 * m + 3) 2).trans (by nlinarith))
  have hside : n.sqrt ≤ m ^ 2 := by
    have : n.sqrt ≤ 3 * m + 2 := by dsimp [m]; omega
    change n.sqrt ≤ m ^ 2
    nlinarith [Nat.mul_le_mul_right m hm5]
  obtain ⟨S, size, primes⟩ := prime_supply k (by omega)
  obtain ⟨D, hd, hdn⟩ := many_vectors S fun p hp => ⟨(primes p hp).1, (primes p hp).2.1⟩
  let M := ∏ p ∈ S, p
  have hsize : M ≤ k ^ (10 * k) := (prod_le_prod' fun p hp => (primes p hp).2.2).trans_eq (by simp [size, ← pow_mul])
  have count : m ^ 2 * 2 ^ k ≤ 2 * Erdos1085.f 2 n :=
    (Nat.mul_le_mul_left _ (size ▸ hd)).trans (grid D M m n (prod_pos fun p hp => (primes p hp).1.pos)
      (hsize.trans ((Nat.le_sqrt.mpr (by simpa [pow_two] using hp)).trans hside)) hspace hdn)
  have hpower : (n : ℝ) ^ (log 2 / 160 / H) < (2 : ℝ) ^ (k - 7) := by
    rw [rpow_def_of_pos hnpos]; conv_rhs => rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul]
    refine exp_lt_exp.mpr ?_; change L * (log 2 / 160 / H) < _; rw [Nat.cast_sub (by omega : 7 ≤ k)]; push_cast
    have hlog2 : 0 < log 2 := log_pos (by norm_num)
    have hh : L / H < 160 * ((k : ℝ) - 7) := (div_lt_iff₀ hH).mpr <| by
      have hkr : (16 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right hkr hH.le]
    calc L * (log 2 / 160 / H) = (L / H) * (log 2 / 160) := by ring
      _ < (160 * ((k : ℝ) - 7)) * (log 2 / 160) := by gcongr
      _ = _ := by ring
  have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 7) * 128 := by
    rw [← Nat.sub_add_cancel (by omega : 7 ≤ k), pow_add]; norm_num
  have hc : (m : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ 2 * (Erdos1085.f 2 n : ℝ) := by exact_mod_cast count
  have hns : (n : ℝ) ≤ 36 * (m : ℝ) ^ 2 := by exact_mod_cast hnside
  change (n : ℝ) ^ (1 + log 2 / 160 / H) < _; rw [rpow_add hnpos, rpow_one]
  have := mul_lt_mul_of_pos_left hpower hnpos
  have := mul_le_mul_of_nonneg_right hns (by positivity : 0 ≤ (2 : ℝ) ^ (k - 7))
  rw [hsplit] at hc; nlinarith

end OMA.E1085

theorem OMA.solution : type_of% @Erdos1085.erdos_1085.variants.lower_d2 := OMA.E1085.main
