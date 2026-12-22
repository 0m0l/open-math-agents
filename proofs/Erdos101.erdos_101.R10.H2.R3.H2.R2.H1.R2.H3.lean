import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
/- References:
The parent reduction describes the within-block pair bound and the use of common block indices.
The ordered-buckets argument in proofs/Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.lean supplies the rank block construction.
-/

namespace OMA.Erdos101OrderBlocks

open Finset
open scoped BigOperators

private theorem rankCuts {β : Type} {N k w : ℕ} (C : Finset β)
    (E : β → Finset (Fin N)) (hN : 0 < N) (hk : 0 < k) (hw : 0 < w)
    (hcover : N < k * w)
    (hfour : ∀ n ∈ C, (E n).card = 4)
    (hlinear : ∀ n ∈ C, ∀ m ∈ C, ∀ x y, x ≠ y →
      x ∈ E n → y ∈ E n → x ∈ E m → y ∈ E m → n = m)
    (T : ℝ) (hT : 0 < T)
    (hdense : (N : ℝ) * (w : ℝ) + (k : ℝ)^4 * T ≤ C.card) :
    ∃ (D : Finset β) (cut : Fin 3 → Fin N), D ⊆ C ∧ T ≤ D.card ∧
      StrictMono cut ∧ ∀ n ∈ D, ∀ i : Fin 3,
        ((E n).filter (· < cut i)).card = i.val + 1 := by
  classical
  let v (n : β) (j : Fin 4) : Fin N :=
    if hn : (E n).card = 4 then ((E n).orderIsoOfFin hn j).val else ⟨0, hN⟩
  have hv (n) (hn : n ∈ C) (j) : v n j = ((E n).orderIsoOfFin (hfour n hn) j).val := by
    simp only [v, dif_pos (hfour n hn)]
  have hvmem n (hn : n ∈ C) j : v n j ∈ E n := by
    rw [hv n hn]
    exact ((E n).orderIsoOfFin (hfour n hn) j).property
  have hvmono n (hn : n ∈ C) : StrictMono (v n) := by
    intro i j hij
    rw [hv n hn i, hv n hn j]
    exact Subtype.coe_lt_coe.mpr (((E n).orderIsoOfFin (hfour n hn)).strictMono hij)
  have hvsurj n (hn : n ∈ C) x (hx : x ∈ E n) : ∃ j, v n j = x := by
    let e := (E n).orderIsoOfFin (hfour n hn)
    exact ⟨e.symm ⟨x, hx⟩, (hv n hn _).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  let b (x : Fin N) : Fin k :=
    ⟨x.val / w, (Nat.div_lt_iff_lt_mul hw).mpr
      (x.isLt.trans hcover)⟩
  let sig (n : β) (j : Fin 4) := b (v n j)
  let B := C.filter (fun n => ¬ Function.Injective (sig n))
  let G := C.filter (fun n => Function.Injective (sig n))
  have collision (n : β) (hn : n ∈ B) :
      ∃ p : Fin 4 × Fin 4, sig n p.1 = sig n p.2 ∧ p.1 ≠ p.2 := by
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp (mem_filter.mp hn).2
    exact ⟨(i, j), hij, hne⟩
  let pair (n : β) : Fin 4 × Fin 4 := if hn : n ∈ B then (collision n hn).choose else (0, 0)
  have hpair n (hn : n ∈ B) :
      sig n (pair n).1 = sig n (pair n).2 ∧ (pair n).1 ≠ (pair n).2 := by
    simpa only [pair, dif_pos hn] using (collision n hn).choose_spec
  -- The first rank determines the block of the second vertex.
  let key (n : β) : Fin N × Fin w :=
    (v n (pair n).1, ⟨(v n (pair n).2).val % w, Nat.mod_lt _ hw⟩)
  have hbad : B.card ≤ N * w := by
    refine (Finset.card_le_card_of_injOn key (t := Finset.univ) (by simp) ?_).trans_eq ?_
    · intro n hn m hm hnm
      have hnC : n ∈ C := (mem_filter.mp hn).1
      have hmC : m ∈ C := (mem_filter.mp hm).1
      have hfirst : v n (pair n).1 = v m (pair m).1 := congrArg Prod.fst hnm
      have hmod : (v n (pair n).2).val % w = (v m (pair m).2).val % w :=
        congrArg (fun p : Fin N × Fin w => p.2.val) hnm
      have hdiv : (v n (pair n).2).val / w = (v m (pair m).2).val / w :=
        congrArg Fin.val ((hpair n hn).1.symm.trans
          ((congrArg b hfirst).trans (hpair m hm).1))
      have hsecond : v n (pair n).2 = v m (pair m).2 := by
        apply Fin.ext
        calc
          (v n (pair n).2).val = (v n (pair n).2).val % w + w * ((v n (pair n).2).val / w) :=
            (Nat.mod_add_div _ _).symm
          _ = (v m (pair m).2).val := by rw [hmod, hdiv, Nat.mod_add_div]
      exact hlinear n hnC m hmC _ _
        (fun he => (hpair n hn).2 ((hvmono n hnC).injective he))
        (hvmem n hnC _) (hvmem n hnC _)
        (hfirst.symm ▸ hvmem m hmC _) (hsecond.symm ▸ hvmem m hmC _)
    · simp [Fintype.card_prod]
  have hsplit : G.card + B.card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (fun n => Function.Injective (sig n))
  have hsplitR : (G.card : ℝ) + B.card = C.card := by exact_mod_cast hsplit
  have hbadR : (B.card : ℝ) ≤ (N : ℝ) * (w : ℝ) := by exact_mod_cast hbad
  have hgood : (k : ℝ)^4 * T ≤ G.card := by linarith only [hdense, hsplitR, hbadR]
  let F (s : Fin 4 → Fin k) := G.filter (fun n => sig n = s)
  have hfib : G.card = ∑ s : Fin 4 → Fin k, (F s).card :=
    Finset.card_eq_sum_card_fiberwise (f := sig) (t := Finset.univ) (by simp)
  have hfibR : (G.card : ℝ) = ∑ s : Fin 4 → Fin k, ((F s).card : ℝ) := by
    exact_mod_cast hfib
  have havg : (∑ _s : Fin 4 → Fin k, T) ≤ ∑ s : Fin 4 → Fin k, ((F s).card : ℝ) := by
    rw [← hfibR, Finset.sum_const, nsmul_eq_mul]
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hgood
  have hdom : (Finset.univ : Finset (Fin 4 → Fin k)).Nonempty :=
    ⟨fun _ => ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le hdom havg
  have hdpos : (F s).Nonempty := Finset.card_pos.mp (by exact_mod_cast hT.trans_le hs)
  obtain ⟨n₀, hn₀⟩ := hdpos
  have hsC n (hn : n ∈ F s) : n ∈ C := (mem_filter.mp (mem_filter.mp hn).1).1
  have hsig n (hn : n ∈ F s) : sig n = s := (mem_filter.mp hn).2
  have hsmono : StrictMono s := by
    rw [← hsig n₀ hn₀]
    have hinj : Function.Injective (sig n₀) := (mem_filter.mp (mem_filter.mp hn₀).1).2
    intro i j hij
    exact lt_of_le_of_ne
      (Nat.div_le_div_right ((hvmono n₀ (hsC n₀ hn₀) hij).le))
      (fun he => hij.ne (hinj he))
  have hbound (j : Fin 4) : (s j).val * w < N := by
    rw [← hsig n₀ hn₀]
    change (v n₀ j).val / w * w < N
    exact (Nat.div_mul_le_self _ _).trans_lt (v n₀ j).isLt
  -- Start each cut at the first rank of the next occupied block.
  let next (i : Fin 3) : Fin 4 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let cut (i : Fin 3) : Fin N := ⟨(s (next i)).val * w, hbound _⟩
  refine ⟨F s, cut, ?_, hs, ?_, ?_⟩
  · intro n hn
    exact hsC n hn
  · intro i j hij
    have hnext : next i < next j := Nat.add_lt_add_right hij 1
    exact Nat.mul_lt_mul_of_pos_right (hsmono hnext) hw
  · intro n hn i
    have hlt (j : Fin 4) : v n j < cut i ↔ j < next i := by
      change (v n j).val < (s (next i)).val * w ↔ j < next i
      rw [← Nat.div_lt_iff_lt_mul hw]
      change (sig n j).val < (s (next i)).val ↔ j < next i
      rw [hsig n hn]
      exact hsmono.lt_iff_lt
    have heq : (E n).filter (· < cut i) = (Finset.Iio (next i)).image (v n) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx, hltx⟩ := mem_filter.mp hx
        obtain ⟨j, rfl⟩ := hvsurj n (hsC n hn) x hx
        exact mem_image.mpr ⟨j, Finset.mem_Iio.mpr ((hlt j).mp hltx), rfl⟩
      · intro hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨hvmem n (hsC n hn) j, (hlt j).mpr (Finset.mem_Iio.mp hj)⟩
    rw [heq, Finset.card_image_of_injective _ (hvmono n (hsC n hn)).injective, Fin.card_Iio]

end OMA.Erdos101OrderBlocks

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H3 := by
  classical
  intro η hη
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / η)
  have hkR : (0 : ℝ) < k := (div_pos (by norm_num) hη).trans hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hkη : 2 ≤ η / 2 * (k : ℝ) := by
    have h := (div_lt_iff₀ hη).mp hk
    nlinarith
  let δ : ℝ := (η / 2) / (k : ℝ)^4
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  refine ⟨δ, hδ, k, ?_⟩
  intro α β U C inc h hsize hinj hfour hlinear hdense
  let N := U.card
  have hN : 0 < N := hkN.trans_le hsize
  let w := N / k + 1
  have hw : 0 < w := Nat.succ_pos _
  have hcover : N < k * w := by
    have hrem := Nat.mod_lt N hkN
    have hdiv := Nat.mod_add_div N k
    dsimp [w]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hwidth : w * k ≤ 2 * N := by
    dsimp [w]
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self N k
    change k ≤ N at hsize
    omega
  have hwidthR : (w : ℝ) * (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hwidth
  have hsmall : (w : ℝ) ≤ (η / 2) * (N : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hkR
    calc
      (w : ℝ) * k ≤ 2 * (N : ℝ) := hwidthR
      _ ≤ (η / 2 * (k : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right hkη (Nat.cast_nonneg _)
      _ = (η / 2 * (N : ℝ)) * (k : ℝ) := by ring
  have hbad : (N : ℝ) * (w : ℝ) ≤ (η / 2) * (N : ℝ)^2 := by
    calc
      _ ≤ (N : ℝ) * (η / 2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
      _ = _ := by ring
  have hδeq : (k : ℝ)^4 * δ = η / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hkR.ne')
  have hcount : (N : ℝ) * (w : ℝ) + (k : ℝ)^4 * (δ * (N : ℝ)^2) ≤ C.card := by
    calc
      _ ≤ (η / 2) * (N : ℝ)^2 + (k : ℝ)^4 * (δ * (N : ℝ)^2) := add_le_add hbad le_rfl
      _ = (η / 2) * (N : ℝ)^2 + ((k : ℝ)^4 * δ) * (N : ℝ)^2 := by ring
      _ = η * (N : ℝ)^2 := by rw [hδeq]; ring
      _ ≤ C.card := hdense
  let S := U.image h
  let e : Fin N ≃o S := S.orderIsoOfFin (Finset.card_image_of_injOn hinj)
  have hmem {u} (hu : u ∈ U) : h u ∈ S := Finset.mem_image_of_mem h hu
  let r (u : α) : Fin N := if hu : h u ∈ S then e.symm ⟨h u, hu⟩ else ⟨0, hN⟩
  have hrval {u} (hu : u ∈ U) : (e (r u)).val = h u := by
    rw [show r u = e.symm ⟨h u, hmem hu⟩ from dif_pos (hmem hu), e.apply_symm_apply]
  have hrinj : Set.InjOn r ↑U := by
    intro u hu v hv huv
    apply hinj hu hv
    rw [← hrval hu, ← hrval hv, huv]
  have hrlt {u} (hu : u ∈ U) (j : Fin N) : r u < j ↔ h u < (e j).val := by
    rw [← hrval hu]
    exact e.strictMono.lt_iff_lt.symm
  let E (n : β) := (U.filter (inc n)).image r
  have hE n : (E n).card = (U.filter (inc n)).card :=
    Finset.card_image_of_injOn (hrinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hunique : ∀ n ∈ C, ∀ m ∈ C, ∀ x y, x ≠ y →
      x ∈ E n → y ∈ E n → x ∈ E m → y ∈ E m → n = m := by
    intro n hn m hm x y hxy hxn hyn hxm hym
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hxn
    obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp hyn
    obtain ⟨u', hu', hu'x⟩ := Finset.mem_image.mp hxm
    obtain ⟨v', hv', hv'y⟩ := Finset.mem_image.mp hym
    obtain ⟨huU, hun⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvU, hvn⟩ := Finset.mem_filter.mp hv
    obtain ⟨hu'U, hum⟩ := Finset.mem_filter.mp hu'
    obtain ⟨hv'U, hvm⟩ := Finset.mem_filter.mp hv'
    have hu_eq := hrinj huU hu'U (hux.trans hu'x.symm)
    have hv_eq := hrinj hvU hv'U (hvy.trans hv'y.symm)
    have huv : u ≠ v := by
      intro he
      exact hxy (hux.symm.trans ((congrArg r he).trans hvy))
    exact hlinear n hn m hm u huU v hvU huv hun hvn (hu_eq.symm ▸ hum) (hv_eq.symm ▸ hvm)
  obtain ⟨D, cut, hDC, hD, hmono, hcut⟩ :=
    OMA.Erdos101OrderBlocks.rankCuts C E hN hkN hw hcover (fun n hn => (hE n).trans (hfour n hn)) hunique
      (δ * (N : ℝ)^2) (mul_pos hδ (pow_pos (by exact_mod_cast hN) _)) hcount
  refine ⟨D, fun i => (e (cut i)).val, hDC, hD, ?_, ?_⟩
  · intro i j hij
    exact e.strictMono (hmono hij)
  · intro n hn i
    let A := U.filter (fun u => inc n u ∧ h u < (e (cut i)).val)
    have hA : A.image r = (E n).filter (· < cut i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨huU, hun, huc⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem r (Finset.mem_filter.mpr ⟨huU, hun⟩), (hrlt huU _).mpr huc⟩
      · intro hx
        obtain ⟨hx, hxc⟩ := Finset.mem_filter.mp hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨huU, hun⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_image_of_mem r (Finset.mem_filter.mpr ⟨huU, hun, (hrlt huU _).mp hxc⟩)
    have hAc : (A.image r).card = A.card :=
      Finset.card_image_of_injOn (hrinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    change A.card = _
    rw [← hAc, hA, hcut n hn i]
