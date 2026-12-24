import OMAReductions.R_mo_259626_R1
import Mathlib

namespace OMA.S_mo_259626

private lemma eval_modEq {k : ℕ} {q : ℤ} (P : MvPolynomial (Fin k) ℤ)
    {u v : Fin k → ℤ} (h : ∀ j, u j ≡ v j [ZMOD q]) :
    MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q] := by
  induction P using MvPolynomial.induction_on <;> simp [*, Int.ModEq.add, Int.ModEq.mul]

private def modQ {k q : ℕ} (hq : 0 < q) (u : Fin k → ℤ) : Fin k → Fin q :=
  fun j => ⟨(u j % q).toNat, by have := (u j).emod_lt_of_pos (Int.natCast_pos.2 hq); omega⟩

private lemma modQ_val {k q : ℕ} (hq : 0 < q) (u : Fin k → ℤ) (j : Fin k) :
    ((modQ hq u j : ℕ) : ℤ) = u j % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private lemma modQ_add_diff {k q : ℕ} (hq : 0 < q) {u : Fin k → ℤ} {v w : Fin k → Fin q}
    (hv : modQ hq u = v) :
    modQ hq (fun j => u j + ((w j : ℤ) - (v j : ℤ))) = w := by
  subst hv
  ext j
  have := (w j).isLt
  rw [← Int.natCast_inj, modQ_val, modQ_val, add_sub_left_comm, Int.emod_def (u j), sub_sub_cancel,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega

private lemma mem_ball_iff {k R : ℕ} {x : Fin k → ℤ} :
    x ∈ ball k R ↔ ∑ i, (x i)^2 ≤ (R : ℤ)^2 := by
  simp only [ball, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  exact fun h i => abs_le_of_sq_le_sq'
    ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h) (by positivity)

private lemma card_interval_shift_out (R : ℕ) (M d : ℤ) :
    ((Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2)).card ≤ d.natAbs := by
  have hsq (t : ℤ) : t^2 ≤ M ↔ 0 ≤ M ∧ t.natAbs ≤ Nat.sqrt M.toNat := by
    by_cases h0 : 0 ≤ M
    · simp [h0, Nat.le_sqrt']
    · simp only [h0, false_and, iff_false, not_le]; nlinarith [sq_nonneg t]
  generalize Nat.sqrt M.toNat = n at hsq
  calc _ ≤ (Finset.Icc ((n : ℤ) - d + 1) n ∪ Finset.Icc (-(n : ℤ)) (-n - d - 1)).card :=
        Finset.card_le_card fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, ← not_le, hsq] at ht ⊢
          omega
    _ ≤ _ := Finset.card_union_le _ _
    _ = _ := by simp only [Int.card_Icc]; omega

private lemma card_update_out {k R : ℕ} (j : Fin k) (d : ℤ) :
    ((ball k R).filter (fun x => Function.update x j (x j + d) ∉ ball k R)).card ≤
      d.natAbs * (2 * R + 1)^(k - 1) := by
  classical
  let B : Finset ({i // i ≠ j} → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R
  let M (y : {i // i ≠ j} → ℤ) : ℤ := (R : ℤ)^2 - ∑ i : {i // i ≠ j}, (y i)^2
  let fiber (y : {i // i ≠ j} → ℤ) : Finset ℤ :=
    (Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M y ∧ M y < (t + d)^2)
  let S := (ball k R).filter (fun x => Function.update x j (x j + d) ∉ ball k R)
  let f : (Fin k → ℤ) → Σ _ : ({i // i ≠ j} → ℤ), ℤ :=
    fun x => ⟨fun i => x i.1, x j⟩
  have hmaps : Set.MapsTo f (S : Set (Fin k → ℤ)) (B.sigma fiber : Set _) := by
    intro x hx
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with ⟨hxball, hxout⟩
    have hxbox : ∀ i, x i ∈ Finset.Icc (-(R : ℤ)) R := by
      unfold ball at hxball
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hxball
      exact hxball.1
    simp only [Finset.mem_coe, Finset.mem_sigma, B, fiber, Fintype.mem_piFinset, Finset.mem_filter]
    refine ⟨fun i => hxbox i.1, hxbox j, ?_, ?_⟩
    · have hsum := mem_ball_iff.mp hxball
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at hsum
      dsimp [M, f]
      linarith
    · have hsum := mt mem_ball_iff.mpr hxout
      have h2 : ∑ i : {i // i ≠ j}, (Function.update x j (x j + d) i)^2 = ∑ i : {i // i ≠ j}, (x i)^2 :=
        Finset.sum_congr rfl fun i _ => by rw [Function.update_of_ne i.2]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j, Function.update_self, h2] at hsum
      dsimp [M, f]
      linarith
  have hinj : Set.InjOn f (S : Set (Fin k → ℤ)) := fun x₁ _ x₂ _ h => funext fun i => by
    by_cases hij : i = j
    · subst hij; exact congrArg Sigma.snd h
    · exact congrFun (congrArg Sigma.fst h) ⟨i, hij⟩
  have hcard : S.card ≤ (B.sigma fiber).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hsigma : (B.sigma fiber).card ≤ B.card * d.natAbs := by
    rw [Finset.card_sigma]
    simpa using Finset.sum_le_card_nsmul B _ _ fun y _ => card_interval_shift_out R (M y) d
  have hB : B.card = (2 * R + 1)^(k - 1) := by
    simp only [B, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    congr 1
    omega
  rw [← hB, Nat.mul_comm]
  exact hcard.trans hsigma

private def pShift {k : ℕ} (δ : Fin k → ℤ) (m : ℕ) (u : Fin k → ℤ) : Fin k → ℤ :=
  fun i => if i.val < m then u i + δ i else u i

private lemma pShift_zero {k : ℕ} (δ : Fin k → ℤ) (u : Fin k → ℤ) :
    pShift δ 0 u = u := by
  funext i; simp [pShift]

private lemma pShift_full {k : ℕ} (δ : Fin k → ℤ) (u : Fin k → ℤ) :
    pShift δ k u = fun i => u i + δ i := by
  funext i; simp [pShift, i.isLt]

private lemma pShift_succ {k : ℕ} (δ : Fin k → ℤ) (j : Fin k) (u : Fin k → ℤ) :
    pShift δ (j.val + 1) u =
      Function.update (pShift δ j.val u) j (pShift δ j.val u j + δ j) := by
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp [pShift]
  · simp [pShift, Function.update_of_ne hij, le_iff_lt_or_eq, Fin.val_ne_of_ne hij]

private lemma exists_step_out {k R : ℕ} (δ : Fin k → ℤ) (u : Fin k → ℤ) :
    ∀ m ≤ k, u ∈ ball k R → pShift δ m u ∉ ball k R →
      ∃ j : Fin k, j.val < m ∧ pShift δ j.val u ∈ ball k R ∧
        pShift δ (j.val + 1) u ∉ ball k R := by
  intro m
  induction m with
  | zero => simp_all [pShift_zero]
  | succ m ih =>
    intro hm hu hout
    by_cases hm_in : pShift δ m u ∈ ball k R
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hm_in, hout⟩
    · obtain ⟨j, hjm, h⟩ := ih (by omega) hu hm_in
      exact ⟨j, by omega, h⟩

private lemma card_shift_out {k R q : ℕ} (δ : Fin k → ℤ)
    (hδ : ∀ j, (δ j).natAbs ≤ q - 1) :
    ((ball k R).filter (fun u => (fun i => u i + δ i) ∉ ball k R)).card ≤
      k * (q - 1) * (2 * R + 1)^(k - 1) := by
  classical
  let E := (ball k R).filter (fun u => (fun i => u i + δ i) ∉ ball k R)
  let stepSet (j : Fin k) :=
    (ball k R).filter (fun u =>
      pShift δ j.val u ∈ ball k R ∧ pShift δ (j.val + 1) u ∉ ball k R)
  have hsub : E ⊆ Finset.univ.biUnion stepSet := by
    intro u hu
    simp only [E, Finset.mem_filter] at hu
    have hout : pShift δ k u ∉ ball k R := by
      rw [pShift_full]
      exact hu.2
    rcases exists_step_out δ u k le_rfl hu.1 hout with ⟨j, _, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hu.1, h1, h2⟩⟩
  have hstep (j : Fin k) : (stepSet j).card ≤ (q - 1) * (2 * R + 1)^(k - 1) := by
    refine (Finset.card_le_card_of_injOn (pShift δ j.val) (fun u hu => ?_)
      fun u₁ _ u₂ _ h => funext fun i => ?_).trans
        ((card_update_out j (δ j)).trans (Nat.mul_le_mul_right _ (hδ j)))
    · simp only [stepSet, Finset.mem_coe, Finset.mem_filter] at hu ⊢
      exact ⟨hu.2.1, pShift_succ δ j u ▸ hu.2.2⟩
    · have hi := congrFun h i
      dsimp [pShift] at hi
      split_ifs at hi <;> omega
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hstep j).trans_eq (by simp [Nat.mul_assoc]))

private lemma card_fiber_diff {k R q : ℕ} (hq : 0 < q) (a b : Fin k → Fin q) :
    (((ball k R).filter (fun u => modQ hq u = a)).card : ℤ) -
      (((ball k R).filter (fun u => modQ hq u = b)).card : ℤ) ≤
      (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1)^(k - 1) := by
  classical
  let δ : Fin k → ℤ := fun j => (b j : ℤ) - (a j : ℤ)
  have hδ (j) : (δ j).natAbs ≤ q - 1 := by
    have := (a j).isLt; have := (b j).isLt; dsimp [δ]; omega
  let Fa := (ball k R).filter (fun u => modQ hq u = a)
  let Fb := (ball k R).filter (fun u => modQ hq u = b)
  let Out := (ball k R).filter (fun u => (fun i => u i + δ i) ∉ ball k R)
  let FaIn := Fa.filter (fun u => (fun i => u i + δ i) ∈ ball k R)
  let FaOut := Fa.filter (fun u => (fun i => u i + δ i) ∉ ball k R)
  have hpart : Fa.card = FaIn.card + FaOut.card := (Finset.card_filter_add_card_filter_not _).symm
  have hin : FaIn.card ≤ Fb.card := Finset.card_le_card_of_injOn (fun u i => u i + δ i)
    (fun u hu => by
      simp only [FaIn, Fa, Fb, Finset.mem_coe, Finset.mem_filter] at hu ⊢
      exact ⟨hu.2, modQ_add_diff hq hu.1.2⟩)
    fun u₁ _ u₂ _ h => funext fun i => add_right_cancel (congrFun h i)
  have hout : FaOut.card ≤ Out.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have := (Nat.cast_le (α := ℤ)).2 ((hpart.trans_le (Nat.add_le_add hin hout)).trans
    (Nat.add_le_add_left (card_shift_out δ hδ) _))
  push_cast [Nat.cast_pred hq] at this
  linarith

private lemma localBound_proof : LocalBound := by
  classical
  intro k R q hk hq P S
  dsimp only
  let G : Finset (Fin k → Fin q) :=
    Finset.univ.filter (fun v : Fin k → Fin q =>
      ∃ i ∈ S, MvPolynomial.eval (fun j => (v j : ℤ)) P % (q : ℤ) = i.val)
  let good (u : Fin k → ℤ) : Prop :=
    ∃ i ∈ S, MvPolynomial.eval u P % (q : ℤ) = i.val
  let T := ball k R
  let fiber (v : Fin k → Fin q) : Finset (Fin k → ℤ) := T.filter (fun u => modQ hq u = v)
  have hgood_iff (u : Fin k → ℤ) : good u ↔ modQ hq u ∈ G := by
    simp only [good, G, Finset.mem_filter, Finset.mem_univ, true_and, modQ_val]
    rw [(eval_modEq P fun j => (Int.mod_modEq (u j) q).symm).eq]
  have hT_card : T.card = ∑ v : Fin k → Fin q, (fiber v).card :=
    Finset.card_eq_sum_card_fiberwise (by simp)
  have hgood_card : (T.filter good).card = ∑ v ∈ G, (fiber v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := T.filter good) (t := G) (f := modQ hq)
      fun u hu => (hgood_iff u).1 (Finset.mem_filter.1 hu).2]
    exact Finset.sum_congr rfl fun v hv => congrArg Finset.card ((Finset.filter_filter _ _ _).trans
      (Finset.filter_congr fun u _ => ⟨And.right, fun h => ⟨(hgood_iff u).2 (h ▸ hv), h⟩⟩))
  have hcard_univ : Fintype.card (Fin k → Fin q) = q^k := by
    simp
  have hident : (q : ℤ)^k * ((T.filter good).card : ℤ) - (G.card : ℤ) * (T.card : ℤ) =
      ∑ v ∈ G, ∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ)) := by
    rw [hgood_card, hT_card, ← Finset.sum_add_sum_compl G, ← Nat.cast_pow, ← hcard_univ,
      ← Finset.card_add_card_compl G]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  let B : ℤ := (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1)^(k - 1)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
    positivity
  have hbound1 : |(q : ℤ)^k * ((T.filter good).card : ℤ) - (G.card : ℤ) * (T.card : ℤ)| ≤
      (G.card : ℤ) * (Gᶜ.card : ℤ) * B := by
    rw [hident]
    calc |∑ v ∈ G, ∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ))|
        ≤ ∑ v ∈ G, |∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ G, ∑ w ∈ Gᶜ, |((fiber v).card : ℤ) - ((fiber w).card : ℤ)| :=
          Finset.sum_le_sum (fun v _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _v ∈ G, ∑ _w ∈ Gᶜ, B :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => abs_le.2
            ⟨neg_le.1 ((neg_sub _ _).trans_le (card_fiber_diff hq w v)), card_fiber_diff hq v w⟩
      _ = (G.card : ℤ) * (Gᶜ.card : ℤ) * B := by
          simp [mul_assoc]
  have hprod : G.card * Gᶜ.card ≤ q^k * min G.card (q^k - G.card) := by
    rw [← hcard_univ, ← Finset.card_add_card_compl G, Nat.add_sub_cancel_left]
    rcases le_total G.card Gᶜ.card with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hprodZ : (G.card : ℤ) * (Gᶜ.card : ℤ) ≤ (q : ℤ)^k * (min G.card (q^k - G.card) : ℕ) := by
    exact_mod_cast hprod
  calc _ ≤ (G.card : ℤ) * (Gᶜ.card : ℤ) * B := hbound1
    _ ≤ (q : ℤ)^k * (min G.card (q^k - G.card) : ℕ) * B := mul_le_mul_of_nonneg_right hprodZ hB_nonneg
    _ = (q : ℤ)^k * ↑(min G.card (q^k - G.card)) * ↑k * (↑q - 1) * (2 * ↑R + 1)^(k - 1) := by
        dsimp [B]; ring

end OMA.S_mo_259626

theorem OMA.solution : OMA.R_mo_259626_R1.H1 :=
  OMA.S_mo_259626.localBound_proof
