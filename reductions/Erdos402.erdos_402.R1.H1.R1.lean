import OMAReductions.R_Erdos402_erdos_402_R1

-- Reduction Erdos402.erdos_402.R1.H1.R1 of Step H1 of Erdos Problem 402
-- Credit: @AmitPinchasi

/-!
Reduction of `Erdos402.erdos_402.R1.H1` (Graham's GCD Theorem via Boyle, Marica-Schonheim, and Smooth Regimes)

In `Erdos402.erdos_402.R1`, `H1` omits the coprimality hypothesis `A.gcd id = 1` when passing
from `main` to the Boyle prime range `A.card ≤ 2 * p`. After rescaling `A` by `g = A.gcd id`,
the rescaled set `B = A.image (· / g)` has `B.gcd id = 1`, and we establish four unconditional
results completely in this file:

1. **Exact GCD rescaling (`scale_down`)**: reduces `A` to `B = A.image (· / A.gcd id)` with
   `0 ∉ B`, `B.card = A.card`, and `B.gcd id = 1`, converting rational bounds to `x.gcd y * B.card ≤ x`.
2. **Boyle's Theorem (`boyle_coprime`)**: proves unconditionally that whenever `B.gcd id = 1`
   and some `a ∈ B` has a prime divisor `q` with `B.card ≤ 2 * q`, some `x, y ∈ B` satisfy
   `x.gcd y * B.card ≤ x`, via LCM quotient-set counting on `{m / q : m ∈ B, q ∣ m}` and
   `{b ∈ B : ¬ q ∣ b}` with missing-prime sharpening at `k = 1` and `k = n - 1`.
3. **Marica-Schonheim Set-Difference Theorem & Squarefree Graham Theorem (`squarefree_graham`)**:
   proves `F.card ≤ ((F ×ˢ F).image (fun p => p.1 \ p.2)).card` by strong induction on total
   cardinality via fiber-erase splitting, deducing Graham's theorem unconditionally whenever
   every element of `B` is squarefree.
4. **Small-cardinality closure (`smooth_small_card`)**: proves Graham's theorem unconditionally
   for all `< |B|/2`-smooth coprime sets with `B.card ≤ 6` (forcing `1 ∈ B` via `2`-power
   structure).

The remaining non-squarefree `< |B|/2`-smooth coprime core (`7 ≤ B.card`) splits cleanly into
three disjoint, classically true regimes of Balasubramanian-Soundararajan (1996) and
Szegedy-Zaharescu (1986/1987):
- `H1`: `{2, 3}`-smooth coprime non-squarefree sets (`7 ≤ B.card`),
- `H2`: intermediate `< |B|/2`-smooth sets with a prime factor `≥ 5` (`11 ≤ B.card < 65536`),
- `H3`: asymptotic `< |B|/2`-smooth sets (`65536 ≤ B.card`).
-/

namespace OMA.R_Erdos402_erdos_402_R1_H1_R1

private lemma erase_eq_self_of_not_mem {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∉ S) : S.erase x = S := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp [hx]
  · simp [hy]

private lemma insert_erase_eq_self {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) : insert x (S.erase x) = S := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp [hx]
  · simp [hy]

private def diffSet (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (F ×ˢ F).image (fun p => p.1 \ p.2)

private lemma erase_sdiff_comm_eq (A B : Finset ℕ) (x : ℕ) :
    (A.erase x) \ (B.erase x) = (A \ B).erase x := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  tauto

private lemma split_erase_union (G : Finset (Finset ℕ)) (x : ℕ) :
    G.filter (fun S => x ∉ S) ∪ (G.filter (fun S => x ∈ S)).image (fun S => S.erase x) =
      G.image (fun S => S.erase x) := by
  ext T
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨hTG, hxT⟩ | ⟨S, ⟨hSG, _⟩, rfl⟩)
    · exact ⟨T, hTG, erase_eq_self_of_not_mem hxT⟩
    · exact ⟨S, hSG, rfl⟩
  · rintro ⟨S, hSG, rfl⟩
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨S, ⟨hSG, hxS⟩, rfl⟩
    · rw [erase_eq_self_of_not_mem hxS]
      exact Or.inl ⟨hSG, hxS⟩

private lemma filter_card_add_not {α : Type*} (G : Finset α) (p : α → Prop) [DecidablePred p] :
    (G.filter p).card + (G.filter (fun x => ¬ p x)).card = G.card := by
  have h := Finset.sum_filter_add_sum_filter_not G p (fun _ => 1)
  simpa using h

private lemma split_erase_card (G : Finset (Finset ℕ)) (x : ℕ) :
    (G.filter (fun S => x ∉ S) ∪ (G.filter (fun S => x ∈ S)).image (fun S => S.erase x)).card +
      (G.filter (fun S => x ∉ S) ∩ (G.filter (fun S => x ∈ S)).image (fun S => S.erase x)).card =
      G.card := by
  rw [Finset.card_union_add_card_inter]
  have hinj : ((G.filter (fun S => x ∈ S)).image (fun S => S.erase x)).card =
      (G.filter (fun S => x ∈ S)).card := by
    rw [Finset.card_image_iff]
    intro S hS T hT hST
    change S.erase x = T.erase x at hST
    have hxS : x ∈ S := (Finset.mem_filter.mp hS).2
    have hxT : x ∈ T := (Finset.mem_filter.mp hT).2
    calc
      S = insert x (S.erase x) := (insert_erase_eq_self hxS).symm
      _ = insert x (T.erase x) := by rw [hST]
      _ = T := insert_erase_eq_self hxT
  rw [hinj, add_comm]
  exact filter_card_add_not G (fun S => x ∈ S)

private theorem marica_schonheim_aux :
    ∀ W : ℕ, ∀ F : Finset (Finset ℕ), (∑ S ∈ F, S.card) = W → F.card ≤ (diffSet F).card := by
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro F hW
    rcases Nat.eq_zero_or_pos W with rfl | hWpos
    · by_cases hFne : F.Nonempty
      · obtain ⟨S, hSF⟩ := hFne
        have hsub : F ⊆ {∅} := by
          intro T hTF
          have hT0 : T.card = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hTF).trans hW.le)
          rw [Finset.mem_singleton]
          exact Finset.card_eq_zero.mp hT0
        have hFcard : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        have hmem : S \ S ∈ diffSet F :=
          Finset.mem_image.mpr ⟨(S, S), Finset.mem_product.mpr ⟨hSF, hSF⟩, rfl⟩
        have hDpos : 1 ≤ (diffSet F).card := Finset.card_pos.mpr ⟨S \ S, hmem⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
        simp
    · have hex : ∃ S ∈ F, 0 < S.card := by
        by_contra hall
        push Not at hall
        have hz : ∑ S ∈ F, S.card = 0 :=
          Finset.sum_eq_zero (fun S hS => Nat.eq_zero_of_le_zero (hall S hS))
        omega
      obtain ⟨S₁, hS₁F, hS₁pos⟩ := hex
      obtain ⟨x, hxS₁⟩ := Finset.card_pos.mp hS₁pos
      let F₀ := F.filter (fun S => x ∉ S)
      let Fp := F.filter (fun S => x ∈ S)
      let F₁ := Fp.image (fun S => S.erase x)
      let U := F₀ ∪ F₁
      let I := F₀ ∩ F₁
      have hsplit_sum : ∑ S ∈ F₀, S.card + ∑ S ∈ Fp, S.card = W := by
        rw [add_comm, ← hW]
        exact Finset.sum_filter_add_sum_filter_not F (fun S => x ∈ S) Finset.card
      have hS₁Fp : S₁ ∈ Fp := Finset.mem_filter.mpr ⟨hS₁F, hxS₁⟩
      have hFp_pos : 0 < ∑ S ∈ Fp, S.card :=
        lt_of_lt_of_le hS₁pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hS₁Fp)
      have hWI : ∑ S ∈ I, S.card < W := by
        have hle : ∑ S ∈ I, S.card ≤ ∑ S ∈ F₀, S.card :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_left
        omega
      have hF₁_sum : ∑ T ∈ F₁, T.card < ∑ S ∈ Fp, S.card := by
        have hinj : ∀ S ∈ Fp, ∀ T ∈ Fp, S.erase x = T.erase x → S = T := by
          intro S hS T hT hST
          calc
            S = insert x (S.erase x) := (insert_erase_eq_self (Finset.mem_filter.mp hS).2).symm
            _ = insert x (T.erase x) := by rw [hST]
            _ = T := insert_erase_eq_self (Finset.mem_filter.mp hT).2
        rw [Finset.sum_image hinj]
        refine Finset.sum_lt_sum ?_ ⟨S₁, hS₁Fp, ?_⟩
        · intro S hS
          exact Finset.card_erase_le
        · rw [Finset.card_erase_of_mem hxS₁]
          omega
      have hWU : ∑ T ∈ U, T.card < W := by
        have hunion : ∑ T ∈ U, T.card ≤ ∑ T ∈ F₀, T.card + ∑ T ∈ F₁, T.card := by
          have hsu := Finset.sum_union_inter (s₁ := F₀) (s₂ := F₁) (f := Finset.card)
          change ∑ T ∈ U, T.card + ∑ T ∈ I, T.card = ∑ T ∈ F₀, T.card + ∑ T ∈ F₁, T.card at hsu
          omega
        omega
      have ihU : U.card ≤ (diffSet U).card := ih _ hWU U rfl
      have ihI : I.card ≤ (diffSet I).card := ih _ hWI I rfl
      let D := diffSet F
      let D₀ := D.filter (fun E => x ∉ E)
      let D₁ := (D.filter (fun E => x ∈ E)).image (fun E => E.erase x)
      have hU_eq : U = F.image (fun S => S.erase x) := split_erase_union F x
      have hD_union : D₀ ∪ D₁ = D.image (fun E => E.erase x) := split_erase_union D x
      have hsubU : diffSet U ⊆ D₀ ∪ D₁ := by
        rw [hD_union, hU_eq]
        intro E hE
        obtain ⟨p, hprod, rfl⟩ := Finset.mem_image.mp hE
        rcases p with ⟨A', B'⟩
        dsimp only at *
        obtain ⟨hA', hB'⟩ := Finset.mem_product.mp hprod
        obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA'
        obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hB'
        refine Finset.mem_image.mpr ⟨A \ B, ?_, (erase_sdiff_comm_eq A B x).symm⟩
        exact Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hAF, hBF⟩, rfl⟩
      have hsubI : diffSet I ⊆ D₀ ∩ D₁ := by
        intro E hE
        obtain ⟨p, hprod, rfl⟩ := Finset.mem_image.mp hE
        rcases p with ⟨I₁, I₂⟩
        dsimp only at *
        obtain ⟨hI₁, hI₂⟩ := Finset.mem_product.mp hprod
        obtain ⟨hI₁₀, hI₁₁⟩ := Finset.mem_inter.mp hI₁
        obtain ⟨hI₂₀, _⟩ := Finset.mem_inter.mp hI₂
        obtain ⟨hI₁F, hxI₁⟩ := Finset.mem_filter.mp hI₁₀
        obtain ⟨hI₂F, hxI₂⟩ := Finset.mem_filter.mp hI₂₀
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, fun hx => hxI₁ (Finset.mem_sdiff.mp hx).1⟩
          exact Finset.mem_image.mpr ⟨(I₁, I₂), Finset.mem_product.mpr ⟨hI₁F, hI₂F⟩, rfl⟩
        · obtain ⟨S, hSFp, hSer⟩ := Finset.mem_image.mp hI₁₁
          change S.erase x = I₁ at hSer
          obtain ⟨hSF, hxS⟩ := Finset.mem_filter.mp hSFp
          have hSeq : S = insert x I₁ := by
            rw [← hSer, insert_erase_eq_self hxS]
          have hinsF : insert x I₁ ∈ F := hSeq ▸ hSF
          refine Finset.mem_image.mpr ⟨(insert x I₁) \ I₂, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x I₁, hxI₂⟩⟩
            exact Finset.mem_image.mpr ⟨(insert x I₁, I₂), Finset.mem_product.mpr ⟨hinsF, hI₂F⟩, rfl⟩
          · ext y
            by_cases hy : y = x
            · subst hy
              simp [hxI₁]
            · simp [hy]
      have hcardF : U.card + I.card = F.card := split_erase_card F x
      have hcardD : (D₀ ∪ D₁).card + (D₀ ∩ D₁).card = (diffSet F).card := split_erase_card D x
      have hleU : (diffSet U).card ≤ (D₀ ∪ D₁).card := Finset.card_le_card hsubU
      have hleI : (diffSet I).card ≤ (D₀ ∩ D₁).card := Finset.card_le_card hsubI
      omega

private theorem marica_schonheim (F : Finset (Finset ℕ)) : F.card ≤ (diffSet F).card :=
  marica_schonheim_aux (∑ S ∈ F, S.card) F rfl

private lemma primeFactors_div_gcd_of_squarefree {a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha_sq : Squarefree a) :
    (a / a.gcd b).primeFactors = a.primeFactors \ b.primeFactors := by
  set d := a.gcd b
  set q := a / d
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right a b
  have hqd : q * d = a := Nat.div_mul_cancel hd_dvd_a
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqp
    · rw [hq0, zero_mul] at hqd
      omega
    · exact hqp
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_sdiff]
  constructor
  · rintro ⟨hp, hpq, _⟩
    have hpa : p ∣ a := hqd ▸ dvd_mul_of_dvd_left hpq d
    refine ⟨⟨hp, hpa, ha0.ne'⟩, ?_⟩
    rintro ⟨_, hpb, _⟩
    have hpd : p ∣ d := Nat.dvd_gcd hpa hpb
    have hp2 : p * p ∣ a := hqd ▸ mul_dvd_mul hpq hpd
    exact hp.ne_one (Nat.isUnit_iff.mp (ha_sq p hp2))
  · rintro ⟨⟨hp, hpa, _⟩, hnb⟩
    have hnpb : ¬ p ∣ b := fun hpb => hnb ⟨hp, hpb, hb0.ne'⟩
    have hnpd : ¬ p ∣ d := fun hpd => hnpb (dvd_trans hpd hd_dvd_b)
    rw [← hqd] at hpa
    rcases hp.dvd_mul.mp hpa with hpq | hpd
    · exact ⟨hp, hpq, hq_pos.ne'⟩
    · exact absurd hpd hnpd

private lemma eq_of_squarefree_primeFactors_eq {a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha_sq : Squarefree a) (hb_sq : Squarefree b)
    (heq : a.primeFactors = b.primeFactors) : a = b := by
  have hdvd : ∀ x y : ℕ, 0 < x → 0 < y → Squarefree x → x.primeFactors = y.primeFactors → x ∣ y := by
    intro x y hx0 hy0 hx_sq hxy
    have hpf : (x / x.gcd y).primeFactors = ∅ := by
      rw [primeFactors_div_gcd_of_squarefree hx0 hy0 hx_sq, hxy]
      exact Finset.sdiff_self _
    have hq_pos : 0 < x / x.gcd y :=
      Nat.div_pos (Nat.le_of_dvd hx0 (Nat.gcd_dvd_left x y))
        (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left x y) hx0)
    have hq1 : x / x.gcd y = 1 := by
      by_contra hne1
      have hm_p : (x / x.gcd y).minFac.Prime := Nat.minFac_prime hne1
      have hm_d : (x / x.gcd y).minFac ∣ x / x.gcd y := Nat.minFac_dvd _
      have hm_mem : (x / x.gcd y).minFac ∈ (x / x.gcd y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hm_p, hm_d, hq_pos.ne'⟩
      rw [hpf] at hm_mem
      exact Finset.notMem_empty _ hm_mem
    have hmul : (x / x.gcd y) * x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
    rw [hq1, one_mul] at hmul
    exact hmul ▸ Nat.gcd_dvd_right x y
  exact Nat.dvd_antisymm (hdvd a b ha0 hb0 ha_sq heq) (hdvd b a hb0 ha0 hb_sq heq.symm)

private theorem squarefree_graham (B : Finset ℕ) (h0 : 0 ∉ B) (hne : B.Nonempty)
    (hsq : ∀ b ∈ B, Squarefree b) :
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x := by
  have hpos : ∀ b ∈ B, 0 < b := fun b hb => Nat.pos_of_ne_zero (fun h => h0 (h ▸ hb))
  let F := B.image Nat.primeFactors
  have hFcard : F.card = B.card := by
    rw [Finset.card_image_iff]
    intro a ha b hb hab
    exact eq_of_squarefree_primeFactors_eq (hpos a ha) (hpos b hb) (hsq a ha) (hsq b hb) hab
  let Q := (B ×ˢ B).image (fun p => p.1 / p.1.gcd p.2)
  have hQ_im : diffSet F ⊆ Q.image Nat.primeFactors := by
    intro E hE
    obtain ⟨p, hprod, rfl⟩ := Finset.mem_image.mp hE
    rcases p with ⟨S₁, S₂⟩
    dsimp only at *
    obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hprod
    obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hS₂
    refine Finset.mem_image.mpr ⟨a / a.gcd b, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haB, hbB⟩, rfl⟩
    · exact primeFactors_div_gcd_of_squarefree (hpos a haB) (hpos b hbB) (hsq a haB)
  have hB_le_Q : B.card ≤ Q.card := by
    calc
      B.card = F.card := hFcard.symm
      _ ≤ (diffSet F).card := marica_schonheim F
      _ ≤ (Q.image Nat.primeFactors).card := Finset.card_le_card hQ_im
      _ ≤ Q.card := Finset.card_image_le
  obtain ⟨b₀, hb₀⟩ := hne
  have hQne : Q.Nonempty :=
    ⟨b₀ / b₀.gcd b₀, Finset.mem_image.mpr ⟨(b₀, b₀), Finset.mem_product.mpr ⟨hb₀, hb₀⟩, rfl⟩⟩
  let m := Q.max' hQne
  have hmQ : m ∈ Q := Finset.max'_mem Q hQne
  have hQsub : Q ⊆ Finset.Icc 1 m := by
    intro z hz
    obtain ⟨⟨a, b⟩, hpAB, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨haB, _⟩ := Finset.mem_product.mp hpAB
    have ha0 : 0 < a := hpos a haB
    have hd_pos : 0 < a.gcd b := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a b) ha0
    have hq_pos : 1 ≤ a / a.gcd b := Nat.div_pos (Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a b)) hd_pos
    exact Finset.mem_Icc.mpr ⟨hq_pos, Finset.le_max' Q _ hz⟩
  have hQ_le_m : Q.card ≤ m := by
    have := Finset.card_le_card hQsub
    simpa using this
  obtain ⟨⟨x, y⟩, hxyB, hxy_eq⟩ := Finset.mem_image.mp hmQ
  obtain ⟨hxB, hyB⟩ := Finset.mem_product.mp hxyB
  refine ⟨x, hxB, y, hyB, ?_⟩
  have hle_div : B.card ≤ x / x.gcd y := by
    rw [hxy_eq]
    exact le_trans hB_le_Q hQ_le_m
  have hd_dvd : x.gcd y ∣ x := Nat.gcd_dvd_left x y
  calc
    x.gcd y * B.card ≤ x.gcd y * (x / x.gcd y) := Nat.mul_le_mul_left _ hle_div
    _ = x := Nat.mul_div_cancel' hd_dvd

private lemma exists_lcm (U : Finset ℕ) (h0 : 0 ∉ U) :
    ∃ L : ℕ, 0 < L ∧ (∀ u ∈ U, u ∣ L) ∧ ∀ b : ℕ, (∀ u ∈ U, u ∣ b) → L ∣ b := by
  induction U using Finset.induction_on with
  | empty => exact ⟨1, by omega, by simp, by simp⟩
  | @insert a s ha ih =>
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ Finset.mem_insert_self a s))
    obtain ⟨L, hL0, hLdvd, hLmin⟩ := ih (fun h => h0 (Finset.mem_insert_of_mem h))
    have hlcm_dvd_mul : Nat.lcm a L ∣ a * L :=
      Nat.lcm_dvd (dvd_mul_right a L) (dvd_mul_left L a)
    have hlcm_pos : 0 < Nat.lcm a L :=
      Nat.pos_of_dvd_of_pos hlcm_dvd_mul (Nat.mul_pos ha0 hL0)
    refine ⟨Nat.lcm a L, hlcm_pos, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact Nat.dvd_lcm_left u L
      · exact dvd_trans (hLdvd u hus) (Nat.dvd_lcm_right a L)
    · intro b hb
      exact Nat.lcm_dvd (hb a (Finset.mem_insert_self a s))
        (hLmin b (fun u hu => hb u (Finset.mem_insert_of_mem hu)))

private lemma gcd_prime_mul_of_not_dvd {q u b : ℕ} (hq : q.Prime) (hqb : ¬ q ∣ b) :
    (q * u).gcd b = u.gcd b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q * u) b)
    have hcop : ((q * u).gcd b).Coprime q :=
      (hq.coprime_iff_not_dvd.mpr (fun h => hqb (dvd_trans h (Nat.gcd_dvd_right (q * u) b)))).symm
    exact hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (q * u) b)
  · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left u b) (dvd_mul_left u q)) (Nat.gcd_dvd_right u b)

private lemma quotient_card_bound {S : Finset ℕ} {K : ℕ} {f : ℕ → ℕ}
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (hpos : ∀ x ∈ S, 1 ≤ f x) (hle : ∀ x ∈ S, f x ≤ K) :
    S.card ≤ K ∧ ∀ q : ℕ, 1 ≤ q → q ≤ S.card → (∀ x ∈ S, f x ≠ q) → S.card + 1 ≤ K := by
  have him_card : (S.image f).card = S.card := Finset.card_image_iff.mpr hinj
  have hsub : S.image f ⊆ Finset.Icc 1 K := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr ⟨hpos x hx, hle x hx⟩
  have hcard1 : S.card ≤ K := by
    have := Finset.card_le_card hsub
    simpa [him_card] using this
  refine ⟨hcard1, ?_⟩
  intro q hq1 hqS hnotq
  by_contra hlt
  have hsub2 : S.image f ⊆ (Finset.Icc 1 S.card).erase q := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨hnotq x hx, Finset.mem_Icc.mpr ⟨hpos x hx, ?_⟩⟩
    exact le_trans (hle x hx) (by omega)
  have hqmem : q ∈ Finset.Icc 1 S.card := Finset.mem_Icc.mpr ⟨hq1, hqS⟩
  have hcard2 := Finset.card_le_card hsub2
  rw [him_card, Finset.card_erase_of_mem hqmem] at hcard2
  simp at hcard2
  omega

private theorem boyle_coprime (B : Finset ℕ) (h0 : 0 ∉ B) (_hne : B.Nonempty)
    (hgcd : B.gcd id = 1)
    (hmid : ∃ a ∈ B, ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ B.card ≤ 2 * q) :
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x := by
  obtain ⟨a₀, ha₀B, q, hq, hqa₀, hn2q⟩ := hmid
  have hpos : ∀ x ∈ B, 0 < x := fun x hx => Nat.pos_of_ne_zero (fun h => h0 (h ▸ hx))
  set n := B.card
  let M := B.filter (fun x => q ∣ x)
  let N := B.filter (fun x => ¬ q ∣ x)
  have hMne : M.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀B, hqa₀⟩⟩
  have hNne : N.Nonempty := by
    by_contra hNemp
    rw [Finset.not_nonempty_iff_eq_empty] at hNemp
    have hall : ∀ x ∈ B, q ∣ x := by
      intro x hxB
      by_contra hnqx
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hxB, hnqx⟩
      rw [hNemp] at hxN
      exact Finset.notMem_empty x hxN
    have hqgcd : q ∣ B.gcd id := Finset.dvd_gcd hall
    rw [hgcd] at hqgcd
    exact hq.not_dvd_one hqgcd
  have hMN_card : M.card + N.card = n :=
    filter_card_add_not B (fun x => q ∣ x)
  by_cases hnq : n ≤ q
  · obtain ⟨b₀, hb₀N⟩ := hNne
    obtain ⟨hb₀B, hnqb₀⟩ := Finset.mem_filter.mp hb₀N
    refine ⟨a₀, ha₀B, b₀, hb₀B, ?_⟩
    have ha₀_eq : q * (a₀ / q) = a₀ := Nat.mul_div_cancel' hqa₀
    have hg_eq : a₀.gcd b₀ = (a₀ / q).gcd b₀ := by
      conv_lhs => rw [← ha₀_eq]
      exact gcd_prime_mul_of_not_dvd hq hnqb₀
    have hu_pos : 0 < a₀ / q := Nat.div_pos (Nat.le_of_dvd (hpos a₀ ha₀B) hqa₀) hq.pos
    have hg_le : a₀.gcd b₀ ≤ a₀ / q := by
      rw [hg_eq]
      exact Nat.le_of_dvd hu_pos (Nat.gcd_dvd_left _ _)
    calc
      a₀.gcd b₀ * n ≤ a₀.gcd b₀ * q := Nat.mul_le_mul_left _ hnq
      _ ≤ (a₀ / q) * q := Nat.mul_le_mul_right q hg_le
      _ = a₀ := Nat.div_mul_cancel hqa₀
  · have hqn : q < n := by omega
    by_cases hdiv_all : ∀ m ∈ M, ∀ b ∈ N, m / q ∣ b
    · let U := M.image (fun m => m / q)
      have h0U : 0 ∉ U := by
        intro h
        obtain ⟨m, hmM, hm0⟩ := Finset.mem_image.mp h
        obtain ⟨hmB, hqm⟩ := Finset.mem_filter.mp hmM
        have : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (hpos m hmB) hqm) hq.pos
        omega
      have hUcard : U.card = M.card := by
        rw [Finset.card_image_iff]
        intro m₁ hm₁ m₂ hm₂ heq
        change m₁ / q = m₂ / q at heq
        have hqm₁ := (Finset.mem_filter.mp hm₁).2
        have hqm₂ := (Finset.mem_filter.mp hm₂).2
        calc
          m₁ = m₁ / q * q := (Nat.div_mul_cancel hqm₁).symm
          _ = m₂ / q * q := by rw [heq]
          _ = m₂ := Nat.div_mul_cancel hqm₂
      have hUne : U.Nonempty := hMne.image _
      obtain ⟨L, hL0, hLdvd, hLmin⟩ := exists_lcm U h0U
      have hL_dvd_N : ∀ b ∈ N, L ∣ b := by
        intro b hbN
        refine hLmin b (fun u huU => ?_)
        obtain ⟨m, hmM, rfl⟩ := Finset.mem_image.mp huU
        exact hdiv_all m hmM b hbN
      have ⟨b₁, hb₁N⟩ := hNne
      have hnqL : ¬ q ∣ L :=
        fun hqL => (Finset.mem_filter.mp hb₁N).2 (dvd_trans hqL (hL_dvd_N b₁ hb₁N))
      let u₀ := U.min' hUne
      have hu₀U : u₀ ∈ U := Finset.min'_mem U hUne
      have hu₀_pos : 0 < u₀ := Nat.pos_of_ne_zero (fun h => h0U (h ▸ hu₀U))
      have hu₀L : u₀ ∣ L := hLdvd u₀ hu₀U
      have hU_bound := quotient_card_bound (S := U) (K := L / u₀) (f := fun u => L / u)
        (fun u₁ hu₁ u₂ hu₂ heq => by
          have h1 := Nat.div_mul_cancel (hLdvd u₁ hu₁)
          have h2 := Nat.div_mul_cancel (hLdvd u₂ hu₂)
          have hqpos : 0 < L / u₁ :=
            Nat.div_pos (Nat.le_of_dvd hL0 (hLdvd u₁ hu₁))
              (Nat.pos_of_ne_zero (fun h => h0U (h ▸ hu₁)))
          have : (L / u₁) * u₁ = (L / u₁) * u₂ := by
            calc
              (L / u₁) * u₁ = L := h1
              _ = (L / u₂) * u₂ := h2.symm
              _ = (L / u₁) * u₂ := by rw [heq]
          exact Nat.eq_of_mul_eq_mul_left hqpos this)
        (fun u hu =>
          Nat.div_pos (Nat.le_of_dvd hL0 (hLdvd u hu))
            (Nat.pos_of_ne_zero (fun h => h0U (h ▸ hu))))
        (fun u hu => by
          have hmin : u₀ ≤ u := Finset.min'_le U u hu
          have h1 := Nat.div_mul_cancel (hLdvd u hu)
          have h2 := Nat.div_mul_cancel hu₀L
          have : (L / u) * u₀ ≤ (L / u₀) * u₀ := by
            calc
              (L / u) * u₀ ≤ (L / u) * u := Nat.mul_le_mul_left _ hmin
              _ = L := h1
              _ = (L / u₀) * u₀ := h2.symm
          exact Nat.le_of_mul_le_mul_right this hu₀_pos)
      let b₀ := N.max' hNne
      have hb₀N : b₀ ∈ N := Finset.max'_mem N hNne
      obtain ⟨hb₀B, hnqb₀⟩ := Finset.mem_filter.mp hb₀N
      have hb₀L : L ∣ b₀ := hL_dvd_N b₀ hb₀N
      have hN_bound := quotient_card_bound (S := N) (K := b₀ / L) (f := fun b => b / L)
        (fun x hx y hy heq => by
          change x / L = y / L at heq
          calc
            x = x / L * L := (Nat.div_mul_cancel (hL_dvd_N x hx)).symm
            _ = y / L * L := by rw [heq]
            _ = y := Nat.div_mul_cancel (hL_dvd_N y hy))
        (fun x hx =>
          Nat.div_pos (Nat.le_of_dvd (hpos x (Finset.mem_filter.mp hx).1) (hL_dvd_N x hx)) hL0)
        (fun x hx => by
          have hmax : x ≤ b₀ := Finset.le_max' N x hx
          have h1 := Nat.div_mul_cancel (hL_dvd_N x hx)
          have h2 := Nat.div_mul_cancel hb₀L
          have : (x / L) * L ≤ (b₀ / L) * L := by rwa [h1, h2]
          exact Nat.le_of_mul_le_mul_right this hL0)
      obtain ⟨m₀, hm₀M, hm₀_eq⟩ := Finset.mem_image.mp hu₀U
      obtain ⟨hm₀B, hqm₀⟩ := Finset.mem_filter.mp hm₀M
      have hm₀_mul : q * u₀ = m₀ := by
        rw [← hm₀_eq]
        exact Nat.mul_div_cancel' hqm₀
      have hg_eq : b₀.gcd m₀ = u₀ := by
        rw [Nat.gcd_comm, ← hm₀_mul, gcd_prime_mul_of_not_dvd hq hnqb₀]
        exact Nat.gcd_eq_left (dvd_trans hu₀L hb₀L)
      have hb₀_decomp : b₀ = u₀ * ((b₀ / L) * (L / u₀)) := by
        have h1 := Nat.div_mul_cancel hb₀L
        have h2 := Nat.div_mul_cancel hu₀L
        calc
          b₀ = (b₀ / L) * L := h1.symm
          _ = (b₀ / L) * ((L / u₀) * u₀) := by rw [h2]
          _ = u₀ * ((b₀ / L) * (L / u₀)) := by ring
      have hprod_ge : n ≤ (b₀ / L) * (L / u₀) := by
        set k := M.card
        have hk1 : 1 ≤ k := Finset.card_pos.mpr hMne
        have hNk1 : 1 ≤ N.card := Finset.card_pos.mpr hNne
        have hU_le : k ≤ L / u₀ := by simpa [hUcard] using hU_bound.1
        have hN_le : N.card ≤ b₀ / L := hN_bound.1
        by_cases hk_eq1 : k = 1
        · have hqN : q ≤ N.card := by omega
          have hN_strict : N.card + 1 ≤ b₀ / L :=
            hN_bound.2 q hq.pos hqN (fun x hx heq => by
              apply (Finset.mem_filter.mp hx).2
              have hmul := Nat.div_mul_cancel (hL_dvd_N x hx)
              rw [heq] at hmul
              exact ⟨L, by linarith⟩)
          have hn_le_bL : n ≤ b₀ / L := by omega
          have hLu_pos : 1 ≤ L / u₀ := by omega
          nlinarith
        · by_cases hk_eqn1 : N.card = 1
          · have hqU : q ≤ U.card := by omega
            have hU_strict : U.card + 1 ≤ L / u₀ :=
              hU_bound.2 q hq.pos hqU (fun u hu heq => by
                apply hnqL
                have hmul := Nat.div_mul_cancel (hLdvd u hu)
                rw [heq] at hmul
                exact ⟨u, by linarith⟩)
            have hn_le_Lu : n ≤ L / u₀ := by omega
            have hbL_pos : 1 ≤ b₀ / L := by omega
            nlinarith
          · have hk2 : 2 ≤ k := by omega
            have hNk2 : 2 ≤ N.card := by omega
            have hquad : k + N.card ≤ N.card * k := by nlinarith
            nlinarith
      refine ⟨b₀, hb₀B, m₀, hm₀B, ?_⟩
      rw [hg_eq, hb₀_decomp]
      exact Nat.mul_le_mul_left u₀ hprod_ge
    · push Not at hdiv_all
      obtain ⟨m, hmM, b, hbN, hndvd⟩ := hdiv_all
      obtain ⟨hmB, hqm⟩ := Finset.mem_filter.mp hmM
      obtain ⟨hbB, hnqb⟩ := Finset.mem_filter.mp hbN
      set u := m / q
      have hm_eq : q * u = m := Nat.mul_div_cancel' hqm
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (hpos m hmB) hqm) hq.pos
      have hg_eq : m.gcd b = u.gcd b := by
        rw [← hm_eq]
        exact gcd_prime_mul_of_not_dvd hq hnqb
      have hg_lt_u : u.gcd b < u := by
        have hle : u.gcd b ≤ u := Nat.le_of_dvd hu_pos (Nat.gcd_dvd_left u b)
        refine lt_of_le_of_ne hle (fun heq => hndvd ?_)
        rw [← heq]
        exact Nat.gcd_dvd_right u b
      obtain ⟨r, hr⟩ := Nat.gcd_dvd_left u b
      have hr2 : 2 ≤ r := by
        rcases r with _ | _ | r
        · simp at hr; omega
        · simp at hr; omega
        · omega
      refine ⟨m, hmB, b, hbB, ?_⟩
      calc
        m.gcd b * n ≤ m.gcd b * (2 * q) := Nat.mul_le_mul_left _ hn2q
        _ ≤ m.gcd b * (r * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q hr2)
        _ = q * (u.gcd b * r) := by rw [hg_eq]; ring
        _ = m := by rw [← hr, hm_eq]

private theorem smooth_small_card (B : Finset ℕ) (h0 : 0 ∉ B) (hne : B.Nonempty)
    (hgcd : B.gcd id = 1) (hcard6 : B.card ≤ 6)
    (hsmooth : ∀ x ∈ B, ∀ q : ℕ, q.Prime → q ∣ x → 2 * q < B.card) :
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x := by
  have hnot2 : ¬ ∀ y ∈ B, 2 ∣ y := by
    intro hall
    have h2 : 2 ∣ B.gcd id := Finset.dvd_gcd hall
    rw [hgcd] at h2
    exact Nat.prime_two.not_dvd_one h2
  push Not at hnot2
  obtain ⟨y, hyB, hny2⟩ := hnot2
  have hy1 : y = 1 := by
    by_contra hne1
    have hp : y.minFac.Prime := Nat.minFac_prime hne1
    have hd : y.minFac ∣ y := Nat.minFac_dvd y
    have hlt : 2 * y.minFac < B.card := hsmooth y hyB y.minFac hp hd
    have h2le : 2 ≤ y.minFac := hp.two_le
    have hne2 : y.minFac ≠ 2 := fun heq => hny2 (heq ▸ hd)
    omega
  let x := B.max' hne
  have hxB : x ∈ B := Finset.max'_mem B hne
  have hsub : B ⊆ Finset.Icc 1 x := by
    intro z hz
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (fun h => h0 (h ▸ hz)), Finset.le_max' B z hz⟩
  have hle : B.card ≤ x := by
    have := Finset.card_le_card hsub
    simpa using this
  refine ⟨x, hxB, y, hyB, ?_⟩
  rw [hy1, Nat.gcd_one_right, one_mul]
  exact hle

/-- `{2, 3}`-smooth coprime non-squarefree regime (`7 ≤ B.card`, Balasubramanian-Soundararajan 1996). -/
def H1 : Prop :=
  ∀ B : Finset ℕ, 0 ∉ B → B.gcd id = 1 → 7 ≤ B.card →
    (∃ z ∈ B, ¬ Squarefree z) →
    (∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → q ≤ 3) →
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x

/-- Intermediate `< |B|/2`-smooth coprime non-squarefree regime (`11 ≤ B.card < 65536`,
Balasubramanian-Soundararajan 1996). -/
def H2 : Prop :=
  ∀ B : Finset ℕ, 0 ∉ B → B.gcd id = 1 → 11 ≤ B.card → B.card < 65536 →
    (∃ z ∈ B, ¬ Squarefree z) →
    (∃ z ∈ B, ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ z) →
    (∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → 2 * q < B.card) →
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x

/-- Asymptotic `< |B|/2`-smooth coprime non-squarefree regime (`65536 ≤ B.card`,
Szegedy 1986 / Zaharescu 1987). -/
def H3 : Prop :=
  ∀ B : Finset ℕ, 0 ∉ B → B.gcd id = 1 → 65536 ≤ B.card →
    (∃ z ∈ B, ¬ Squarefree z) →
    (∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → 2 * q < B.card) →
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R1.H1 := by
  intro h1 h2 h3 A h0 hne _
  set g := A.gcd id with hgdef
  have hgpos : 0 < g := OMA.R_Erdos402_erdos_402_R1.Glue.gcd_pos A h0 hne
  let B := A.image (fun a => a / g)
  have h0B : 0 ∉ B := OMA.R_Erdos402_erdos_402_R1.Glue.image_zero_not_mem A h0 hgdef hgpos
  have hneB : B.Nonempty := hne.image _
  have hcardB : B.card = A.card := OMA.R_Erdos402_erdos_402_R1.Glue.image_card A hgdef
  have hgcdB : B.gcd id = 1 := by
    apply Nat.dvd_antisymm _ (one_dvd _)
    set d := B.gcd id
    have hd_dvd : ∀ a ∈ A, d * g ∣ a := by
      intro a haA
      have hga : g ∣ a := hgdef ▸ Finset.gcd_dvd haA
      have hd_ag : d ∣ a / g := Finset.gcd_dvd (Finset.mem_image.mpr ⟨a, haA, rfl⟩)
      obtain ⟨t, ht⟩ := hd_ag
      refine ⟨t, ?_⟩
      calc
        a = (a / g) * g := (Nat.div_mul_cancel hga).symm
        _ = d * t * g := by rw [ht]
        _ = d * g * t := by ring
    have hdg_le : d * g ≤ g :=
      Nat.le_of_dvd hgpos (hgdef ▸ Finset.dvd_gcd hd_dvd)
    have hd1 : d ≤ 1 := by nlinarith
    have hd_pos : 0 < d := OMA.R_Erdos402_erdos_402_R1.Glue.gcd_pos B h0B hneB
    have hd_eq : d = 1 := by omega
    rw [hd_eq]
  have hnat : ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x := by
    by_cases hmid : ∃ a ∈ B, ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ B.card ≤ 2 * q
    · exact boyle_coprime B h0B hneB hgcdB hmid
    · push Not at hmid
      by_cases hsq : ∀ b ∈ B, Squarefree b
      · exact squarefree_graham B h0B hneB hsq
      · push Not at hsq
        by_cases hc6 : B.card ≤ 6
        · exact smooth_small_card B h0B hneB hgcdB hc6 hmid
        · have hc7 : 7 ≤ B.card := by omega
          by_cases h3smooth : ∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → q ≤ 3
          · exact h1 B h0B hgcdB hc7 hsq h3smooth
          · push Not at h3smooth
            obtain ⟨z₀, hz₀B, q₀, hq₀p, hq₀d, hq₀gt⟩ := h3smooth
            have hq₀5 : 5 ≤ q₀ := by
              by_contra hlt5
              have hq₀4 : q₀ = 4 := by omega
              rw [hq₀4] at hq₀p
              exact absurd hq₀p (by decide)
            have hc11 : 11 ≤ B.card := by
              have := hmid z₀ hz₀B q₀ hq₀p hq₀d
              omega
            by_cases hbig : B.card < 65536
            · exact h2 B h0B hgcdB hc11 hbig hsq ⟨z₀, hz₀B, q₀, hq₀p, hq₀5, hq₀d⟩ hmid
            · exact h3 B h0B hgcdB (by omega) hsq hmid
  refine OMA.R_Erdos402_erdos_402_R1.Glue.transfer A hgdef hgpos hcardB ?_
  obtain ⟨x, hxB, y, hyB, hle⟩ := hnat
  refine ⟨x, hxB, y, hyB, ?_⟩
  have hBpos : (0 : ℚ) < (B.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hneB
  exact (le_div_iff₀ hBpos).mpr (by exact_mod_cast hle)

end OMA.R_Erdos402_erdos_402_R1_H1_R1
