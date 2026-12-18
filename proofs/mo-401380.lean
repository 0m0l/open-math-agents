import OMAStatements.S_mo_401380

namespace CliqueThresholdProof

open OMA.S_mo_401380 Finset Filter
open scoped Topology

variable {α : Type*}

private theorem congrE {U : Finset α} {p : ℝ} {f g : Finset α → ℝ}
    (h : ∀ G ⊆ U, f G = g G) : expectation U p f = expectation U p g := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro G hG
  rw [h G (mem_powerset.mp hG)]

private theorem monoE {U : Finset α} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {f g : Finset α → ℝ} (h : ∀ G, f G ≤ g G) : expectation U p f ≤ expectation U p g := by
  unfold expectation
  exact sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G)
    (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))

private theorem constMulE (U : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    expectation U p (fun G => c*f G) = c*expectation U p f := by
  simp only [expectation,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem addE (U : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    expectation U p (fun G => f G + g G) = expectation U p f + expectation U p g := by
  simp [expectation,mul_add,Finset.sum_add_distrib]

private theorem sumE {β : Type*} (U : Finset α) (p : ℝ) (s : Finset β)
    (f : β → Finset α → ℝ) :
    expectation U p (fun G => ∑ j ∈ s, f j G) = ∑ j ∈ s, expectation U p (f j) := by
  simp only [expectation,mul_sum]
  apply sum_comm

variable [DecidableEq α]

private theorem stepE (U : Finset α) (a : α) (ha : a ∉ U) (p : ℝ) (f : Finset α → ℝ) :
    expectation (insert a U) p f =
      (1-p)*expectation U p f + p*expectation U p (fun G => f (insert a G)) := by
  simp only [expectation,sum_powerset_insert ha,mul_sum,card_insert_of_notMem ha]
  congr 1
  · apply sum_congr rfl
    intro G hG
    have hc := card_le_card (mem_powerset.mp hG)
    rw [show U.card+1-G.card = U.card-G.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro G hG
    have hG' : a ∉ G := fun h => ha (mem_powerset.mp hG h)
    simp [card_insert_of_notMem hG',pow_succ]
    ring

private theorem constE (U : Finset α) (p c : ℝ) : expectation U p (fun _ => c) = c := by
  induction U using Finset.induction_on with
  | empty => simp [expectation]
  | insert a U h ih => rw [stepE U a h,ih]; ring

private theorem monoParam {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hpq : p ≤ q) (U : Finset α) (f : Finset α → ℝ) (hf : Monotone f) :
    expectation U p f ≤ expectation U q f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [expectation]
  | insert a U ha ih =>
    rw [stepE U a ha,stepE U a ha]
    let g := fun G => f (insert a G)
    have hfg : expectation U q f ≤ expectation U q g :=
      monoE hq fun _ => hf (subset_insert _ _)
    have hg : Monotone g := fun _ _ h => hf (insert_subset_insert _ h)
    have h1 := mul_le_mul_of_nonneg_left (ih f hf) (sub_nonneg.mpr hp.2)
    have h2 := mul_le_mul_of_nonneg_left (ih g hg) hp.1
    change _ + p*expectation U p g ≤ _ + q*expectation U q g
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hfg)]

private theorem forceOne (U : Finset α) {a : α} (ha : a ∈ U) (p : ℝ) (f : Finset α → ℝ) :
    expectation U p (fun G => if a ∈ G then f G else 0) =
      p*expectation U p (fun G => f (insert a G)) := by
  let V := U.erase a
  have hV : a ∉ V := notMem_erase _ _
  have hsplit : U = insert a V := (insert_erase ha).symm
  rw [hsplit,stepE V a hV,stepE V a hV]
  have hzero : expectation V p (fun G => if a ∈ G then f G else 0) = 0 := by
    calc
      _ = expectation V p (fun _ => 0) := ?_
      _ = 0 := constE V p 0
    apply congrE
    intro G hG
    simp [show a ∉ G from fun h => hV (hG h)]
  simp only [hzero,mul_zero,zero_add,mem_insert_self,if_true,insert_idem]
  ring

private theorem force (U A : Finset α) (hA : A ⊆ U) (p : ℝ) (f : Finset α → ℝ) :
    expectation U p (fun G => if A ⊆ G then f G else 0) =
      p^A.card*expectation U p (fun G => f (G ∪ A)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | insert a A ha ih =>
    obtain ⟨hau,hAU⟩ := insert_subset_iff.mp hA
    calc
      _ = expectation U p (fun G => if a ∈ G then (if A ⊆ G then f G else 0) else 0) := by
        apply congrE
        intro G _
        by_cases h : a ∈ G <;> simp [insert_subset_iff,h]
      _ = p*expectation U p (fun G => if A ⊆ insert a G then f (insert a G) else 0) :=
        forceOne U hau p _
      _ = p*expectation U p (fun G => if A ⊆ G then f (insert a G) else 0) := by
        congr 1
        apply congrE
        intro G _
        have he : A ⊆ insert a G ↔ A ⊆ G := by grind
        simp only [he]
      _ = _ := by
        rw [ih hAU,card_insert_of_notMem ha,pow_succ]
        simp only [union_insert]
        ring

private def avoid {β : Type*} (E : β → Finset α) (B : Finset β) (G : Finset α) : ℝ :=
  if ∀ i ∈ B, ¬ E i ⊆ G then 1 else 0

private theorem avoid_nonneg {β : Type*} (E : β → Finset α) (B : Finset β) (G : Finset α) :
    0 ≤ avoid E B G := by unfold avoid; split <;> norm_num

private theorem avoid_anti {β : Type*} (E : β → Finset α) (B : Finset β) :
    Antitone (avoid E B) := by
  intro x y h
  unfold avoid
  split_ifs with h₁ h₂ h₂ <;> try norm_num
  exact False.elim (h₂ fun j hj hsub => h₁ j hj (hsub.trans h))

private theorem nonnegE {U : Finset α} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {f : Finset α → ℝ} (h : ∀ G, 0 ≤ f G) : 0 ≤ expectation U p f :=
  (constE U p 0) ▸ monoE hp h

private theorem janson {β : Type*} [DecidableEq β] (U : Finset α) (F : Finset β)
    (E : β → Finset α) (e : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hU : ∀ i ∈ F, E i ⊆ U) (he : ∀ i ∈ F, (E i).card = e)
    (hdep : ∀ i ∈ F, ∑ j ∈ F.filter (fun j => j ≠ i ∧ ¬Disjoint (E j) (E i)),
      p^((E j \ E i).card) ≤ 1/2) :
    expectation U p (avoid E F) ≤ (1-p^e/2)^F.card := by
  have bound (B : Finset β) (hB : B ⊆ F) :
      expectation U p (avoid E B) ≤ (1-p^e/2)^B.card := by
    induction B using Finset.induction_on with
    | empty =>
      rw [show avoid E ∅ = (fun _ => 1) by funext G; simp [avoid], constE]
      simp
    | insert i B hi ih =>
      obtain ⟨hiF,hBF⟩ := insert_subset_iff.mp hB
      let D := F.filter (fun j => j ≠ i ∧ ¬Disjoint (E j) (E i))
      let H := avoid E B
      let g := fun j (G : Finset α) => if E j \ E i ⊆ G then H G else 0
      have hn (j) (G : Finset α) : 0 ≤ g j G := by dsimp [g]; split <;> simp [H,avoid_nonneg]
      have hpoint (G : Finset α) : H G ≤ H (G ∪ E i) + ∑ j ∈ D, g j G := by
        by_cases h : ∀ j ∈ B, ¬ E j ⊆ G
        · have hG : H G = 1 := if_pos h
          by_cases hf : ∀ j ∈ B, ¬ E j ⊆ G ∪ E i
          · rw [hG,show H (G ∪ E i) = 1 from if_pos hf]
            linarith [sum_nonneg (fun j _ => hn j G) (s := D)]
          · push Not at hf
            obtain ⟨j,hj,hjG⟩ := hf
            have hjD : j ∈ D := by
              apply mem_filter.mpr
              refine ⟨hBF hj,fun heq => hi (heq ▸ hj),?_⟩
              intro hdis
              exact h j hj (by intro a ha; rcases mem_union.mp (hjG ha) with ha'|ha'
                               · exact ha'
                               · exact False.elim (disjoint_left.mp hdis ha ha'))
            have hs : E j \ E i ⊆ G := by grind
            have h1 := single_le_sum (fun j _ => hn j G) hjD
            rw [show g j G = H G from if_pos hs] at h1
            linarith [avoid_nonneg E B (G ∪ E i)]
        · rw [show H G = 0 from if_neg h]
          exact add_nonneg (avoid_nonneg _ _ _) (sum_nonneg fun j _ => hn j G)
      have hj (j) (hjD : j ∈ D) : expectation U p (g j) ≤
          p^(E j \ E i).card * expectation U p H := by
        rw [show expectation U p (g j) = _ from
          force U (E j \ E i) (sdiff_subset.trans (hU j (mem_filter.mp hjD).1)) p H]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.1 _)
        exact monoE hp fun G => avoid_anti E B subset_union_left
      have hpoint' := monoE hp hpoint (U := U)
      rw [addE,sumE] at hpoint'
      have hsum := sum_le_sum hj
      rw [← sum_mul] at hsum
      have hD := hdep i hiF
      change (∑ j ∈ D, _) ≤ _ at hD
      have hH := nonnegE hp (avoid_nonneg E B) (U := U)
      have hf : expectation U p H / 2 ≤ expectation U p (fun G => H (G ∪ E i)) := by
        linarith [mul_le_mul_of_nonneg_right hD hH]
      have hnew : expectation U p (avoid E (insert i B)) +
          p^e * expectation U p (fun G => H (G ∪ E i)) = expectation U p H := by
        rw [← he i hiF,← force U (E i) (hU i hiF) p H,← addE]
        apply congrE
        intro G _
        by_cases h : E i ⊆ G <;> simp [avoid,H,h]
      have hp' := pow_nonneg hp.1 e
      have hle := pow_le_one₀ hp.1 hp.2 (n := e)
      rw [card_insert_of_notMem hi,pow_succ]
      calc
        _ ≤ expectation U p H * (1-p^e/2) := by
          linarith [mul_le_mul_of_nonneg_left hf hp']
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih hBF) (by linarith)
  exact bound F Finset.Subset.rfl

private theorem edgeInter (i j : Finset α) : edges i ∩ edges j = edges (i ∩ j) := by
  ext x
  simp only [edges,mem_inter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hi,hs⟩,hj,-⟩
    exact ⟨subset_inter hi hj,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨⟨h.trans inter_subset_left,hs⟩,h.trans inter_subset_right,hs⟩

private def err (n t : ℕ) (p : ℝ) : ℝ :=
  ∑ l ∈ Finset.Ico 2 t, (2:ℝ)^t * (n:ℝ)^(t-l) * p^(t.choose 2 - l.choose 2)

private theorem deps {n t : ℕ} {S i : Finset (Fin n)} (hi : i ∈ S.powersetCard t)
    (p : ℝ) (hp : 0 ≤ p) :
    ∑ j ∈ (S.powersetCard t).filter (fun j => j ≠ i ∧ ¬ Disjoint (edges j) (edges i)),
      p^(edges j \ edges i).card ≤ err n t p := by
  let D := (S.powersetCard t).filter (fun j => j ≠ i ∧ ¬ Disjoint (edges j) (edges i))
  let f := fun j : Finset (Fin n) => (j ∩ i).card
  have hi' := (mem_powersetCard.mp hi).2
  have hj' {j} (hj : j ∈ D) := (mem_powersetCard.mp (mem_filter.mp hj).1).2
  have hr : ∀ j ∈ D, f j ∈ Finset.Ico 2 t := by
    intro j h
    obtain ⟨hne,hd⟩ := (mem_filter.mp h).2
    obtain ⟨z,hz⟩ := not_disjoint_iff_nonempty_inter.mp hd
    rw [edgeInter] at hz
    obtain ⟨hz,h2⟩ := mem_powersetCard.mp hz
    apply mem_Ico.mpr
    refine ⟨h2 ▸ card_le_card hz,?_⟩
    by_contra! hlarge
    have e₁ := eq_of_subset_of_card_le (inter_subset_left (s₂ := i) (s₁ := j)) ((hj' h).le.trans hlarge)
    have e₂ := eq_of_subset_of_card_le (inter_subset_right (s₂ := i) (s₁ := j)) (hi'.le.trans hlarge)
    exact hne (e₁.symm.trans e₂)
  have hex {j} (hj : j ∈ D) : (edges j \ edges i).card = t.choose 2 - (f j).choose 2 := by
    have hz := card_sdiff_add_card_inter (edges j) (edges i)
    rw [edgeInter] at hz
    simp only [edges,card_powersetCard,hj' hj] at hz
    dsimp [f, edges] at ⊢
    omega
  have hcnt (l : ℕ) : (D.filter (fun j => f j = l)).card ≤ 2^t * n^(t-l) := by
    let T := i.powerset ×ˢ (univ : Finset (Fin n)).powersetCard (t-l)
    calc
      _ ≤ T.card := by
        apply card_le_card_of_injOn (fun j => (j ∩ i, j \ i))
        · intro j h
          obtain ⟨hj,hf⟩ := mem_filter.mp h
          apply mem_product.mpr
          refine ⟨mem_powerset.mpr inter_subset_right,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
          have hh := card_sdiff_add_card_inter j i
          change (j ∩ i).card = l at hf
          rw [hf,hj' hj] at hh
          change (j \ i).card = t - l
          omega
        · intro j _ k _ h
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          change j ∩ i = k ∩ i at h₁
          change j \ i = k \ i at h₂
          ext z
          by_cases hz : z ∈ i
          · simpa [hz] using Finset.ext_iff.mp h₁ z
          · simpa [hz] using Finset.ext_iff.mp h₂ z
      _ ≤ _ := by
        simp only [T,card_product,card_powerset,hi',card_powersetCard,card_univ,Fintype.card_fin]
        gcongr
        exact Nat.choose_le_pow _ _
  change (∑ j ∈ D, _) ≤ _
  unfold err
  rw [← sum_fiberwise_of_maps_to hr]
  apply sum_le_sum
  intro l hl
  have eqs : (∑ j ∈ D.filter (fun j => f j = l), p^(edges j \ edges i).card) =
      ∑ _j ∈ D.filter (fun j => f j = l), p^(t.choose 2-l.choose 2) := by
    apply sum_congr rfl
    intro j hj
    rw [hex (mem_filter.mp hj).1,(mem_filter.mp hj).2]
  rw [eqs,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  exact_mod_cast hcnt l

private theorem probRange (n t : ℕ) (ε p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    probability n t ε p ∈ Set.Icc (0:ℝ) 1 := by
  classical
  unfold probability
  refine ⟨nonnegE hp (by intro G; split <;> norm_num),?_⟩
  exact (monoE hp (g := fun _ => 1) (by intro G; split <;> norm_num)).trans_eq (constE _ _ _)

private theorem probMono (n t : ℕ) (ε : ℝ) {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q) :
    probability n t ε p ≤ probability n t ε q := by
  classical
  apply monoParam hp hq hpq
  intro G H h
  have hm : covers n t ε G → covers n t ε H := by
    intro hc S hS
    obtain ⟨k,hk,hG⟩ := hc S hS
    exact ⟨k,hk,hG.trans h⟩
  dsimp only
  split_ifs <;> norm_num <;> tauto

private theorem sparse {n t : ℕ} (ht : 0 < t) (ε p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    ((1-ε)*n) * probability n t ε p ≤ (t : ℝ) * n.choose t * p^(t.choose 2) := by
  classical
  let U := edges (univ : Finset (Fin n))
  let F := (univ : Finset (Fin n)).powersetCard t
  let h := fun (K : Finset (Fin n)) (G : Finset (Finset (Fin n))) =>
    if edges K ⊆ G then (1:ℝ) else 0
  have hpnt (G : Finset (Finset (Fin n))) : ((1-ε)*n) * (if covers n t ε G then 1 else 0) ≤
      (t : ℝ) * ∑ K ∈ F, h K G := by
    let B := F.filter (fun K => edges K ⊆ G)
    have hb : (∑ K ∈ F, h K G) = B.card := by simp [h,B]
    rw [hb]
    split_ifs with hc
    · let Z := B.biUnion id
      have hZ : Z.card ≤ B.card*t := by
        calc
          _ ≤ ∑ K ∈ B, K.card := card_biUnion_le
          _ = _ := by
            convert sum_const (s := B) t using 1
            · apply sum_congr rfl
              intro j hj
              exact (mem_powersetCard.mp (mem_filter.mp hj).1).2
            · simp
      have hsmall : ¬ ε*n ≤ ((univ : Finset (Fin n)) \ Z).card := by
        intro hc'
        obtain ⟨K,hK,hKG⟩ := hc _ hc'
        obtain ⟨hKS,hKt⟩ := mem_powersetCard.mp hK
        have hKB : K ∈ B := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hKt⟩,hKG⟩
        obtain ⟨v,hv⟩ := card_pos.mp (hKt ▸ ht)
        exact (mem_sdiff.mp (hKS hv)).2 (mem_biUnion.mpr ⟨K,hKB,hv⟩)
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,Nat.cast_sub
        (by simpa using card_le_univ Z)] at hsmall
      have hh : (Z.card : ℝ) ≤ B.card*t := by exact_mod_cast hZ
      nlinarith
    · simp only [mul_zero]; positivity
  have H := monoE hp hpnt (U := U)
  rw [constMulE,constMulE,sumE] at H
  have he (K) (hk : K ∈ F) : expectation U p (h K) = p^(t.choose 2) := by
    have hs : edges K ⊆ U := powersetCard_mono (subset_univ _)
    rw [show expectation U p (h K) = _ from force U (edges K) hs p (fun _ => 1),constE]
    simp [edges,(mem_powersetCard.mp hk).2]
  change _ ≤ _ at H
  rw [sum_congr rfl he] at H
  simpa [probability,U,F, mul_assoc] using H

private theorem dense {n t : ℕ} (ε p : ℝ) (hp : p ∈ Set.Icc 0 1) (hErr : err n t p ≤ 1/2)
    (hcount : ∀ S : Finset (Fin n), ε*n ≤ S.card →
      2*(n : ℝ) ≤ (S.card.choose t : ℝ)*p^(t.choose 2)/2) :
    1-probability n t ε p ≤ Real.exp (-(n : ℝ)) := by
  classical
  let V := (univ : Finset (Fin n))
  let U := edges V
  let B := V.powerset.filter (fun S => ε*n ≤ S.card)
  let bad := fun S : Finset (Fin n) => avoid edges (S.powersetCard t)
  let cov := fun G => if covers n t ε G then (1:ℝ) else 0
  have hpnt (G : Finset (Finset (Fin n))) : 1 ≤ cov G + ∑ S ∈ B, bad S G := by
    by_cases hc : covers n t ε G
    · rw [show cov G = 1 from if_pos hc]
      linarith [sum_nonneg (s := B) (fun S _ => avoid_nonneg edges (S.powersetCard t) G)]
    · obtain ⟨S,hS,h⟩ : ∃ S : Finset (Fin n), ε*n ≤ S.card ∧
          ∀ K ∈ S.powersetCard t, ¬ edges K ⊆ G := by
        unfold covers at hc
        push Not at hc
        exact hc
      have hSB : S ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hS⟩
      rw [show cov G = 0 from if_neg hc,zero_add,← show bad S G = 1 from if_pos h]
      exact single_le_sum (fun S _ => avoid_nonneg edges (S.powersetCard t) G) hSB
  have H := monoE hp hpnt (U := U)
  rw [constE,addE,sumE] at H
  have hlocal (S : Finset (Fin n)) (hS : S ∈ B) :
      expectation U p (bad S) ≤ Real.exp (-2*n) := by
    have HH := janson U (S.powersetCard t) edges (t.choose 2) p hp
      (fun K _ => powersetCard_mono (subset_univ K))
      (fun K hK => by simp [edges,(mem_powersetCard.mp hK).2])
      (fun K hK => (deps hK p hp.1).trans hErr)
    rw [card_powersetCard] at HH
    apply HH.trans
    let w := p^(t.choose 2)/2
    have hw : 0 ≤ 1-w := by dsimp [w]; linarith [pow_le_one₀ hp.1 hp.2 (n := t.choose 2)]
    calc
      _ ≤ Real.exp (-w)^(S.card.choose t) :=
        pow_le_pow_left₀ hw (by linarith [Real.add_one_le_exp (-w)]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        have H' := hcount S (mem_filter.mp hS).2
        dsimp [w]
        linarith
  have Hsum := sum_le_sum hlocal
  rw [sum_const,nsmul_eq_mul] at Hsum
  have hcard : (B.card : ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (show B.card ≤ 2^n by simpa only [B,card_powerset,V,card_univ,Fintype.card_fin] using card_le_card (filter_subset (fun S => ε*n ≤ S.card) V.powerset))
  have hpow : (2:ℝ)^n ≤ Real.exp (n : ℝ) := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) n
  have hh := mul_le_mul_of_nonneg_right (hcard.trans hpow) (Real.exp_nonneg (-2*n))
  rw [← Real.exp_add,show (n : ℝ) + -2*n = -n by ring] at hh
  change 1 ≤ probability n t ε p + _ at H
  linarith

private theorem powerTerm {n t l : ℕ} (hn : 0 < n) (ht : 0 < t) (hl : l ≤ t) (C : ℝ) :
    (n : ℝ)^(t-l) * (C*((n:ℝ)^(-2/(t:ℝ))))^(t.choose 2-l.choose 2) =
      C^(t.choose 2-l.choose 2) * (n:ℝ)^(((l:ℝ)-1)*((l:ℝ)-t)/t) := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have htp : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [mul_pow, ← Real.rpow_mul_natCast hnp.le, ← Real.rpow_natCast (n:ℝ) (t-l)]
  rw [mul_left_comm,← Real.rpow_add hnp]
  congr 2
  rw [Nat.cast_sub hl,Nat.cast_sub (Nat.choose_le_choose 2 hl),Nat.cast_choose_two,Nat.cast_choose_two]
  field_simp
  <;> ring

private theorem err_limit {t : ℕ} (ht : 0 < t) (C : ℝ) :
    Tendsto (fun n : ℕ => err n t (C*(n:ℝ)^(-2/(t:ℝ)))) atTop (𝓝 0) := by
  unfold err
  rw [← Finset.sum_const_zero (s := Finset.Ico 2 t) (M := ℝ)]
  apply tendsto_finsetSum
  intro l hl
  obtain ⟨h2,hlt⟩ := mem_Ico.mp hl
  let a := ((l:ℝ)-1)*((l:ℝ)-t)/t
  have hneg : a < 0 := by
    dsimp [a]
    apply div_neg_of_neg_of_pos _ (by exact_mod_cast ht)
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast (show (1:ℕ)<l by omega)))
      (sub_neg.mpr (by exact_mod_cast hlt))
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp tendsto_natCast_atTop_atTop
  have hlim' := hlim.const_mul ((2:ℝ)^t * C^(t.choose 2-l.choose 2))
  simp only [mul_zero] at hlim'
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [a]
  rw [mul_assoc,← powerTerm hn ht hlt.le]
  ring

private theorem scaled {t n : ℕ} (ht : 0 < t) (hn : 0 < n) (p : ℝ) :
    (p*(n:ℝ)^(2/(t:ℝ)))^(t.choose 2)*(n:ℝ) = (n:ℝ)^t * p^(t.choose 2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [mul_pow,← Real.rpow_mul_natCast hn'.le, Nat.cast_choose_two]
  have h : 2/(t:ℝ)*(t*(t-1)/2) = (t:ℝ)-1 := by field_simp
  have hx : (n:ℝ)^((t:ℝ)-1)*(n:ℝ) = (n:ℝ)^t := by
    calc
      _ = (n:ℝ)^((t:ℝ)-1)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn',sub_add_cancel,Real.rpow_natCast]
  rw [h,mul_assoc,hx,mul_comm]

private theorem countLarge {t n : ℕ} (ht : 0 < t) (hn : 0 < n) {ε C : ℝ}
    (hε : 0 < ε) (hsize : 2*(t:ℝ) ≤ ε*n) (hC : 0 ≤ C)
    (hmag : 4*(t.factorial : ℝ) ≤ (ε/2)^t * C^(t.choose 2))
    (S : Finset (Fin n)) (hS : ε*n ≤ S.card) :
    2*(n:ℝ) ≤ (S.card.choose t : ℝ)*(C*(n:ℝ)^(-2/(t:ℝ)))^(t.choose 2)/2 := by
  let q := C*(n:ℝ)^(-2/(t:ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hfact : (0:ℝ) < t.factorial := by positivity
  have hts : t ≤ S.card+1 := by
    exact_mod_cast (show (t:ℝ) ≤ (S.card : ℝ)+1 by linarith)
  have hbase : (ε/2)*(n:ℝ) ≤ ((S.card+1-t : ℕ) : ℝ) := by
    rw [Nat.cast_sub hts]
    push_cast
    linarith
  have hbin : ((ε/2)*(n:ℝ))^t / t.factorial ≤ (S.card.choose t : ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) hfact.le).trans
      (Nat.pow_le_choose t S.card)
  have heq : (n:ℝ)^t*q^(t.choose 2) = C^(t.choose 2)*n := by
    have h := powerTerm (l := 0) hn ht (Nat.zero_le t) C
    simpa [q,ht.ne',show (t:ℝ) ≠ 0 by exact_mod_cast ht.ne'] using h
  change _ ≤ _*q^(t.choose 2)/2
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbin (pow_nonneg hq _))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_pow]
  calc
    _ ≤ ((ε/2)^t * C^(t.choose 2)) * n / (2*t.factorial) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hmag (Nat.cast_nonneg (α := ℝ) n)]
    _ = _ := by rw [mul_assoc _ (C^_) (n:ℝ),← heq]; ring

end CliqueThresholdProof

open OMA.S_mo_401380 CliqueThresholdProof Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401380.main := by
  intro t ht ε hε hε' p hp
  let e := t.choose 2
  have he : 0 < e := Nat.choose_pos (by omega)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  let r := fun n : ℕ => (n:ℝ)^(2/(t:ℝ))
  have hr (n : ℕ) (hn : 0 < n) : 0 < r n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hprob := fun n => probRange n t ε (p n) (hp n)
  constructor
  · intro h
    have h0 : Tendsto (fun n : ℕ => ((t:ℝ)/(1-ε))*(p n*r n)^e) atTop (𝓝 0) := by
      simpa [he.ne'] using (h.pow e).const_mul ((t:ℝ)/(1-ε))
    apply squeeze_zero' (Eventually.of_forall fun n => (hprob n).1) _ h0
    filter_upwards [eventually_gt_atTop 0] with n hn
    have H := sparse (n := n) (t := t) (by omega) ε (p n) (hp n)
    have hc : (n.choose t : ℝ) ≤ (n:ℝ)^t := by exact_mod_cast Nat.choose_le_pow n t
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg t))
      (pow_nonneg (hp n).1 e)
    have hs := scaled (t := t) (by omega) hn (p n)
    change (p n*r n)^e*n = (n:ℝ)^t*(p n)^e at hs
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h2 : probability n t ε (p n)*(1-ε)*n ≤ ((t:ℝ)*(p n*r n)^e)*n := by
      calc
        _ = ((1-ε)*n)*probability n t ε (p n) := by ring
        _ ≤ ((t:ℝ)*(n:ℝ)^t)*(p n)^e := H.trans h1
        _ = _ := by rw [mul_assoc,← hs]; ring
    calc
      _ ≤ ((t:ℝ)*(p n*r n)^e)/(1-ε) := (le_div_iff₀ (sub_pos.mpr hε')).mpr
        ((mul_le_mul_iff_left₀ hn').mp h2)
      _ = _ := by ring
  · intro h
    let A := (ε/2)^t
    have hA : 0 < A := by dsimp [A]; positivity
    let C := 1+4*t.factorial/A
    have hC : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ 4*(t.factorial:ℝ)/A by positivity]
    have hC' : 0 ≤ C := by linarith
    have hmag : 4*(t.factorial:ℝ) ≤ A * C^e := by
      have H := le_self_pow₀ hC he.ne'
      have hbase : 4*(t.factorial:ℝ) ≤ A*C := by
        dsimp [C]
        field_simp
        nlinarith
      exact hbase.trans (mul_le_mul_of_nonneg_left H hA.le)
    let q := fun n : ℕ => C*(n:ℝ)^(-2/(t:ℝ))
    have hq0 : Tendsto q atTop (𝓝 0) := by
      have hh := (tendsto_rpow_neg_atTop (div_pos (by norm_num : (0:ℝ)<2) ht')).comp
        tendsto_natCast_atTop_atTop
      simpa [q,neg_div,Function.comp_def] using hh.const_mul C
    have hEr := (err_limit (t := t) (by omega) C).eventually_le_const (by norm_num : (0:ℝ)<1/2)
    have hmin := h.eventually_ge_atTop C
    have hnlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*t/ε)
    have hx : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1-Real.exp (-(n:ℝ)))
      (by simpa using tendsto_const_nhds.sub hx) tendsto_const_nhds _
      (Eventually.of_forall fun n => (hprob n).2)
    filter_upwards [hEr,hmin,hnlarge,hq0.eventually_le_const zero_lt_one,eventually_gt_atTop 0]
      with n hE hsmall hnlarge hq1 hn
    have hq : q n ∈ Set.Icc 0 1 := ⟨by dsimp [q]; positivity,hq1⟩
    have hqp : q n ≤ p n := by
      change C ≤ p n*r n at hsmall
      simpa [q,r,neg_div,Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv] using
        (div_le_iff₀ (hr n hn)).mpr hsmall
    have h2 := dense (n := n) (t := t) ε (q n) hq hE
      (countLarge (by omega) hn hε (by linarith [(div_le_iff₀ hε).mp hnlarge]) hC' hmag)
    linarith [probMono n t ε hq (hp n) hqp]

