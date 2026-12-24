import OMAStatements.S_mo_268789
import Mathlib

/-!
# Signed ranks for codimension-two affine evaluation spaces

A planar Gale transform has two equations. Choose the first coordinate
generically, so only zero columns have vanishing first coordinate. Divide
each remaining second coordinate by its first to get a slope. A face then
requires a signed vector on its complement of total mass and moment zero.
The existence of such a vector depends just on the signs and slope comparisons.
Conversely, a balance on the full label set makes the constant function a
member of the kernel. Projecting off that function recovers the d coordinates.
-/

open OMA.S_mo_268789 Finset Module

namespace SignedRanks
section Balance
variable {ι : Type} [Fintype ι] {P M : Finset ι} {w : ι → ℝ}

private def signs (P M : Finset ι) (w : ι → ℝ) : Prop :=
  ∀ i, (0 < w i ↔ i ∈ P) ∧ (w i < 0 ↔ i ∈ M)

private def balanced (P M : Finset ι) (r : ι → ℝ) : Prop :=
  ∃ w, signs P M w ∧ ∑ i, w i = 0 ∧ ∑ i, w i * r i = 0

private lemma both_sides (hw : signs P M w) (hs : ∑ i, w i = 0) :
    P.Nonempty ↔ M.Nonempty := by
  constructor
  · rintro ⟨i,hi⟩
    by_contra h
    have h0 : ∀ j ∈ univ, 0 ≤ w j :=
      fun j _ => le_of_not_gt (fun x => h ⟨j,(hw j).2.mp x⟩)
    exact (sum_pos' h0 ⟨i,mem_univ _,(hw i).1.mpr hi⟩).ne' hs
  · rintro ⟨i,hi⟩
    by_contra h
    have h0 : ∀ j ∈ univ, w j ≤ 0 :=
      fun j _ => le_of_not_gt (fun x => h ⟨j,(hw j).1.mp x⟩)
    exact (sum_neg' h0 ⟨i,mem_univ _,(hw i).2.mpr hi⟩).ne hs

/-- If all positive slopes lie to the right of all negative slopes,
zero moment forces the two groups to coincide at a single slope. -/
private lemma no_crossing (hw : signs P M w) (hs : ∑ i, w i = 0)
    (r : ι → ℝ) (hm : ∑ i, w i * r i = 0)
    (h : ¬ ∃ i ∈ P, ∃ j ∈ M, r i < r j) :
    ¬ ∃ i ∈ P, ∃ j ∈ M, r j < r i := by
  rintro ⟨i,hi,j,hj,lt⟩
  obtain ⟨k,hk,top⟩ := M.exists_max_image r ⟨j,hj⟩
  have nonneg (u : ι) (_ : u ∈ univ) : 0 ≤ w u * (r u - r k) := by
    rcases lt_trichotomy (w u) 0 with hn | he | hp
    · exact mul_nonneg_of_nonpos_of_nonpos hn.le
        (sub_nonpos.mpr (top _ ((hw u).2.mp hn)))
    · simp [he]
    · exact mul_nonneg hp.le (sub_nonneg.mpr
        (le_of_not_gt (fun hlt => h ⟨u,(hw u).1.mp hp,k,hk,hlt⟩)))
  have hz : ∑ u, w u * (r u - r k) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, hm, zero_mul, sub_zero]
  have z := (sum_eq_zero_iff_of_nonneg nonneg).mp hz
  have ei := (mul_eq_zero.mp (z i (mem_univ _))).resolve_left ((hw i).1.mpr hi).ne'
  have ej := (mul_eq_zero.mp (z j (mem_univ _))).resolve_left ((hw j).2.mpr hj).ne
  exact lt.ne ((sub_eq_zero.mp ej).trans (sub_eq_zero.mp ei).symm)

private lemma balanced_test {r : ι → ℝ} (h : balanced P M r) : test P M r := by
  obtain ⟨w,hw,hs,hm⟩ := h
  refine ⟨both_sides hw hs, ?_⟩
  constructor
  · intro h
    by_contra hn
    have hm' : ∑ i, w i * (-r i) = 0 := by simp [hm]
    have s := no_crossing hw hs (fun i => -r i) hm'
    simp only [neg_lt_neg_iff] at s
    exact s hn h
  · exact fun h => by_contra fun hn => no_crossing hw hs r hm hn h

/-- Adding equal mass on the opposite sides keeps total mass zero. -/
private lemma repair_moment [DecidableEq ι] (hw : signs P M w)
    (hs : ∑ i, w i = 0) (r : ι → ℝ) (i j : ι) (hi : i ∈ P) (hj : j ∈ M)
    (b : ℝ) (hb : 0 ≤ b) (fix : (∑ i, w i * r i) + b * (r i - r j) = 0) :
    balanced P M r := by
  let z (a : ι) := w a + (if a = i then b else 0) - (if a = j then b else 0)
  have pi := (hw i).1.mpr hi
  have nj := (hw j).2.mpr hj
  have ne : i ≠ j := fun e => (pi.trans_le (e ▸ nj.le : w i ≤ 0)).false
  refine ⟨z, ?_, ?_, ?_⟩
  · intro a
    rw [← (hw a).1, ← (hw a).2]
    by_cases hai : a = i
    · subst a
      simp [z,ne,pi,add_pos_of_pos_of_nonneg pi hb,not_lt.mpr pi.le,
        not_lt.mpr (add_nonneg pi.le hb)]
    by_cases haj : a = j
    · subst a
      simp [z,ne.symm,nj,sub_neg.mpr (nj.trans_le hb),
        not_lt.mpr nj.le,not_lt.mpr (sub_nonpos.mpr (nj.le.trans hb))]
    simp [z,hai,haj]
  · simp [z,sum_sub_distrib,sum_add_distrib,hs]
  · simp only [z,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,
      sum_ite_eq',mem_univ,if_true]
    linarith only [fix]

private lemma test_balanced {r : ι → ℝ} (h : test P M r) (hd : Disjoint P M) :
    balanced P M r := by
  classical
  by_cases hP : P.Nonempty
  · have hM := h.1.mp hP
    have cp : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hP
    have cm : (0 : ℝ) < M.card := by exact_mod_cast card_pos.mpr hM
    let w (k : ι) : ℝ := (if k ∈ P then (M.card : ℝ) else 0) -
      (if k ∈ M then (P.card : ℝ) else 0)
    have hw : signs P M w := by
      intro k
      by_cases p : k ∈ P
      · have m : k ∉ M := disjoint_left.mp hd p
        simp [w,p,m,cm,not_lt.mpr cm.le]
      by_cases m : k ∈ M
      · simp [w,p,m,cp,not_lt.mpr cp.le]
      simp [w,p,m]
    have hs : ∑ k, w k = 0 := by
      simp [w,sum_sub_distrib,mul_comm]
    let m := ∑ k, w k * r k
    by_cases cross : ∃ i ∈ P, ∃ j ∈ M, r i < r j
    · obtain ⟨p,hp,q,hq,gt⟩ := h.2.mp cross
      obtain ⟨i,hi,j,hj,lt⟩ := cross
      by_cases pos : 0 ≤ m
      · have e : (r i - r j) < 0 := sub_neg.mpr lt
        exact repair_moment hw hs r i j hi hj (-m / (r i - r j))
          (div_nonneg_of_nonpos (neg_nonpos.mpr pos) e.le)
          (by rw [div_mul_cancel₀ _ e.ne]; exact add_neg_cancel m)
      · have e : 0 < r p - r q := sub_pos.mpr gt
        exact repair_moment hw hs r p q hp hq (-m / (r p - r q))
          (div_nonneg (neg_nonneg.mpr (le_of_not_ge pos)) e.le)
          (by rw [div_mul_cancel₀ _ e.ne']; exact add_neg_cancel m)
    · obtain ⟨p,hp⟩ := hP
      obtain ⟨q,hq⟩ := hM
      have same (i : ι) (hi : i ∈ P) (j : ι) (hj : j ∈ M) : r i = r j :=
        le_antisymm (le_of_not_gt (fun e => cross (h.2.mpr ⟨i,hi,j,hj,e⟩)))
          (le_of_not_gt (fun e => cross ⟨i,hi,j,hj,e⟩))
      refine ⟨w,hw,hs,?_⟩
      calc
        _ = ∑ i, w i * r p := by
          apply sum_congr rfl
          intro i _
          rcases lt_trichotomy (w i) 0 with hn|hz|ht
          · rw [same p hp i ((hw i).2.mp hn)]
          · rw [hz,zero_mul,zero_mul]
          · rw [same i ((hw i).1.mp ht) q hq,same p hp q hq]
        _ = 0 := by rw [← sum_mul,hs,zero_mul]
  · have hM := mt h.1.mpr hP
    rw [not_nonempty_iff_eq_empty.mp hP,not_nonempty_iff_eq_empty.mp hM]
    exact ⟨fun _ => 0, by simp [signs], by simp, by simp⟩

end Balance

section Codes

variable {d : ℕ}

private noncomputable def rankOf (r : Label d → ℝ) (i : Label d) : Label d :=
  ⟨(univ.filter fun j => r j < r i).card, by
    have h : (univ.filter fun j => r j < r i) ⊂ univ :=
      ⟨subset_univ _,fun f => (lt_irrefl (r i)) (mem_filter.mp (f (mem_univ i))).2⟩
    simpa [Label] using card_lt_card h⟩

private lemma rank_lt {r : Label d → ℝ} {i j : Label d} :
    rankOf r i < rankOf r j ↔ r i < r j := by
  change (univ.filter fun k => r k < r i).card <
    (univ.filter fun k => r k < r j).card ↔ _
  constructor
  · intro h
    by_contra! ne
    exact (not_le_of_gt h) (card_le_card (fun k hk => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hk).2 ne⟩))
  · intro h
    apply card_lt_card
    refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 h⟩, ?_⟩
    intro back
    have m := back (mem_filter.mpr ⟨mem_univ i,h⟩)
    exact (lt_irrefl (r i)) (mem_filter.mp m).2

private lemma rank_test (P M : Finset (Label d)) (r : Label d → ℝ) :
    test P M (rankOf r) ↔ test P M r := by
  simp only [test,rank_lt]

private lemma face_iff (C : Code d) (A : Finset (Label d)) :
    A ∈ faces C ↔ test (plus C A) (minus C A) C.2 := by
  classical
  simp [faces]

private lemma disjointSides (C : Code d) (A : Finset (Label d)) :
    Disjoint (plus C A) (minus C A) := by
  rw [disjoint_left]
  intro i hp hn
  have e := (mem_filter.mp hp).2.2.symm.trans (mem_filter.mp hn).2.2
  exact (by decide : (1 : Fin 3) ≠ 2) e

private def positions (C : Code d) (u : Label d → ℝ) : Prop :=
  ∀ i, (0 < u i ↔ C.1 i = 1) ∧ (u i < 0 ↔ C.1 i = 2)

private lemma not_zero {C : Code d} {u : Label d → ℝ} (h : positions C u) (i : Label d) :
    u i ≠ 0 ↔ C.1 i ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := h i
  have e : C.1 i ≠ 0 ↔ C.1 i = 1 ∨ C.1 i = 2 := by
    generalize C.1 i = a
    fin_cases a <;> decide
  rw [e,← h₁,← h₂]
  exact ne_iff_lt_or_gt.trans or_comm

private noncomputable def equations (u r : Label d → ℝ) :
    (Label d → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (∑ i, u i * x i, ∑ i, u i * x i * r i)
  map_add' x y := by
    simp [Pi.add_apply,mul_add,add_mul,sum_add_distrib,Prod.mk_add_mk]
  map_smul' c x := by
    apply Prod.ext <;> simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst,
      Prod.smul_snd, RingHom.id_apply, mul_sum] <;>
      apply sum_congr rfl <;> intros <;> ring

private lemma supports {C : Code d} {u : Label d → ℝ} (h : positions C u)
    (r : Label d → ℝ) (A : Finset (Label d)) :
    (∃ x ∈ LinearMap.ker (equations u r), exposes A x) ↔
    balanced (plus C A) (minus C A) r := by
  constructor
  · rintro ⟨x,hx,hex⟩
    rw [LinearMap.mem_ker] at hx
    refine ⟨fun i => u i * x i, ?_, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
    intro i
    obtain ⟨hp,hm⟩ := h i
    by_cases hi : i ∈ A
    · simp [plus,minus,hi,(hex i).1 hi]
    · have xi := (hex i).2 hi
      simp only [plus,minus,mem_filter,mem_univ,true_and,hi,not_false_eq_true,
        mul_pos_iff_of_pos_right xi,hp]
      rw [← hm]
      simpa only [zero_mul] using (show u i * x i < 0 * x i ↔ u i < 0 from mul_lt_mul_iff_of_pos_right xi)
  · rintro ⟨w,hw,hs,hz⟩
    have z (i : Label d) (a : i ∈ A ∨ u i = 0) : w i = 0 := by
      rcases lt_trichotomy (w i) 0 with hn | he | hp
      · obtain ⟨ha,hb⟩ := (mem_filter.mp ((hw i).2.mp hn)).2
        exact (a.elim ha ((h i).2.mpr hb).ne).elim
      · exact he
      · obtain ⟨ha,hb⟩ := (mem_filter.mp ((hw i).1.mp hp)).2
        exact (a.elim ha ((h i).1.mpr hb).ne').elim
    let x (i : Label d) := if i ∈ A then (0:ℝ) else if u i = 0 then 1 else w i / u i
    have mul (i : Label d) : u i * x i = w i := by
      by_cases ha : i ∈ A
      · simp [x,ha,z i (.inl ha)]
      by_cases hu : u i = 0
      · simp [x,ha,hu,z i (.inr hu)]
      simp [x,ha,hu,mul_div_cancel₀ _ hu]
    refine ⟨x, ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      change ((∑ i, u i * x i), (∑ i, u i * x i * r i)) = (0,0)
      simp only [mul,hs,hz]
    · intro i
      refine ⟨fun ha => by simp [x,ha], fun ha => ?_⟩
      simp only [x,if_neg ha]
      rcases lt_trichotomy (u i) 0 with hn | he | hp
      · rw [if_neg hn.ne]
        exact div_pos_of_neg_of_neg ((hw i).2.mpr (mem_filter.mpr
          ⟨mem_univ _,ha,(h i).2.mp hn⟩)) hn
      · simp [he]
      · rw [if_neg hp.ne']
        exact div_pos ((hw i).1.mpr (mem_filter.mpr
          ⟨mem_univ _,ha,(h i).1.mp hp⟩)) hp

end Codes

section RankTwo

variable {d : ℕ}

private theorem onto_criterion (u r : Label d → ℝ) :
    Function.Surjective (equations u r) ↔
    ∃ i j, u i ≠ 0 ∧ u j ≠ 0 ∧ r i ≠ r j := by
  classical
  constructor
  · intro onto
    obtain ⟨x,hx⟩ := onto (1,0)
    obtain ⟨y,hy⟩ := onto (0,1)
    have ex : ∑ i, u i * x i = 1 := congrArg Prod.fst hx
    have ey : ∑ i, u i * y i = 0 := congrArg Prod.fst hy
    have ez : ∑ i, u i * y i * r i = 1 := congrArg Prod.snd hy
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      simp [h] at ex
    by_contra! h
    have eq : (∑ j, u j * y j * r j) = (∑ j, u j * y j) * r i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      by_cases hj : u j = 0
      · simp [hj]
      · rw [h i j hi hj]
    rw [ey,ez,zero_mul] at eq
    exact one_ne_zero eq
  · rintro ⟨i,j,hi,hj,hij⟩ ⟨x,y⟩
    have col (k : Label d) (a : ℝ) :
        equations u r (Pi.single k a) = (u k * a, u k * a * r k) := by
      simp [equations,Pi.single_apply,mul_ite,ite_mul]
    let a := (y - x * r j) / (r i - r j)
    let b := x - a
    refine ⟨Pi.single i (a / u i) + Pi.single j (b / u j), ?_⟩
    rw [map_add,col,col,mul_div_cancel₀ _ hi,mul_div_cancel₀ _ hj]
    have ea : a * (r i - r j) = y - x * r j :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hij)
    apply Prod.ext
    · change a + b = x
      dsimp [b]
      ring
    · change a * r i + b * r j = y
      dsimp [b]
      linarith only [ea]

private lemma planar (W : Submodule ℝ (Label d → ℝ)) (dim : finrank ℝ W = d+1) :
    ∃ u r : Label d → ℝ, LinearMap.ker (equations u r) = W ∧
      Function.Surjective (equations u r) := by
  classical
  have hd : finrank ℝ ((Label d → ℝ) ⧸ W) = finrank ℝ (ℝ × ℝ) := by
    have h := W.finrank_quotient_add_finrank
    rw [dim, finrank_pi, Fintype.card_fin] at h
    rw [finrank_prod, finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let L := e.toLinearMap.comp W.mkQ
  have sur : Function.Surjective L := e.surjective.comp W.mkQ_surjective
  have ker : LinearMap.ker L = W := by
    rw [show L = e.toLinearMap.comp W.mkQ from rfl,
      LinearMap.ker_comp_of_ker_eq_bot W.mkQ (LinearMap.ker_eq_bot.mpr e.injective),
      W.ker_mkQ]
  let a (i : Label d) := (L (Pi.single i 1)).1
  let b (i : Label d) := (L (Pi.single i 1)).2
  have expansion (x : Label d → ℝ) :
      L x = (∑ i, a i * x i, ∑ i, b i * x i) := by
    have h : (∑ i, x i • (Pi.single i (1:ℝ) : Label d → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    have l := congrArg L h
    rw [map_sum] at l
    rw [← l]
    apply Prod.ext <;> simp [a,b, map_smul,Prod.fst_sum,Prod.snd_sum,mul_comm]
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  obtain ⟨z,hz⟩ := Finset.exists_notMem (univ.image fun i => -(a i) / b i)
  let u (i : Label d) := a i + z * b i
  have nonzero (i : Label d) (h : u i = 0) : b i = 0 := by
    by_contra hb
    refine hz (mem_image.mpr ⟨i,mem_univ _,Eq.symm ((eq_div_iff hb).mpr ?_)⟩)
    dsimp [u] at h
    linarith
  let r (i : Label d) := b i / u i
  have identity (x : Label d → ℝ) :
      equations u r x = ((L x).1 + z * (L x).2, (L x).2) := by
    rw [expansion]
    apply Prod.ext
    · change (∑ i, u i * x i) = (∑ i, a i * x i) + z * ∑ i, b i * x i
      simp [u,add_mul,mul_assoc,sum_add_distrib,mul_sum]
    · change (∑ i, u i * x i * r i) = ∑ i, b i * x i
      apply sum_congr rfl
      intro i _
      by_cases h : u i = 0
      · simp [h,nonzero _ h]
      · rw [mul_right_comm, show u i * r i = b i from mul_div_cancel₀ _ h]
  refine ⟨u,r,?_,?_⟩
  · rw [← ker]
    ext x
    simp only [LinearMap.mem_ker,identity,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨by simpa [k] using h,k⟩
    · rintro ⟨h,k⟩
      exact ⟨by simp [h,k],k⟩
  · rintro ⟨s,t⟩
    obtain ⟨x,hx⟩ := sur (s - z*t,t)
    exact ⟨x,by rw [identity,hx]; simp⟩

end RankTwo

section Affine
variable {d : ℕ}

private noncomputable def evalMap (p : Points d) :
    (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (Label d → ℝ) where
  toFun := evalForm p
  map_add' x y := by ext i; simp [evalForm]; ring
  map_smul' c x := by ext i; simp [evalForm, mul_add]

/-- If the rows of allowable evaluations form a space of dimension d+1
containing the constants, read off d coordinates after subtracting the
value at label zero. This realizes the same face family with actual points. -/
private theorem points_of_space (W : Submodule ℝ (Label d → ℝ))
    (dim : finrank ℝ W = d+1) (unit : (fun _ : Label d => (1 : ℝ)) ∈ W) :
    ∃ p : Points d, Function.Injective (evalForm p) ∧
      ∀ x : Label d → ℝ, x ∈ W ↔ ∃ a, evalForm p a = x := by
  let L : W →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Label d)).comp W.subtype
  have onto : Function.Surjective L := by
    intro t
    refine ⟨⟨_, W.smul_mem t unit⟩, ?_⟩
    change t * 1 = t
    exact mul_one _
  have dk : finrank ℝ (Fin d → ℝ) = finrank ℝ (LinearMap.ker L) := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_self, dim] at h
    rw [finrank_pi, Fintype.card_fin]
    omega
  let _ : Module.Free ℝ (LinearMap.ker L) := Module.Free.of_divisionRing ℝ (LinearMap.ker L)
  let e : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker L :=
    LinearEquiv.ofFinrankEq (Fin d → ℝ) (LinearMap.ker L) dk
  let g : (Fin d → ℝ) →ₗ[ℝ] (Label d → ℝ) :=
    W.subtype.comp ((LinearMap.ker L).subtype.comp e.toLinearMap)
  let p : Points d := fun i => (LinearMap.proj i).comp g
  have atZero (a : ℝ × (Fin d → ℝ)) : evalForm p a 0 = a.1 := by
    have h : g a.2 0 = 0 := (e a.2).property
    change a.1 + g a.2 0 = a.1
    rw [h,add_zero]
  refine ⟨p, ?_, ?_⟩
  · intro x y h
    have eq : x.1 = y.1 := by rw [← atZero x, ← atZero y, h]
    refine Prod.ext eq (e.injective ?_)
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have atI : x.1 + g x.2 i = y.1 + g y.2 i := congrFun h i
    rw [eq] at atI
    exact add_left_cancel atI
  · intro x
    constructor
    · intro hx
      let y : W := ⟨_,W.sub_mem hx (W.smul_mem (x 0) unit)⟩
      have hy : y ∈ LinearMap.ker L := by
        change x 0 - x 0 * 1 = 0
        ring
      obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
      refine ⟨(x 0,z), ?_⟩
      funext i
      have he : g z i = x i - x 0 * 1 :=
        congrArg (fun r : LinearMap.ker L => r.val.val i) hz
      change x 0 + g z i = x i
      rw [he]
      ring
    · rintro ⟨a,rfl⟩
      have hg : g a.2 ∈ W := (e a.2).val.property
      have he : evalForm p a = a.1 • (fun _ : Label d => (1:ℝ)) + g a.2 := by
        funext i
        change a.1 + g a.2 i = a.1 * 1 + g a.2 i
        rw [mul_one]
      rw [he]
      exact W.add_mem (W.smul_mem _ unit) hg

end Affine

section Complete
variable {d : ℕ}

/-- Encode a real configuration by ordering the slopes of the planar transform. -/
private theorem encode {F : Family d} (hf : polytope F) : F ∈ catalogue d := by
  classical
  obtain ⟨vertices,p,inj,hface⟩ := hf
  let W := LinearMap.range (evalMap p)
  have hd : finrank ℝ W = d + 1 := by
    have h : Function.Injective (evalMap p) := inj
    rw [show W = LinearMap.range (evalMap p) from rfl,
      LinearMap.finrank_range_of_inj h, finrank_prod, finrank_self, finrank_pi,
      Fintype.card_fin, Nat.add_comm]
  obtain ⟨u,r,hker,onto⟩ := planar W hd
  let C : Code d := (fun i => if 0 < u i then 1 else if u i < 0 then 2 else 0, rankOf r)
  have h : positions C u := by
    intro i
    rcases lt_trichotomy (u i) 0 with neg|zero|pos
    · simp [C,neg,not_lt.mpr neg.le]
    · simp [C,zero]
    · simp [C,pos,not_lt.mpr pos.le]
  have eq : faces C = F := by
    ext A
    rw [face_iff,hface]
    change test (plus C A) (minus C A) (rankOf r) ↔ _
    rw [rank_test,show test (plus C A) (minus C A) r ↔
        balanced (plus C A) (minus C A) r from
        ⟨fun ht => test_balanced ht (disjointSides C A), balanced_test⟩,
      ← supports h r A,hker]
    constructor
    · rintro ⟨x,⟨z,rfl⟩,hx⟩
      exact ⟨z,hx⟩
    · rintro ⟨z,hz⟩
      exact ⟨_,⟨z,rfl⟩,hz⟩
  unfold catalogue
  apply mem_image.mpr
  refine ⟨C,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  unfold valid
  rw [eq]
  refine ⟨?_, ?_, vertices⟩
  · obtain ⟨i,j,hi,hj,hneq⟩ := (onto_criterion u r).mp onto
    refine ⟨i,j,(not_zero h i).mp hi,(not_zero h j).mp hj, ?_⟩
    change rankOf r i ≠ rankOf r j
    rcases lt_or_gt_of_ne hneq with lt | gt
    · exact (rank_lt.mpr lt).ne
    · exact (rank_lt.mpr gt).ne'
  · apply (hface ∅).mpr
    exact ⟨(1,0),by simp [exposes,evalForm]⟩

/-- A valid code transforms back into a full-dimensional configuration with
exactly its prescribed faces, including arbitrary slope ties and zero columns. -/
private theorem decode {F : Family d} (hF : F ∈ catalogue d) : polytope F := by
  classical
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hF
  obtain ⟨⟨i,j,hi,hj,diff⟩,full,vertices⟩ := (mem_filter.mp hC).2
  let r (k : Label d) : ℝ := ((C.2 k).val : ℝ)
  have compare (k l : Label d) : r k < r l ↔ C.2 k < C.2 l := by
    simp only [r,Nat.cast_lt,Fin.lt_def]
  have criterion (A : Finset (Label d)) :
      A ∈ faces C ↔ balanced (plus C A) (minus C A) r := by
    rw [face_iff]
    have eq : test (plus C A) (minus C A) r ↔ test (plus C A) (minus C A) C.2 := by
      simp only [test, compare]
    rw [← eq]
    exact ⟨fun ht => test_balanced ht (disjointSides _ _), balanced_test⟩
  obtain ⟨u,hu,hs,hz⟩ := (criterion ∅).mp full
  have h : positions C u := by
    intro k
    simpa [plus,minus] using hu k
  have onto : Function.Surjective (equations u r) := by
    apply (onto_criterion u r).mpr
    refine ⟨i,j,(not_zero h i).mpr hi,(not_zero h j).mpr hj, ?_⟩
    rcases lt_or_gt_of_ne diff with lt|gt
    · exact ((compare _ _).mpr lt).ne
    · exact ((compare _ _).mpr gt).ne'
  let W := LinearMap.ker (equations u r)
  have unit : (fun _ : Label d => (1:ℝ)) ∈ W := by
    change (equations u r) (fun _ => 1) = 0
    simp [equations,hs,hz]
  have dim : finrank ℝ W = d+1 := by
    have hdim := (equations u r).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_prod,
      finrank_self,finrank_pi,Fintype.card_fin] at hdim
    change 1 + 1 + finrank ℝ W = d + 3 at hdim
    omega
  obtain ⟨p,inj,mem⟩ := points_of_space W dim unit
  refine ⟨vertices,p,inj,?_⟩
  intro A
  rw [criterion,← supports h r A]
  constructor
  · rintro ⟨x,hx,ex⟩
    obtain ⟨z,rfl⟩ := (mem x).mp hx
    exact ⟨z,ex⟩
  · rintro ⟨z,hz'⟩
    exact ⟨_,(mem _).mpr ⟨z,rfl⟩,hz'⟩

end Complete
end SignedRanks

theorem OMA.solution : type_of% @OMA.S_mo_268789.main := by
  classical
  intro d
  have h (F : Family d) : polytope F ↔ F ∈ catalogue d :=
    ⟨SignedRanks.encode,SignedRanks.decode⟩
  refine ⟨h, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext F
    exact h F
  · unfold countSimplicial
    rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext F
    simp [h]
