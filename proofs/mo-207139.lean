import OMAStatements.S_mo_207139

namespace OMA.S_mo_207139
open Finset
noncomputable section
private def total {n : ℕ} (x : V n) := ∑ i,x i
private theorem sumPref {n : ℕ} (d : Layer n → ℝ) (k : Layer n) : total (pref d k) = ht d k := by
  let b : {i : Fin n // i.val<k.val} ≃ Fin k.val :=
    { toFun := fun i => ⟨i.1.val,i.2⟩
      invFun := fun j => ⟨⟨j.val,by omega⟩,j.isLt⟩
      left_inv := fun i => rfl
      right_inv := fun j => rfl }
  have he := Fintype.card_congr b
  simp only [Fintype.card_fin,Fintype.card_subtype] at he
  simp [total,pref,ht,Finset.sum_ite,he]

private theorem totalOrbit {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : V n) :
    total (orbit σ x)=total x := Equiv.sum_comp σ x
private theorem totalMix {n : ℕ} (a b : ℝ) (x y : V n) :
    total (a • x+b • y)=a*total x+b*total y := by
  simp [total,Finset.sum_add_distrib,Finset.mul_sum]
private theorem scoreMix {n : ℕ} (c : V n) (a b : ℝ) (x y : V n) :
    score c (a • x+b • y)=a*score c x+b*score c y := by
  simp [score,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
private theorem simplexMem {n : ℕ} {e : ℝ} (he : 0<e) (x : V n) :
    x∈simplex n e ↔ (∀ i,0≤x i) ∧ total x=e := by
  classical
  constructor
  · apply fun h => convexHull_min (t := {v : V n | (∀ i,0≤v i) ∧ total v=e}) ?_ ?_ h
    · rintro _ ⟨i,rfl⟩
      exact ⟨fun j => by by_cases h : j=i <;> simp [h,he.le],by
        simp [total,Pi.single_apply,eq_comm]⟩
    · intro u hu v hv a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),?_⟩
      rw [totalMix,hu.2,hv.2,←add_mul,hab,one_mul]
  · rintro ⟨hn,ht⟩
    let w (i : Fin n) := x i/e
    have hw : ∑ i,w i=1 := by
      rw [show (∑ i,w i)=total x/e from (Finset.sum_div ..).symm,ht,div_self he.ne']
    have hh := (convex_convexHull ℝ (Set.range (fun i : Fin n => Pi.single i e))).sum_mem
      (t := univ) (w := w) (z := fun i => Pi.single i e) (fun i _ => div_nonneg (hn i) he.le) hw
      (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)
    suffices h : (∑ i,w i • Pi.single i e)=x from h ▸ hh
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite,w,he.ne']

private theorem candFin {n : ℕ} (d : Layer n → ℝ) (e : ℝ) : (candidates d e).Finite := by
  let A (p : Layer n × Equiv.Perm (Fin n)) := orbit p.2 (pref d p.1)
  let B (p : Layer n × Layer n × Equiv.Perm (Fin n)) := orbit p.2.2 (cut d e p.1 p.2.1)
  apply ((Set.finite_range A).union (Set.finite_range B)).subset
  rintro x (⟨k,σ,_,rfl⟩|⟨k,l,σ,_,_,rfl⟩)
  · exact Or.inl ⟨(k,σ),rfl⟩
  · exact Or.inr ⟨(k,l,σ),rfl⟩

private theorem repr {n : ℕ} (f : StrongDual ℝ (V n)) (x : V n) :
    f x=score (fun j => f (Pi.single j 1)) x := by
  classical
  have he : (∑ j,x j • Pi.single j (1:ℝ))=x := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  calc
    f x = f (∑ j,x j • Pi.single j 1) := congrArg f he.symm
    _ = _ := by simp [score,mul_comm]
end
end OMA.S_mo_207139

namespace OMA.S_mo_207139
open Finset
noncomputable section
private theorem bestOrder {n : ℕ} (d : Layer n → ℝ) (hd : ∀ k,0 ≤ d k) (c : V n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k τ, score c (orbit τ (pref d k)) ≤ score c (orbit σ (pref d k)) := by
  let s := Tuple.sort (fun j => -c j)
  have ha : Antitone (c ∘ s) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -c j) hij)
  refine ⟨s.symm,?_⟩
  intro k τ
  have hm : Antitone (pref d k) := by
    intro i j hij
    have h' : i.val ≤ j.val := hij
    dsimp [pref]
    split_ifs <;> first | rfl | exact hd k | omega
  have h := (ha.monovary hm).sum_mul_comp_perm_le_sum_mul (σ := s.trans τ)
  have aux (ρ : Equiv.Perm (Fin n)) : score c (orbit ρ (pref d k)) =
      ∑ i, c (s i)*pref d k (ρ (s i)) := (Equiv.sum_comp s (fun i => c i*pref d k (ρ i))).symm
  rw [aux,aux]
  simpa [Function.comp_def] using h

private theorem slope {ι : Type*} [Fintype ι] (H V : ι → ℝ)
    (hz : ∀ i,H i=0 → V i<0)
    (hcross : ∀ i j, H i<0 → 0<H j → V j/H j < V i/H i) :
    ∃ t : ℝ, ∀ i, V i ≤ t*H i := by
  classical
  let ratio (i : ι) := V i/H i
  let A := (univ.filter (fun i => 0<H i)).image ratio
  let B := (univ.filter (fun i => H i<0)).image ratio
  have hab : ∀ u∈A,∀ v∈B,u<v := by
    rintro _ hu _ hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hcross i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨t,hA,hB⟩ := Finset.exists_between' A B hab
  refine ⟨t,fun i => ?_⟩
  rcases lt_trichotomy (H i) 0 with hi|hi|hi
  · exact ((lt_div_iff_of_neg hi).1 (hB _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))).le
  · simpa [hi] using (hz i hi).le
  · exact ((div_lt_iff₀ hi).1 (hA _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))).le

private theorem orbitMix {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : ℝ) (x y : V n) :
    orbit σ (a • x+b • y) = a • orbit σ x+b • orbit σ y := rfl

private theorem hullUpper {n : ℕ} (d : Layer n → ℝ) (hd : ∀ k,0≤d k)
    (e b : ℝ) (c : V n) (hc : ∀ y ∈ candidates d e, score c y < b) :
    ∃ t : ℝ, ∀ z ∈ scaleHull d, score c z ≤ b+t*(total z-e) := by
  obtain ⟨σ,hσ⟩ := bestOrder d hd c
  let H (k : Layer n) := ht d k-e
  let V (k : Layer n) := score c (orbit σ (pref d k))-b
  have hz (k) (hk : H k=0) : V k<0 := by
    apply sub_neg.mpr
    exact hc _ (Or.inl ⟨k,σ,sub_eq_zero.mp hk,rfl⟩)
  have hcross (k l) (hk : H k<0) (hl : 0<H l) : V l/H l < V k/H k := by
    have hk' : ht d k<e := sub_neg.mp hk
    have hl' : e<ht d l := sub_pos.mp hl
    have hD := sub_pos.mpr (hk'.trans hl')
    have hs := hc _ (Or.inr ⟨k,l,σ,hk',hl',rfl⟩)
    rw [cut,orbitMix,scoreMix] at hs
    have hadd : (ht d l-e)*score c (orbit σ (pref d k))+
        (e-ht d k)*score c (orbit σ (pref d l)) < b*(ht d l-ht d k) := by
      apply (div_lt_iff₀ hD).1
      calc
        _ = ((ht d l-e)/(ht d l-ht d k))*score c (orbit σ (pref d k)) +
          ((e-ht d k)/(ht d l-ht d k))*score c (orbit σ (pref d l)) := by ring
        _ < b := hs
    rw [show V k/H k = (-V k)/(-H k) by ring]
    apply (div_lt_div_iff₀ hl (neg_pos.mpr hk)).2
    dsimp only [V,H]
    linarith
  obtain ⟨t,ht⟩ := slope H V hz hcross
  refine ⟨t,convexHull_min (t := {z | score c z ≤ b+t*(total z-e)}) ?_ ?_⟩
  · rintro _ ⟨⟨k,τ⟩,rfl⟩
    change score c (orbit τ (pref d k)) ≤ b+t*(total (orbit τ (pref d k))-e)
    rw [totalOrbit,sumPref]
    have h := ht k
    dsimp only [H,V] at h
    linarith [hσ k τ]
  · intro x hx y hy a b' ha hb hab
    change score c x ≤ _ at hx
    change score c y ≤ _ at hy
    change score c _ ≤ _
    rw [scoreMix,totalMix]
    calc
      _ ≤ a*(b+t*(total x-e))+b'*(b+t*(total y-e)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by linear_combination (b-t*e)*hab
end
end OMA.S_mo_207139

namespace OMA.S_mo_207139
open Finset
noncomputable section
private theorem cutHull {n : ℕ} (d : Layer n → ℝ) (hd : ∀ k,0 ≤ d k) (e : ℝ) (he : 0<e) :
    scaleHull d ∩ simplex n e = convexHull ℝ (candidates d e) := by
  have hbase (k : Layer n) (σ : Equiv.Perm (Fin n)) : orbit σ (pref d k)∈scaleHull d :=
    subset_convexHull ℝ _ ⟨(k,σ),rfl⟩
  have nn (k : Layer n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : 0 ≤ orbit σ (pref d k) i := by
    dsimp [orbit,pref]
    split_ifs <;> first | exact hd _ | rfl
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hx'⟩
    by_contra h
    obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((candFin d e).isClosed_convexHull ℝ) h
    let c (i : Fin n) := f (Pi.single i 1)
    have hlt (y) (hy : y∈candidates d e) : score c y < b :=
      (repr f y) ▸ hf y (subset_convexHull ℝ _ hy)
    obtain ⟨t,ht⟩ := hullUpper d hd e b c hlt
    have h₁ := ht x hx
    rw [((simplexMem he x).1 hx').2,sub_self,mul_zero,add_zero] at h₁
    exact (not_lt_of_ge h₁) ((repr f x) ▸ hb)
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro _ (⟨k,σ,hk,rfl⟩|⟨k,l,σ,hk,hl,rfl⟩)
    · exact ⟨hbase k σ,(simplexMem he _).2 ⟨nn k σ,by rw [totalOrbit,sumPref,hk]⟩⟩
    · let a := (ht d l-e)/(ht d l-ht d k)
      let b := (e-ht d k)/(ht d l-ht d k)
      have hD := sub_pos.mpr (hk.trans hl)
      have ha : 0≤a := div_nonneg (sub_nonneg.mpr hl.le) hD.le
      have hb : 0≤b := div_nonneg (sub_nonneg.mpr hk.le) hD.le
      have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
      rw [cut,orbitMix]
      refine ⟨(convex_convexHull ℝ _) (hbase k σ) (hbase l σ) ha hb hab,(simplexMem he _).2 ⟨?_,?_⟩⟩
      · intro i
        exact add_nonneg (mul_nonneg ha (nn k σ i)) (mul_nonneg hb (nn l σ i))
      · rw [totalMix,totalOrbit,totalOrbit,sumPref,sumPref]
        field_simp
        ring
end
end OMA.S_mo_207139

namespace OMA.S_mo_207139
open Finset
noncomputable section

private theorem actual {n : ℕ} (S : Set (V n)) (hS : S.Finite) (x : V n) :
    x ∈ (convexHull ℝ S).extremePoints ℝ ↔ x∈S ∧ ∃ c : V n,
      ∀ y∈S, y≠x → score c y < score c x := by
  classical
  constructor
  · intro hx
    refine ⟨extremePoints_convexHull_subset hx,?_⟩
    have hn : x ∉ convexHull ℝ (S \ {x}) := by
      have h := ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
      apply fun hh => h (convexHull_mono (t := convexHull ℝ S \ {x}) ?_ hh)
      exact fun y hy => ⟨subset_convexHull ℝ _ hy.1,hy.2⟩
    obtain ⟨f,b,hy,hx'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((hS.subset Set.sdiff_subset).isClosed_convexHull ℝ) hn
    refine ⟨fun i => f (Pi.single i 1),fun y hy' hne => ?_⟩
    rw [←repr,←repr]
    exact (hy y (subset_convexHull ℝ _ ⟨hy',hne⟩)).trans hx'
  · rintro ⟨hx,c,hc⟩
    let P : Set (V n) := {y | score c y < score c x ∨ y=x}
    have hP : convexHull ℝ S ⊆ P := by
      apply convexHull_min
      · intro y hy
        by_cases h : y=x
        · exact Or.inr h
        · exact Or.inl (hc y hy h)
      · rintro y (hy|ey) z (hz|ez) a b ha hb hab
        · left
          rw [scoreMix]
          rcases ha.eq_or_lt with h|h
          · have hb' : b=1 := by linarith
            simpa [←h,hb'] using hz
          · linarith [mul_lt_mul_of_pos_left hy h,mul_le_mul_of_nonneg_left hz.le hb,
              congrArg (fun v => v*score c x) hab]
        · subst z
          by_cases h : a=0
          · right
            have hb' : b=1 := by linarith
            simp [h,hb']
          · left
            rw [scoreMix]
            linarith [mul_lt_mul_of_pos_left hy (lt_of_le_of_ne ha (Ne.symm h)),
              congrArg (fun v => v*score c x) hab]
        · subst y
          by_cases h : b=0
          · right
            have ha' : a=1 := by linarith
            simp [h,ha']
          · left
            rw [scoreMix]
            linarith [mul_lt_mul_of_pos_left hz (lt_of_le_of_ne hb (Ne.symm h)),
              congrArg (fun v => v*score c x) hab]
        · subst y
          subst z
          right
          rw [←add_smul,hab,one_smul]
    refine ⟨subset_convexHull ℝ S hx,?_⟩
    rintro y hy z hz ⟨a,b,ha,hb,hab,hm⟩
    by_contra h
    have hy' := (hP hy).resolve_right h
    have hz' : score c z ≤ score c x := (hP hz).elim le_of_lt (fun e => e ▸ le_rfl)
    have hv := congrArg (score c) hm
    rw [scoreMix] at hv
    nlinarith [mul_lt_mul_of_pos_left hy' ha,mul_le_mul_of_nonneg_left hz' hb.le,
      congrArg (fun v => v*score c x) hab]

end
end OMA.S_mo_207139

open OMA.S_mo_207139 in
theorem OMA.solution : type_of% @OMA.S_mo_207139.main := by
  intro n d e hd he
  have h := cutHull d hd e he
  exact ⟨h,fun x => h ▸ actual _ (candFin d e) x⟩
