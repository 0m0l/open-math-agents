import OMAStatements.S_mo_311217

/-!
# Negative association in sampling without replacement

Source: Lwins, https://mathoverflow.net/questions/311217 (CC BY-SA 4.0).
Credit: @connoranderson.

Condition on the number of successes in one block. Uniform subsets in
the two blocks then vary independently. Double counting adjacent layers
shows their increasing-test means vary in opposite directions as that
number increases. A weighted covariance inequality finishes the proof.
-/

namespace OMA.S_mo_311217
open Finset

variable {α : Type*} [DecidableEq α]

noncomputable def layerAvg (A : Finset α) (f : Finset α → ℝ) (i : ℕ) : ℝ :=
  (∑ U ∈ A.powersetCard i, f U) / (A.powersetCard i).card

theorem layer_average_mono (A : Finset α) (f : Finset α → ℝ) (hf : Monotone f)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ A.card) : layerAvg A f i ≤ layerAvg A f j := by
  classical
  let I := A.powersetCard i
  let J := A.powersetCard j
  let m : ℝ := (A.card - i).choose (j - i)
  let k : ℝ := j.choose i
  have row (U : Finset α) (hU : U ∈ I) :
      (∑ V ∈ J, if U ⊆ V then f U else 0) = f U * m := by
    obtain ⟨hUA,hUi⟩ := Finset.mem_powersetCard.mp hU
    rw [← Finset.sum_filter]
    simp [J,m,Finset.card_filter_powersetCard_subset U A j hUA (hUi.trans_le hij),hUi,mul_comm]
  have col (V : Finset α) (hV : V ∈ J) :
      (∑ U ∈ I, if U ⊆ V then f V else 0) = f V * k := by
    obtain ⟨hVA,hVj⟩ := Finset.mem_powersetCard.mp hV
    have eq : I.filter (· ⊆ V) = V.powersetCard i := by
      ext U
      simp only [I,Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hVA,h.2⟩,h.1⟩⟩
    rw [← Finset.sum_filter,eq]
    simp [k,hVj,mul_comm]
  have h : (∑ U ∈ I, f U) * m ≤ (∑ V ∈ J, f V) * k := by
    calc
      _ = ∑ U ∈ I, ∑ V ∈ J, if U ⊆ V then f U else 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun U hU => (row U hU).symm)
      _ ≤ ∑ U ∈ I, ∑ V ∈ J, if U ⊆ V then f V else 0 := by
        exact Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun V _ =>
          by split_ifs with hs; exact hf hs; rfl
      _ = _ := by
        rw [Finset.sum_comm,Finset.sum_mul]
        exact Finset.sum_congr rfl col
  have ci : 0 < (I.card:ℝ) := by
    exact_mod_cast (Finset.card_powersetCard i A).symm ▸ Nat.choose_pos (hij.trans hj)
  have cj : 0 < (J.card:ℝ) := by
    exact_mod_cast (Finset.card_powersetCard j A).symm ▸ Nat.choose_pos hj
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast Nat.choose_pos hij
  have balance : (J.card:ℝ)*k = (I.card:ℝ)*m := by
    simpa only [J,I,k,m,Finset.card_powersetCard,←Nat.cast_mul] using
      congrArg ((↑) : ℕ → ℝ) (Nat.choose_mul (n:=A.card) hij)
  apply (div_le_div_iff₀ ci cj).2
  apply (mul_le_mul_iff_left₀ hk).mp
  calc
    _ = ((∑ U ∈ I, f U)*m)*I.card := by
      change ((∑ U ∈ I, f U)*J.card)*k = _
      rw [mul_assoc,balance]
      ring
    _ ≤ ((∑ V ∈ J, f V)*k)*I.card := mul_le_mul_of_nonneg_right h ci.le
    _ = _ := by ring
end OMA.S_mo_311217

namespace OMA.S_mo_311217
open Finset

theorem split_sum {α : Type*} [DecidableEq α] (A C : Finset α) (h : Disjoint A C)
    (m : ℕ) (H : Finset α → ℝ) :
    (∑ S ∈ (A ∪ C).powersetCard m, H S) =
      ∑ i ∈ Finset.range (m+1), ∑ U ∈ A.powersetCard i, ∑ V ∈ C.powersetCard (m-i), H (U∪V) := by
  classical
  let K := (A∪C).powersetCard m
  have cover {S : Finset α} (hs : S ∈ K) : (S ∩ A) ∪ (S ∩ C) = S := by
    rw [←Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powersetCard.mp hs).1
  have subcard (S : Finset α) (hs : S ∈ K) : (S ∩ A).card ∈ Finset.range (m+1) := by
    have hz := Finset.card_le_card (Finset.inter_subset_left (s₁:=S) (s₂:=A))
    rw [(Finset.mem_powersetCard.mp hs).2] at hz
    exact Finset.mem_range.mpr (by omega)
  rw [←Finset.sum_fiberwise_of_maps_to subcard H]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
  rw [←Finset.sum_product']
  let T := (A.powersetCard i) ×ˢ (C.powersetCard (m-i))
  have parts (p : Finset α × Finset α) (hp : p ∈ T) :
      (p.1 ∪ p.2) ∩ A = p.1 ∧ (p.1 ∪ p.2) ∩ C = p.2 := by
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    have huA := (Finset.mem_powersetCard.mp hu).1
    have hvC := (Finset.mem_powersetCard.mp hv).1
    have hVA := Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hvC)
    have hUC := Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left huA)
    simp [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr huA,
      Finset.inter_eq_left.mpr hvC,hVA,hUC]
  apply Finset.sum_bij' (fun S _ => (S ∩ A,S ∩ C)) (fun p _ => p.1 ∪ p.2)
  · intro S hs
    obtain ⟨hS,hiS⟩ := Finset.mem_filter.mp hs
    have ds : Disjoint (S∩A) (S∩C) := h.mono Finset.inter_subset_right Finset.inter_subset_right
    have he := Finset.card_union_of_disjoint ds
    rw [cover hS,(Finset.mem_powersetCard.mp hS).2,hiS] at he
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hiS⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,by change (S ∩ C).card = m-i; omega⟩⟩
  · intro p hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    obtain ⟨hUA,hUi⟩ := Finset.mem_powersetCard.mp hu
    obtain ⟨hVC,hVi⟩ := Finset.mem_powersetCard.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hUA hVC,?_⟩,?_⟩
    · rw [Finset.card_union_of_disjoint (h.mono hUA hVC),hUi,hVi]
      omega
    · simpa only [(parts p hp).1] using hUi
  · intro S hs
    exact cover (Finset.mem_filter.mp hs).1
  · intro p hp
    exact Prod.ext (parts p hp).1 (parts p hp).2
  · intro S hs
    rw [cover (Finset.mem_filter.mp hs).1]
end OMA.S_mo_311217

namespace OMA.S_mo_311217
open Finset
noncomputable section

private lemma weighted_covariance (s : Finset ℕ) (w a b : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hop : ∀ i ∈ s, ∀ j ∈ s, w i ≠ 0 → w j ≠ 0 → 0 ≤ (a i-a j)*(b j-b i)) :
    (∑ i ∈ s, w i)*(∑ i ∈ s, w i*a i*b i) ≤
      (∑ i ∈ s, w i*a i)*(∑ i ∈ s, w i*b i) := by
  have hterm (i : ℕ) (hi : i∈s) (j : ℕ) (hj : j∈s) :
      0 ≤ (w i*a i)*(w j*b j) + (w i*b i)*(w j*a j) -
        w i*(w j*a j*b j) - (w i*a i*b i)*w j := by
    by_cases h : w i=0
    · simp [h]
    by_cases h' : w j=0
    · simp [h']
    have hprod := mul_nonneg (mul_nonneg (hw i) (hw j)) (hop i hi j hj h h')
    linarith only [hprod]
  have pos := Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (hterm i hi))
  have cross (u v : ℕ→ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, u i*v j) = (∑ i ∈ s, u i)*(∑ j ∈ s, v j) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at pos
  rw [cross (fun i => w i*a i) (fun i => w i*b i),cross (fun i => w i*b i) (fun i => w i*a i),
    cross w (fun i => w i*a i*b i),cross (fun i => w i*a i*b i) w] at pos
  linarith only [pos]

variable {α : Type*} [DecidableEq α]

private lemma layer_sum_eq (A : Finset α) (f : Finset α→ℝ) (i : ℕ) :
    (∑ U ∈ A.powersetCard i, f U) = ((A.powersetCard i).card : ℝ)*layerAvg A f i := by
  by_cases h : A.powersetCard i=∅
  · simp [h,layerAvg]
  · have hc : ((A.powersetCard i).card : ℝ)≠0 := by
      exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    unfold layerAvg
    field_simp

private lemma slice_factor (A C : Finset α) (h : Disjoint A C) (m : ℕ)
    (f g : Finset α → ℝ) :
    (∑ S ∈ (A∪C).powersetCard m, f (S∩A)*g (S∩C)) =
      ∑ i ∈ range (m+1), (∑ U ∈ A.powersetCard i, f U)*(∑ V ∈ C.powersetCard (m-i), g V) := by
  rw [split_sum A C h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro V hV
  have ua := (Finset.mem_powersetCard.mp hU).1
  have vc := (Finset.mem_powersetCard.mp hV).1
  have h₁ : (U∪V)∩A=U := by
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr ua,
      Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left vc),Finset.union_empty]
  have h₂ : (U∪V)∩C=V := by
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr vc,
      Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left ua),Finset.empty_union]
  rw [h₁,h₂]

theorem subset_covariance (A C : Finset α) (h : Disjoint A C) (m : ℕ)
    (f g : Finset α→ℝ) (hf : Monotone f) (hg : Monotone g) :
    (((A∪C).powersetCard m).card : ℝ)*(∑ S ∈ (A∪C).powersetCard m, f (S∩A)*g (S∩C)) ≤
      (∑ S ∈ (A∪C).powersetCard m, f (S∩A))*(∑ S ∈ (A∪C).powersetCard m, g (S∩C)) := by
  let w (i : ℕ) : ℝ := ((A.powersetCard i).card : ℝ)*((C.powersetCard (m-i)).card : ℝ)
  let a (i : ℕ) := layerAvg A f i
  let b (i : ℕ) := layerAvg C g (m-i)
  have h0 := slice_factor A C h m (fun _ => 1) (fun _ => 1)
  have h1 := slice_factor A C h m f (fun _ => 1)
  have h2 := slice_factor A C h m (fun _ => 1) g
  have h12 := slice_factor A C h m f g
  simp only [one_mul,mul_one,Finset.sum_const,nsmul_eq_mul] at h0 h1 h2
  rw [h0,h1,h2,h12]
  have upper (D : Finset α) (i : ℕ) (hi : ((D.powersetCard i).card:ℝ)≠0) : i≤D.card := by
    by_contra! bad
    exact hi (by simp [Finset.card_powersetCard,Nat.choose_eq_zero_of_lt bad])
  have hm (i j : ℕ) (wi : w i≠0) (wj : w j≠0) (hij : i≤j) : a i≤a j ∧ b j≤b i := by
    exact ⟨layer_average_mono A f hf hij (upper A j (left_ne_zero_of_mul wj)),
      layer_average_mono C g hg (Nat.sub_le_sub_left hij _) (upper C (m-i) (right_ne_zero_of_mul wi))⟩
  have hh := weighted_covariance (range (m+1)) w a b (fun i => by dsimp [w];positivity)
    (by
      intro i _ j _ wi wj
      rcases le_total i j with hij|hji
      · obtain ⟨ha,hb⟩ := hm i j wi wj hij
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
      · obtain ⟨ha,hb⟩ := hm j i wj wi hji
        exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  simp_rw [layer_sum_eq A f,layer_sum_eq C g]
  simpa only [a,b,w,mul_assoc,mul_left_comm,mul_comm] using hh

end
end OMA.S_mo_311217

namespace OMA.S_mo_311217

private lemma success_card {n m : ℕ} (hm : m≤n) (σ : Equiv.Perm (Fin n)) :
    (successSet m σ).card=m := by
  classical
  let e : successSet m σ ≃ Fin m :=
    { toFun := fun i => ⟨(σ i.1).val,(Finset.mem_filter.mp i.2).2⟩
      invFun := fun j => ⟨σ.symm (j.castLE hm),by simp [successSet]⟩
      left_inv := fun i => by apply Subtype.ext;apply σ.injective;simp
      right_inv := fun j => by apply Fin.ext;simp }
  simpa using Fintype.card_congr e

private lemma perm_sends {n : ℕ} (s t : Finset (Fin n)) (hc : s.card=t.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, e i ∈ t ↔ i ∈ s := by
  classical
  let f : s ≃ t := Finset.equivOfCardEq hc
  let g : {i : Fin n // i ∉ s} ≃ {i : Fin n // i ∉ t} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,hc])
  let e := Equiv.subtypeCongr (p:=fun i => i∈s) (q:=fun i => i∈t) f g
  refine ⟨e,?_⟩
  intro i
  by_cases hi : i ∈ s
  · simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hi,hi]
  · simpa [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hi,hi] using (g ⟨i,hi⟩).property

lemma uniform_successSet (n m : ℕ) (hm : m≤n) : ∃ c : ℕ, ∀ H : Finset (Fin n) → ℝ,
    (∑ σ : Equiv.Perm (Fin n), H (successSet m σ)) =
      (c:ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, H S := by
  classical
  let I := successSet m (Equiv.refl (Fin n))
  let fiber (s : Finset (Fin n)) := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => successSet m σ=s)
  have hcard (s : Finset (Fin n)) (hs : s.card=m) : (fiber I).card=(fiber s).card := by
    obtain ⟨e,he⟩ := perm_sends s I (hs.trans (success_card hm _).symm)
    let J : Equiv.Perm (Equiv.Perm (Fin n)) :=
      {toFun := fun σ => e.trans σ
       invFun := fun σ => e.symm.trans σ
       left_inv := fun σ => by ext;simp
       right_inv := fun σ => by ext;simp}
    have J_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) : (J σ) i=σ (e i) := rfl
    apply Finset.card_bijective J J.bijective
    intro σ
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h;ext i
      simpa only [successSet,Finset.mem_filter,Finset.mem_univ,true_and,J_apply] using
        (Finset.ext_iff.mp h (e i)).trans (he i)
    · intro h;ext i
      have h' := (Finset.ext_iff.mp h (e.symm i)).trans (he (e.symm i)).symm
      simpa only [successSet,Finset.mem_filter,Finset.mem_univ,true_and,J_apply,
        Equiv.apply_symm_apply] using h'
  refine ⟨(fiber I).card,?_⟩
  intro H
  let U := (Finset.univ : Finset (Fin n)).powersetCard m
  have maps (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) : successSet m σ ∈ U := by
    simp [U,success_card hm]
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun σ => H (successSet m σ)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hS : s.card=m := (Finset.mem_powersetCard.mp hs).2
  calc
    _ = ∑ _σ ∈ fiber s, H s := by
      apply Finset.sum_congr rfl;intro σ hσ
      exact congrArg H (Finset.mem_filter.mp hσ).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul,← hcard s hS]

end OMA.S_mo_311217

namespace OMA.S_mo_311217
open Finset

theorem sample_covariance (n m : ℕ) (hm : m≤n) (A B : Finset (Fin n)) (hd : Disjoint A B)
    (f g : Finset (Fin n) → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A) * g (successSet m σ ∩ B)) ≤
      (∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A)) *
      (∑ σ : Equiv.Perm (Fin n), g (successSet m σ ∩ B)) := by
  classical
  have hB : B ⊆ Aᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr (fun ha => Finset.disjoint_left.mp hd ha hi)
  let g' := fun V : Finset (Fin n) => g (V∩B)
  have hg' : Monotone g' := fun _ _ h => hg (Finset.inter_subset_inter_right h)
  have hsub := subset_covariance A Aᶜ disjoint_compl_right m f g' hf hg'
  simp only [g',Finset.union_compl,Finset.inter_assoc,Finset.inter_eq_right.mpr hB] at hsub
  obtain ⟨c,hc⟩ := uniform_successSet n m hm
  have hc0 := hc (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc0
  rw [hc0,hc (fun S => f (S∩A)*g (S∩B)),hc (fun S => f (S∩A)),hc (fun S => g (S∩B))]
  nlinarith only [mul_le_mul_of_nonneg_left hsub (sq_nonneg (c:ℝ))]

end OMA.S_mo_311217

theorem OMA.solution : type_of% @OMA.S_mo_311217.main := by
  intro n k m _ hm A B _ hd f g hf hg
  exact OMA.S_mo_311217.sample_covariance n m hm A B hd f g hf hg
